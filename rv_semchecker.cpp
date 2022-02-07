/*
 * rv_semchecker.cpp
 *
 *  Created on: Nov 19, 2011
 *      Author: edima
 */
#include "rv_framasum.h"
#include <rv_error.h>
#include <rv_consts.h>
#include <rv_macros.h>
#include <rv_etc.h>
#include "rv_semchecker.h"
#include <rv_gen.h>
#include "rv_glob.h"
#include "rv_arrays.h"
#include "rv_replace.h"
#include "rv_propagate.h"
#include "rv_summarizer.h"
#include "RVTextualUnroller.h"
#include "RVArithConverter.h"
#define RV_SECTION RV_SEC_MAIN

using namespace std;


RVSemChecker::RVSemChecker(const RVMain& o)
	: RVMain(o), m_boundedMemchkUsed(false)
{
	RVGlob::pushPtr(RVGlob::GLOB_RV_ARRAYS, new RVArrays(m_temps));
}

RVSemChecker::~RVSemChecker() {
	delete& rv_arrays();
	RVGlob::popPtr(RVGlob::GLOB_RV_ARRAYS);
}


class RVSemCheckResultReporter {
public:
	RVSemCheckResultReporter(const RVFuncPair* pfp, const string& semchk_dir,
		const string& fname, int semchk_timeout,
		ofstream& rv_log)
		: m_resCode(RVCommands::ILLEGAL_ID),
		m_pfp(pfp),
		m_semchk_dir(semchk_dir),
		m_fname(fname),
		m_semchk_timeout(semchk_timeout),
		m_rvLog(rv_log) {}


	~RVSemCheckResultReporter() {
		switch (m_resCode) {
		case RVCommands::UNKNOWN:
			rv_errstrm << "UNKOWN result : CBMC failed compile or CTRL-C from outside "
				<< m_fname << ".rv.c) for cbmc !" "\n  ";
			break;

		case RVCommands::UNCOMPILABLE:
			rv_errstrm << "Internal error: RVMain::check_semantic_equivalence() generated an uncompilable file ("
				<< m_fname << ".rv.c) for cbmc !\n  (see " << m_semchk_dir << m_fname << ".gcc) \n";
			break;

		case RVCommands::TIMEOUT:
			rv_errstrm << "Info: RVMain::check_semantic_equivalence() reached timeout on \""
				<< m_fname << "\" (timeout = " << m_semchk_timeout << " cpu seconds).\n";
			break;

		case RVCommands::IO_ERROR:
			rv_errstrm << "Warning: failed to generate semantic check for: " << m_pfp->side_name[0] << "\n";
			if (DBG) rv_errstrm << "RVMain::check_semantic_equivalence(): function pair \""
				<< m_pfp->name << "\" is assumed \"semantically different\".\n";
			//m_pfp->passed_semantic_check( false );
			break;

		case RVCommands::SUCCESS:
			m_rvLog << m_pfp->side_name[0] << " == " << m_pfp->side_name[1] << "\n";
			break;

		case RVCommands::FAIL:
			m_rvLog << m_pfp->side_name[0] << " != " << m_pfp->side_name[1] << "\n";
			break;

		default:
			fatal_error((char*)"RVMain::check_semantic_equivalence(): unsupported error code");
			return;
		}
	}

	RVCommands::ResCode operator= (RVCommands::ResCode v) {
		m_resCode = v;
		return v;
	}

private:
	RVCommands::ResCode m_resCode;
	const RVFuncPair* m_pfp;
	const string& m_semchk_dir;
	const string& m_fname;
	int                 m_semchk_timeout;
	ofstream& m_rvLog;
};

RVCommands::ResCode RVSemChecker::check_semantic_equivalence(int f0_id, const std::set<int> idsOfUfs[2], std::string side0_fpath, std::string side1_fpath, const bool apply_CS_PART_EQ)
{

	RVFuncPair* pfp = rv_ufs.getFuncPairById(f0_id, 0, true);
	if (pfp == NULL)
		return RVCommands::ILLEGAL_ID;

	if (apply_CS_PART_EQ) {
		if (DBG)  rv_errstrm << "Trying to apply CS_PART_EQ\n";
		RVCommands::ResCode res = checkRecursiveEquivalence(pfp, idsOfUfs, side0_fpath, side1_fpath);
		if (res == RVCommands::ResCode::SUCCESS)
			return res;
		// If CS_PART_EQ failed, continue normally.
	}

	std::string fname = rv_commands.combineFilePath(base_name, pfp->name); // ofer: used to include + "_" in the middle
	RVSemCheckResultReporter errcode(pfp, semchk_dir, fname, semchk_timeout, *m_pLog);
	if (is_checking_partial_equiv() && pfp->is_equal_semantics())
		return errcode = RVCommands::SUCCESS;

	decision_params.pIdsOfUfs_0 = idsOfUfs;
	decision_params.pIdsOfUfs_1 = idsOfUfs + 1;

	bool baseCaseChkres = false;
	if (seperate_basecase_proof || unrollingIsUsed(pfp->side_name[0])) {
		baseCaseChkres = proveBaseCase(pfp->side_name[0], side0_fpath, side1_fpath);
		if (!baseCaseChkres) {

			return errcode = RVCommands::FAIL;
		}
	}
	else {
		baseCaseChkres = true;
	}


	bool outputGenerated = generate_output(fname, pfp->side_name[0], side0_fpath, side1_fpath);

	decision_params.pIdsOfUfs_0 = NULL;
	decision_params.pIdsOfUfs_1 = NULL;

	if (!outputGenerated) {
		//pfp->passed_semantic_check( false );
		return errcode = RVCommands::IO_ERROR;
	}

	if (DBG) rv_errstrm << "Semantic Check side0(" << pfp->side_name[0] << ")\tside1(" << pfp->side_name[1] << ") \n";


	bool chkres = rv_commands.run_sem_check(semchk_dir,
		fname,
		K > 0 ? K : -1,
		semchk_timeout,
		m_bAbortIfUnknownCbmcErr,
		m_c99, unitrv, mutual_term_check);

	//pfp->passed_semantic_check( chkres );

	errcode = rv_commands.get_result();
	if (DBG) {
		string resstr("was verified to be ");
		if (chkres)
			resstr.append(mutual_term_check ? "mutually terminating" : "semantically equal");
		else
			resstr.assign("failed the semantic check");
		rv_errstrm << DBG_INFO << "Function pair \"" << pfp->name << "\" " << resstr << ".\n";
	}

	return chkres && baseCaseChkres ? RVCommands::SUCCESS : RVCommands::FAIL;
}

// The implemantation of CS-PART-EQ
RVCommands::ResCode RVSemChecker::checkRecursiveEquivalence(RVFuncPair* pfp, const std::set<int> idsOfUfs[2], const std::string side0_fpath, const std::string side1_fpath)
{
	string side_paths[2] = { side0_fpath, side1_fpath };
	bool are_equivalent = true;
	string assumptions[2][3] = { {"1","1","1" },{"1","1","1" } };; // This object will maintain the assumptions that are held on each side, devided to base case, gap case and step case assumptions. Assumptions are set to TRUE by default.

	/*OXOXOXOXOOXOXOXOXOOXOXOXOXOXOXOOXOXOXOXOOXOXOXOXOXOXOOXOXOXOXOOXOXOXOXOXOXOOXOXOXOXOOXOX*/
	/*
	createVerificationTask(pfp, side_paths, assumptions, BASECASE_PRECONDITION, ""); // For generating base case path predicates
	createVerificationTask(pfp, side_paths, assumptions, BASECASE_PROOF, ""); // For bascase proof
	createVerificationTask(pfp, side_paths, assumptions, GET_ALL_PATHS, ""); // For generating all the paths predicates
	*/
	/*OXOXOXOXOOXOXOXOXOOXOXOXOXOXOXOOXOXOXOXOOXOXOXOXOXOXOOXOXOXOXOOXOXOXOXOXOXOOXOXOXOXOOXOX*/
	list<string>* paths_predicates[2];

	paths_predicates[0] = getAllPathsPredicates(pfp, side_paths, assumptions, 0);// Nothing should be assumed here
	paths_predicates[1] = getAllPathsPredicates(pfp, side_paths, assumptions, 1);// Nothing should be assumed here

	assumptions[0][BASECASE] = getBaseCasePrecondition(pfp, side_paths, assumptions, 0, "");// Nothing should be assumed here
	assumptions[1][BASECASE] = getBaseCasePrecondition(pfp, side_paths, assumptions, 1, "");// Nothing should be assumed here
	for (const string& pp0 : *paths_predicates[0]) {
		for (const string& pp1 : *paths_predicates[1]) {
			assumptions[0][STEPCASE] = pp0;
			assumptions[1][STEPCASE] = pp1;
			string sync_unrolling = generateSyncUnrolling(pfp, side_paths, assumptions);// !BASECASE || STEPCASE 
			assumptions[0][GAPCASE] = getBaseCasePrecondition(pfp, side_paths, assumptions, 0, sync_unrolling);// BASECASE || STEPCASE before main calls
			assumptions[1][GAPCASE] = getBaseCasePrecondition(pfp, side_paths, assumptions, 1, sync_unrolling);// BASECASE || STEPCASE before main calls
			bool base_equivalance = proveExtendedBaseCase(pfp, side_paths, assumptions, sync_unrolling);// GAPCASE before main calls
			bool step_equivalance = proveStepCase(pfp, side_paths, assumptions, sync_unrolling);// STEPCASE && !GAPCASE before main calls
			are_equivalent = are_equivalent && base_equivalance && step_equivalance;
		}
	}

	return are_equivalent ? RVCommands::ResCode::SUCCESS : RVCommands::ResCode::FAIL;
}


std::list<std::string>* RVSemChecker::getAllPathsPredicates(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], int side) {
	string file_path = createVerificationTask(pfp, side_paths, assumptions, GET_ALL_PATHS, "");
	if (file_path.empty())
		return NULL;
	return rv_commands.run_path_predicates_generation(file_path, "chk" + std::to_string(side) + "_" + pfp->side_name[side]);

}

std::string RVSemChecker::getBaseCasePrecondition(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], int side, const string sync_unrolling)
{
	string file_path = createVerificationTask(pfp, side_paths, assumptions, BASECASE_PRECONDITION, sync_unrolling);
	if (file_path.empty())
		return "";
	return rv_commands.run_basecase_precondition_generation(file_path, "chk" + std::to_string(side) + "_" + pfp->side_name[side]);
}

std::string RVSemChecker::generateSyncUnrolling(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3])
{
	string file_path = createVerificationTask(pfp,side_paths,assumptions,SYNC_UNROLLING,"");
	/*if (file_path.empty())
		return "";*/// Return this when the func bellow is no longer a stub
	return rv_commands.run_sync_unrolling_generation(file_path);
}

std::string RVSemChecker::createSyncUnrollingFile(const std::string side_paths[2], const std::string assumptions[2][3])
{
	/*
		TODO:
		1. Add depth and id of the recursive call to the function's signature.
		2. Add at the beginning of the functions assume(assumption[i][STEPCASE] && !assumption[i][BASECASE]).
		3. Add after the assumption a non_det() condition that will record the input arguments.
	*/
	return "";
}


bool RVSemChecker::proveExtendedBaseCase(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], const std::string sync_unrolling)
{
	createVerificationTask(pfp, side_paths, assumptions, BASECASE_PROOF, sync_unrolling);
	//Follow algorithm 5
	return false;
}

bool RVSemChecker::proveStepCase(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], const std::string sync_unrolling)
{
	string file_path = createVerificationTask(pfp, side_paths, assumptions, STEPCASE_PROOF, sync_unrolling);
	if (file_path.empty())
		return "";
	//Follow algorithm 6
	return false;
}

const std::string RVSemChecker::generateSuffix(const FileGenerationMode mode)
{
	switch (mode)
	{
	case GET_ALL_PATHS: return "get_paths.pc";
	case BASECASE_PRECONDITION: return "bc_cond.pc";
	case BASECASE_PROOF: return "bc_proof.klee";
	case STEPCASE_PROOF: return "rv";
	case SYNC_UNROLLING: return "su.rv";
	default:
		rv_errstrm << "received unknown FileGenerationMode:" << mode;
		return NULL;
	}
}



bool RVSemChecker::generate_output(const std::string& fname, const std::string& pair_name, std::string side0_fpath, std::string side1_fpath)
{
	string ofname = rv_commands.combineFilePath(semchk_dir, fname, RV_OUTPUT_EXT);
	string aufname("");
	set<string> special_func_lst;
	bool check_cps = decision_params.allow_cps_in_ufs;
	bool gen_recursive = false;

	decision_params.allow_ubs = (ubs_depth_k > 1);

	RVFramaSum sum0(rv_parser.side_parsetree[0], &m_temps, &rv_commands);
	sum0.start(frama);
	RVFramaSum sum1(rv_parser.side_parsetree[1], &m_temps, &rv_commands);
	sum1.start(frama);


	RVMainGen maingen(m_temps, rv_parser.side_parsetree, pair_name);
	maingen.set_unitrv(unitrv);
	maingen.set_ubs_depth(ubs_depth_k);
	maingen.set_read_only_globals(read_only_globals);
	maingen.setMain(this);
	maingen.set_input_assumption("1");



	if (!maingen.check_mains(true)) {
		rv_errstrm << "**  Error: Can't generate calls to \"" << pair_name
			<< "\" with appropreate arguments. \n";
		return false;
	}

	if (DBG) rv_errstrm << "generate_output(" << pair_name << ")\n";

	/* decide which pairs will be generated as UFs */
	m_mainPair = maingen.get_main_pair();
	rv_ufs.decide_ufs_fname(aufname, decision_params, m_mainPair);

	/* mark all functions which we may need in this output file: */
	RVMarkNeededDfs needed_dfs(rv_parser.side_parsetree, pair_name);

	if (DBG) rv_errstrm << DBG_INFO << "before semcheck processing: \n";

	RVFuncPair* semchk_pair = maingen.get_main_pair();
	if (semchk_pair == NULL)
		fatal_error("Internal: in generate_output() - no semchk_pair during semantic_check !\n");

	gen_recursive = semchk_pair->side_func[0]->fnode.recursive && semchk_recursive;

	if (DBG) {
		PRT_VAR("pair_name", pair_name);
		rv_errstrm << DBG_INFO << "open output file and start generation.\n";
	}

	RVDischarger discharger;
	if (!m_temps.open(discharger, ofname, seperate_basecase_proof, ios_base::out)) {
		rv_errstrm << "Error: Unable to open output file: \"" << ofname << "\"\n";
		rv_errstrm << "  for semantic function equality check of function: " << pair_name << " \n";
		return false;
	}

	m_temps.set_max_records(max_records);

	start_generation(check_cps);

	if (DBG) rv_errstrm << DBG_INFO << "P24: Start print renamed version of each side: \n";

	RVRenameTree* ren[2] = { NULL, NULL };

	m_temps.flush();

	rv_unroller* unroller0 = NULL, * unroller1 = NULL;
	if (side0_unroll_threshold >= 0 && side1_unroll_threshold >= 0) {
		unroller0 = new rv_unroller(side0_unroll_threshold, 0);
		unroller1 = new rv_unroller(side1_unroll_threshold, 1);
	}
	else {
		unroller0 = NULL;
		unroller1 = NULL;
	}


	/* prepare side: rename all identifiers: */
	ren[0] = prepare_side(0, side0_fpath, semchk_pair, check_cps, gen_recursive, NULL);
	discharger.addDischargeeHeapPtr(ren[0]);
	ren[1] = prepare_side(1, side1_fpath, semchk_pair, check_cps, gen_recursive, NULL);
	discharger.addDischargeeHeapPtr(ren[1]);

	if (NULL == ren[0] || NULL == ren[1]) {
		m_temps.close(discharger);
		return false;
	}

	int side_thresholds[2] = { side0_unroll_threshold, side1_unroll_threshold };
	if (side0_unroll_threshold != -1 || side1_unroll_threshold != -1) {
		unrollSide(0, pair_name, ren, side_thresholds[0], true);
		unrollSide(1, pair_name, ren, side_thresholds[1], true);
	}


	m_temps.flush();
	/*  RVSummarizer summarizer_side0(fname, side0_fpath, &rv_commands, 0);
	 RVSummarizer summarizer_side1(fname, side1_fpath, &rv_commands, 1);
   */
	unique_ptr<RVUFGen> ufgen(mutual_term_check ? new RVReUfGen(m_temps, sum0, sum1, seperate_basecase_proof) //DIMA_REACH_EQUIV
		: new RVUFGen(m_temps, sum0, sum1, seperate_basecase_proof));

	ufgen->set_unitrv(unitrv);
	ufgen->set_rens(rv_parser.side_parsetree, ren);
	ufgen->set_ubs_depth(ubs_depth_k);
	ufgen->set_look_back(ufs_look_back);
	ufgen->set_read_only_globals(read_only_globals);
	ufgen->set_is_mutual_termination_tokens_created(false);
	ufgen->set_is_mutual_termination_set(mutual_term_check);
	ufgen->setMain(this);

	/* print all global decelerations: */
	if (!print_global_decls(ren[0], ren[1], NO_CS_PART_EQ)) {
		m_temps.close(discharger);
		return false;
	}

	m_temps.flush();



	/* process sides and output them renamed and with check point code to outstream: */

	{
		bool res;
		if (DBG) rv_errstrm << "/*** Functions side 0: ***/\n";
		m_temps.print("\n/*** Functions side 0: ***/\n");
		res = ren[0]->print_all(m_temps, false, true);
		if (DBG) rv_errstrm << "/*** Functions side 1: ***/\n";
		m_temps.print("\n/*** Functions side 1: ***/\n");
		res = res && ren[1]->print_all(m_temps, false, true);
		if (!res) { m_temps.close(discharger);  return false; }
	}

	m_temps.flush();


	if (DBG) rv_errstrm << DBG_INFO << "P25\n";
	/* UF generation */


	try {
		ufgen->gen_ufs(decision_params.allow_cps_in_ufs); // makes equivalent descendants uninterpreted.


		if (gen_recursive) {
			ufgen->gen_one_uf(semchk_pair, decision_params.allow_cps_in_ufs, true); // makes a recursive call uninterpreted.
			//mutual_term_check = mutual_term_check && ufgen->get_is_created_mutual_termination_tokens();
			if (mutual_term_check) {
				//ufgen->gen_initializing_of_unitrv_mutual_termination_variables_function(semchk_pair);
			}
		}
		//ufgen->gen_initializing_of_unitrv_mutual_termination_variables_function();

		//mutual_term_check = mutual_term_check && ufgen->get_is_created_mutual_termination_tokens();

		/*if (mutual_term_check){
			ufgen->gen_initializing_of_unitrv_mutual_termination_variables_function(semchk_pair);
		}*/

		//ren[0]->delete_parsetree(); // Could be executed automatically
		//ren[1]->delete_parsetree(); // upon leaving this method.

		//DIMA_REACH_EQ
		check_cps = mutual_term_check;


		if (!unitrv) {
			if (DBG) rv_errstrm << DBG_INFO << "P26\n";
			if (check_cps) ufgen->generate_aux();
			if (DBG) rv_errstrm << DBG_INFO << "P27\n";

			//Generating the main function
			m_temps.print("  /* now starting main */\n");
			m_temps.gen_main_head();
			m_temps.separate_uf_streams();
			maingen.gen_main(check_cps);
			//m_temps.unite_uf_streams();  // we now unite inside gen_main
		}


		if (DBG) rv_errstrm << DBG_INFO << "P28\n";

		m_temps.close(discharger);
		cout << "the value of mutual term check: " << mutual_term_check << "\n";
		if (mutual_term_check)
			ufgen->determineLoopBackDepths(ofname, *this, fname);

		return true;
	}
	catch (RVSemCheckException e) {
		rv_errstrm << "Aborting semantic check: " << e.getMsg() << '\n';
		return false;
	}
}

void RVSemChecker::generate_channels()
{
	SymEntry* se;
	HashTblIter hit = accessDirectives().get_channels_iter();
	if (DBG) rv_errstrm << DBG_INFO << "generate_channels()\n";
	for (se = hit.begin(); !hit.end(); se = hit.next())
		if (RVDirectives::is_channel(se))
			m_temps.gen_channel(se->name);
}


void RVSemChecker::start_generation(bool gen_channels)
{
	if (DBG) rv_errstrm << DBG_INFO << "enter start_generation()\n";
	// m_temps.gen_cbmc_func_headers();
	m_temps.include_rv_declarations(); // ofer: now all declarations in rv_declarations.h
	if (external_inputs > 0) {
		stringstream s;
		s << external_inputs;
		m_temps.print("#define RV_MAX_INPUTS " + s.str() + "\n");
		m_temps.print("#include \"rv_inputs.c\"");
	}

	if (gen_channels) {
		m_temps.gen_channel_def();
		if (DBG) rv_errstrm << DBG_INFO << "after gen_channel_def()\n";
		m_temps.gen_RVCHECK();

		generate_channels();
		if (DBG) rv_errstrm << DBG_INFO << "after generate_channels()\n";
	}
}

bool RVSemChecker::print_global_decls(RVRenameTree* ren0, RVRenameTree* ren1,FileGenerationMode mode)
{
	CHK_NULL1(ren0, "RVMain::print_global_decls()");
	CHK_NULL1(ren1, "RVMain::print_global_decls()");

	bool ret = true;

	if (unitrv) {
		m_temps.print("\n/*** global declarations of both sides: ***/\n");
		ret = ren0->print_mutual_global_declarations(m_temps, get_all_uf_names(), mutual_term_check) && ret;
	}

	if (mode == NO_CS_PART_EQ || mode == UNDEFINED) {
		string s = GLOBAL_BASECASE_FALG_NAME;
		m_temps.print(UNROLLING_GLOBAL_VARIABLES_START);
		m_temps.print("int " + s + " = 0;\n");

		m_temps.print(UNROLLING_GLOBAL_VARIABLES_END);
	}
	if(mode == SYNC_UNROLLING) {
		printRecordingArraysAndSize(ren0, ren1);
	}


	m_temps.print("\n/*** global declarations side 0: ***/\n");
	ret = ren0->print_all(m_temps, true, false) && ret;
	m_temps.print("\n/*** global declarations side 1: ***/\n");
	ret = ren1->print_all(m_temps, true, false) && ret;
	m_temps.print("\n/*** end of global declarations side 1: ***/\n");


	//  DIMA_DEL
	//  const std::set<std::string>& special_func_lst = ren[0]->get_recursive_func_lst();
	//
	//  // Special case for the recursive calls
	//  //
	//
	//
	//  for (set<string>::const_iterator i = special_func_lst.begin(); i != special_func_lst.end(); ++i) {
	//	  ret = ren[0]->print_uf_rec_decl(*i , rv_outstrm)  && ret;
	//	  ret = ren[1]->print_uf_rec_decl(*i , rv_outstrm)  && ret;
	//  }

	if (arrays_to_uas)
		ret = rv_arrays().gen_prototypes() && ret;
	m_temps.print("/*** end of global declarations. ***/\n");
	return ret;
}

RVRenameTree* RVSemChecker::prepare_side(const RVSide& side, Project* pt, RVFuncPair* semchk_pair, bool check_cps,
	bool recursive, rv_unroller* unroller) {


	bool ret = true;
	RVRenameTree* ren(new RVRenameTree(pt, side, unroller));

	ren->set_unitrv(unitrv);

	if (semchk_pair)
		ren->set_semchk_pair(semchk_pair, recursive);

	if (check_cps)
		ren->set_directs(&accessDirectives());

	RVTypeProp rv_type_prop("RVSemChecker::prepare_side");
	/* do type prop - mainly to fix struct component entries  */
	ret = rv_type_prop.process_all(pt, side) && ret;

	/* Note: the func names are checked thru rv_parser.is_needed(). */
	if (!keep_all_code)
		ret = ren->remove_unneeded_funcs() && ret;

	/* replace array decls and types with the UA form: */
	if (arrays_to_uas)
		ret = rv_arrays().replace_array_decls_and_types(pt, side.index()) && ret;


	ret = ren->rename_all(decision_params) && ret;


	if (ret) {
		if (unitrv) {
			std::vector<std::string>* all_uf_names = get_all_uf_names();
			ren->adjust_all_functions_to_unitrv(ren->get_parse_tree(), side.index(), all_uf_names);
		}
		return ren;
	}
	delete ren;
	return NULL;
}

RVRenameTree* RVSemChecker::prepare_side(const RVSide& side,
	const string& side_fpath,
	RVFuncPair* semchk_pair,
	bool check_cps,
	bool recursive,
	rv_unroller* unroller)
	// returns the rename after renaming - but before printed anything
{
	RVParse parser;
	if (!parser.parse_path(side_fpath, side.toString()))
		return NULL;

	bool ret = true;
	Project* pt = parser.take_parsetree();

	return prepare_side(side, pt, semchk_pair, check_cps, recursive, unroller);
}


void RVSemChecker::warnBoundedMemchkUsed(void) {
	if (m_boundedMemchkUsed) return;
	stringstream w;
	w << "The check of (" << getMainPair()->side_name[0] << ", "
		<< getMainPair()->side_name[1]
		<< ") relied on an assumption that the contents dereferenced by a void* pointer cannot exceed "
		<< RV_VOID_PTR_SIZE << " bytes (this size is controlled by RV_VOID_PTR_SIZE).\n";
	warn(w.str(), DBG_INFO);
	m_boundedMemchkUsed = true;
}

std::vector<std::string>* RVSemChecker::get_all_uf_names()
{
	std::vector<std::string>* ret = new std::vector<std::string>();

	HashTblIter  it = rv_ufs.get_func_pair_iter(1);
	RVFuncPair* pfp;
	SymEntry* item;
	bool         first = true;

	/*for all RVFuncPairs in RVFuncPairList aufs (automatic) or fufs (forced): */
	for (item = it.begin(); !it.end(); item = it.next()) {
		pfp = (RVFuncPair*)item->u2FunctionDef;
		if (DBG) {
			rv_errstrm << "print_first_call_flag_variable(" << pfp->name << ")\n";
			rv_errstrm << "is_needed : " << pfp->is_needed() << " is_uf :" << pfp->is_uf() << "\n";
		}
		assert(pfp->valid_pair());
		if (pfp && pfp->is_uf()) {
			std::string name = pfp->name;
			std::string flag_name = "rvt_token_" + name + "_first_call_to_uf_flag";
			ret->push_back(flag_name);
		}
	}

	return ret;
}

bool RVSemChecker::unrollingIsUsed(const std::string& pair_name)
{
	string aufname("");
	RVMainGen maingen(m_temps, rv_parser.side_parsetree, pair_name);
	maingen.set_unitrv(unitrv);
	maingen.set_ubs_depth(ubs_depth_k);
	maingen.set_read_only_globals(read_only_globals);
	maingen.setMain(this);

	if (!maingen.check_mains(true)) {
		rv_errstrm << "**  Error: Can't generate calls to \"" << pair_name
			<< "\" with appropriate arguments. \n";
		return false;
	}

	bool gen_recursive = maingen.get_main_pair()->side_func[0]->fnode.recursive && semchk_recursive;
	return gen_recursive && side0_unroll_threshold >= 0 && side1_unroll_threshold >= 0;
}

bool RVSemChecker::proveBaseCase(const std::string& pair_name, std::string side0_fpath, std::string side1_fpath)
{
	string side_paths[2] = { side0_fpath, side1_fpath };
	int side_thresholds[2] = { side0_unroll_threshold, side1_unroll_threshold };
	int side_unwind[2] = { side0_unwind, side1_unwind };


	keep_all_code = true;
	if (!(createBaseCaseTestFile(pair_name, side_paths, side_thresholds, 0) &&
		createBaseCaseTestFile(pair_name, side_paths, side_thresholds, 1))) {
		rv_errstrm << "Unable to create base case test file\n";
		return false;
	}
	keep_all_code = false;

	return checkBaseCaseEquivalence(pair_name, side_unwind);
}

//keep_all_code has to be true for this to work.
std::string RVSemChecker::createVerificationTask(const RVFuncPair* pfp, const std::string side_paths[2], const string assumptions[2][3], const FileGenerationMode mode, const string sync_unrolling)
{
	keep_all_code = true;
	RVDischarger discharger;
	std::string file_path = rv_commands.combineFilePath(semchk_dir, pfp->side_name[0] + "." + generateSuffix(mode) + ".c");
	if (!m_temps.open(discharger, file_path, false, ios_base::out)) {
		rv_errstrm << "Unable to open m_temps for file " << pfp->side_name[0] << "\n";
		keep_all_code = false;
		return "";
	}

	RVParse parser;
	Project* p[2];
	parser.parse_path(side_paths[0], "");
	p[0] = parser.take_parsetree();
	parser.parse_path(side_paths[1], "");
	p[1] = parser.take_parsetree();

	RVMainGen maingen(m_temps, p, pfp->side_name[0]);
	maingen.set_ubs_depth(ubs_depth_k);
	maingen.set_unitrv(false);
	maingen.set_read_only_globals(read_only_globals);
	maingen.setMain(this);
	maingen.set_input_assumption("1");
	maingen.set_file_generation_mode(mode);
	maingen.set_assumptions(assumptions);


	m_temps.set_max_records(max_records);

	if (!maingen.check_mains(true)) {
		rv_errstrm << "**  Error: Can't generate calls to \"" << pfp->side_name[0]
			<< "\" with appropriate arguments. \n";
		keep_all_code = false;
		return "";
	}

	RVFuncPair* semchk_pair = maingen.get_main_pair();

	RVRenameTree* ren[2] = { NULL, NULL };
	ren[0] = prepare_side(0, side_paths[0], semchk_pair, false, false, NULL);
	ren[1] = prepare_side(1, side_paths[1], semchk_pair, false, false, NULL);
	if (NULL == ren[0] || NULL == ren[1]) {
		rv_errstrm << "Failed when preparing sides\n";
		keep_all_code = false;
		return "";
	}
	if (sync_unrolling.empty() && mode == BASECASE_PRECONDITION) {
		// This is invoked on the first time basecase precondition is invoked - for generating the sync unrolling base case precondition 
		blockSide(0, pfp->side_name[0], ren);
		blockSide(1, pfp->side_name[1], ren);
		m_temps.flush();
	}
	if (sync_unrolling.empty() && mode == SYNC_UNROLLING) {
		blockBaseCase(pfp, ren, assumptions);
		addNonDetRecording(pfp, ren);
		addDepthAndLoc(pfp,ren);
		m_temps.flush();
	}
	
	if (!sync_unrolling.empty() && mode != BASECASE_PROOF) {
		unrollSide(0, pfp->side_name[0], ren, sync_unrolling, mode);
		unrollSide(1, pfp->side_name[1], ren, sync_unrolling, mode);
		m_temps.flush();
	}


	//RVArithConverter* conv0 = new RVArithConverter(ren[0]->parsetree);
	//conv0->convert_abstract_arithmetics_to_concrete();
	//RVArithConverter* conv1 = new RVArithConverter(ren[1]->parsetree);
	//conv1->convert_abstract_arithmetics_to_concrete();


	if (!print_global_decls(ren[0], ren[1],mode)) {
		rv_errstrm << "Failed printing globals\n";
		keep_all_code = false;
		return "";
	}
	m_temps.flush();

	if (!print_function_bodies(ren)) {
		rv_errstrm << "Failed printing function bodies\n";
		keep_all_code = false;
		return "";
	}
	if (mode == BASECASE_PROOF || mode == STEPCASE_PROOF || mode == SYNC_UNROLLING) {
		//Generating the main function
		m_temps.print("  /* now starting main */\n");
		m_temps.gen_main_head();
		m_temps.separate_uf_streams();
		maingen.gen_main(false, 0);
	}
	m_temps.flush();
	keep_all_code = false;
	return file_path;
}


bool RVSemChecker::createBaseCaseTestFile(const std::string& pair_name, std::string side_paths[2], int side_thresholds[2], int side)
{
	RVDischarger discharger;
	if (!m_temps.open(discharger, rv_commands.combineFilePath(semchk_dir, getUnrollFileName(pair_name, side) + ".rv.c"), false, ios_base::out)) {
		rv_errstrm << "Unable to open m_temps for file " << pair_name << "\n";
		return false;
	}

	RVParse parser;
	Project* p[2];
	parser.parse_path(side_paths[0], "");
	p[0] = parser.take_parsetree();
	parser.parse_path(side_paths[1], "");
	p[1] = parser.take_parsetree();

	RVMainGen maingen(m_temps, p, pair_name);
	maingen.set_ubs_depth(ubs_depth_k);
	maingen.set_unitrv(false);
	maingen.set_read_only_globals(read_only_globals);
	maingen.setMain(this);
	maingen.set_input_assumption("1");

	m_temps.set_max_records(max_records);

	if (!maingen.check_mains(true)) {
		rv_errstrm << "**  Error: Can't generate calls to \"" << pair_name
			<< "\" with appropriate arguments. \n";
		return false;
	}

	RVFuncPair* semchk_pair = maingen.get_main_pair();

	RVRenameTree* ren[2] = { NULL, NULL };
	ren[0] = prepare_side(0, side_paths[0], semchk_pair, false, false, NULL);
	ren[1] = prepare_side(1, side_paths[1], semchk_pair, false, false, NULL);
	if (NULL == ren[0] || NULL == ren[1]) {
		rv_errstrm << "Failed when preparing sides\n";
		return false;
	}

	unrollSide(side, pair_name, ren, side_thresholds[side], false);

	RVArithConverter* conv0 = new RVArithConverter(ren[0]->parsetree);
	conv0->convert_abstract_arithmetics_to_concrete();
	RVArithConverter* conv1 = new RVArithConverter(ren[1]->parsetree);
	conv1->convert_abstract_arithmetics_to_concrete();


	if (!print_global_decls(ren[0], ren[1], NO_CS_PART_EQ)) {
		rv_errstrm << "Failed printing globals\n";
		return false;
	}
	m_temps.flush();

	if (!print_function_bodies(ren)) {
		rv_errstrm << "Failed printing function bodies\n";
		return false;
	}
	m_temps.flush();

	//Generating the main function
	m_temps.print("  /* now starting main */\n");
	m_temps.gen_main_head();
	m_temps.separate_uf_streams();
	maingen.gen_main(false, side);
	m_temps.flush();
	return true;
}


string RVSemChecker::getUnrollFileName(string funcName, int side) {
	stringstream ss_fileName;
	ss_fileName << funcName << "_unroll_" << side;
	return ss_fileName.str();
}

bool RVSemChecker::print_function_bodies(RVRenameTree* ren[2])
{
	bool res;
	if (DBG) rv_errstrm << "/*** Functions side 0: ***/\n";
	m_temps.print("\n/*** Functions side 0: ***/\n");
	res = ren[0]->print_all(m_temps, false, true);
	if (DBG) rv_errstrm << "/*** Functions side 1: ***/\n";
	m_temps.print("\n/*** Functions side 1: ***/\n");
	res = res && ren[1]->print_all(m_temps, false, true);
	if (!res) { return false; }
	return true;
}

void RVSemChecker::unrollSide(int side, const std::string& pair_name, RVRenameTree* ren[2], int threshold, bool call_uf)
{
	stringstream ss;
	ss << "chk" << side << "_" << pair_name;
	RVTextualUnroller* textualUnroller = new RVTextualUnroller(ren[side]->parsetree, call_uf);
	textualUnroller->add_unrolling_functions(ss.str(), threshold);
}

void RVSemChecker::unrollSide(int side, const std::string& func_name, RVRenameTree* ren[2], const string sync_unrolling, FileGenerationMode mode)
{
	stringstream ss;
	ss << "chk" << side << "_" << func_name;
	RVTextualUnroller::ModelChecker model = RVTextualUnroller::modeToModel(mode);
	RVTextualUnroller* textualUnroller = new RVTextualUnroller(ren[side]->parsetree, mode == STEPCASE_PROOF, model);
	textualUnroller->add_unrolling_functions(ss.str(), side, sync_unrolling);
}

void RVSemChecker::blockSide(int side, const std::string& pair_name, RVRenameTree* ren[2])
{
	stringstream ss;
	ss << "chk" << side << "_" << pair_name;
	RVTextualUnroller* textualUnroller = new RVTextualUnroller(ren[side]->parsetree, false, RVTextualUnroller::PATH_CRAWLER);
	textualUnroller->add_unrolling_functions(ss.str(), 0);
}

void RVSemChecker::blockBaseCase(const RVFuncPair* pfp, RVRenameTree* ren[2], const std::string assumptions[2][3])
{

	for (int side = 0; side < 2; side++)
	{
		stringstream ss;
		ss << "chk" << side << "_" << pfp->side_name[side];
		RVTextualUnroller* textualUnroller = new RVTextualUnroller(ren[side]->parsetree, false, RVTextualUnroller::CBMC);
		textualUnroller->addAssumptions(ss.str(), "!("+assumptions[side][BASECASE]+")");
	}
}

void RVSemChecker::addNonDetRecording(const RVFuncPair* pfp, RVRenameTree* ren[2])
{
	
	/**
	get proto from function_lookup with pfp->side_name
	for (int i = 0; i < proto0->nArgs; i++) {
		Decl* decl0 = proto0->args[i]->dup();
		Decl* decl1 = proto1->args[i]->dup();

		unnamed_arg(decl0, decl1, i, true);

		if (decl0 && decl0->name) {
			current_side = SIDE0;
			add_prefix_to_type(arg_prefix[0], decl0->form);
			gen_decl(decl0->form, arg_prefix[0], decl0->name, location);
		}

		if (decl1 && decl1->name) {
			current_side = SIDE1;
			add_prefix_to_type(arg_prefix[1], decl1->form);
			gen_decl(decl1->form, arg_prefix[1], decl1->name, location);
		}
		// }
		//else if(decl0 && decl0->name) { 
		// current_side = SIDE0; // convert types to side 0 version
		// add_prefix_to_type(arg_prefix[0], decl0->form); // adds prefixes if it is a typedef
		// gen_decl(decl0->form, "", decl0->name);
		//}	

		delete decl0;
		delete decl1;
	}*/
}

void RVSemChecker::addDepthAndLoc(const RVFuncPair* pfp, RVRenameTree* ren[2])
{
	for (int i = 0; i < 2; i++)
	{
		Project* parsetree = ren[i]->parsetree;
		stringstream ss;
		ss << "chk" << i << "_" << pfp->side_name[i];
		FunctionDef* func_def = RVCtool::lookup_function(ss.str(), parsetree)->u2FunctionDef;
		RVCtool::add_new_parameter_to_function_definition(func_def, new BaseType(BT_Int), "rv" + to_string(i) + "_depth", RVCtool::get_glob_stemnt(parsetree));
		RVCtool::add_new_parameter_to_function_definition(func_def, new BaseType(BT_Int), "rv" + to_string(i) + "_call_site", RVCtool::get_glob_stemnt(parsetree));
	}
}

void RVSemChecker::printRecordingArraysAndSize(RVRenameTree* ren0, RVRenameTree* ren1)
{
	string s = GLOBAL_BASECASE_FALG_NAME;
	m_temps.print(UNROLLING_GLOBAL_VARIABLES_START);
	m_temps.print("int " + s + " = 0;\n");

	m_temps.print(UNROLLING_GLOBAL_VARIABLES_END);
}

bool RVSemChecker::checkBaseCaseEquivalence(const std::string& pair_name, int side_unwind[2])
{
	bool side0 = rv_commands.run_sem_check(semchk_dir,
		getUnrollFileName(pair_name, 0),
		side_unwind[0],
		semchk_timeout,
		m_bAbortIfUnknownCbmcErr,
		m_c99, false, false);

	bool side1 = rv_commands.run_sem_check(semchk_dir,
		getUnrollFileName(pair_name, 1),
		side_unwind[1],
		semchk_timeout,
		m_bAbortIfUnknownCbmcErr,
		m_c99, false, false);

	return side0 && side1;
}

