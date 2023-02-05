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
	cs_ts = 0;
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

RVCommands::ResCode RVSemChecker::check_semantic_equivalence(int f0_id, const std::set<int> idsOfUfs[2], std::string side0_fpath, std::string side1_fpath, const bool apply_unbalanced_proof, const bool use_klee)
{

	RVFuncPair* pfp = rv_ufs.getFuncPairById(f0_id, 0, true);
	if (pfp == NULL)
		return RVCommands::ILLEGAL_ID;

	std::string fname = rv_commands.combineFilePath(base_name, pfp->name); // ofer: used to include + "_" in the middle
	RVSemCheckResultReporter errcode(pfp, semchk_dir, fname, semchk_timeout, *m_pLog);
	if (is_checking_partial_equiv() && pfp->is_equal_semantics())
		return errcode = RVCommands::SUCCESS;
	
	decision_params.pIdsOfUfs_0 = idsOfUfs;
	decision_params.pIdsOfUfs_1 = idsOfUfs + 1;

	/***Beginning of Maor's separate-basecase proof***/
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
	/***End of Maor's separate-basecase proof***/

	if (use_klee) {
		if (DBG)  rv_errstrm << "Trying to prove semantic equivalence with KLEE\n";
		decision_params.pIdsOfUfs_0 = idsOfUfs;
		decision_params.pIdsOfUfs_1 = idsOfUfs + 1;
		m_current_pair = pfp;
		string side_paths[2] = { side0_fpath, side1_fpath };
		string assumptions[2][3] = { {"1","1","1" },{"1","1","1" } };
		// The proveStepCase is in fact the normal proof of RVT. In fact, the 'else' part can  theoretically be replaced with the same line below: 
		// proveStepCase(side_paths, assumptions, "", use_klee)
		// But this should be verified thoroughly.
		if (proveStepCase(side_paths, assumptions, "", use_klee))
			return errcode = RVCommands::SUCCESS;;
	}
	else {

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
		if (chkres && baseCaseChkres)
			return RVCommands::SUCCESS;
	}
	// If the normal proof failed, we will try the complex step proof. We try this after
	// the normal proof because it requires a lot of computing efforts.
	if (apply_unbalanced_proof) {
		decision_params.pIdsOfUfs_0 = idsOfUfs;
		decision_params.pIdsOfUfs_1 = idsOfUfs + 1;
		if (DBG)  rv_errstrm << "Trying to apply FULL-PART-EQ for unbalanced recursions with multiple recursive calls\n";
		m_current_pair = pfp;
		// MRC stands for Multiple Recursive Calls
		RVCommands::ResCode res = checkMRCEquivalence(idsOfUfs, side0_fpath, side1_fpath,use_klee);
		if (res == RVCommands::ResCode::SUCCESS)
			return errcode = RVCommands::SUCCESS;
		// If (MRC-PART-EQ) failed, continue normally.
	}

	return errcode = RVCommands::FAIL;
}

// The implementation of FULL-PART-EQ in Chaked's paper (Alg. 4)
// MRC stands for Multiple Recursive Calls. 
RVCommands::ResCode RVSemChecker::checkMRCEquivalence(const std::set<int> idsOfUfs[2], const std::string side0_fpath, const std::string side1_fpath,const bool use_klee)
{
	string side_paths[2] = { side0_fpath, side1_fpath };
	string assumptions[2][3] = { {"1","1","1" },{"1","1","1" } }; // This array will maintain the assumptions that are held on each side, divided to base case, gap case and step case assumptions. The gap case are in fact the base case of the unrolled program. Assumptions are set to TRUE by default.
	list<string>* paths_predicates[2];
	// In this functions, whenever we send a program to a tool we will comment what is assumed for clarity.
	paths_predicates[0] = getAllPathsPredicates(side_paths, assumptions, 0); // Nothing should be assumed here
	paths_predicates[1] = getAllPathsPredicates(side_paths, assumptions, 1); // Nothing should be assumed here
	// If one of the paths list is empty it means PathCrawler had a problem and we abort
	if (!paths_predicates[0] || !paths_predicates[1] || paths_predicates[0]->empty() || paths_predicates[1]->empty()) return RVCommands::ResCode::FAIL;
	assumptions[0][BASECASE] = getBaseCasePrecondition(side_paths, assumptions, 0, ""); // Nothing should be assumed here 
	assumptions[1][BASECASE] = getBaseCasePrecondition(side_paths, assumptions, 1, ""); // Nothing should be assumed here

	for (const string& pp0 : *paths_predicates[0]) {
		for (const string& pp1 : *paths_predicates[1]) {
			assumptions[0][STEPCASE] = pp0;
			assumptions[1][STEPCASE] = pp1;
			if (!checkAssumptions(side_paths, assumptions, CHECK_STEPS_COEXIST)) {
				// Check the steps can co-exist. If they can't, the pair are vacuously 
				// equivalent upon assuming those steps.
				rv_errstrm << "paths unfeasible - SKIPPING\n";
				continue;
			}
			/* Generating a sync unrolling is currently a heavy task that should be avoided
			if there is no need. Therefor, we check if the provided STEPCASE assumptions
			conjoined with the negation of the BASECASE assumptions are satisfiable. In cases
			where the STEPCASE assumptions are contained in the BASECASE assumptions, the
			sync unrolling generation attempt is a waste of time. */
			if (!checkAssumptions(side_paths, assumptions, CHECK_SU_ASSUMPTIONS))
				continue;

			string sync_unrolling = generateSyncUnrolling(side_paths, assumptions);// !BASECASE && STEPCASE 
			
			
			// If we could not find a sync unrolling, there is no point in continuing this proof.
			if (sync_unrolling.empty() || sync_unrolling.compare("{\n\t\"side0\" : {},\n\t\"side1\" : {}\n}") == 0)
				return  RVCommands::ResCode::FAIL;

			assumptions[0][GAPCASE] = getBaseCasePrecondition(side_paths, assumptions, 0, sync_unrolling);// assumes BASECASE || STEPCASE 
			assumptions[1][GAPCASE] = getBaseCasePrecondition(side_paths, assumptions, 1, sync_unrolling);// assumes BASECASE || STEPCASE 
			bool base_equivalance = proveExtendedBaseCase(side_paths, assumptions, sync_unrolling);// assumes GAPCASE
			bool step_equivalance = proveStepCase(side_paths, assumptions, sync_unrolling, use_klee);// assumes !GAPCASE && STEPCASE
			if (!base_equivalance || !step_equivalance)
				return  RVCommands::ResCode::FAIL;
		}	
	}

	return RVCommands::ResCode::SUCCESS;
}




std::list<std::string>* RVSemChecker::getAllPathsPredicates(const std::string side_paths[2], const std::string assumptions[2][3], int side) {
	string file_path = createVerificationTask(side_paths, assumptions, GET_ALL_PATHS, "");
	if (file_path.empty())
		return NULL;
	return rv_commands.run_path_predicates_generation(file_path, getRVname(m_current_pair->side_name[side], side), RVGlob::flags(RVGlob::GLBL_OUTLINE));

}

bool RVSemChecker::checkAssumptions(const std::string side_paths[2], const std::string assumptions[2][3], const FileGenerationMode mode)
{
	string file_path = createVerificationTask(side_paths, assumptions, mode, "");
	if (file_path.empty())
		return NULL;
	// semchk require removing the path and the rv.c suffix
	string file_name = file_path.substr(file_path.find_last_of("/") + 1);
	int last_index = file_name.find_last_of(".");
	file_name = file_name.substr(0, last_index);
	last_index = file_name.find_last_of(".");
	file_name = file_name.substr(0, last_index);

	bool chkres = rv_commands.run_sem_check(semchk_dir,
		file_name,
		K > 0 ? K : -1,
		semchk_timeout,
		m_bAbortIfUnknownCbmcErr,
		m_c99, unitrv, mutual_term_check);

	return !chkres;
}

std::string RVSemChecker::getBaseCasePrecondition(const std::string side_paths[2], const std::string assumptions[2][3], int side, const string sync_unrolling)
{

	string file_path = createVerificationTask(side_paths, assumptions, BASECASE_PRECONDITION, sync_unrolling);
	if (file_path.empty())
		return "";
	return rv_commands.run_basecase_precondition_generation(file_path, getRVname(m_current_pair->side_name[side], side), RVGlob::flags(RVGlob::GLBL_OUTLINE));
}

std::string RVSemChecker::generateSyncUnrolling(const std::string side_paths[2], const std::string assumptions[2][3])
{
	string file_path = createVerificationTask(side_paths, assumptions, SYNC_UNROLLING, ""); 
	
	std::string result = file_path.empty()? "" : rv_commands.run_sync_unrolling_generation(file_path);

	/* When a step case is one iteration before the basecase, the sync unrolling generation might fail (take
			  for example the 'Dynamic Programing 2' sample where there is a special step case for n==2. 
			  for n<2 we reach basecase). For this case we want to retry generating the sync
			  unrolling without blocking the basecase in each frame.*/
	if (!result.empty() && !result.compare("{\n\t\"side0\" : {},\n\t\"side1\" : {}\n}") == 0)
		return result;

	file_path = createVerificationTask(side_paths, assumptions, SYNC_UNROLLING, "no block"); // "no block" is quick and dirty but does the trick. It is used to inform createVerificationTask that we should not block the basecases on each frame. Might be a good idea to refactor it later.
	return file_path.empty() ? "" : rv_commands.run_sync_unrolling_generation(file_path);
}


bool RVSemChecker::proveExtendedBaseCase(const std::string side_paths[2], const std::string assumptions[2][3], const std::string sync_unrolling)
{
	//Follow algorithm 5 in the CS_PART_EQ article
	string file_path = createVerificationTask(side_paths, assumptions, BASECASE_PROOF, sync_unrolling);
	if (file_path.empty())
		return false;
	return rv_commands.run_klee(file_path);
}


bool RVSemChecker::proveStepCase(const std::string side_paths[2], const std::string assumptions[2][3], const std::string sync_unrolling, const bool use_klee)
{
	//Follow the step case proof in Chaked's paper. Basically this is the normal proof of RVT.

	if (use_klee) {
		string file_path = createVerificationTask(side_paths, assumptions, KLEE_SEMANTIC_CHECK, sync_unrolling);
		if (file_path.empty()) 
			return false;
		return rv_commands.run_klee(file_path);
	}
	else {
		string file_path = createVerificationTask(side_paths, assumptions, STEPCASE_PROOF, sync_unrolling);
		if (file_path.empty()) {
			return false;
		}
		//std::string base_filename = path.substr(path.find_last_of("/\\") + 1)
		string file_path_for_semchk = file_path.substr(0, file_path.size() - 5); // Remove the .rv.c suffix
		file_path_for_semchk = file_path_for_semchk.substr(file_path_for_semchk.find_last_of("/") + 1); // Remove full path

		bool chkres = rv_commands.run_sem_check(semchk_dir,
			file_path_for_semchk,
			1, // We want to block all the calls that wasn't unrolled by the sync unroll.
			semchk_timeout,
			m_bAbortIfUnknownCbmcErr,
			m_c99, unitrv, mutual_term_check);
		RVSemCheckResultReporter errcode(m_current_pair, semchk_dir, file_path_for_semchk, semchk_timeout, *m_pLog);
		errcode = rv_commands.get_result();
		if (DBG) {
			string resstr("was verified to be ");
			if (chkres)
				resstr.append("semantically equal");
			else
				resstr.assign("failed the semantic check");
			rv_errstrm << DBG_INFO << "Function pair \"" << m_current_pair->name << "\" " << resstr << ".\n";
		}
		rv_errstrm << "VERIFICATION " << (chkres ? "SUCCESSFUL\n" : "FAILED\n");
		return chkres;
	}
	
}


const std::string RVSemChecker::generateSuffix(const FileGenerationMode mode)
{
	switch (mode)
	{
	case GET_ALL_PATHS: return "get_paths.pc";
	case BASECASE_PRECONDITION: return "bc_cond.pc";
	case BASECASE_PROOF: return "bc_proof.klee";
	case STEPCASE_PROOF: return "sc_proof.rv";
	case SYNC_UNROLLING: return "su.rv";
	case CHECK_STEPS_COEXIST: return "chk_steps.rv";
	case CHECK_SU_ASSUMPTIONS: return "chk_su_assmp.rv";
	case KLEE_SEMANTIC_CHECK: return "sc_proof.klee";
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
	if (!print_global_decls(ren, NO_CS_PART_EQ)) {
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

bool RVSemChecker::print_global_decls(RVRenameTree* ren[2], FileGenerationMode mode)
{
	CHK_NULL1(ren[0], "RVMain::print_global_decls()");
	CHK_NULL1(ren[1], "RVMain::print_global_decls()");

	bool ret = true;

	if (unitrv) {
		m_temps.print("\n/*** global declarations of both sides: ***/\n");
		ret = ren[0]->print_mutual_global_declarations(m_temps, get_all_uf_names(), mutual_term_check) && ret;
	}

	if (mode == NO_CS_PART_EQ || mode == UNDEFINED) {
		string s = GLOBAL_BASECASE_FALG_NAME;
		m_temps.print(UNROLLING_GLOBAL_VARIABLES_START);
		m_temps.print("int " + s + " = 0;\n");

		m_temps.print(UNROLLING_GLOBAL_VARIABLES_END);
	}
	if (mode == SYNC_UNROLLING) {
		printRecordingArraysAndSize(ren);
	}


	m_temps.print("\n/*** global declarations side 0: ***/\n");
	ret = ren[0]->print_all(m_temps, true, false) && ret;
	m_temps.print("\n/*** global declarations side 1: ***/\n");
	ret = ren[1]->print_all(m_temps, true, false) && ret;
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


/*
* This function creates all the verification tasks for (MRC-PART-EQ).
* The full range of verification tasks that can be created here are described
* in Documentation/MRC-PART-EQ/README.md.
* This function returns the created file's path. 
*/
//keep_all_code has to be true for this to work.
std::string RVSemChecker::createVerificationTask(const std::string side_paths[2], const string assumptions[2][3], const FileGenerationMode mode, const string sync_unrolling)
{
	keep_all_code = true;
	RVDischarger discharger;
	std::string file_path = rv_commands.combineFilePath(semchk_dir, m_current_pair->side_name[0] + ".ts" + to_string(cs_ts++) + "." + generateSuffix(mode) + ".c");
	if (!m_temps.open(discharger, file_path, false, ios_base::out)) {
		rv_errstrm << "Unable to open m_temps for file " << m_current_pair->side_name[0] << "\n";
		keep_all_code = false;
		return "";
	}

	RVParse parser;
	Project* p[2];
	parser.parse_path(side_paths[0], "");
	p[0] = parser.take_parsetree();
	parser.parse_path(side_paths[1], "");
	p[1] = parser.take_parsetree();

	RVMainGen maingen(m_temps, p, m_current_pair->side_name[0]);
	maingen.set_ubs_depth(ubs_depth_k);
	maingen.set_unitrv(false);
	maingen.set_read_only_globals(read_only_globals);
	maingen.setMain(this);
	maingen.set_input_assumption("1");
	maingen.set_file_generation_mode(mode);
	maingen.set_assumptions(assumptions);

	if (mode == SYNC_UNROLLING) {
		m_temps.include_rv_declarations();
		m_temps.print("#include \"rv_sets.c\" // This is used for the sync unroll assertion in main()\n");
		m_temps.print("int rv0_reached_rec_call = 0;\n");
		m_temps.print("int rv1_reached_rec_call = 0;\n");
	}
	if (mode == BASECASE_PROOF || mode == KLEE_SEMANTIC_CHECK) {
		// Add KLEE includes
		m_temps.print("#include \"../../klee_src/include/klee/klee.h\"\n");
		m_temps.print("#include <assert.h>");
	}
	if (mode == BASECASE_PRECONDITION) {
		// Add a flag that would be toggled when a basecase is reached.
		m_temps.print("int basecase_reached = 0;\n");
		m_temps.flush();
	}

	m_temps.set_max_records(max_records);

	if (!maingen.check_mains(true)) {
		rv_errstrm << "**  Error: Can't generate calls to \"" << m_current_pair->side_name[0]
			<< "\" with appropriate arguments. \n";
		keep_all_code = false;
		return "";
	}

	RVFuncPair* semchk_pair = maingen.get_main_pair();

	RVRenameTree* ren[2] = { NULL, NULL };
	ren[0] = prepare_side(0, side_paths[0], semchk_pair, false, mode == STEPCASE_PROOF, NULL);
	ren[1] = prepare_side(1, side_paths[1], semchk_pair, false, mode == STEPCASE_PROOF, NULL);
	if (NULL == ren[0] || NULL == ren[1]) {
		rv_errstrm << "Failed when preparing sides\n";
		keep_all_code = false;
		return "";
	}



	if (mode == BASECASE_PRECONDITION || mode == STEPCASE_PROOF || mode == GET_ALL_PATHS || mode == KLEE_SEMANTIC_CHECK) {
		unrollSide(0, m_current_pair->side_name[0], ren, sync_unrolling, mode, assumptions);
		unrollSide(1, m_current_pair->side_name[1], ren, sync_unrolling, mode, assumptions);
		m_temps.flush();
		if (!sync_unrolling.empty() && mode == BASECASE_PRECONDITION) {
			/* When we unroll using the sync unrolling, there might be some recursive
			   calls that are not addressed in the sync-unrolling and we need to
			   block them with an assume false (because they should not be reached).
			   This is common for complex step recursions.*/
			
			unrollSide(0, m_current_pair->side_name[0], ren, "", BLOCK_UNADDRESSED, assumptions);
			unrollSide(1, m_current_pair->side_name[1], ren, "", BLOCK_UNADDRESSED, assumptions);
			createMainForBasecasePrecondition(m_current_pair->side_name, ren);
			m_temps.flush();
		}
	}
	if (mode == SYNC_UNROLLING) {
		/* This function add everything needed for the sync unrolling file */
		addSyncUnrollAdjustments(ren, assumptions,sync_unrolling.empty());
		m_temps.flush();
	}
	unique_ptr<RVUFGen> ufgen = NULL;
	if (mode == STEPCASE_PROOF || mode == KLEE_SEMANTIC_CHECK) {
		/* decide which pairs will be generated as UFs */
		m_mainPair = maingen.get_main_pair();
		string aufname("");
		rv_ufs.decide_ufs_fname(aufname, decision_params, m_mainPair);

		// This is here to support Maor's abstract interpretation part, but
		// it currently does not work due to API changes in framaC that ought
		// to be fixed. 
		RVFramaSum sum0(rv_parser.side_parsetree[0], &m_temps, &rv_commands);
		sum0.start(frama);
		RVFramaSum sum1(rv_parser.side_parsetree[1], &m_temps, &rv_commands);
		sum1.start(frama);
		ufgen = unique_ptr<RVUFGen>(new RVUFGen(m_temps, sum0, sum1, false));
		
		ufgen->set_file_generation_mode(mode);
		ufgen->set_unitrv(unitrv);
		ufgen->set_rens(rv_parser.side_parsetree, ren);
		ufgen->set_ubs_depth(ubs_depth_k);
		ufgen->set_look_back(ufs_look_back);
		ufgen->set_read_only_globals(read_only_globals);
		ufgen->set_is_mutual_termination_tokens_created(false);
		ufgen->set_is_mutual_termination_set(mutual_term_check);
		ufgen->setMain(this);
	}
	

	if (!print_global_decls(ren, mode)) {
		rv_errstrm << "Failed printing globals\n";
		keep_all_code = false;
		return "";
	}
	m_temps.flush();

	if (mode == STEPCASE_PROOF || mode == KLEE_SEMANTIC_CHECK) {
		/* When using the KLEE's UF generator in RVUFGen::gen_one_uf_in_both_sides, RVT print the function and do
		   NOT add them to the parse tree. Hence, we can not print their prototypes in print_global_decls()
		   bellow and they are called in the function bodies without being declared before. So Printing them here
		   solve this problem.*/
		if(mode == KLEE_SEMANTIC_CHECK) m_temps.print("\n\n/*** UF's section started ***/\n");
		ufgen->gen_ufs(decision_params.allow_cps_in_ufs); // makes equivalent descendants uninterpreted.
		ufgen->gen_one_uf(semchk_pair, decision_params.allow_cps_in_ufs, true); // makes a recursive call uninterpreted.
		if (mode == KLEE_SEMANTIC_CHECK) m_temps.print("\n/*** UF's section ended ***/\n");
		m_temps.flush();
	}

	if ((mode != CHECK_STEPS_COEXIST && mode != CHECK_SU_ASSUMPTIONS) && !print_function_bodies(ren)) {
		rv_errstrm << "Failed printing function bodies\n";
		keep_all_code = false;
		return "";
	}

	
	if (mode == BASECASE_PROOF || mode == STEPCASE_PROOF || mode == SYNC_UNROLLING || mode == CHECK_STEPS_COEXIST || mode == CHECK_SU_ASSUMPTIONS || mode == KLEE_SEMANTIC_CHECK) {
		//Generating the main function
		m_temps.print("  /* now starting main */\n");
		m_temps.gen_main_head();
		m_temps.separate_uf_streams();
		if (mode == CHECK_STEPS_COEXIST || mode == CHECK_SU_ASSUMPTIONS)
			maingen.gen_chk_assume_main("", 0);
		else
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


	if (!print_global_decls(ren, NO_CS_PART_EQ)) {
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
const std::string RVSemChecker::getRVname(const std::string name, const int side) {
	stringstream ss;
	ss << "chk" << side << "_" << name;
	return ss.str();
}


void RVSemChecker::unrollSide(int side, const std::string& pair_name, RVRenameTree* ren[2], int threshold, bool call_uf)
{
	RVTextualUnroller::DeepestMode deepest_mode = call_uf ? RVTextualUnroller::CALL_UF : RVTextualUnroller::ASSUME_FALSE;
	RVTextualUnroller* textualUnroller = new RVTextualUnroller(ren[side]->parsetree, deepest_mode);
	textualUnroller->add_unrolling_functions(getRVname(pair_name, side), threshold);
}

void RVSemChecker::unrollSide(int side, const std::string& func_name, RVRenameTree* ren[2], const string sync_unrolling, FileGenerationMode mode, const std::string assumptions[2][3])
{
	RVTextualUnroller::DeepestMode deepest_mode = RVTextualUnroller::modeToDeepestMode(mode);
	RVTextualUnroller::ModelChecker model = RVTextualUnroller::modeToModel(mode);
	// When we block unaddressed recursive calls (due to sync-unrolling), the deepest frame was created before 
	// and declaring it again is bad.
	RVTextualUnroller* textualUnroller = new RVTextualUnroller(ren[side]->parsetree, deepest_mode, model,mode != BLOCK_UNADDRESSED,assumptions[side][BASECASE]);
	if (sync_unrolling.empty()) // If there is no sync_unrolling, unroll everything zero times.
		textualUnroller->add_unrolling_functions(getRVname(func_name, side), 0);
	else
		textualUnroller->add_unrolling_functions(getRVname(func_name, side), side, sync_unrolling);
}

void RVSemChecker::blockSide(int side, const std::string& pair_name, RVRenameTree* ren[2], const FileGenerationMode mode)
{
	RVTextualUnroller::DeepestMode deepest_mode = RVTextualUnroller::modeToDeepestMode(mode);
	RVTextualUnroller* textualUnroller = new RVTextualUnroller(ren[side]->parsetree, deepest_mode, RVTextualUnroller::PATH_CRAWLER);
	textualUnroller->add_unrolling_functions(getRVname(pair_name, side), 0);
}


void RVSemChecker::addSyncUnrollAdjustments(RVRenameTree* ren[2], const std::string assumptions[2][3], const bool block_base_cases) {
	RVSyncUnroller* su_finder = new RVSyncUnroller(getRVname(m_current_pair->side_name[0], 0), getRVname(m_current_pair->side_name[1], 1), ren[0]->parsetree, ren[1]->parsetree);
	FunctionDef* defs[2] = { m_current_pair->side_func[0], m_current_pair->side_func[1] };
	su_finder->addNonDetRecording(defs);
	string bc_assumptions[2] = { assumptions[0][BASECASE],assumptions[1][BASECASE] };
	if(block_base_cases) su_finder->blockBaseCase(bc_assumptions);
	su_finder->addDepthAndLoc();
}

void RVSemChecker::printRecordingArraysAndSize(RVRenameTree* ren[2])
{
	m_temps.print(SU_GLOBAL_DEFINITION_START);
	for (int side = 0; side < 2; side++)
	{
		FunctionType* func = (FunctionType*)m_current_pair->side_func[side]->decl->form;
		for (int i = 0; i < func->nArgs; i++) {
			string arg_name = func->args[i]->name->name;
			std::ostringstream type_strm;
			func->args[i]->form->printBase(type_strm, 0);
			string arg_type = type_strm.str();
			string recording_array_name = RECORD_ARR_PREFIX(side) + arg_name;
			string recorded_size_name = RECORD_SIZE_PREFIX(side) + arg_name;
			m_temps.print(arg_type + " " + recording_array_name + "[" + RECORD_THRESHOLD + "];\n");
			m_temps.print("int " + recorded_size_name + " = 0;\n");
		}
	}
	m_temps.print(SU_GLOBAL_DEFINITION_END);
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

void RVSemChecker::createMainForBasecasePrecondition(const string names[2], RVRenameTree* ren[2]) 
{
	for (int i = 0; i < 2; i++)
	{
		RVTextualUnroller* textualUnroller = new RVTextualUnroller(ren[i]->parsetree);
		textualUnroller->create_main_for_basecase_precondition(getRVname(names[i], i), "rvs" + to_string(i) + "_main");
	}
	
	
}
