/*
 * rv_semchecker.h
 *
 *  Created on: Nov 19, 2011
 *      Author: edima
 */

#ifndef RV_SEMCHECKER_H_
#define RV_SEMCHECKER_H_

#include "rv_main.h"
#include "rv_temps.h"
#include "rv_unroller.h"


class RVRenameTree;


class RVSemChecker: public RVMain {
private:
	RVTemp m_temps;
	RVFuncPair   *m_mainPair;
	bool          m_boundedMemchkUsed;
	
public:
	RVSemChecker(const RVMain&);
	virtual ~RVSemChecker();

	RVCommands::ResCode check_semantic_equivalence(int f0_id, const std::set<int> idsOfUfs[2], std::string side0_fpath, std::string side1_fpath, const bool are_recursive);
	const RVFuncPair* getMainPair(void) const { return m_mainPair; }

private:
	enum Cases { BASECASE, GAPCASE, STEPCASE };
	enum FileGenerationMode {GET_ALL_PATHS, BASECASE_PROOF, BASECASE_PRECONDITION};
	RVSemChecker(void) {}

	bool generate_output(const std::string& fname, const std::string& pair_name, std::string side0_fpath, std::string side1_fpath);
	void generate_channels();
	void start_generation(bool gen_channels);
	bool print_global_decls( RVRenameTree* ren0,  RVRenameTree* ren1);
	RVRenameTree *prepare_side(const RVSide& side, const std::string& side_fpath,
		RVFuncPair* semchk_pair, bool check_cps, bool recursive, rv_unroller* unroller);

	RVRenameTree* prepare_side(const RVSide& side, Project *pt, RVFuncPair* semchk_pair, bool check_cps,
		bool recursive,	rv_unroller* unroller);

	void warnBoundedMemchkUsed(void);
	std::vector<std::string>* get_all_uf_names();
	
	bool unrollingIsUsed(const std::string& fname);
	bool proveBaseCase(const std::string& pair_name, std::string side0_fpath, std::string side1_fpath );
	bool createUnrollFile(const std::string& pair_name, std::string side_fpath, int unroll_threshold, int side);
	bool createBaseCaseTestFile( const std::string& pair_name, std::string side_paths[2], int side_thresholds[2], int side );

	void unrollSide(int side, const std::string& pair_name, RVRenameTree * ren[2], int threshold, bool call_uf);

	void blockSide(int side, const std::string& pair_name, RVRenameTree* ren[2]);

	bool print_function_bodies(RVRenameTree * ren[2]);
	std::string getUnrollFileName(std::string funcName, int side);
	bool checkBaseCaseEquivalence( const std::string& pair_name, int side_thresholds[2] );
	std::string createVerificationTask(const std::string& pair_name, const std::string side_paths[2], const FileGenerationMode mode);
	RVCommands::ResCode checkRecursiveEquivalence(RVFuncPair* pfp, const std::set<int> idsOfUfs[2], const std::string side0_fpath, const std::string side1_fpath);
	std::list<std::string>* getAllPathsPredicates(const RVFuncPair* pfp, const std::string side_paths[2], int side);
	std::string getBaseCasePrecondition(const RVFuncPair* pfp, const std::string side_paths[2], int side);
	std::string generateSyncUnrolling(const RVFuncPair* pfp, const std::string side_paths[2],const std::string assumptions[2][3]);
	std::string createSyncUnrollingFile(const std::string side_paths[2], const std::string assumptions[2][3]);
	std::string getExtendedBaseCasePrecondition(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], int side, const std::string sync_unrolling);
	bool proveExtendedBaseCase(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], const std::string sync_unrolling);
	bool proveStepCase(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], const std::string sync_unrolling);
};

#endif /* RV_SEMCHECKER_H_ */
