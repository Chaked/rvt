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
	enum FileGenerationMode { GET_ALL_PATHS, BASECASE_PROOF, BASECASE_PRECONDITION,STEPCASE_PROOF, SYNC_UNROLLING,UNDEFINED,NO_CS_PART_EQ };
	enum Cases { BASECASE, GAPCASE, STEPCASE };

private:
	
	RVSemChecker(void) {}

	bool generate_output(const std::string& fname, const std::string& pair_name, std::string side0_fpath, std::string side1_fpath);
	void generate_channels();
	void start_generation(bool gen_channels);
	bool print_global_decls( RVRenameTree* ren0,  RVRenameTree* ren1, FileGenerationMode mode);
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

	void unrollSide(int side, const std::string& func_name, RVRenameTree* ren[2], const string sync_unrolling, FileGenerationMode mode);

	void blockSide(int side, const std::string& pair_name, RVRenameTree* ren[2]);

	void blockBaseCase(const RVFuncPair* pfp, RVRenameTree* ren[2], const std::string assumptions[2][3]);
	void addNonDetRecording(const RVFuncPair* pfp, RVRenameTree* ren[2]);
	void addDepthAndLoc(const RVFuncPair* pfp, RVRenameTree* ren[2]);

	void printRecordingArraysAndSize(RVRenameTree* ren0, RVRenameTree* ren1);

	bool print_function_bodies(RVRenameTree * ren[2]);
	std::string getUnrollFileName(std::string funcName, int side);
	bool checkBaseCaseEquivalence( const std::string& pair_name, int side_thresholds[2] );
	std::string createVerificationTask(const RVFuncPair* pfp, const std::string side_paths[2], const string assumptions[2][3], const FileGenerationMode mode, const string sync_unroll);
	RVCommands::ResCode checkRecursiveEquivalence(RVFuncPair* pfp, const std::set<int> idsOfUfs[2], const std::string side0_fpath, const std::string side1_fpath);
	std::list<std::string>* getAllPathsPredicates(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], int side);
	std::string getBaseCasePrecondition(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], int side,const string sync_unrolling);
	std::string generateSyncUnrolling(const RVFuncPair* pfp, const std::string side_paths[2],const std::string assumptions[2][3]);
	std::string createSyncUnrollingFile(const std::string side_paths[2], const std::string assumptions[2][3]);
	bool proveExtendedBaseCase(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], const std::string sync_unrolling);
	bool proveStepCase(const RVFuncPair* pfp, const std::string side_paths[2], const std::string assumptions[2][3], const std::string sync_unrolling);
	const std::string generateSuffix(const FileGenerationMode mode);


};

#endif /* RV_SEMCHECKER_H_ */
