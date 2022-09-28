#pragma once

#include <string>
#include <json/json.h>
#include "rv_walk.h"
#include "rv_side.h"
#include "rv_etc.h"
#include "rv_unroller.h"
#include "rv_temps.h"
#include "rv_semchecker.h"

class RVTextualUnroller :
	public RVWalk
{ 
public:
	enum ModelChecker { CBMC, PATH_CRAWLER, KLEE };
	enum DeepestMode { ASSUME_FALSE, CALL_UF, EMPTY_UNROLL, UNDEFINED};

	RVTextualUnroller(Project* _tree, DeepestMode deepest_mode = ASSUME_FALSE, ModelChecker model = CBMC , bool create_deepest = true,  string basecase_precondition = "");
	virtual ~RVTextualUnroller();
	void add_unrolling_functions(const std::string& pair_name, int unrolling_threshold);
	void add_unrolling_functions(const std::string& func_name, const int side, const std::string& sync_unrolling);
	void addAssumptions(const std::string& func_name, const std::string& assumption);

	void modifyOriginalFunction(FunctionDef* def, int unrolling_threshold);

	bool matchingStatement(Statement* st, const std::string& pair_name);
	void create_deepest_dup(const FunctionDef* def, const std::string& pair_name);

	void create_uf_deep_func(const std::string& pair_name, const FunctionDef* def, FunctionDef* deep);

	void create_assume_false_deep_func(FunctionDef* deep);
	void create_empty_deep_func(FunctionDef* deep);

	void print_all(RVTemp& m_temps);
	FunctionDef* create_unrolling_iteration_dup(FunctionDef* def, int i, int unrolling_threshold);
	void toggle_flag_upon_basecases(FunctionDef* func_def);

	void adjustFunctionCalls(FunctionDef* unroll_i, int i, int unrolling_threshold, string funcName);
	void adjustFunctionCalls(FunctionDef* func_def, string func_name, const string change_to, int location_to_change, int current_depth);
	void clear_recursive_calls_changes(FunctionDef* func_def, string func_name);
	virtual bool process(Symbol* it);
	bool arithmeticAbstraction(Statement* st);
	std::string extract_uf_function_name(const std::string& pair_name);
	static const ModelChecker modeToModel(const RVSemChecker::FileGenerationMode mode);
	static const DeepestMode modeToDeepestMode(const RVSemChecker::FileGenerationMode mode);
	void create_main_for_basecase_precondition(const string& func_name, const string& main_name);
private:
	Project* parsetree;

	DeepestMode deepest_mode;
	ModelChecker model;
	bool create_deepest;
	string basecase_precondition;
	/******** process() variables ********/
	string curFunc;
	string curPostFix;
	string curFuncUf;

	bool granular_process; // This boolean distincts the granular unrolling from the simple unrolling
	int location; // The location of the recursive call that needs to be changed 
	int seen; // How many recursive calls we have seen so far
	int depth; // The current depth of the unrolling instance that is being processed
	std::vector<int> changed_in_each_depth; // Stores the amount of changed recursive calls for each depth 

	bool clear_replacements; // This flag indicate that the process_block is aimed to replace all the previously replaced recursive calls.
	/******** END of process() variables ********/


	bool create_granular_unrolling(const std::string& func_name, const Json::Value& root, unsigned short depth, FunctionDef* caller_def, FunctionDef* original_def);

	void redirect_recursive_call(Block* block, const std::string& original_name, const int call_location_to_replace, const std::string& redirect_to, int& loc);

	bool expr_is_rec_call(Expression* expr, const string& original_name);

	void look_for_rec_call_in_expression_and_replace(Expression* parentExpr, const std::string& original_name, const int call_location_to_replace, const std::string& redirect_to, int& loc);

	void check_and_replace_rec_call(Expression* parentExpr, const std::string& original_name, const int call_location_to_replace, const std::string& redirect_to, int& loc);

	void block_call(Json::Value rec_call_location, FunctionDef* caller_def, const std::string& func_name, const std::string& loc, int depth);

	const string modelAssumeStatement();

	std::string get_deepest_name();
};

class RVSyncUnroller :
	public RVWalk {
public:
	 RVSyncUnroller(const string name0, const string name1, Project* p0, Project* p1);
	virtual ~RVSyncUnroller();

	void blockBaseCase(const std::string bc_assumptions[2]);

	void addNonDetRecording(FunctionDef* func_defs[2]);

	void addDepthAndLoc();

	virtual bool process(Expression* expr);

private:
	string names[2];
	Project * parsetrees[2];
	string cur_func;
	string cur_func_UF;
	int call_site_location;
	string depth_name;

};