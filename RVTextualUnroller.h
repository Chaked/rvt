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
	enum model_checker {CBMC,PATH_CRAWLER,KLEE};

	RVTextualUnroller(Project* _tree, bool call_uf = false, model_checker model = CBMC, RVSemChecker::FileGenerationMode mode = RVSemChecker::FileGenerationMode::UNDEFINED);
	virtual ~RVTextualUnroller();
	void add_unrolling_functions(const std::string& pair_name, int unrolling_threshold);
	void add_unrolling_functions(const std::string& pair_name, const std::string& sync_unrolling);


	void modifyOriginalFunction( FunctionDef* def, int unrolling_threshold );

	bool matchingStatement( Statement* st, const std::string& pair_name );
	FunctionDef* create_deepest_dup( const FunctionDef* def, const std::string& pair_name );

	void create_uf_deep_func( const std::string& pair_name, const FunctionDef* def, FunctionDef* deep );

	void create_assume_false_deep_func( FunctionDef* deep);

	void print_all( RVTemp& m_temps );
	FunctionDef* create_unrolling_iteration_dup( FunctionDef* def, int i, int unrolling_threshold );

	void adjustFunctionCalls( FunctionDef* unroll_i , int i, int unrolling_threshold, string funcName);
	virtual bool process(Symbol* it);
	bool arithmeticAbstraction( Statement* st );
	std::string extract_uf_function_name( const std::string& pair_name );
private:
	Project* parsetree;

	bool call_uf;
	model_checker model;

	string curFunc;
	string curPostFix;
	string curFuncUf;
};

