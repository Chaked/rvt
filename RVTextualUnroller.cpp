#include "RVTextualUnroller.h"



RVTextualUnroller::RVTextualUnroller(Project* _tree, bool _call_uf, ModelChecker _model)
	: RVWalk(/*decl_to_symbol =*/ true), parsetree(_tree), call_uf(_call_uf), model(_model) {
	found = false;
	granular_process = false;
}


RVTextualUnroller::~RVTextualUnroller() {

}

void RVTextualUnroller::add_unrolling_functions(const std::string& func_name, const int side, const std::string& sync_unrolling)
{
	if (sync_unrolling.empty()) {
		rv_errstrm << "Got an empty sync unrolling";
		return;
	}
	Json::Value root;
	Json::Reader reader;
	bool parsingSuccessful = reader.parse(sync_unrolling, root);
	if (!parsingSuccessful)
	{
		rv_errstrm << "Failed to parse" << reader.getFormattedErrorMessages();
		return;
	}

	string side_key = side == 0 ? "side0" : "side1";
	Json::Value unrolling = root.get(side_key, "NaN");
	if (unrolling.isString() && !unrolling.asString().compare("NaN")) {
		rv_errstrm << "Failed to parse:\n" << root.toStyledString();
		return;
	}
	FunctionDef* original_def = RVCtool::lookup_function(func_name, parsetree)->u2FunctionDef;
	// Unroll according to sync_unrolling and redirect the recursive calls
	create_granular_unrolling(func_name, unrolling, 0, original_def, original_def);
	// Craete the deepest duplications
	FunctionDef* deepest_def = create_deepest_dup(original_def, func_name);
	get_glob_stemnt(parsetree)->insertBeforeTransUnit(deepest_def, parsetree->Parse_TOS->transUnit);
}

void RVTextualUnroller::addAssumptions(const std::string& func_name, const std::string& assumption)
{
	FunctionDef* def = RVCtool::lookup_function(func_name, parsetree)->u2FunctionDef;
	// Create the assume symbol
	Symbol* assumeStmnt = new Symbol();
	assumeStmnt->name = modelAssumeStatement();
	// Create the assumption itself. 
	Symbol* assumeSymbol = new Symbol();
	assumeSymbol->name = assumption;
	// Create the assumption line
	FunctionCall* call_assume = new FunctionCall(new Variable(assumeStmnt, def->location), def->location);
	call_assume->addArg(new Variable(assumeSymbol, def->location));
	// Add it to the begininng of the function
	def->head->insertBefore(new ExpressionStemnt(call_assume, def->location), def);
}

void RVTextualUnroller::add_unrolling_functions(const std::string& pair_name, int unrolling_threshold)
{
	Statement* first_st = get_glob_stemnt(parsetree);
	// Iterate through the statements of the program parsed in parsetree
	for (Statement* st = first_st; st; st = st->next) {
		// If we find the function we want to unroll
		if (matchingStatement(st, pair_name)) {

			FunctionDef* def = (FunctionDef*)st;

			// Craete deepest (UF or assume(flase))
			FunctionDef* def1 = create_deepest_dup(def, pair_name);
			// Add the new duplication def1 to the program 
			def->insertBeforeTransUnit(def1, parsetree->Parse_TOS->transUnit);

			// Unroll the function
			for (int i = unrolling_threshold; i > 0; i--) {
				FunctionDef* def2 = create_unrolling_iteration_dup(def, i, unrolling_threshold);
				def->insertBeforeTransUnit(def2, parsetree->Parse_TOS->transUnit);
			}

			// Modify the recursive calls to call the unrolled version
			modifyOriginalFunction(def, unrolling_threshold);

			break;
		}
	}
}

bool RVTextualUnroller::matchingStatement(Statement* st, const std::string& pair_name)
{
	return st->isFuncDef() && ((FunctionDef*)st)->FunctionName()->name.compare(pair_name) == 0;
}

FunctionDef* RVTextualUnroller::create_deepest_dup(const FunctionDef* def, const std::string& pair_name)
{
	FunctionDef* deep = (FunctionDef*)def->dup();

	if (call_uf) {
		create_uf_deep_func(pair_name, def, deep);

	}
	else {
		create_assume_false_deep_func(deep);

	}
	deep->decl->name->name += "_deepest";
	return deep;

}



FunctionDef* RVTextualUnroller::create_unrolling_iteration_dup(FunctionDef* def, int i, int unrolling_threshold)
{

	string funcName = def->decl->name->name;

	stringstream ss;

	FunctionDef* unroll_i = (FunctionDef*)def->dup();

	ss << funcName << "_unroll_" << i;
	unroll_i->decl->name->name = ss.str();

	if (unrolling_threshold > -1) adjustFunctionCalls(unroll_i, i, unrolling_threshold, funcName);

	return unroll_i;
}


void RVTextualUnroller::adjustFunctionCalls(FunctionDef* unroll_i, int i, int unrolling_threshold, string func_name)
{
	curFunc = func_name;
	curFuncUf = func_name;
	curFuncUf[0] = 'r';
	curFuncUf[1] = 'v';
	curFuncUf[2] = 's';


	stringstream ss;
	ss << "_unroll_" << (i + 1);

	curPostFix = func_name + (i == unrolling_threshold ? "_deepest" : ss.str());
	process_block((Block*)unroll_i);
}

void RVTextualUnroller::adjustFunctionCalls(FunctionDef* func_def, string funcName, const string change_to)
{
	curFunc = funcName;
	curFuncUf = funcName;
	curFuncUf[0] = 'r';
	curFuncUf[1] = 'v';
	curFuncUf[2] = 's';

	curPostFix = change_to;
	found = false;
	granular_process = true;

	process_block((Block*)func_def);
	granular_process = false;
}

bool RVTextualUnroller::process(Symbol* it) {

	if (it->name.compare(curFunc) == 0 || it->name.compare(curFuncUf) == 0) {
		if (granular_process) {
			// We want to change only the next instance that wasn't changed already.
			if (!found) {
				it->name = curPostFix;
				found = true;
			}
		}
		else {
			it->name = curPostFix;
		}
	}
	return true;
}

void RVTextualUnroller::print_all(RVTemp& m_temps)
{
	Statement* first_st = get_glob_stemnt(parsetree);
	for (Statement* st = first_st; st; st = st->next) {
		st->print(m_temps.get_strm(), 0);
		m_temps.print("\n");
	}
}

void RVTextualUnroller::modifyOriginalFunction(FunctionDef* def, int unrolling_threshold)
{
	adjustFunctionCalls(def, 0, unrolling_threshold, def->decl->name->name);
}

std::string RVTextualUnroller::extract_uf_function_name(const std::string& pair_name)
{
	string result = pair_name;
	result[0] = 'r';
	result[1] = 'v';
	result[2] = 's';
	return result;
}

const RVTextualUnroller::ModelChecker RVTextualUnroller::modeToModel(const RVSemChecker::FileGenerationMode mode)
{
	switch (mode)
	{
	case RVSemChecker::STEPCASE_PROOF:
	case RVSemChecker::SYNC_UNROLLING: return RVTextualUnroller::CBMC;
	case RVSemChecker::GET_ALL_PATHS:
	case RVSemChecker::BASECASE_PRECONDITION: return RVTextualUnroller::PATH_CRAWLER;
	case RVSemChecker::BASECASE_PROOF: return RVTextualUnroller::KLEE;
	default:
		break;
	}
}

const string RVTextualUnroller::modelAssumeStatement() {
	switch (model)
	{
	case RVTextualUnroller::CBMC:
		return "__CPROVER_assume";
	case RVTextualUnroller::PATH_CRAWLER:
		return  "pathcrawler_assume";
	case RVTextualUnroller::KLEE:
		return "klee_assume";
	default:
		rv_errstrm << "**  Error: Given model in create_assume_false_deep_func is not on list: " << model << "\n";
		return NULL;
	}
}

void RVTextualUnroller::create_assume_false_deep_func(FunctionDef* deep)
{
	Symbol* assumeSymbol = new Symbol();
	assumeSymbol->name = modelAssumeStatement();

	FunctionCall* s = new FunctionCall(new Variable(assumeSymbol, deep->location), deep->location);

	switch (model)
	{
	case RVTextualUnroller::PATH_CRAWLER:
		s->addArg(new RelExpr(RO_Equal, new IntConstant(0, false, deep->location), new IntConstant(1, false, deep->location), deep->location));
		deep->head = new ExpressionStemnt(s, deep->location);
		deep->head->next = new ReturnStemnt(new IntConstant(0, false, deep->location), deep->location); // If the functions is void, this should have no return value, but PathCrawler fails in case of void functions anyways for some unknown reasons so I left it returning a value anyway.

		return;
	case RVTextualUnroller::CBMC:
	case RVTextualUnroller::KLEE:
	default:
		s->addArg(new IntConstant(0, false, deep->location));
		break;
	}

	deep->head = new ExpressionStemnt(s, deep->location);
}

void RVTextualUnroller::create_uf_deep_func(const std::string& pair_name, const FunctionDef* def, FunctionDef* deep)
{
	Symbol* uf_name = new Symbol();
	uf_name->name = extract_uf_function_name(pair_name);
	FunctionCall* fc = new FunctionCall(new Variable(uf_name, def->location), def->location);

	FunctionType* funcType = ((FunctionType*)deep->decl->form);
	for (int i = 0; i < funcType->nArgs; i++) {
		Symbol* s = new Symbol();
		s->name = funcType->args[i]->name->name;
		Variable* v = new Variable(s, deep->location);
		fc->addArg(v);
	}

	if (deep->isVoid()) {
		deep->head = new ReturnStemnt(fc, def->location);
	}
	else {
		deep->head = new ExpressionStemnt(fc, def->location);
	}
}

bool RVTextualUnroller::create_granular_unrolling(const std::string& func_name, const Json::Value& root, unsigned short depth, FunctionDef* caller_def, FunctionDef* original_def)
{
	//	string caller_name = func_name + (depth == 0 ? "" : "_" + std::to_string(depth) + "_" + father_key);
	depth += 1;

	if (root.size() < 1) {
		rv_errstrm << "invalid sync unrolling structure in " << func_name << "at depth " << depth << "\n";
		return false;
	}

	for (int i = 0; i < root.size(); i++)
	{
		Json::Value rec_call_location = root[std::to_string(i)];
		if (rec_call_location.isString() && rec_call_location.asString().compare("deepest") == 0) {
			// The current recursive call is blocked
			adjustFunctionCalls(caller_def, func_name, func_name + "_deepest");
		}
		else {
			FunctionDef* dup_def = create_unrolling_iteration_dup(original_def, depth, -1); // Create a new unrolled duplication 
			string unrolled_named = func_name + "_" + std::to_string(depth) + "_" + std::to_string(i);
			dup_def->decl->name->name = unrolled_named; // Change the name of the new iteration
			original_def->insertBeforeTransUnit(dup_def, parsetree->Parse_TOS->transUnit);
			adjustFunctionCalls(caller_def, caller_def->decl->name->name, unrolled_named);// Redirect the father i-th recursive call to call the new iteration  
			create_granular_unrolling(func_name, rec_call_location, depth, dup_def, original_def); // Unroll the new iteration

		}
	}
	return true;
}


void RVTextualUnroller::redirect_recursive_call(Block* block, const std::string& original_name, const int call_location_to_replace, const std::string& redirect_to, int& loc) {
	for (Statement* statement = block->head; statement; statement = statement->next)
	{
		if (statement->statementContainsBlock()) {
			std::vector<Block*>* b = statement->getBlockFromStatement();
			for (unsigned int i = 0; i < b->size(); i++) {
				redirect_recursive_call(b->at(i), original_name, call_location_to_replace, redirect_to, loc);
			}
		}
		else if (statement->type == ST_ExpressionStemnt) {
			ExpressionStemnt* exprStemnt = (ExpressionStemnt*)statement;
			Expression* expr = exprStemnt->expression;
			check_and_replace_rec_call(expr, original_name, call_location_to_replace, redirect_to, loc);
			if (loc > call_location_to_replace) return;
		}
	}

}

bool RVTextualUnroller::expr_is_rec_call(Expression* expr, const string& original_name)
{
	if (expr->etype == ET_FunctionCall) {
		FunctionCall* funcCallExpr = (FunctionCall*)expr;
		Variable* v = (Variable*)funcCallExpr->function;
		std::string funcName = v->name->name;
		return funcName.compare(original_name) == 0;
	}
	else {
		return false;
	}
}

void RVTextualUnroller::look_for_rec_call_in_expression_and_replace(Expression* parentExpr, const std::string& original_name, int call_location_to_replace, const std::string& redirect_to, int& loc)
{
	std::vector<Expression*>* subExpressions = parentExpr->getSubExpressions();

	for (unsigned int i = 0; i < subExpressions->size(); i++) {
		Expression* expr = subExpressions->at(i);
		check_and_replace_rec_call(expr, original_name, call_location_to_replace, redirect_to, loc);
		if (loc > call_location_to_replace) return;
	}
}

void RVTextualUnroller::check_and_replace_rec_call(Expression* expr, const std::string& original_name, const int call_location_to_replace, const std::string& redirect_to, int& loc)
{
	if (expr_is_rec_call(expr, original_name)) {
		if (call_location_to_replace == loc) {
			//We have found the call to replace
			FunctionCall* funcCallExpr = (FunctionCall*)expr;
			((Variable*)funcCallExpr->function)->name->name = redirect_to;
		}
		loc++;
	}
	else {
		look_for_rec_call_in_expression_and_replace(expr, original_name, call_location_to_replace, redirect_to, loc);
	}
}

