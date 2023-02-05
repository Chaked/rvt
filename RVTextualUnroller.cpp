#include "RVTextualUnroller.h"



RVTextualUnroller::RVTextualUnroller(Project* _tree, DeepestMode _deepest_mode, ModelChecker _model, bool _create_deepest, string _basecase_precondition)
	: RVWalk(/*decl_to_symbol =*/ true), parsetree(_tree), deepest_mode(_deepest_mode), model(_model), create_deepest(_create_deepest), basecase_precondition(_basecase_precondition){
	granular_process = false;
	clear_replacements = false;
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
	changed_in_each_depth = std::vector<int>(1);
	create_granular_unrolling(func_name, unrolling, 0, original_def, original_def);
	// Create and add the deepest duplications if it doesn't exist
	create_deepest_dup(original_def, func_name);
	// If we unroll to create the extended basecase precondition we want to toggle the flag
	// when reaching a base case.
	if (deepest_mode != CALL_UF) toggle_flag_upon_basecases(original_def);
	// When we use ASSUME_FALSE (when trying to generate the basecase precondition), we also
	// need to create the deepest_empty duplication. This is because when we
	// handle a gap case, we need to assume false only on the deepest frame, and block the
	// others with an empty unroll. Hence, both _deepest functions ought to be created. The 
	// deepest_empty dup is created in the following line:
	deepest_mode = EMPTY_UNROLL;
	create_deepest_dup(original_def, func_name);

	
		
}

void RVTextualUnroller::addAssumptions(const std::string& func_name, const std::string& assumption)
{
	FunctionDef* def = RVCtool::lookup_function(func_name, parsetree)->u2FunctionDef;
	// Create the assume symbol
	Symbol* assume_stmnt = new Symbol();
	assume_stmnt->name = modelAssumeStatement();
	// Create the assumption itself. 
	Symbol* assume_symbol = new Symbol();
	assume_symbol->name = assumption;
	// Create the assumption line
	FunctionCall* call_assume = new FunctionCall(new Variable(assume_stmnt, def->location), def->location);
	call_assume->addArg(new Variable(assume_symbol, def->location));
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

			// Create and add the deepest dup (UF or assume(false)) if not exist
			create_deepest_dup(def, pair_name);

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

void RVTextualUnroller::create_deepest_dup(const FunctionDef* def, const std::string& pair_name)
{
	/*// If the deepest duplication was already created, return it instead of creating a new one
	SymEntry* previous_def = RVCtool::lookup_function(def->decl->name->name + get_deepest_name(), parsetree);
	if (previous_def != NULL) return;
	THIS DOES NOT WORK FOR SOME REASONS :( 
	Instead we do this:*/
	if (!create_deepest) return;

	FunctionDef* deep = (FunctionDef*)def->dup();

	switch (deepest_mode) {
		case CALL_UF:create_uf_deep_func(pair_name, def, deep); break;
		case ASSUME_FALSE: create_assume_false_deep_func(deep); break;
		case EMPTY_UNROLL: create_empty_deep_func(deep); break;
	}

	deep->decl->name->name += get_deepest_name();
	get_glob_stemnt(parsetree)->insertBeforeTransUnit(deep, parsetree->Parse_TOS->transUnit);

}


void RVTextualUnroller::clear_recursive_calls_changes(FunctionDef* func_def, string func_name) {
	clear_replacements = true;
	curFunc = func_name;
	process_block((Block*)func_def);
	clear_replacements = false;
}


FunctionDef* RVTextualUnroller::create_unrolling_iteration_dup(FunctionDef* def, int i, int unrolling_threshold)
{

	string funcName = def->decl->name->name;

	stringstream ss;

	FunctionDef* unroll_i = (FunctionDef*)def->dup();

	// For granular unrolling, the name is set in the function that calls this function.
	ss << funcName << "_unroll_" << i;
	unroll_i->decl->name->name = ss.str();


	if (unrolling_threshold > -1) {
		adjustFunctionCalls(unroll_i, i, unrolling_threshold, funcName);
		return unroll_i;
	}
	// This is relevant only for the granular unrolling because we change the calls 
	// in create_granular_unrolling()
	clear_recursive_calls_changes(unroll_i, funcName);

	return unroll_i;
}

void RVTextualUnroller::toggle_flag_upon_basecases(FunctionDef* func_def)
{
	
	FunctionType* func = (FunctionType*)func_def->decl->form;
	//FunctionDef* func_def = RVCtool::lookup_function(func_name, parsetree)->u2FunctionDef;
		
	// I tried several ways to create the then_block for the IfStemnt bellow, and nothing work. So I went the ugly way - I created the block textually, and wrapped it with whatever it took to feed the IfStemnt c'tor.
	string then_block = "basecase_reached = 1";
	Symbol* then = new Symbol();
	then->name = then_block;
	// This is not really a variable, we use Variable to parse free text.
	Symbol* toggle_flag_cond_sym = new Symbol();
	toggle_flag_cond_sym->name = basecase_precondition;
	Variable* toggle_flag_cond_var = new Variable(toggle_flag_cond_sym, func_def->location);

	Statement* if_basecase = new IfStemnt(toggle_flag_cond_var, new ExpressionStemnt(new Variable(then, func_def->location), func_def->location), func_def->location);
	// Add the condition to the beginning of the function.
	func_def->head->insertBefore(if_basecase, func_def);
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

	curPostFix = func_name + (i == unrolling_threshold ? get_deepest_name() : ss.str());
	process_block((Block*)unroll_i);
}

void RVTextualUnroller::adjustFunctionCalls(FunctionDef* func_def, string func_name, const string change_to, int location_to_change, int current_depth)
{
	curFunc = func_name;
	curFuncUf = func_name;
	curFuncUf[0] = 'r';
	curFuncUf[1] = 'v';
	curFuncUf[2] = 's';

	curPostFix = change_to;
	location = location_to_change;
	seen = 0;
	granular_process = true;
	depth = current_depth;
	process_block((Block*)func_def);
	granular_process = false;
}

bool RVTextualUnroller::process(Symbol* it) {
	// This function is executed on each Symbol in the block that is sent to process_block.
	// This implantation has 3 mode::
	// 1. Clear replacements that change the calls to the original recursive call. (Line 232)
	// 2. Regular unrolling that aims to find a single recursive call in the body. (Line 229)
	// 3. Granular processing that changes each recursive call individually. (Line 223)
	if (!clear_replacements && (it->name.compare(curFunc) == 0 || it->name.compare(curFuncUf) == 0)) {
		if (granular_process) {
			// We want to change only the #<location> recursive call.
			if ((seen++ + changed_in_each_depth[depth]) == location) {
				it->name = curPostFix;
				changed_in_each_depth[depth]++;
			}
		}
		else {
			it->name = curPostFix;
		}
	} else if (clear_replacements && it->name.rfind(curFunc + "_",0) == 0) {
		it->name = curFunc;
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
	case RVSemChecker::BLOCK_UNADDRESSED:
	case RVSemChecker::BASECASE_PRECONDITION: return RVTextualUnroller::PATH_CRAWLER;
	case RVSemChecker::KLEE_SEMANTIC_CHECK:
	case RVSemChecker::BASECASE_PROOF: return RVTextualUnroller::KLEE;
	default:
		break;
	}
}

const RVTextualUnroller::DeepestMode RVTextualUnroller::modeToDeepestMode(const RVSemChecker::FileGenerationMode mode)
{
	switch (mode)
	{
	case RVSemChecker::KLEE_SEMANTIC_CHECK:
	case RVSemChecker::STEPCASE_PROOF: return CALL_UF;
	case RVSemChecker::BLOCK_UNADDRESSED:
	case RVSemChecker::BASECASE_PRECONDITION: return ASSUME_FALSE;
	case RVSemChecker::GET_ALL_PATHS: return EMPTY_UNROLL;
	default:
		break;
	}
	return ASSUME_FALSE;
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

std::string RVTextualUnroller::get_deepest_name()
{
	switch (deepest_mode)
	{
	case ASSUME_FALSE: return "_deepest_assume_false";
	case CALL_UF: return "_deepest_uf";
	case EMPTY_UNROLL: return "_deepest_empty";
	default:
		return "_deepest";
	}
}

void RVTextualUnroller::create_assume_false_deep_func(FunctionDef* deep)
{
	Symbol* assume_symbol = new Symbol();
	assume_symbol->name = modelAssumeStatement();

	FunctionCall* s = new FunctionCall(new Variable(assume_symbol, deep->location), deep->location);

	switch (model)
	{
	case RVTextualUnroller::PATH_CRAWLER:
		s->addArg(new RelExpr(RO_Equal, new IntConstant(0, false, deep->location), new IntConstant(1, false, deep->location), deep->location));
		deep->head = new ExpressionStemnt(s, deep->location);
		deep->head->next = new ReturnStemnt(new IntConstant(0, false, deep->location), deep->location); // If the functions is void, this should have no return value, but PathCrawler fails in case of void functions anyways for some unknown reasons so I left it returning a value.

		return;
	case RVTextualUnroller::CBMC:
	case RVTextualUnroller::KLEE:
	default:
		s->addArg(new IntConstant(0, false, deep->location));
		break;
	}

	deep->head = new ExpressionStemnt(s, deep->location);
}

void RVTextualUnroller::create_empty_deep_func(FunctionDef* deep)
{
	deep->head = new ReturnStemnt(new IntConstant(0, false, deep->location), deep->location);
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


void RVTextualUnroller::block_call(Json::Value rec_call_location, FunctionDef* caller_def, const std::string& func_name, const std::string& loc, int depth) {
	if (rec_call_location.asString().compare("deepest") == 0) {
		// The current recursive call is blocked
		adjustFunctionCalls(caller_def, func_name, func_name + get_deepest_name(), std::stoi(loc), depth);
	}
	else if (rec_call_location.asString().compare("block") == 0) {
		// We use ASSUME_FALSE when trying to generate the basecase precondition. When we
		// handle a gap case, we need to assume false only on the deepest frame, and block the
		// others with an empty unroll.
		if (deepest_mode == ASSUME_FALSE) {
			deepest_mode = EMPTY_UNROLL;
			adjustFunctionCalls(caller_def, func_name, func_name + get_deepest_name(), std::stoi(loc), depth);
			deepest_mode = ASSUME_FALSE;
		}
		else {
			adjustFunctionCalls(caller_def, func_name, func_name + get_deepest_name(), std::stoi(loc), depth);
		}
	}
}

// We don't actually create a main function, but rather warp the original function with a new function that calls the original function and then asserts we have gone through a basecase.
void RVTextualUnroller::create_main_for_basecase_precondition(const string& func_name, const string& main_name) {
	
	FunctionDef* func_def = RVCtool::lookup_function(func_name, parsetree)->u2FunctionDef;
	// We will change the main function to be the wrapping function 
	FunctionDef* main_def = RVCtool::lookup_function(main_name, parsetree)->u2FunctionDef;

	FunctionType* func = (FunctionType*)func_def->decl->form;
	// Change the original function name as it will be called from the wrapping function.
	func_def->decl->name->name = "og_" + func_name;
	// Create the main's body. It simply call the function and then assert the basecase flag
	string main_body = "\n\tog_"+func_name+"(";
	for (int i = 0; i < func->nArgs; i++) {
		main_body += func->args[i]->name->name;
		main_body += (i < func->nArgs - 1) ? "," : "";
	}
	main_body += ");\n\tif(!basecase_reached) pathcrawler_assume(0 == 1)";
	Symbol* body = new Symbol();
	body->name = main_body;
	// Again, we use Variable to parse free text.
	main_def->head = new ExpressionStemnt(new Variable(body, main_def->location), main_def->location);
	main_def->head->next = new ReturnStemnt(new IntConstant(0, false, main_def->location), main_def->location); // If the functions is void, this should have no return value, but PathCrawler fails in case of void functions anyways for some unknown reasons so I left it returning a value.
	main_def->decl->form = func; // Change main signature to be the one of the function it wraps.
	main_def->decl->name->name =  func_name; // Change the main name to be the function name. This way everything else can be left untouched.
}


bool RVTextualUnroller::create_granular_unrolling(const std::string& func_name, const Json::Value& root, unsigned short depth, FunctionDef* caller_def, FunctionDef* original_def)
{
	depth += 1;

	// If the changed indicator was not registered yet in the vector for the current depth, add it
	if (changed_in_each_depth.size() <= depth)
		changed_in_each_depth.push_back(0);

	if (root.size() < 1) {
		rv_errstrm << "invalid sync unrolling instruction in " << func_name << " at depth " << depth << "\n";
		// This proof should be aborted, not sure how... TODO
		return false;
	}
	// We iterate through the current depth keys, which are the recursive call locations and the instructions to unroll them
	for (Json::Value::const_iterator itr = root.begin(); itr != root.end(); itr++) {
		string loc = itr.key().asString();
		Json::Value rec_call_location = root[loc];
		// If the sync unrolling JSON tells us to block the current call, we block it with the _deepest_* functions
		if (rec_call_location.isString() && (rec_call_location.asString().compare("deepest") == 0 || rec_call_location.asString().compare("block") == 0)) {
			block_call(rec_call_location, caller_def, func_name, loc, depth);
		}
		else {
			// Create a new unrolled duplication 
			FunctionDef* dup_def = create_unrolling_iteration_dup(original_def, depth, -1); 
			string unrolled_named = func_name + "_" + std::to_string(depth) + "_" + loc;
			// Change the name of the new iteration
			dup_def->decl->name->name = unrolled_named; 
			// If we unroll to create the extended basecase precondition we want to toggle the flag
			// when reaching a base case.
			if(deepest_mode!=CALL_UF) toggle_flag_upon_basecases(dup_def);
			original_def->insertBeforeTransUnit(dup_def, parsetree->Parse_TOS->transUnit);
			// Redirect the father i-th recursive call to call the new iteration  
			adjustFunctionCalls(caller_def, original_def->decl->name->name, unrolled_named, std::stoi(loc), depth);
			// Unroll the new iteration
			if (!create_granular_unrolling(func_name, rec_call_location, depth, dup_def, original_def))
				return false;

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

RVSyncUnroller::RVSyncUnroller(const string name0, const string name1, Project* p0, Project* p1) {
	names[0] = name0;
	names[1] = name1;
	parsetrees[0] = p0;
	parsetrees[1] = p1;
}
RVSyncUnroller::~RVSyncUnroller() {

}

void RVSyncUnroller::blockBaseCase(const std::string bc_assumptions[2])
{
	for (int side = 0; side < 2; side++)
	{
		RVTextualUnroller* textualUnroller = new RVTextualUnroller(parsetrees[side], RVTextualUnroller::UNDEFINED, RVTextualUnroller::CBMC);
		textualUnroller->addAssumptions(names[side], "!(" + bc_assumptions[side] + ")");
	}
}



void RVSyncUnroller::addNonDetRecording(FunctionDef* func_defs[2])
{
	Symbol* non_det_call = new Symbol();
	non_det_call->name = "nondet_Bool()";

	for (int side = 0; side < 2; side++)
	{
		FunctionType* func = (FunctionType*)func_defs[side]->decl->form;
		// TODO: This might be redundant and can be replaced with func_defs[i]... CHECK THIS!
		FunctionDef* func_def = RVCtool::lookup_function(names[side], parsetrees[side])->u2FunctionDef;
		// This will be used later as the cond of the nonDet if. This is not realy a variable, we use Variable to parse free text.
		Variable* non_det_cond = new Variable(non_det_call, func_def->location);

		// I tried several ways to create the then_block for the IfStemnt bellow, and nothing work. So I went the ugly way - I created the block textually, and wrapped it with whatever it took to feed the IfStemnt c'tor.
		string then_block = "{\n";
		for (int i = 0; i < func->nArgs; i++) {
			string arg_name = func->args[i]->name->name;
			string recording_array_name = RECORD_ARR_PREFIX(side) + arg_name;
			string recorded_size_name = RECORD_SIZE_PREFIX(side) + arg_name;
			then_block += recording_array_name + "[" + recorded_size_name + "++] = " + arg_name + ";\n";

		}
		string side_str = std::to_string(side);
		then_block += "\n\tif(rv" + side_str + "_depth > 0) rv" + side_str + "_reached_rec_call = 1;\n";
		then_block += "\treturn 0;\n}";
		Symbol* then = new Symbol();
		then->name = then_block;
		Statement* if_non_det = new IfStemnt(non_det_cond, new ExpressionStemnt(new Variable(then, func_def->location), func_def->location), func_def->location);
		// Add the non det if to the beginning of the function.
		func_def->head->insertBefore(if_non_det, func_def);
	}
}

/*
	We add to each recursive call 2 arguments - the current depth where the call was made,
	And its call_site - the position of the recursive from all the recursive call in the function.
	In the example below:
	int fib(int n){
		if(n<2) return 1;
		return fib(n-1)+fib(n-2);
	}
	fib(n-1)'s call_site is 0, and fib(n-2)'s call_site is 1
*/
void RVSyncUnroller::addDepthAndLoc()
{
	for (int side = 0; side < 2; side++)
	{
		Project* parsetree = parsetrees[side];
		FunctionDef* func_def = RVCtool::lookup_function(names[side], parsetree)->u2FunctionDef;
		depth_name = "rv" + std::to_string(side) + "_depth";
		// First we add depth and call site location to the signatures
		RVCtool::add_new_parameter_to_function_definition(func_def, new BaseType(BT_Int), depth_name, RVCtool::get_glob_stemnt(parsetree));
		RVCtool::add_new_parameter_to_function_definition(func_def, new BaseType(BT_Int), "rv" + std::to_string(side) + "_call_site", RVCtool::get_glob_stemnt(parsetree));

		// Now we will add depth and loc to any of the function calls
		cur_func = names[side];
		cur_func_UF = names[side];
		cur_func_UF[0] = 'r';
		cur_func_UF[1] = 'v';
		cur_func_UF[2] = 's';
		call_site_location = 0;
		process_block((Block*)func_def);

		// We don't actualy need the old main functions, but I could not find a way to get rid of them and CBMC demands they will be syntactically correct
		call_site_location = -1;
		FunctionDef* main_def = RVCtool::lookup_function("rvs" + std::to_string(side) + "_main", parsetree)->u2FunctionDef;
		process_block((Block*)main_def);

	}
}

bool RVSyncUnroller::process(Expression* expr) {

	if (expr->etype == ET_FunctionCall) {
		FunctionCall* func_call_expr = (FunctionCall*)expr;
		Variable* v = (Variable*)func_call_expr->function;
		std::string func_name = v->name->name;
		if (func_name.compare(cur_func) == 0 || func_name.compare(cur_func_UF) == 0) {
			Symbol* depth = new Symbol;
			Symbol* loc = new Symbol;
			if (call_site_location == -1) {
				// This is invoked when we call the function from outside, like from main	
				depth->name = "-1";
				loc->name = "-1";
			}
			else {
				depth->name = depth_name + "+1";
				loc->name = std::to_string(call_site_location++);
			}
			func_call_expr->addArg(new Variable(depth, expr->location));
			func_call_expr->addArg(new Variable(loc, expr->location));

		}
		// This line bellow handles all the function calls that are arguments of this call.
		go(func_call_expr->args);
	}
	// This handle expressions that have sub-expressions such as exp1+exp2
	ExprVector* sub_exprs = expr->getSubExpressions();
	for (const auto& sub_expr : *sub_exprs) {
		process(sub_expr);
	}
	
	
	return true;
}