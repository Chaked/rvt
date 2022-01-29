#include "rv_assume_converter.h"


RVAssumeConverter::RVAssumeConverter(Project* _tree) : RVWalk(/*decl_to_symbol =*/ true), parsetree(_tree)
{
}


RVAssumeConverter::~RVAssumeConverter(void)
{
}

void RVAssumeConverter::convert_assume_statement(FileGenerationMode mode)
{
	Statement* first_st = get_glob_stemnt(parsetree);
	for (Statement* st = first_st; st; st = st->next) {
		if (cproverDeclaration(st)) {
			Location l(st->location);
			FunctionDef* def1 = new FunctionDef(l);
			def1->decl = ((DeclStemnt*)st)->decls[0]->dup();
			def1->next = st->next;
			st->next = def1;

			Symbol* assumeSymbol = new Symbol();
			switch (model)
			{
			case RVTextualUnroller::CBMC:
				assumeSymbol->name = "__CPROVER_assume";
				break;
			case RVTextualUnroller::PATH_CRAWLER:
				assumeSymbol->name = "pathcrawler_assume";
				break;
			case RVTextualUnroller::KLEE:
				assumeSymbol->name = "klee_assume";
				break;
			default:
				rv_errstrm << "**  Error: Given model in create_assume_false_deep_func is not on list: " << model << "\n";
				return;
			}
			
			Variable* assume_statement = new Variable();
			BinaryExpr* b = new BinaryExpr(BO_Mult, new Variable(sx, l), new Variable(sy, l), l);
			ReturnStemnt* r = new ReturnStemnt(b, l);

			def1->head = r;
		}
	}
}

bool RVAssumeConverter::cproverDeclaration(Statement* st)
{
	return (st->isDeclaration() && ((DeclStemnt*)st)->decls[0]->name->name.find("__CPROVER_assume") != std::string::npos);
}
