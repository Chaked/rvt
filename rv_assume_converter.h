#pragma once


#include <string>
#include <rv_walk.h>
#include "rv_side.h"
#include "rv_etc.h"
#include "rv_unroller.h"
#include "rv_temps.h"


class RVAssumeConverter :
	public RVWalk
{
public:
	RVAssumeConverter(Project* _tree);
	~RVAssumeConverter(void);
	void convert_assume_statement(FileGenerationMode mode);
private:
	Project* parsetree;


};

