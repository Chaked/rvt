(MRC-PART-EQ) is a proof rule for proving the equivalence of recursion with
multiple recursive calls (such as the Fibonacci examples on our site). It is
described thoroughly described in Chaked's thesis. In this document we will described
how is it implemented in RVT.

Services:

1. RVT's container is run using:
docker run -d --cap-add=SYS_PTRACE --restart=always -p 3051:22 -p 3018:3017 chaked/rvt:v7.1 /bin/bash /home/setup 
It contains all of RVT's logic and REVE's as well.
2. KLEE's container is run using:
docker run --restart=always -ti --ulimit='stack=-1:-1' chaked/rvt_klee:v1 /bin/bash /home/klee/rvt_service/setup
It contains KLEE's logic and a web service that listens to RVT's requests and invoke KLEE accordingly.

It is important to run KLEE's container after RVT's, because they are set with IP addresses accordingly.
The address for RVT is 172.17.0.2 and to KLEE is 172.17.0.3. RVT's IP is not important, but KLEE's is because
RVT send requests to KLEE's service by using the 'http://172.17.0.3:5000/bc_proof/' URL (configured in tools/scripts/rv_send_to_klee.py).

RVT implementation:

(MRC-PART-EQ) is first introduced in rv_decompose.cpp:Check() with apply_MRC_PART_EQ flag.
This flag indicates if (MRC-PART-EQ) is to be used according to its limitation (if the SCC
are both recursive and have no mutual recursions).

It is sent to RVSemChecker::check_semantic_equivalence (in rv_semchecker) where (MRC-PART-EQ)
is invoked if the other proof rules fails. It is invoked by calling RVSemChecker::checkMRCEquivalence(),
which implements Alg.7 in Chaked's thesis. Each step calls RVSemChecker::createVerificationTask() 
with the 'mode' variable instructing the functions which kind of task to generate. Each created 
task receives a time stamp that indicate its place in the time line of the proof. it is added to the file's
name after the '.ts' part. Different phases of each verification task keep that same time stamp.
We will delve into the various verification tasks after the high-level review. 
The main objects used by createVerificationTask() are:
1. maingen for generating the main() function. 
2. ufgen to generate the UFs.
3. m_temps to print lines into the generated file. (m_temps.flush() write the changes to the file)
Another key component of the function is RVSemChecker::unrollSide() that unrolls the functions.

After RVSemChecker::createVerificationTask() is called in each step of checkMRCEquivalence(), the 
relative command from rv_commands is used to execute the task and parse its output.

checkMRCEquivalence() maintains an assumptions array called 'assumptions' that for each side save
the BASECASE, GAPCASE and STEPCASE assumptions. 
1.	The BASECASE assumptions are determined once by the first getBaseCasePrecondition() 
	(before the path predicates double-loop) and represent the path predicates that restricts 
	the input to the ones that invoke the base cases on each side before unrolling.
2.	GAPCASE represents the extended basecase described in Chaked's thesis.
3.	STEPCASE represents the current path predicates we are testing. Note that unlike the paper,
	here the STEPCASE assumption may contain a path predicates the belong to the BASECASE/GAPCASE
	because we are iterating over all the possible path predicates.

For every path predicates pair we check if they can co-exist (as described in Chaked's thesis)
using RVSemChecker::checkAssumptions() that checks that the two assumptions intersections isn't empty.

File Generating Mode For RVSemChecker::createVerificationTask():
(All the example files are under Documentation/MRC-PART-EQ/Verification Tasks Examples folder
and are based on p1.c and p2.c)
GET_ALL_PATHS - 
	file suffix:	.get_paths.pc.c
	tool:			PathCrawler
	example:		f.ts0.get_paths.pc.c
	In this file we replace all the recursive calls of the top frame with calls to <funcname>_deepest_empty()
	which is an empty functions. Then, when we run PathCrawler (using the rv_get_paths_predicates.py script through rv_command)
	we get a JSON with all the path predicates which we parse back to RVT.
BASECASE_PRECONDITION - 
	This mode has 2 sub-modes:
	Sync-Unroll is NULL:
		file suffix:	.bc_cond.pc.c
		tool:			PathCrawler
		example:		f.ts2.bc_cond.pc.c
		RVT replaces all the recursive calls with a call to  <funcname>_deepest_assume_false()
		which assumes false to block that paths that reach those recursive calls. The returned
		precondition represents the base cases of the top frame.
		Same as before, PathCrawler return a JSON of predicates that we parse into RVT.
	Sync-Unroll is not NULL:
		file suffix:	.bc_cond.pc.c
		tool:			PathCrawler
		example:		f.ts17.bc_cond.pc.c
		The task receives a sync-unrolling like this (for p1.c and p2.c):
		{
			'side0': {
				'1': 'block', 
				'0': {
					'1': 'block',
					'0': 'block'
				}
			}, 
			'side1': {
				'1': 'block', 
				'0': 'block', 
				'2': 'block'
			}
		}
		It unrolls the functions accordingly, replaces the 'block' recursive calls with 
		<funcname>_deepest_empty(). The recursive calls that are not addressed in the sync-unrolling 
		are replaced with <funcname>_deepest_assume_false() to make sure they are not reached by
		mistake. The basecase_reached flag is added and initialized to false. Then, in each iteration 
		we add a condition that if the natural basecase of the frame is reached then the flag is toggled
		to true. The original function is wrapped with a an auxiliary function that is refereed to as
		the 'main' function in the article. This function has the signature of the original function,
		calls it with the same params, and then assume the flag to prune paths that do not reach base
		cases.
		Same as before, PathCrawler return a JSON of predicates that
		we parse into RVT.
BASECASE_PROOF -
	file suffix:	.bc_proof.klee.c
	tool:			KLEE
	example:		f.ts10.bc_proof.klee.c
	This task aims to prove equivalence for the extended base case. It creates a verification task to KLEE which keep the original 
	functions as they are (no unrolling is applied), but add the GAPCASE assumptions on the inputs. It is sent to KLEE with the
	rv_send_to_klee.py script through rv_command and the results are parsed. 
STEPCASE_PROOF - 
	file suffix:	.sc_proof.rv.c
	tool:			CBMC
	example:		f.ts18.sc_proof.rv.c
	This task aims to prove equivalence for the step case. It unrolls the functions with the given sync-unrolling and replaces
	all recursive call with UFs. CBMC is called with the classic semchk script and the results are parsed.
SYNC_UNROLLING - 
	file suffix:	.su.rv.c
	tool:			CBMC
	example:		f.ts14.su.rv.c
	This task tries to find a sync-unrolling. It adds the depth and loc parameters to the functions to track the current depth
	and what was the recursive call location of the current iteration (i.e., the recursive calls are enumerated by their appearance
	in the function from 0 to the last appearance). It also adds the recording array and the recording index and record the input
	non-deterministically and then returns when doing so. This method is described in Chaked's thesis under section 3.3.
	We use rv_sync_unroll.py to increase the unrolling (by using the CBMC -unwinding flag) of the functions up to a certain limit.
	If an unrolling is found, we use the file with the stack trace of the counterexample that found it 
	(<funcname>.<unwinding_factor>.cbmc_res.txt as can be seen in f.ts14.su.rv.c.4.cbmc_res.txt) to generate the sync-unrolling.
	The stack trace is a DFS trace so we parse it in a reversed order to create the call tree of the counterexample. The results 
	are printed to a JSON file (as can be seen in f.ts14.su.rv.c.su_res.json) that RVT knows to translate to an unrolling.
	NOTE: The tool used to create the unrolling can be replaced, and as long as the JSON output format is kept RVT will know
	how to read and use it.
CHECK_STEPS_COEXIST - 
	file suffix:	.chk_steps.rv.c
	tool:			CBMC
	example:		f.ts4.chk_steps.rv.c
	This task verifies that the intersection of two path predicates is not empty. It assumes the disjunction of the predicates
	and asserts false. If the verification task is true, it means the assumption is empty and the path does not intersect. If
	the verification fails it means there is at list one input that reaches the assertion and the paths co-exists.
CHECK_SU_ASSUMPTIONS - 
	file suffix:	.chk_su_assmp.rv.c
	tool:			CBMC
	example:		f.ts7.chk_su_assmp.rv.c
	Used to verify that the STEPCASE given to the sync-unrolling is not contained in the BASECASE. If it does, we would like to skip
	the sync-unrolling part as it is a time-consuming task.
BLOCK_UNADDRESSED - 
	This is a mode that is used specifically when unrolling is used. When a functions have multiple paths the have recursive
	calls in them, we want to block all the paths that are pruned by the assumption (as the assumption only prune them logically).
	We block them by replacing recursive calls that are exclusively in their path by replacing them with call to
	<funcname>_deepest_assume_false(). This is a double safe guard to protect RVT from cases where unpruned calls are loosely handled. 
	An example of this is presented in f.ts25.bc_cond.pc.c (for the Conditional Fibonacci 4 from RVT's site) with the following unrolling:
	{"side0": {"1": "block", "0": {"1": "deepest", "0": "deepest"}}, "side1": {"1": "deepest", "0": "deepest", "2": "deepest"}}
	(Note how the call in location 3 and 4 on side1 are not addressed in unrolling and replaced in the example with assume false calls.)
UNDEFINED,NO_CS_PART_EQ -
	Those are mode to support earlier proof rules.

