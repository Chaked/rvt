# This is a regression-testing script. It runs on all examples in rvtweb/samples, and compares to the results in the res.json files. 
# Running: python RVT_regression_testing.py <-klee>

import sys
import os
import subprocess
import json

SUCCESS_STRING = '( main, main ) : passed'
RVT_DIR = '/var/tmp/src/rvt/Linux-Debug'

def print_res(eq, can, res):
    if not eq and res or can != res:
        print('<{e},{c},{r}>'.format(e=eq, c=can, r=str(res).upper()))
    else:
        print('<{e},{c},{r}>'.format(e=eq, c=can, r=res))


def main():
    rvt = RVT_DIR + "/build/rvt"
    tests = RVT_DIR + "/rvtweb/samples/"
    i = 0
    print('RVT Regression Testing\nEach test will state whether:\n'
          '1. Is the pair equivalent?\n'
          '2. RVT\'s result until now? (given the parameters in prms.txt)\n'
          '3. Actual result of the test - UPPERCASE RESULT MEANS DIVERSION\n')
    for sample in os.listdir(tests):
        sample.replace(' ','\ ')
        res_path = os.path.join(tests, sample, "res.json")
        try:
            res_file = open(res_path)
            res = json.load(res_file)
        except IOError:
            continue
        finally:
            res_file.close()
        print(str(i) + ". "+ sample), # For Python 3 change this line to:  print(str(i) + ". "+ sample, end=" ")
        p1 = "p1.txt"
        p2 = "p2.txt"
        p1_og = os.path.join(tests, sample, p1)
        p2_og = os.path.join(tests, sample, p2)

        tail_line = subprocess.check_output(['cp', p1_og,p2_og,'.'])

        
        prms_file = os.path.join(tests, sample, "prms.txt")
        with open(prms_file, "r") as f:
            prms = f.readline() # This file should be a one liner
        test_file = "test_output" + str(i) + ".txt"
        i += 1
        with open(test_file, mode='w') as o_w:
            command = '{r} {p} {klee} {p1} {p2}'.format(r=rvt, p=prms,klee=USE_KLEE, p1=p1, p2=p2)
            p = subprocess.Popen(command, stdout=o_w,stderr=o_w, shell=True)
            p.communicate()
        with open(test_file, mode='r') as o_r:
            data = o_r.read()
            eq = res['Equivalent']
            can = res['Can RVT prove this']
            if SUCCESS_STRING in data:
                print_res(eq, can, True)
            else:
                print_res(eq, can, False)


if __name__ == '__main__':
    if '-klee' in str(sys.argv):
        USE_KLEE = '-klee'
        print('Using KLEE instead of CBMC for semantic check')
    else:
        USE_KLEE = ''
    main()
