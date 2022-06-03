from flask import Flask
from flask import request
from subprocess import check_output
import subprocess
import shutil
import os
import time

app = Flask(__name__)

FILE_NAME = 'bc_proof'


# clang -I /home/klee/klee-build/include -emit-llvm -c -g -O0 -Xclang -disable-O0-optnone file.c
# klee file.bc

@app.route('/bc_proof/', methods=['POST'])
def execute_klee():
    execution_dir = 'klee_{id}'.format(id=time.time())
    file_content = request.form['file_content']
    if not os.path.exists(execution_dir):
        os.makedirs(execution_dir)
    path_core = './{path}/{fname}'.format(path=execution_dir, fname=FILE_NAME)
    cfile = path_core + '.c'
    bcfile = path_core + '.bc'
    # Create base file
    with open(cfile, 'w') as program_file:
        program_file.write(file_content)
    # Create the file KLEE requires
    exec_cmd(
        'clang -I /home/klee/klee-build/include -emit-llvm -c -g -O0 -Xclang -disable-O0-optnone -o {outfile} {infile}'.format(
            outfile=bcfile, infile=cfile))
    # Run KLEE on the generated file
    res = exec_cmd('klee -max-time=2min {file}'.format(file=bcfile))

    shutil.rmtree(execution_dir)
    if 'KLEE: ERROR:' in res or 'HaltTimer invoked' in res:
        print('Sending RVT that the VERIFICATION FAILED')
        return 'VERIFICATION FAILED'
    else:
        print('Sending RVT that the VERIFICATION WAS SUCCESSFUL')
        return 'VERIFICATION SUCCESSFUL'


@app.route('/kleecheck/')
def test_service():
    return 'KLEE service is up'


def exec_cmd(command):
    print('EXECUTING {}'.format(command))
    result = check_output(command.split(), stderr=subprocess.STDOUT).decode("utf-8")
    print(result)
    
    return result
