import requests
import sys
import re

URL = 'http://172.17.0.3:5000/bc_proof/'


def concretize_operations(file_name):
    #print('concretizing')
    file = open(file_name, 'r')
    list_of_lines = file.readlines()
    for line_num, line in enumerate(list_of_lines):
        if '/*** end of global declarations. ***/' in line:
            break
        elif re.search('(\s*)rvs[0,1]_rv_mult',line):
            list_of_lines[line_num] = line.replace(';','{  return x*y;  }')
        elif re.search('(\s*)rvs[0,1]_rv_div',line):
             list_of_lines[line_num] = line.replace(';','{  return x/y;  }')
        elif re.search('(\s*)rvs[0,1]_rv_mod',line):
             list_of_lines[line_num] = line.replace(';','{  return x%y;  }')
        

    file = open(file_name, 'w')
    file.writelines(list_of_lines)
    file.close()


def main():
    file_name = sys.argv[1]
    print('Verifying {f} with KLEE'.format(f=file_name))
    concretize_operations(file_name)
    with open(file_name, 'r') as program_file:
        file_content = program_file.read()

    body = {'file_content': file_content}
    try:
        res = requests.post(url=URL, data=body,timeout=180)
        print('KLEE verified {fname} as {res}'.format(fname=file_name, res=res.text))
        with open(file_name + '.res', 'w') as res_file:
            res_file.write(res.text)
    except requests.exceptions.RequestException as e:
        print(e)
        with open(file_name + '.res', 'w') as res_file:
            res_file.write('Verification Failed')
    


if __name__ == '__main__':
    main()
