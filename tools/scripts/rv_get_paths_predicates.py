import json
import requests
import zipfile
from requests_toolbelt import MultipartEncoder
import re
import sys

def html_decode(s):
    """
    Returns the ASCII decoded version of the given HTML string. This does
    NOT remove normal HTML tags like <p>.
    """
    html_codes = (
        ('>', '&gt;'),
        ('<', '&lt;'),
        ('&', '&amp;')
    )
    for code in html_codes:
        s = s.replace(code[1], code[0])
    return s


def convert_to_c(predicate):
    if re.search('[<>]', predicate) is None:
        predicate = predicate.replace('=', '==')
    predicate = predicate.replace('<>', '!=')
    predicate = predicate.replace('=<', '<=')
    return predicate


def exec_path_crawler(zip_file_name, file_name, func_name):  

    # Establish session
    result = requests.get('http://pathcrawler-online.com:8080/doWelcome')
    cookie = result.headers['Set-Cookie'].split(';')[0]
    #print('Session was established with ' + cookie)
    file_content = open(zip_file_name, 'rb').read()

    # Remove the ./semcheck/ part because PathCrawler needs only the files names
    zip_file_name= zip_file_name.split('/')[2]   
    file_name= file_name.split('/')[2] 

    boundary = '------WebKitFormBoundaryWq1hl44p97Q5H2vo'
    fields = {
        'file': (zip_file_name, file_content, 'application/x-zip-compressed'),
        'function': func_name,
        'fileWithDirectory': file_name,
        'validate': 'Test with default parameters'
    }
    m = MultipartEncoder(fields=fields, boundary=boundary)
    h = {'Cookie': cookie,
         'Connection': 'keep-alive',
         'Content-Type': m.content_type,
         'Accept': 'text/html, */*; q=0.01'
         }
    # Send the verification task to PathCrawler server
    requests.post('http://pathcrawler-online.com:8080/doSendFiles', data=m, headers=h)

    context = requests.get('http://pathcrawler-online.com:8080/GetDataInit', headers=h)
    #print(context.text)
    #print('Waiting PathCrawler to finish')
    # This call block until the task is finished
    result = requests.get('http://pathcrawler-online.com:8080/GetFinished', headers=h)
    #print(result.text)
    # Get the tests cases. The predicates for each test case are inside.
    tests_data = requests.get(
        'http://pathcrawler-online.com:8080/GetTestCases?timestamp={ts}&from=&to='.format(
            ts=context.json()["timestamp"]), headers=h)
    #print(tests_data.text)
    return tests_data.json()


def compress_file(file_name):
    zip_file_name = file_name + '.zip'
    compression = zipfile.ZIP_DEFLATED
    zf = zipfile.ZipFile(zip_file_name, mode="w")
    zf.write(file_name, file_name.split('/')[2], compress_type=compression)
    zf.close()
    #print('{zf} was created successfully'.format(zf=zip_file_name))
    return zip_file_name


def parse_predicates(file_name, tests_cases):
    predicates = []
    for tests_cases in tests_cases:
        path_predicate = ''
        first = True
        for predicate in tests_cases['predicate']:
            if first:
                first = False
            else:
                path_predicate += ' && '
            path_predicate += convert_to_c('({p})'.format(p=html_decode(predicate['name'])))
        #print(tests_cases['predicate'])
        #print(path_predicate)
        # We remove cases that their predicate refers to the flag because they refer to step cases
        if path_predicate and 'basecase_reached' not in path_predicate:
            predicates.append(path_predicate)
    with open(file_name + '.pc_res.json', mode='w') as results_file:
        results_file.write(json.dumps(predicates))
    print("PathCrawler generated those predicates:\n"+json.dumps(predicates)+"\n")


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
    func_name = sys.argv[2]
    concretize = sys.argv[3] == 'True'
    print('\nVerifying {func} in {file} with PathCrawler'.format(func=func_name,file=file_name))
    if concretize:
        concretize_operations(file_name)
    zip_file_name = compress_file(file_name)
    tests_cases = exec_path_crawler(zip_file_name, file_name, func_name)
    parse_predicates(file_name, tests_cases)


if __name__ == '__main__':
    main()
