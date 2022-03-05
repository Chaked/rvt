import requests
import sys

URL = 'http://172.17.0.3:5000/bc_proof/'


def main():
    print('Verifying {f} with KLEE'.format(f=sys.argv[1]))
    with open(sys.argv[1], 'r') as program_file:
        file_content = program_file.read()

    body = {'file_content': file_content}

    res = requests.post(url=URL, data=body)
    print('KLEE verfied {fname} as {res}'.format(fname=sys.argv[1], res=res.text))
    with open(sys.argv[1] + '.res', 'w') as res_file:
        res_file.write(res.text)


if __name__ == '__main__':
    main()
