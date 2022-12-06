# This should be executed hourly from rvt's main server.
# We use this command to do so:
# * */1 * * * python /home/chaked/verify_containers_ip.py > /dev/null 2>&1

import subprocess
import json
import os

rvt_container_name = 'rvt'
klee_container_name = 'kleervt'

stop_container = 'docker kill {cnt_name}'
remove_container = 'docker rm {cnt_name}'

run_rvt = 'docker run -d --cap-add=SYS_PTRACE --restart=always -p 3051:22 -p 3018:3017 --name rvt chaked/rvt:v7.3 /bin/bash /home/setup'
run_klee = "docker run --restart=always -ti --ulimit='stack=-1:-1' --name kleervt chaked/rvt_klee:v1 /bin/bash /home/klee/rvt_service/setup"

def main():
    result = subprocess.check_output(['docker', 'inspect', 'bridge'])
    bridge_net = json.loads(result.decode('utf-8'))[0]["Containers"]
    for id, cont_info in bridge_net.items():
        if cont_info["Name"] == rvt_container_name:
            rvt_ip = cont_info["IPv4Address"]
        if cont_info["Name"] == klee_container_name:
            klee_ip = cont_info["IPv4Address"]

    if (rvt_ip is None or klee_ip is None) or rvt_ip != '172.17.0.2/16' or klee_ip != '172.17.0.3/16':
        print('Restarting both containers')
        os.system(stop_container.format(cnt_name=rvt_container_name))
        os.system(remove_container.format(cnt_name=rvt_container_name))
        os.system(stop_container.format(cnt_name=klee_container_name))
        os.system(remove_container.format(cnt_name=klee_container_name))

        os.system(run_rvt)
        os.system(run_klee)

    print(rvt_ip)
    print(klee_ip)


if __name__ == '__main__':
    main()
