# Setting up RVT's containers
# From the main server, where docker is installed, do the following:

# Setup RVT
docker run -d --cap-add=SYS_PTRACE --restart=always -p 3051:22 -p 3018:3017 chaked/rvt:v7.1 /bin/bash /home/setup

# Run Klee service
docker run --restart=always -ti --ulimit='stack=-1:-1' chaked/rvt_klee:v1 /bin/bash /home/klee/rvt_service/setup

It is important to execute those commands in that exact order as Docker allocates an internal IP address for each container
according to their order of execution and RVT relies on KLEE's IP address being 172.17.0.3 .
