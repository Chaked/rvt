# setting up RVT containers
# From the main server, where docker is installed, do the following:

# Setup RVT
docker run -d --cap-add=SYS_PTRACE --restart=always -p 3051:22 -p 3018:3017 chaked/rvt:v6.1 /bin/bash /home/setup

# Run Klee service
docker run --restart=always -ti --ulimit='stack=-1:-1' chaked/rvt_klee:v0 /bin/bash /home/klee/rvt_service/setup
