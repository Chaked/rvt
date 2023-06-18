# Setting up RVT's containers
# From the main server, where docker is installed, do the following:

# Run RVT's service
docker run -d --cap-add=SYS_PTRACE --restart=always -p 3051:22 -p 3018:3017 --name rvt chaked/rvt:v7.5 /bin/bash /home/setup

# Run KLEE's service
docker run --restart=always -ti --ulimit='stack=-1:-1' --name kleervt chaked/rvt_klee:v1 /bin/bash /home/klee/rvt_service/setup

It is important to execute those commands in that exact order as Docker allocates an internal IP address for each container
according to their order of execution and RVT relies on KLEE's IP address being 172.17.0.3 .

Note that the client sends the requests to https://rvt.dds.technion.ac.il/, then the internal proxy redirects it to localhost:3018 and then docker redirects it to localhost:3017 (one could simplify this, depending on your security policy).
