# Copilot Instructions

## Project Guidelines
- For the rvt repository, the user wants to build, run, and debug from Visual Studio using WSL Ubuntu rather than an SSH remote machine or a native Windows toolchain.
- The user works with a CMake project in Visual Studio 2026. Debug > Debug and Launch Settings does not open an editor in their current setup, so the existing .vs/launch.vs.json can be opened directly for configuration.
- The build and executables are in C:\Users\User\source\repos\rvt\WSL-GCC-Debug. Preserve this location when diagnosing or configuring Visual Studio/WSL builds.
- After every successful compilation, copy the rvt executable to the repository's production folder.