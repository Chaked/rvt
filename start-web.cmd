@echo off
wsl.exe --exec bash -lc "cd /mnt/c/Users/User/source/repos/rvt/rvtweb && npm start"
exit /b %errorlevel%
