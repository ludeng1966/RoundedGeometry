@echo off
setlocal
pushd "%~dp0" || exit /b 1
if defined RG_PYTHON (
  "%RG_PYTHON%" -B verify.py %*
) else (
  where.exe py >nul 2>nul
  if errorlevel 1 (
    python -B verify.py %*
  ) else (
    py -3 -B verify.py %*
  )
)
set "rc=%ERRORLEVEL%"
popd
if "%~1"=="" if not defined RG_NO_PAUSE pause
exit /b %rc%
