#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec "${RG_PYTHON:-python3}" -B verify.py "$@"
