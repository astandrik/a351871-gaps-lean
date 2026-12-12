#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -I -B audit.py --integrity
python3 -I -B compare.py
python3 -I -B joint.py
lake build
lake --no-build build
lake env python3 -I -B audit.py
echo "PASS: A351871 gap classification verified."
