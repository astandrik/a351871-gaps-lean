#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe cache get Mathlib
