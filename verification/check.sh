#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONUTF8=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 -B verification/check.py --sources
mkdir -p build-logs
cd lean
lean --version | tee ../build-logs/toolchain.txt
grep -F 'version 4.19.0,' ../build-logs/toolchain.txt | grep -F '6caaee842e94'
lake exe cache get 2>&1 | tee ../build-logs/cache.txt
python3 -B ../verification/check.py --installed
lake env python3 -B -u ../verification/rebuild.py 2>&1 | tee ../build-logs/compile.txt
python3 -B ../verification/check.py --sources
