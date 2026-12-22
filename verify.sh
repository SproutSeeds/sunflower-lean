#!/usr/bin/env bash
# Local verification, using the versions in lean-toolchain and lake-manifest.json.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
lean --version
lake build Bounds Solution
# Challenge is deliberately separate. Only its three statement templates use sorry.
lake build Challenge
python3 -B verify.py
