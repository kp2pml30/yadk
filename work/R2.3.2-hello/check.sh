#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 RUST_MIN_STACK=67108864
unset PYTHONOPTIMIZE
python3 -B stage.py --verify
sha256sum --check fixtures.sha256
for file in hello.yair two-writes.yair; do cmp "fixtures/$file" "../M-hello.0/fixtures/$file"; done
python3 -B binding.py
python3 -B replay.py
