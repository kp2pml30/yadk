#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 RUST_MIN_STACK=67108864
python3 literals/test_emit.py
python3 -u replay.py bytes
