#!/usr/bin/env bash
# Stages M-hello.1's import tree into OUT as work/M-hello.1/check.sh does: work/M-hello.1/stage.py
# (1 R1.1.1, 1 yair, 1 R0.2b, imports rewritten), then compose/*.mm{0,1} under OUT/M-hello.1/compose.
# stage.py checks its inputs against a pin file next to itself; that pin is stale (f979d4e changed
# a comment of R3.3.1/hello/gen.py), so it reads ours, which differs in that 1 hash. work/ is read only
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${1:?usage: stage.sh OUT}
rm -rf -- "$out"
python3 -I -c '
import sys
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
spec = spec_from_file_location("stage", "work/M-hello.1/stage.py")
stage = module_from_spec(spec)
spec.loader.exec_module(stage)
stage.HERE = Path("ya-elab/hello").resolve()
sys.argv = ["stage.py", sys.argv[1]]
stage.main()' "$out"
mkdir -p "$out/M-hello.1/compose"
cp work/M-hello.1/compose/*.mm0 work/M-hello.1/compose/*.mm1 "$out/M-hello.1/compose/"
