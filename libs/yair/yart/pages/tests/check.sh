#!/usr/bin/env bash
# Pages of YART as an ELF and as WASM in wasmtime, with little memory, so that a run ends only if pages go back
# Usage: check.sh [YA-ELAB]
# WASMTIME is else that of the flake's nixpkgs
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../../../.."
dir=$(mktemp -d)
trap 'rm -f -- "$dir"/{run.yair,run,run.wasm} && rmdir -- "$dir"' EXIT
wasmtime=${WASMTIME:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#wasmtime)/bin/wasmtime}
bad=0
# the exit status that CASE has to have with this command
expect() {
	local status=0 want=$1 case=$2
	shift 2
	{ printf %s "$case" | timeout 60 "$@" >/dev/null 2>&1; } 2>/dev/null || status=$?
	if [[ $status != "$want" ]]; then echo "case $case of $1: exit $status, not $want" >&2; bad=1; fi
}
"$lisp" -I elab -I . frontend/myair/main.scm libs/yair/yart/pages/tests/run.myair libs/yair/yart/pages/linux_amd64.myair >"$dir/run.yair"
"$lisp" -I elab -I . cmd/yc.scm "$dir/run.yair" "$dir/run"
chmod +x "$dir/run"
for case in 0 1 3; do expect 0 $case "$dir/run"; done
expect 0 2 bash -c "ulimit -v $((2 * 1024 * 1024)); exec $dir/run"
for case in 4 5; do expect 139 $case bash -c "$dir/run"; done
"$lisp" -I elab -I . frontend/myair/main.scm libs/yair/yart/pages/tests/run.myair libs/yair/{freelist/freelist,yart/pages/wasip1}.myair >"$dir/run.yair"
"$lisp" -I elab -I . libs/yair/yart/pages/tests/wasm.scm "$dir/run.yair" "$dir/run.wasm"
for case in 0 1 2; do expect 0 $case "$wasmtime" -W max-memory-size=$((1100 * 1024 * 1024)) "$dir/run.wasm"; done
[[ $bad == 0 ]] && echo "pages: 9 cases ok"
