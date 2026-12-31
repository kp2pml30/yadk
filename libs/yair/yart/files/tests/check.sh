#!/usr/bin/env bash
# Handles of YART as an ELF and as WASM in wasmtime, without a collector and with one that collects for each 256 KiB: run.myair in an empty directory
# Usage: check.sh [YA-ELAB [BASELINE]], where BASELINE is the compiler, else it is built. With a wasmtime as WASMTIME or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../../../elab/limited.sh"
limit_script 5G "$@"
lisp=${1:-ya-elab} wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../../../.."
ulimit -c 0
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "files: $*" >&2; exit 1; }
all_of() { local p; for p; do wait "$p" || fail "a build ends with $?"; done; }
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$1"; }
yart=libs/yair/yart heap=libs/yair/yart/heap_v01
pids=()
for p in linux_amd64 wasip1; do
	expand "$dir/$p.yair" $yart/files/tests/main.myair $yart/copy/copy.myair $yart/files/{layout,$p,files,tests/run}.myair & pids+=($!)
done
expand "$dir/linux_amd64-often.yair" $heap/tests/often.myair $heap/{classes,heap}.myair $yart/pages/linux_amd64.myair & pids+=($!)
expand "$dir/wasip1-often.yair" $heap/tests/wasip1-often.myair $heap/{classes,heap}.myair libs/yair/{freelist/freelist,yart/pages/wasip1}.myair & pids+=($!)
baseline=${2:-$dir/baseline}
if [[ -z ${2:-} ]]; then
	{ expand "$dir/baseline.yair" libs/yair/yart/heap_v01/classes.myair backend/baseline/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair \
		&& "$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$baseline" && chmod +x "$baseline"; } & pids+=($!)
fi
all_of "${pids[@]}"
# PLATFORM HEAP
made() {
	local h=$2 to=0 name=$dir/$1-$2 host=()
	[[ $h == none ]] || h=$dir/$1-$2.yair
	[[ $1 != wasip1 ]] || { to=3; host=(wasip1); }
	"$lisp" -I elab -I . backend/baseline/tests/encode.scm "$dir/$1.yair" "$h" "$name.1" "${host[@]}"
	{ head -c 24 "$name.1"; printf '%b' "\\x0$to"; tail -c +26 "$name.1"; } | "$baseline" >"$name"
	chmod +x "$name"
}
pids=()
for p in linux_amd64 wasip1; do for h in none often; do made $p $h & pids+=($!); done; done
all_of "${pids[@]}"
for p in linux_amd64 wasip1; do
	for h in none often; do
		mkdir "$dir/in"
		run=("$dir/$p-$h")
		[[ $p != wasip1 ]] || run=("$wasmtime" --dir=. "${run[@]}")
		got=0
		(cd "$dir/in" && printf in | limited_to 2G 60 "${run[@]}" 2>&1 | cat >"$dir/out"; exit "${PIPESTATUS[1]}") || got=$?
		((got == 0)) || fail "$p, $h: exit $got, $(head -c 300 "$dir/out")"
		[[ $(<"$dir/out") == in ]] || fail "$p, $h: stdout has $(head -c 300 "$dir/out")"
		# without any stream; wasmtime takes itself some of their numbers then, so there only stdin is empty
		got=0
		if [[ $p == wasip1 ]]; then (cd "$dir/in" && limited_to 2G 60 "${run[@]}" </dev/null) || got=$?
		else (cd "$dir/in" && limited_to 2G 60 "${run[@]}" <&- >&- 2>&-) || got=$?; fi
		((got == 0)) || fail "$p, $h, without streams: exit $got"
		rmdir "$dir/in" || fail "$p, $h: something is left"
	done
done
echo "files: 2 ELFs and 2 modules: OK"
