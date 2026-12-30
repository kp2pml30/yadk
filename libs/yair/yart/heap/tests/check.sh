#!/usr/bin/env bash
# The collector in ELFs and WASM modules of the baseline compiler, as it is and with a collection at each new object: a program with objects of all sizes, also until
# there is no memory left, and programs of the Lisp
# Usage: check.sh [YA-ELAB [BASELINE]], where BASELINE is the compiler, else it is built. With a wasmtime as WASMTIME or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../../../elab/limited.sh"
limit_script 8G "$@"
lisp=${1:-ya-elab} wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../../../.."
ulimit -c 0
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "heap: $*" >&2; exit 1; }
# the jobs of PIDS are done well
all_of() { local p; for p; do wait "$p" || fail "a build ends with $?"; done; }
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$1"; }

pids=()
expand "$dir/linux_amd64.yair" libs/yair/yart/{heap/{linux_amd64,heap},pages/linux_amd64}.myair & pids+=($!)
expand "$dir/wasip1.yair" libs/yair/{yart/heap/{wasip1,heap},freelist/freelist,yart/pages/wasip1}.myair & pids+=($!)
for h in stress often; do expand "$dir/$h.yair" libs/yair/yart/heap/tests/$h.myair libs/yair/yart/heap/heap.myair libs/yair/yart/pages/linux_amd64.myair & pids+=($!); done
for p in run tight; do expand "$dir/$p.yair" libs/yair/yart/heap/tests/$p.myair & pids+=($!); done
for p in seal smallint; do expand "$dir/$p.yair" backend/baseline/tests/$p.myair & pids+=($!); done
expand "$dir/wasm-often.yair" libs/yair/yart/heap/tests/wasip1.myair libs/yair/yart/heap/heap.myair libs/yair/{freelist/freelist,yart/pages/wasip1}.myair & pids+=($!)
expand "$dir/wasm-stress.yair" libs/yair/yart/heap/tests/wasip1-stress.myair libs/yair/yart/heap/heap.myair libs/yair/{freelist/freelist,yart/pages/wasip1}.myair & pids+=($!)
"$lisp" -I elab -I . libs/yair/yart/heap/tests/kept.scm >"$dir/kept.myair" || fail "kept.scm"
expand "$dir/kept.yair" "$dir/kept.myair" & pids+=($!)
baseline=${2:-$dir/baseline}
if [[ -z ${2:-} ]]; then
	{ expand "$dir/baseline.yair" backend/baseline/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair \
		&& "$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$baseline" && chmod +x "$baseline"; } & pids+=($!)
fi
all_of "${pids[@]}"
for p in linux_amd64 wasip1; do cmp "$dir/$p.yair" libs/yair/yart/heap/$p.yair || fail "write libs/yair/yart/heap/$p.yair again, see README.md"; done

# the same ELF from records of the lower ranks
to() { { head -c 24 "$2"; printf '%b' "\\x0$1"; tail -c +26 "$2"; } | "$baseline" >"$3"; }
for h in linux_amd64 often stress; do
	"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/run.yair" "$dir/$h.yair" "$dir/$h.1"
	to 0 "$dir/$h.1" "$dir/$h"
	to 1 "$dir/$h.1" "$dir/$h.0"
	to 0 "$dir/$h.0" "$dir/again" && cmp "$dir/$h" "$dir/again" || fail "$h: another ELF from rank 0"
	chmod +x "$dir/$h"
	limited_to 1G 60 "$dir/$h" </dev/null || fail "$h: exit $?"
	got=0
	(ulimit -v 300000 && echo x | timeout 60 "$dir/$h") || got=$?
	((got == 3)) || fail "$h without memory: exit $got, not 3"
done

"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/tight.yair" "$dir/linux_amd64.yair" "$dir/tight.1"
to 0 "$dir/tight.1" "$dir/tight"
chmod +x "$dir/tight"
for ((k = 12; k <= 60; k += 2)); do (ulimit -v $((k * 1000)) && timeout 60 "$dir/tight") || fail "tight with $k MB: exit $?"; done

for h in stress wasm-stress; do "$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/kept.yair" "$dir/$h.yair" "$dir/kept-$h.1"; done
to 0 "$dir/kept-stress.1" "$dir/kept"
to 3 "$dir/kept-wasm-stress.1" "$dir/kept.wasm"
chmod +x "$dir/kept"
got=0
(ulimit -v 300000 && timeout 60 "$dir/kept") || got=$?
((got == 3)) || fail "kept: exit $got, not 3"
got=0
limited_to 1G 60 "$wasmtime" -W max-memory-size=100000000 "$dir/kept.wasm" || got=$?
((got == 3)) || fail "kept.wasm: exit $got, not 3"

# sealed objects and small integers, also without a collector
for p in seal smallint; do
	for h in none linux_amd64 stress wasm-none wasm-stress; do
		heap=$dir/$h.yair
		[[ $h != *none ]] || heap=none
		"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/$p.yair" "$heap" "$dir/$p-$h.1"
		if [[ $h == wasm-* ]]; then
			to 3 "$dir/$p-$h.1" "$dir/$p.wasm"
			limited_to 1G 60 "$wasmtime" "$dir/$p.wasm" </dev/null || fail "$p.wasm: exit $?"
			continue
		fi
		to 0 "$dir/$p-$h.1" "$dir/$p"
		for rank in 1 2; do
			to $rank "$dir/$p-$h.1" "$dir/$p.low"
			to 0 "$dir/$p.low" "$dir/again" && cmp "$dir/$p" "$dir/again" || fail "$p, $h: another ELF from records of rank $((rank - 1))"
		done
		chmod +x "$dir/$p"
		limited_to 1G 60 "$dir/$p" </dev/null || fail "$p, $h: exit $?"
		got=0
		(ulimit -v 300000 && echo x | timeout 60 "$dir/$p") || got=$?
		((got == 3)) || fail "$p, $h, without memory: exit $got, not 3"
	done
done

# in rank 0 it is too late for the marks of a module
to 1 "$dir/smallint-none.1" "$dir/smallint.low"
if (to 3 "$dir/smallint.low" "$dir/out") 2>/dev/null; then fail "small integers of rank 0 are taken for a module"; fi
mkdir "$dir/high"
"$lisp" -I . backend/baseline/tests/high-names.scm "$dir/high"
for f in "$dir"/high/*.1; do
	to 0 "$f" "$dir/high/elf"
	to 3 "$f" "$dir/high/wasm"
	chmod +x "$dir/high/elf"
	got=0
	timeout 60 "$dir/high/elf" || got=$?
	((got == 7)) || fail "$(basename "$f"): exit $got, not 7"
	got=0
	limited_to 1G 60 "$wasmtime" "$dir/high/wasm" || got=$?
	((got == 7)) || fail "$(basename "$f") as a module: exit $got, not 7"
done

# NAME FILE HEAP [--wasm]
made() { YA_ELAB=$lisp BASELINE=$baseline HEAP=$3 backend/baseline/lisp.sh ${4:-} "$2" "$dir/$1" 2>/dev/null; }
programs=frontend/lisp/tests/programs names=(eqv strings files symbols)
pids=()
for name in "${names[@]}"; do
	h=stress
	# these keep too much for a collection at each new object
	[[ $name == eqv ]] || h=often
	made "$name" "$programs/$name.scm" "$dir/$h.yair" & pids+=($!)
done
made garbage $programs/garbage.scm "$dir/linux_amd64.yair" & pids+=($!)
made arithmetic backend/baseline/tests/arithmetic.scm "$dir/stress.yair" & pids+=($!)
made plain backend/baseline/tests/arithmetic.scm none & pids+=($!)
for name in eqv strings symbols; do made "$name.wasm" "$programs/$name.scm" "$dir/wasm-often.yair" --wasm & pids+=($!); done
made garbage.wasm $programs/garbage.scm "$dir/wasip1.yair" --wasm & pids+=($!)
all_of "${pids[@]}"
mkdir "$dir/in"
: >"$dir/in/closed"
chmod 0 "$dir/in/closed"
for name in "${names[@]}"; do
	{ cd "$dir/in" && printf 'from stdin' | timeout 60 "$dir/$name" >"$dir/$name.got" 2>/dev/null; } &
done
wait || true
for name in "${names[@]}"; do cmp "$dir/$name.got" "$programs/$name.out" || fail "$name.scm: other output"; done
[[ $(timeout 60 "$dir/arithmetic") == "$(timeout 60 "$dir/plain")" ]] || fail "arithmetic.scm: other output than without a collector"
# about 18 GiB of objects
[[ $(limited_to 64M 120 "$dir/garbage") == "all is what it was" ]] || fail "garbage.scm: exit $? or other output"
for name in eqv strings symbols; do
	limited_to 1G 60 "$wasmtime" "$dir/$name.wasm" >"$dir/out" 2>/dev/null || fail "$name.wasm: exit $?"
	cmp "$dir/out" "$programs/$name.out" || fail "$name.wasm: other output"
done
[[ $(limited_to 256M 120 "$wasmtime" "$dir/garbage.wasm") == "all is what it was" ]] || fail "garbage.wasm: exit $? or other output"
echo "heap: 5 programs with objects, 6 of the Lisp and 5 modules: OK"
