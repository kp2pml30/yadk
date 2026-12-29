#!/usr/bin/env bash
# The collector in ELFs of the baseline compiler, as it is and with a collection at each new object: a program with objects of all sizes, also until
# there is no memory left, and programs of the Lisp
# Usage: check.sh [YA-ELAB [BASELINE]], where BASELINE is the compiler, else it is built
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
ulimit -c 0
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "heap: $*" >&2; exit 1; }
# the jobs of PIDS are done well
all_of() { local p; for p; do wait "$p" || fail "a build ends with $?"; done; }
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$1"; }

pids=()
for p in linux_amd64 wasip1; do expand "$dir/$p.yair" yart/heap/{$p,heap}.myair yart/pages/$p.myair & pids+=($!); done
for h in stress often; do expand "$dir/$h.yair" yart/heap/tests/$h.myair yart/heap/heap.myair yart/pages/linux_amd64.myair & pids+=($!); done
for p in run tight; do expand "$dir/$p.yair" yart/heap/tests/$p.myair & pids+=($!); done
baseline=${2:-$dir/baseline}
if [[ -z ${2:-} ]]; then
	{ expand "$dir/baseline.yair" backend/baseline/{parts,arena,start,alone,main,loop,amd64,objects,lisp}.myair \
		&& "$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$baseline" && chmod +x "$baseline"; } & pids+=($!)
fi
all_of "${pids[@]}"
for p in linux_amd64 wasip1; do cmp "$dir/$p.yair" yart/heap/$p.yair || fail "write yart/heap/$p.yair again, see README.md"; done

# the same ELF from records of the lower ranks
to() { { head -c 24 "$2"; printf '%b' "\\x0$1"; tail -c +26 "$2"; } | "$baseline" >"$3"; }
for h in linux_amd64 often stress; do
	"$lisp" -I elab -I . yart/heap/tests/records.scm "$dir/run.yair" "$dir/$h.yair" "$dir/$h.1"
	to 0 "$dir/$h.1" "$dir/$h"
	to 1 "$dir/$h.1" "$dir/$h.0"
	to 0 "$dir/$h.0" "$dir/again" && cmp "$dir/$h" "$dir/again" || fail "$h: another ELF from rank 0"
	chmod +x "$dir/$h"
	limited_to 1G 60 "$dir/$h" </dev/null || fail "$h: exit $?"
	got=0
	(ulimit -v 300000 && echo x | timeout 60 "$dir/$h") || got=$?
	((got == 3)) || fail "$h without memory: exit $got, not 3"
done

"$lisp" -I elab -I . yart/heap/tests/records.scm "$dir/tight.yair" "$dir/linux_amd64.yair" "$dir/tight.1"
to 0 "$dir/tight.1" "$dir/tight"
chmod +x "$dir/tight"
for ((k = 12; k <= 60; k += 2)); do (ulimit -v $((k * 1000)) && timeout 60 "$dir/tight") || fail "tight with $k MB: exit $?"; done

# NAME FILE HEAP
made() { YA_ELAB=$lisp BASELINE=$baseline HEAP=$3 backend/baseline/lisp.sh "$2" "$dir/$1" 2>/dev/null; }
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
echo "heap: 2 programs with objects and 6 of the Lisp: OK"
