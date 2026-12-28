#!/usr/bin/env bash
# YAIR with objects lowered to its bottom subset (backend/object/lower.scm) and compiled by backend/amd64-baseline: the ELFs
# against an interpreter of the source, the limits of ref_new, and what the lowering refuses
# Usage: object.sh YA-ELAB SCRATCH
set -euo pipefail
source "$(dirname "$0")/../limited.sh"
limit_script 8G "$@"
lisp=$(realpath "$1")
s=$(realpath "$2")/object
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
fail() { echo "object: $*" >&2; exit 1; }

"$lisp" -I . -I elab/tests elab/tests/object/progs.scm "$s" >"$s/cases"
n=0 refused=0
while read -r name want; do
	case $want in
		refused) ((++refused)); continue ;;
		undefined | runs | no-elf) fail "$name: $want" ;;
	esac
	chmod +x "$s/$name.elf"
	got=0
	timeout 10 "$s/$name.elf" >"$s/$name.out" || got=$?
	[[ $got == "$want" ]] || fail "$name: exit $got, not $want"
	[[ ! -e $s/$name.want ]] || cmp "$s/$name.out" "$s/$name.want" || fail "$name: wrong output"
	((++n))
done <"$s/cases"
[[ $refused == 25 ]] || fail "$refused programs refused, not 25"
((n >= 90)) || fail "only $n cases"

# no room for the arena: ref_new takes its second target, but for an object of nothing
no_arena() { bash -c 'ulimit -v 1000000; exec "$1"' _ "$s/$1.elf"; }
got=0; no_arena known-1-0 || got=$?
[[ $got == 99 ]] || fail "without an arena: exit $got, not 99"
for name in known-0-0 unknown-0-0; do
	got=0; no_arena "$name" || got=$?
	[[ $got == 1 ]] || fail "$name without an arena: exit $got, not 1"
done

# the system calls that linux_amd64_ask makes, by both backends
"$lisp" -I . elab/tests/object/text.scm elab/tests/object/asks.yair "$s" asks
for b in bootstrap baseline; do
	chmod +x "$s/asks-$b.elf"
	d=$(mktemp -d -p "$s")
	got=0
	(cd "$d" && exec timeout 10 "$s/asks-$b.elf") || got=$?
	[[ $got == 0 ]] || fail "asks by the $b backend: exit $got, not 0"
	rmdir "$d"
done
echo "object: OK, $n programs, $refused refused"
