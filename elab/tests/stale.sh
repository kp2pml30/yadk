#!/usr/bin/env bash
# elab/corpus/keys.py on a small tree: which tasks are unknown, old or only checked by other tools after each kind of change
# Usage: stale.sh YA-ELAB SCRATCH
set -euo pipefail
lisp=$1 scratch=$2
cd "$(dirname "$0")/../.."
repo=$PWD
t=$scratch/stale
mkdir "$t"
export YA_ELAB_CACHE=$t/cache

# put FILE LINE...: FILE of the tree, tracked
put() {
	mkdir -p "$(dirname "$t/tree/$1")"
	printf '%s\n' "${@:2}" >"$t/tree/$1"
	git -C "$t/tree" add "$1"
}

keys() { (cd "$t/tree" && python3 -IB "$repo/elab/corpus/keys.py" "$lisp" "$@"); }

# says WHAT STATUS LINE...: `keys stale` exits STATUS with just these lines, then all keys are written again
says() {
	local code=0
	keys stale >"$t/out" || code=$?
	[[ $code == "$2" ]] && diff -u <(printf '%s\n' "${@:3}") "$t/out" >&2 || { echo "stale: $1: exit $code, not $2, or other lines" >&2; exit 1; }
	put_keys
}

put_keys() {
	local x
	for x in a b c; do ! keys key "$x" >"$t/key" 2>/dev/null || cp "$t/key" "$t/tree/elab/corpus/$x.key"; done
}

mkdir -p "$t/tree"
git init -q "$t/tree"
put elab/roots lib
put elab/proof-gate.sh gate
put elab/corpus/tasks.txt '# TASK' 'a fast none lib/a lib/a.mm0' 'b fast none lib/b lib/b.mm0' 'c all none lib/c lib/c.mm0'
put lib/a.scm '# (import (lib unread))' '(define-library (lib a) (import (owl toplevel) (prefix (only (lib deep one) F) x:)))'
put lib/deep/one.scm '(import (lib deep two))'
put lib/deep/two.scm '(define x 1)'
put lib/unread.scm '(define x 1)'
put lib/b.scm '(import (lib deep two))'
put lib/c.scm '(define x 1)'
put lib/a.mm0 'import "deep/one.mm0";' '-- import "unread.mm0";' 'sort s;'
put lib/deep/one.mm0 'import "../base.mm0";'
put lib/base.mm0 'sort t;'
put lib/unread.mm0 'sort u;'
put lib/b.mm0 'sort s;'
put lib/c.mm0 'sort s;'
put lib/part.scm '(import (lib deep far))'
put lib/deep/far.scm '(define x 1)'
put lib/part.mm0 'sort s;'
put lib/audit/audit.py 'import helper'
put lib/audit/helper.py 'x = 1'
put lib/old/old.mm0 'import "older.mm0";'
put lib/old/older.mm0 'sort s;'
put elab/corpus/b.controls '{"source": [["n", [["lib/edited.mm0", "s", "t"]], "lib/part", "-", "why"]],' \
	'"audit": {"script": "lib/audit/audit.py", "accept": "", "leaks": []}, "keeps": ["lib/old/old.mm0", []]}'
put lib/edited.mm0 'sort s;'
for x in a b c; do put "elab/corpus/$x.expect" 1 && put "elab/corpus/$x.sha256" 1; done

says 'no keys' 1 'unknown: a' 'unknown: b' 'unknown: c' '3 tasks: 0 as they ran, 0 old, 3 unknown'
says 'keys of now' 0 '3 tasks: 3 as they ran, 0 old, 0 unknown'

# change FILE TASK...: a change of FILE makes just these tasks old
change() {
	local f=$1 x lines=()
	shift
	echo >>"$t/tree/$f"
	for x; do lines+=("old: $x: inputs"); done
	says "$f" $(($# > 0)) "${lines[@]}" "3 tasks: $((3 - $#)) as they ran, $# old, 0 unknown"
}
change lib/deep/two.scm a b
change lib/deep/one.scm a
change lib/base.mm0 a
change lib/unread.scm
change lib/unread.mm0
change lib/edited.mm0 b
change lib/deep/far.scm b
change lib/part.mm0 b
change lib/audit/helper.py b
change lib/old/older.mm0 b
change elab/corpus/b.controls b
change elab/roots

put lib/deep/two.scm '(import (lib unread))'
says 'a new import' 1 'old: a: inputs' 'old: b: inputs' '3 tasks: 1 as they ran, 2 old, 0 unknown'
change lib/unread.scm a b
echo 2 >"$t/tree/elab/corpus/c.sha256"
says 'another pin' 1 'old: c: pins' '3 tasks: 2 as they ran, 1 old, 0 unknown'
put elab/corpus/tasks.txt 'a all none lib/a lib/a.mm0' 'b fast none lib/b lib/b.mm0' 'c all none lib/c lib/b.mm0'
says 'another .mm0 in tasks.txt' 1 'old: c: inputs' '3 tasks: 2 as they ran, 1 old, 0 unknown'
echo >>"$t/tree/elab/proof-gate.sh"
says 'another gate' 0 '3 tasks: 3 as they ran, 0 old, 0 unknown; 3 of those with other tools'
echo '<<<<<<<' >"$t/tree/elab/corpus/a.key"
says 'a key in conflict' 1 'unknown: a' '3 tasks: 2 as they ran, 0 old, 1 unknown'
put elab/corpus/tasks.txt 'a all none lib/a lib/a.mm0' 'c all stage lib/c lib/c.mm0'
says 'a staged task' 1 'unknown: c' '2 tasks: 1 as they ran, 0 old, 1 unknown'
put elab/corpus/tasks.txt 'c all none lib/c lib/c.mm0'
rm "$t/tree/lib/c.scm"
code=0
keys stale c >"$t/out" 2>"$t/err" || code=$?
[[ $code == 2 && ! -s $t/out ]] && grep -qF 'lib/c.scm is tracked but missing' "$t/err" || { echo "stale: a missing file is not reported" >&2; exit 1; }
echo "stale: OK"
