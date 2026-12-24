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

# counts RAN OLD OTHER UNKNOWN: the last lines
counts() {
	echo "$(($1 + $2 + $3 + $4)) tasks: $1 as they ran, $2 old, $4 unknown"
	(($3 == 0)) || echo "$3 ran with other tools"
}

says 'no keys' 1 'unknown: a' 'unknown: b' 'unknown: c' "$(counts 0 0 0 3)"
says 'keys of now' 0 "$(counts 3 0 0 0)"

# change FILE TASK...: a change of FILE makes just these tasks old
change() {
	local f=$1 x lines=()
	shift
	echo >>"$t/tree/$f"
	for x; do lines+=("old: $x: inputs"); done
	says "$f" $(($# > 0)) "${lines[@]}" "$(counts $((3 - $#)) $# 0 0)"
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

put lib/deep/two.scm '(import (lib unread))'
says 'a new import' 1 'old: a: inputs' 'old: b: inputs' "$(counts 1 2 0 0)"
change lib/unread.scm a b
put elab/corpus/tasks.txt 'a all none lib/a lib/a.mm0' 'b fast none lib/b lib/b.mm0' 'c all none lib/c lib/b.mm0'
says 'another .mm0 in tasks.txt' 1 'old: c: inputs' "$(counts 2 1 0 0)"
echo '<<<<<<<' >>"$t/tree/elab/corpus/a.key"
says 'a key in conflict' 1 'unknown: a' "$(counts 2 0 0 1)"
for x in proof-gate.sh roots; do
	echo >>"$t/tree/elab/$x"
	code=0
	keys stale --tools a >"$t/out" || code=$?
	[[ $code == 1 ]] && diff -u <(counts 0 0 1 0) "$t/out" >&2 || { echo "stale: --tools after another $x: exit $code, not 1, or other lines" >&2; exit 1; }
	says "another $x" 0 "$(counts 0 0 3 0)"
done
code=0
keys stale --tools >"$t/out" || code=$?
[[ $code == 0 ]] || { echo "stale: --tools with keys of now: exit $code" >&2; exit 1; }

# what the gate reads whether git tracks it or not
echo 2 >"$t/tree/elab/corpus/c.sha256"
says 'another pin' 1 'old: c: pins' "$(counts 2 1 0 0)"
git -C "$t/tree" rm -qf --cached elab/corpus/c.sha256
says 'a pin that is not tracked' 0 "$(counts 3 0 0 0)"
echo 3 >"$t/tree/elab/corpus/c.sha256"
says 'another such pin' 1 'old: c: pins' "$(counts 2 1 0 0)"
echo '{}' >"$t/tree/elab/corpus/c.controls"
says 'controls that are not tracked' 1 'old: c: inputs' "$(counts 2 1 0 0)"

# write_key of proof-gate.sh: no key when the inputs, the tools or the pins are not those of the run
source "$repo/elab/proof-gate.sh"
run=$t/run
mkdir "$run"
# after WHAT FILE [WHY]: a run that ends after a change of FILE writes no key, for WHY; or one, without WHY
after() {
	local c=$t/tree/elab/corpus code=0
	rm -f "$c/c.key"
	cp "$c/c.expect" "$run/expect" && cp "$c/c.sha256" "$run/pinned"
	keys key c >"$run/before"
	[[ -z $2 ]] || echo >>"$t/tree/$2"
	(cd "$t/tree" && write_key c "$run/before" "$run") 2>"$t/err" || code=$?
	if [[ -n ${3:-} ]]; then
		[[ $code != 0 && ! -e $c/c.key ]] && grep -qF "$3" "$t/err"
	else
		[[ $code == 0 ]] && keys key c | cmp - "$c/c.key"
	fi || { echo "stale: write_key after $1" >&2; exit 1; }
}
after 'no change' ''
after 'a change of another task' lib/deep/far.scm
after 'a change of a pin' elab/corpus/c.expect 'other pins'
after 'a change of a pin' elab/corpus/c.sha256 'other pins'
after 'a change of an input' lib/c.scm 'other inputs'
after 'a change of a tool' elab/proof-gate.sh 'other inputs'
put_keys

put elab/corpus/tasks.txt 'a all none lib/a lib/a.mm0' 'c all stage lib/c lib/c.mm0'
says 'a staged task' 1 'unknown: c' "$(counts 1 0 0 1)"
for x in '[]' null '{' $'\xff'; do
	for f in "$YA_ELAB_CACHE"/imports-*.json; do echo "$x" >"$f"; done
	says "the cache $x" 1 'unknown: c' "$(counts 1 0 0 1)"
done

# fails WHAT TEXT: `keys stale` exits 2, with TEXT on stderr
fails() {
	local code=0
	keys stale >"$t/out" 2>"$t/err" || code=$?
	[[ $code == 2 ]] && grep -qF "$2" "$t/err" || { echo "stale: $1: exit $code, not 2 with: $2" >&2; exit 1; }
}
put lib/deep/one.scm '(import'
fails 'a library that cannot be read' 'lib/deep/one.scm'
rm "$t/tree/lib/deep/one.scm"
fails 'a missing file' 'lib/deep/one.scm is tracked but missing'
mv "$t/tree/.git" "$t/git"
export GIT_CEILING_DIRECTORIES=$t
fails 'no repository' 'ls-files'
echo "stale: OK"
