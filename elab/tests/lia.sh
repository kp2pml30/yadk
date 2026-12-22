#!/usr/bin/env bash
# Usage: lia.sh YA-ELAB SCRATCH
# The tactic of logic/word/lia: its goals proved and checked by mm0-c, false goals and stale certificates refused
set -euo pipefail
export YA_LISP_JOBS=1
lisp=$(realpath "$1")
s=$(mktemp -d "$(realpath "$2")/lia.XXXXXX")
trap 'rm -rf -- "$s"' EXIT
cd "$(dirname "$0")/../.."
source elab/roots.sh

fail() {
	printf 'lia: %s\n' "$@" >&2
	exit 1
}

link_sources "$PWD" "$s"
cp elab/tests/lia/*.{scm,mm0} "$s/"
check() {
	timeout "${LIA_TIMEOUT:-300}" "$lisp" -I elab -I . "$s/$1.scm" check "${@:2}"
}

check lia --out "$s/lia.mmb" >"$s/prove.log" 2>&1 || fail "elaboration" "$(<"$s/prove.log")"
"$lisp" elab/mm0-join.scm "$s/lia.mm0" "$s/joined.mm0" >"$s/join.log" 2>&1 || fail "join" "$(<"$s/join.log")"
mm0-c "$s/lia.mmb" <"$s/joined.mm0" >"$s/verdict.log" 2>&1 || fail "mm0-c" "$(<"$s/verdict.log")"

# THEOREM refused with a tactic error that says WHY
refuse() {
	local theorem=$1 why=$2 code=0
	check bad --only "$theorem" >"$s/bad.log" 2>&1 || code=$?
	if [[ $code != 1 ]] || ! grep -qF "in $theorem at " "$s/bad.log" || ! grep -qF "$why" "$s/bad.log"; then
		fail "$theorem: expected a refusal with '$why' (exit $code)" "$(<"$s/bad.log")"
	fi
}
refuse la_b_irrefl 'no sum of the facts'
refuse la_b_off 'no sum of the facts'
refuse la_b_nat 'a pNat is missing'
refuse la_b_stale 'leaves a negative part'
refuse la_b_uncertified 'uncertified'
refuse la_b_eqIneq 'for an equality'
refuse la_b_wa 'a list of 2'
echo 'lia: goals accepted by mm0-c; false goals, missing naturals and wrong certificates refused'
