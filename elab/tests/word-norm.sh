#!/usr/bin/env bash
# Usage: word-norm.sh YA-ELAB SCRATCH [--proofs | --page-proofs]
# The default gate runs only the structural cases and the small layout proof.
set -euo pipefail
export YA_LISP_JOBS=1
lisp=$(realpath "$1")
s=$(mktemp -d "$(realpath "$2")/word-norm.XXXXXX")
trap 'rm -rf -- "$s"' EXIT
cd "$(dirname "$0")/../.."
source elab/roots.sh
fixtures=elab/tests/word-norm
mode=${3-}
# in seconds; each of the proof modes takes about 11 min
limit=${WORD_NORM_TIMEOUT:-$([[ -z $mode ]] && echo 300 || echo 1800)}

fail() {
	printf 'word-norm: %s\n' "$@" >&2
	exit 1
}

# Resolve MM0 imports and Scheme libraries through the same checkout.
link_sources "$PWD" "$s"
cp "$fixtures"/*.{scm,mm0} "$s/"
check() {
	timeout "$limit" "$lisp" -I elab -I . "$s/$1.scm" check "${@:2}"
}
prove() {
	local fixture=$1
	check "$fixture" --out "$s/$fixture.mmb" >"$s/prove.log" 2>&1 || fail "$fixture: elaboration" "$(<"$s/prove.log")"
	"$lisp" elab/mm0-join.scm "$s/$fixture.mm0" "$s/joined.mm0" >"$s/join.log" 2>&1 ||
		fail "$fixture: join" "$(<"$s/join.log")"
	mm0-c "$s/$fixture.mmb" <"$s/joined.mm0" >"$s/verdict.log" 2>&1 || fail "$fixture: mm0-c" "$(<"$s/verdict.log")"
}
reject() {
	local theorem=$1 code=0
	check bad --only "$theorem" >"$s/bad.log" 2>&1 || code=$?
	if [[ $code != 1 ]] || ! grep -qF "error[unify] in $theorem at " "$s/bad.log"; then
		fail "$theorem: expected proof rejection (exit $code)" "$(<"$s/bad.log")"
	fi
}

case $mode in
'')
	"$lisp" -I elab "$s/structural.scm"
	prove layout
	echo 'word-norm: structural cases pass; symbolic layout proof accepted by mm0-c'
	;;
--proofs)
	prove wrap
	# A natural offset is not necessarily a word. Supply its naturality proof where
	# the generator expects a proof of the word bound; the kernel must reject it.
	sed 's/(wv #"G -> x_word V")/(wv #"G -> pNat V")/' "$s/wrap.scm" >"$s/bad.scm"
	sed -i 's/wv: \$ G -> x_word V \$/wv: $ G -> pNat V $/' "$s/wrap.mm0"
	reject wn_cancel_zero
	echo 'word-norm: wrapped addition and bounded zero, prefix and suffix cancellation accepted by mm0-c; unbounded cancellation rejected'
	;;
--page-proofs)
	[[ -f e2e/forward/path.scm && -f e2e/forward/path.mm0 &&
		-f backend/amd64/layout/sys.scm && -f backend/amd64/layout/sys.mm0 ]] ||
		fail '--page-proofs requires the libraries e2e/forward/path and backend/amd64/layout/sys'
	prove page
	# 4097 must round up to 8192; forcing the same generator to prove a result of
	# 4096 instead must fail even though 4096 is page aligned.
	sed 's/x_pageUp (Tb1 u800) = u2000/x_pageUp (Tb1 u800) = u1000/' "$s/page.scm" >"$s/bad.scm"
	sed -i 's/x_pageUp (Tb1 u800) = u2000/x_pageUp (Tb1 u800) = u1000/' "$s/page.mm0"
	reject wn_page_4097
	echo 'word-norm: page facts, argument normalization and rounding accepted by mm0-c; rounding down rejected'
	;;
*) fail "unknown mode: $mode" ;;
esac
