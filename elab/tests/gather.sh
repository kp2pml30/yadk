#!/usr/bin/env bash
# Usage: gather.sh YA-ELAB SCRATCH
set -euo pipefail
export YA_LISP_JOBS=1
lisp=$(realpath "$1")
s=$(realpath "$2")/gather
cd "$(dirname "$0")/../.."
mkdir -p "$s/t"
ln -s "$PWD"/elab/{core,mm0,out} "$PWD/logic" "$s/"
cp elab/tests/gather/main.scm "$s/"
fixture=elab/tests/gather/gather.scm
"$lisp" elab/mm0-join.scm "$PWD/logic/zf/set.mm0" "$s/set.mm0"
# 129 leaves cost 257 visits; the larger goal exceeds the input bound.
chain() {
	local term=a i
	for ((i=1; i<$1; i++)); do term="a /\\ $term"; done
	printf '%s' "$term"
}
wide=$(chain 129)
# wa associates left: b at the far left costs 39 projections per target leaf.
deep="$(chain 40 | sed 's/^a/b/')"
long=$(chain 520)
target=$(chain 124 | tr a b)
for store in c ref; do
	sed '/# NEGATIVE/,$d' "$fixture" >"$s/t/gather.scm"
	echo '))' >>"$s/t/gather.scm"
	"$lisp" "$s/main.scm" check --store "$store" --cache "$s/$store" --out "$s/ok.mmb"
	mm0-c "$s/ok.mmb" <"$s/set.mm0"
	# Keep the very same closing line, removing only the two named steps.
	sed -e '/(got[CD] /d' -e '$d' "$fixture" >"$s/t/gather.scm"
	cat >>"$s/t/gather.scm" <<END
		(theorem F gatherG ((a b wff)) #"$wide -> b" (proof (by gather)))
		(theorem F gatherTarget ((a wff)) #"a -> $wide" (proof (by gather)))
		(theorem F gatherInput ((a wff)) #"a -> $(chain 2050)" (proof (by gather)))
		(theorem F gatherProof ((a b wff)) #"$deep -> $target" (proof (by gather)))
		(theorem F gatherLong ((a b c wff)) #"a -> (b -> $long) /\ c" (proof (by gather)))
))
END
	code=0
	"$lisp" "$s/main.scm" check --store "$store" --cache "$s/$store" --errors sexp >"$s/log" 2>&1 || code=$?
	[[ $code == 1 ]]
	sed -n 's/^(error (kind \([^)]*\)).*(decl \([^)]*\)) (path (\([^)]*\))).*(message "\(.*\)") (\(tactic\|expected\) .*/\2 \1 [\3] \4/p' "$s/log" >"$s/errors"
	[[ $(grep -c '^(error ' "$s/log") == $(wc -l <"$s/errors") ]]
	diff -u elab/tests/gather/errors.expect "$s/errors"
done
