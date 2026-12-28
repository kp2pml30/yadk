#!/usr/bin/env bash
# Usage: collect.sh YA-ELAB SCRATCH
set -euo pipefail
export YA_LISP_JOBS=1
lisp=$(realpath "$1")
s=$(realpath "$2")/collect
cd "$(dirname "$0")/../.."
mkdir -p "$s/t"
ln -s "$PWD"/elab/{core,mm0,out} "$PWD/logic" "$s/"
cp elab/tests/collect/main.scm "$s/"
fixture=elab/tests/collect/collect.scm
sed '/# NEGATIVE/,$d' "$fixture" >"$s/t/collect.scm"
echo '))' >>"$s/t/collect.scm"
"$lisp" "$s/main.scm" check --cache "$s/cache" --out "$s/ok.mmb"
"$lisp" elab/mm0-join.scm "$PWD/logic/zf/set.mm0" "$s/set.mm0"
mm0-c "$s/ok.mmb" <"$s/set.mm0"
while read -r name; do
	sed -e '/# NEGATIVE/,$d' "$fixture" >"$s/t/collect.scm"
	grep -F "(theorem F $name " "$fixture" >>"$s/t/collect.scm"
	echo '))' >>"$s/t/collect.scm"
	code=0
	"$lisp" "$s/main.scm" check --cache "$s/cache" --errors sexp >"$s/$name.log" 2>&1 || code=$?
	if [[ $code != 1 ]] || ! grep -Fq 'collect:' "$s/$name.log" ||
		! grep -Fq "(decl $name)" "$s/$name.log" || ! grep -Fq "(kind tactic)" "$s/$name.log"; then
		cat "$s/$name.log" >&2
		exit 1
	fi
	if [[ $name == collectLimit ]]; then grep -Fq "conjunction search limit reached" "$s/$name.log"; fi
done < <(sed -n '/# NEGATIVE/,$s/.*(theorem F \([^ ]*\) .*/\1/p' "$fixture")
