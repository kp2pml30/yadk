#!/usr/bin/env bash
# SX export (bootstrap/sx/export): the refusals, the committed .mm0 of the test units and of
# backend/amd64-bootstrap as the export prints them, and the pilot's defs computing as A's Lisp; the proofs of the test
# units are the corpus tasks SX-export, SX-export-reuse and SX-pilot
# Usage: sx-export.sh YA-ELAB
set -euo pipefail
source "$(dirname "$0")/../limited.sh"
limit_script 8G "$@"
lisp=$(realpath "$1")
cd "$(dirname "$0")/../.."

"$lisp" -I . -I elab elab/tests/sx-export/unit.scm
"$lisp" -I . -I elab elab/tests/sx-export/mm0.scm
"$lisp" -I . -I elab elab/tests/sx-export/eval.scm
"$lisp" -I . -I elab elab/tests/sx-bridge/mm0.scm
# the backends that the proofs are about are those of their sources; a changed source is noticed
"$lisp" -I . -I elab backend/amd64-bootstrap/proof/export/mm0.scm
"$lisp" -I . -I elab backend/amd64-baseline/proof/export/mm0.scm
"$lisp" -I . -I elab backend/object/proof/export/mm0.scm
"$lisp" -I . -I elab backend/collector/proof/export/mm0.scm
"$lisp" -I . -I elab backend/wasm/proof/export/mm0.scm
"$lisp" -I . -I elab frontend/lisp/lower/export/mm0.scm
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
mkdir -p "$s/backend/amd64-bootstrap"
sed 's/(nat-lt x 4096)/(nat-lt x 4095)/' backend/amd64-bootstrap/image.scm >"$s/backend/amd64-bootstrap/image.scm"
! cmp -s backend/amd64-bootstrap/image.scm "$s/backend/amd64-bootstrap/image.scm" || { echo "sx-export: the control changes nothing" >&2; exit 1; }
if "$lisp" -I "$s" -I . -I elab backend/amd64-bootstrap/proof/export/mm0.scm >"$s/log" 2>&1 ||
	! grep -Fqx "backend/amd64-bootstrap/proof/export/image.mm0: differs from the export" "$s/log"; then
	echo "sx-export: a changed backend is not noticed" >&2
	cat "$s/log" >&2
	exit 1
fi
# the ELF that is proved to end does, with what the client gets from the module
"$lisp" -I . -I elab elab/tests/sx-export/link.scm "$s/link"
chmod +x "$s/link"
got=0
"$s/link" || got=$?
if [ "$got" != 3 ]; then echo "sx-export: the linked example exits with $got, not 3" >&2; exit 1; fi
# a name declared in 2 units of 1 import tree clashes once both are imported
dups=$(cat bootstrap/sx/enc/*.mm0 bootstrap/sx/rec/*.mm0 bootstrap/sx/export/*.mm0 bootstrap/sx/pilot/*.mm0 bootstrap/sx-compiler/rec/*.mm0 bootstrap/sx-compiler/export/*.mm0 bootstrap/sx-compiler/export/*/*.mm0 |
	grep -oE '^(def|theorem|term|axiom) [A-Za-z0-9_]+' | awk '{print $2}' | sort | uniq -d)
if [ -n "$dups" ]; then echo "sx-export: declared twice: $dups" >&2; exit 1; fi
# the compiler's export meets the old compiler (e2e, its parts and their import closure) in the top theorem; the
# closure stops at bootstrap/, which the proof of backend/amd64-bootstrap imports
names() {
	xargs cat | grep -oE '^((pub|local|abstract|pure|strict|provable|free) )*(def|theorem|term|axiom|sort) [A-Za-z0-9_.]+' |
		awk '{print $NF}' | sort -u
}
declare -A seen
todo=($(find model frontend backend e2e example/octet -name '*.mm0'))
old=()
while ((${#todo[@]})); do
	f=$(realpath -m "${todo[0]}")
	todo=("${todo[@]:1}")
	[[ -z ${seen[$f]:-} && -f $f && $f != "$PWD"/bootstrap/* ]] || continue
	seen[$f]=1
	old+=("$f")
	while read -r i; do todo+=("$(dirname "$f")/$i"); done < <(sed -n 's/^import "\(.*\)";.*/\1/p' "$f")
done
clash=$(comm -12 <(printf '%s\n' "${old[@]}" | names) <(ls bootstrap/sx-compiler/export/*.mm0 bootstrap/sx-compiler/export/*/*.mm0 | names))
if [ -n "$clash" ]; then echo "sx-export: sx-compiler/export names of the old compiler:" $clash >&2; exit 1; fi
echo "sx-export: OK"
