#!/usr/bin/env bash
# Regressions of the transpiled path on small trees: each transpiled by tools/mm1-transpile, proved by
# ya-elab and judged by mm0-rs (exit 0) and mm0-c (exit 0) against its .mm0
# - redef: a def takes a global bound before it as its value then, as mm0-rs compiles it (h, and a
#   def calling the one it replaces); one not bound yet is looked up when it runs (a letrec);
#   group.mm1, a bound reference into a letrec group that binds the name again, is refused
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/repro/check.sh "$@"
fi

[[ -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-lisp)/bin/ya-lisp
transpile=$(nix build --no-link --print-out-paths .#mm1-transpile)/bin/mm1-transpile
rs=$(readlink -e tools/bin/mm0-rs)
c=$(readlink -e tools/bin/mm0-c)
r=ya-elab/repro
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# tree OUT DIR ROOT MM0: ROOT.mm1 of DIR transpiled into OUT, with a proof file OUT/ROOT.scm proving
# DIR/MM0
tree() {
	local out=$1 dir=$2 root=$3 mm0=$4
	mkdir -p "$out"
	ln -sfn "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$out/"
	"$transpile" --root "$dir/$root.mm1" --own "$dir" --out "$out/t" --name t >"$out/$root.transpile" 2>&1 ||
		fail "$root: transpiler:" "$(<"$out/$root.transpile")"
	printf '(import (core file) (prefix (only (t %s) F) top:))\n(define P (proof-file "%s"))\n(import-unit P top:F)\n(define main (proof-main P))\n' \
		"$root" "$(realpath --relative-to="$out" "$dir/$mm0")" >"$out/$root.scm"
}

# prove OUT ROOT MM0 [ARG ...]: OUT/ROOT.scm proved into OUT/ROOT.mmu and judged against MM0
prove() {
	local out=$1 root=$2 mm0=$3
	shift 3
	"$lisp" "$out/$root.scm" check --out "$out/$root.mmu" "$@" >"$out/$root.out" 2>&1 || fail "$root: elaboration:" "$(tail -5 "$out/$root.out")"
	"$rs" compile -q "$out/$root.mmu" "$out/$root.mmb" >"$out/$root.rs.log" 2>&1 || fail "$root: mm0-rs:" "$(tail -5 "$out/$root.rs.log")"
	"$c" "$out/$root.mmb" <"$mm0" >"$out/$root.c.log" 2>&1 || fail "$root: mm0-c:" "$(tail -5 "$out/$root.c.log")"
}

tree "$s/redef" $r/redef a a.mm0
prove "$s/redef" a $r/redef/a.mm0
echo "redef: $(grep -o '[0-9]* theorems elaborated' "$s/redef/a.out"), accepted by mm0-rs and mm0-c"
code=0
"$transpile" --root $r/redef/group.mm1 --own $r/redef --out "$s/group" --name t >"$s/group.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'h refers to g as it is before a def of the same letrec group binds it again, not mapped' "$s/group.log" ||
	fail "redef: group.mm1: exit $code" "$(<"$s/group.log")"
echo "redef: group.mm1 refused: $(<"$s/group.log")"
echo OK
