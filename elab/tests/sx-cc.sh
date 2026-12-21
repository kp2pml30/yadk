#!/usr/bin/env bash
# The SX compiler (bootstrap/sx-compiler/src): helper and emitter tests, the backend on the octet example, then the compiler
# program bootstrap/sx-compiler/src/top/main.scm on each module of elab/tests/sx/data/mods: its ELF and node layout equal the
# Python mirror's (emit4.py of branch byte-example) on the same blocks and data, and the octet example's ELF is the
# pinned one of the mirror's ex_elf.py; then the 2 backends against each other on the examples of cmd/yair
# Usage: sx-cc.sh YA-ELAB SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$(realpath "$2")/sx-cc
cd "$(dirname "$0")/../.."
mkdir -p "$s"
mods=elab/tests/sx/data/mods

fail() {
	printf 'sx-cc: %s\n' "$@" >&2
	exit 1
}

"$lisp" -I . elab/tests/sx/cc/base.scm
"$lisp" -I . elab/tests/sx/cc/emit.scm
"$lisp" -I . elab/tests/sx/cc/image.scm "$mods/ex.sxv"

# invocations: budget, K, the arguments of function 0; the octet example's is `ws_xArgs fgxm_nine (Tb1 u2)`
declare -A inv=([ex]="9 5 1" [flow]="9 5 4294967295" [two]="18446744073709551615 3 7 18446744073709551615"
	[none]="0 0" [unfit]="9 5" [empty]="1 1" [huge]="9 5" [ops]="100 4 18446744073709551615")
for f in "$mods"/*.sxv; do
	m=$(basename "$f" .sxv)
	[[ -n ${inv[$m]:-} ]] || fail "$m: no invocation"
	# shellcheck disable=SC2086
	"$lisp" -I . bootstrap/sx-compiler/src/top/main.scm "$f" "$s/$m.elf" ${inv[$m]} || fail "$m: compiler exit $?"
	# shellcheck disable=SC2086
	"$lisp" -I . elab/tests/sx/cc/dump.scm "$f" "$s/$m.dump" "$s/$m.nodes" ${inv[$m]}
	python3 -I elab/tests/sx/cc/mirror.py "$s/$m.dump" "$s/$m.mirror.elf" "$s/$m.mirror.nodes"
	cmp -s "$s/$m.nodes" "$s/$m.mirror.nodes" || fail "$m: node layout differs from the mirror's"
	cmp -s "$s/$m.elf" "$s/$m.mirror.elf" || fail "$m: ELF differs from the mirror's"
done

want=8eb90be2a8908010fec407f906db89a8fed7b3e988a344806778fd88b53a8d13
got=$(sha256sum "$s/ex.elf" | cut -d' ' -f1)
[[ $got == "$want" ]] || fail "ELF of the octet example: sha256 $got, expected $want"

# refusals of the program: bad usage, input that is no Module or has a data entry past 255, hypotheses of the
# main theorem (K below 20, B a 64-bit word, the arguments typed by function 0's parameters)
printf '(Module SNil 1 (SCons 256))\n' >"$s/bad.sxv"
printf '(Module SNil (B0 Z) SNil)\n' >"$s/b0z.sxv"
printf '(Module SNil 1 (SCons 256 SNil))\n' >"$s/big.sxv"
for c in "$s/bad.sxv $s/x.elf 0 0" "$s/b0z.sxv $s/x.elf 0 0" "$s/big.sxv $s/x.elf 0 0" "$s/none.sxv $s/x.elf 0 0" \
	"$mods/ex.sxv $s/x.elf 9 20 1" "$mods/ex.sxv $s/x.elf 18446744073709551616 5 1" "$mods/ex.sxv $s/x.elf 9 5 4294967296" \
	"$mods/ex.sxv $s/x.elf 9 5" "$mods/ex.sxv $s/x.elf 9 5 1 1" "$mods/none.sxv $s/x.elf 9 5 1" "$mods/ex.sxv $s/x.elf 9" \
	"$mods/ex.sxv $s/x.elf 9 -1 1" "$mods/ex.sxv $s/x.elf 9 5 x"; do
	code=0
	# shellcheck disable=SC2086
	"$lisp" -I . bootstrap/sx-compiler/src/top/main.scm $c 2>"$s/refused.log" || code=$?
	[[ $code == 1 ]] || fail "accepted or crashed ($code): $c"
	grep -q '^sx-cc: ' "$s/refused.log" || fail "no message: $c"
done

# the backend with every block's start computed once against the one that sums the blocks before every address
terms=()
for f in cmd/yair/*.yair; do
	m=$(basename "$f" .yair)
	"$lisp" -I . cmd/yair.scm "$f" "$s/$m.term" || fail "$m: refused"
	terms+=("$s/$m.term")
done
"$lisp" -I . elab/tests/sx/cc/fast.scm "${terms[@]}" || fail "the 2 backends differ"
echo "sx-cc: OK"
