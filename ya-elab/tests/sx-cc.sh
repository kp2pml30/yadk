#!/usr/bin/env bash
# The SX compiler (work/SX/cc): helper and emitter tests, the backend on the octet example, then the compiler
# program work/SX/cc/top/main.scm on each module of ya-elab/tests/sx/data/mods: its ELF and node layout equal the
# Python mirror's (emit4.py of branch byte-example) on the same blocks and data, and the octet example's ELF is the
# pinned one of the mirror's ex_elf.py
# Usage: sx-cc.sh YA-ELAB SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$(realpath "$2")/sx-cc
cd "$(dirname "$0")/../.."
mkdir -p "$s"
mods=ya-elab/tests/sx/data/mods

fail() {
	printf 'sx-cc: %s\n' "$@" >&2
	exit 1
}

"$lisp" -I work ya-elab/tests/sx/cc/base.scm
"$lisp" -I work ya-elab/tests/sx/cc/emit.scm
"$lisp" -I work ya-elab/tests/sx/cc/image.scm "$mods/ex.sxv"

# invocation of every module: Args = (1), budget 9, K = 5, as the octet example's
for f in "$mods"/*.sxv; do
	m=$(basename "$f" .sxv)
	"$lisp" -I work work/SX/cc/top/main.scm "$f" "$s/$m.elf" 9 5 1 || fail "$m: compiler exit $?"
	"$lisp" -I work ya-elab/tests/sx/cc/dump.scm "$f" "$s/$m.dump" "$s/$m.nodes" 9 5 1
	python3 -I ya-elab/tests/sx/cc/mirror.py "$s/$m.dump" "$s/$m.mirror.elf" "$s/$m.mirror.nodes"
	cmp -s "$s/$m.nodes" "$s/$m.mirror.nodes" || fail "$m: node layout differs from the mirror's"
	cmp -s "$s/$m.elf" "$s/$m.mirror.elf" || fail "$m: ELF differs from the mirror's"
done

want=9d2f7c9f4f0e62933f2e67e5560cb8a7c66b306cf85e14394275ab6e0646228a
got=$(sha256sum "$s/ex.elf" | cut -d' ' -f1)
[[ $got == "$want" ]] || fail "ELF of the octet example: sha256 $got, expected $want"

# refusals of the program: bad usage, input that is no Module, K past the theorem's bound
printf '(Module SNil 1 (SCons 256))\n' >"$s/bad.sxv"
printf '(Module SNil (B0 Z) SNil)\n' >"$s/b0z.sxv"
printf '(Module SNil 1 (SCons 256 SNil))\n' >"$s/big.sxv"
for c in "$s/bad.sxv $s/x.elf 9 5" "$s/b0z.sxv $s/x.elf 9 5" "$s/big.sxv $s/x.elf 9 5""$mods/ex.sxv $s/x.elf 9 20" "$mods/ex.sxv $s/x.elf 9" \
	"$mods/ex.sxv $s/x.elf 9 -1"; do
	code=0
	# shellcheck disable=SC2086
	"$lisp" -I work work/SX/cc/top/main.scm $c 2>"$s/refused.log" || code=$?
	[[ $code == 1 ]] || fail "accepted or crashed ($code): $c"
	grep -q '^sx-cc: ' "$s/refused.log" || fail "no message: $c"
done
echo "sx-cc: OK"
