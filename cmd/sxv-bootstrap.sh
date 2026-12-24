#!/usr/bin/env bash
# The verified SX compiler from its sources, in DIR: compiler.sx, its text, and compiler.elf, what the compiler makes of that.
# The first ELF is OLD, an older compiler whose text of SX still reads this one, or what ya-lisp makes when it runs the source.
# OLD may be the compiler.elf of DIR; the files of an older run are replaced only at the end.
# With --certify also DIR/run, the theorems of compiler.elf (cmd/sxv.sh): hours and many GB, see cmd/README.md. With TEXT the same
# for a program, which compiler.elf compiles to DIR/program.elf: minutes for cat. UNIT is as in sxv.sh
# Usage: sxv-bootstrap.sh DIR [OLD] [--certify [TEXT [UNIT]]]
# YA_ELAB and MM0_C are the programs to run, else the flake's
set -euo pipefail
usage() { sed -n 's/^# Usage: /usage: /p' "${BASH_SOURCE[0]}" >&2; exit 2; }
(($#)) && [[ $1 != -* ]] || usage
dir=$(realpath -m -- "$1") old= certify=
shift
(($# == 0)) || [[ $1 == -* ]] || { old=$(realpath -e -- "$1"); shift; }
text=$dir/compiler.sx elf=$dir/compiler.elf unit=bootstrap/sx-compiler/top/self-says
if (($#)); then
	[[ $1 == --certify ]] && (($# <= 3)) || usage
	certify=1
	(($# == 1)) || { text=$(realpath -e -- "$2") elf=$dir/program.elf unit=${3-}; }
fi
cd "$(dirname "${BASH_SOURCE[0]}")/.."
YA_ELAB=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
export YA_ELAB
mkdir -p -- "$dir"
w=$(mktemp -d "$dir/bootstrap.XXXXXX")
trap 'rm -rf -- "$w"' EXIT

source=(bootstrap/sx-compiler/src/sx/verified.scm sx-top-verified sxv-main)
"$YA_ELAB" -I . elab/tests/sx-text/elf.scm "${source[@]}" "$w/step0" ${old:+text}
[[ -z $old ]] || cp -- "$old" "$w/step0.elf"
# step1.elf is by the old compiler, step2.elf by the new one, so step3.elf is the first that must not change
for i in 1 2 3; do
	chmod +x "$w/step$((i - 1)).elf"
	"$w/step$((i - 1)).elf" <"$w/step0.sx" >"$w/step$i.elf" || { echo "sxv-bootstrap: exit $? of step$((i - 1)).elf" >&2; exit 1; }
done
cmp -- "$w/step2.elf" "$w/step3.elf"
chmod +x "$w/step3.elf"
mv -f -- "$w/step0.sx" "$dir/compiler.sx"
mv -f -- "$w/step3.elf" "$dir/compiler.elf"
(cd "$dir" && sha256sum compiler.sx compiler.elf)
[[ -n $certify ]] || exit 0
# the theorems are about the octets that the prover computes, so these have to be those of compiler.elf
[[ $elf == "$dir/compiler.elf" ]] || "$dir/compiler.elf" <"$text" >"$elf" || { echo "sxv-bootstrap: exit $? of compiler.elf for $text" >&2; exit 1; }
bash cmd/sxv.sh "$text" "$dir/certified.elf" "$dir/run" ${unit:+--says "$unit"}
cmp -- "$elf" "$dir/certified.elf"
chmod +x "$elf"
echo "sxv-bootstrap: $elf is certified"
