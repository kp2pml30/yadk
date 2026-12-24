#!/usr/bin/env bash
# The verified SX compiler from its sources, in DIR: compiler.sx, its text, and compiler.elf, what the compiler makes of that.
# The first ELF is OLD, an older compiler whose text of SX still reads this one, or what ya-lisp makes when it runs the source.
# With --certify also DIR/run, the theorems of compiler.elf (cmd/sxv.sh): hours and many GB, see cmd/README.md
# Usage: sxv-bootstrap.sh [--certify] DIR [OLD]
# YA_ELAB is the ya-elab to run, else the flake's
set -euo pipefail
usage() { sed -n 's/^# Usage: /usage: /p' "${BASH_SOURCE[0]}" >&2; exit 2; }
certify=
[[ ${1-} != --certify ]] || { certify=1; shift; }
(($# == 1 || $# == 2)) && [[ $1 != -* ]] || usage
dir=$(realpath -m -- "$1") old=
(($# == 1)) || old=$(realpath -e -- "$2")
cd "$(dirname "${BASH_SOURCE[0]}")/.."
YA_ELAB=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
export YA_ELAB
mkdir -p -- "$dir"
rm -f -- "$dir"/compiler.{sx,elf} "$dir"/step{0,1,2}.elf

source=(bootstrap/sx-compiler/src/sx/verified.scm sx-top-verified sxv-main)
"$YA_ELAB" -I . elab/tests/sx-text/elf.scm "${source[@]}" "$dir/step0" ${old:+text}
mv -- "$dir/step0.sx" "$dir/compiler.sx"
[[ -z $old ]] || cp -- "$old" "$dir/step0.elf"
for i in 1 2; do
	chmod +x "$dir/step$((i - 1)).elf"
	"$dir/step$((i - 1)).elf" <"$dir/compiler.sx" >"$dir/step$i.elf" || { echo "sxv-bootstrap: exit $? of step$((i - 1)).elf" >&2; exit 1; }
done
# step1.elf is by the old compiler, step2.elf by the new one, so a third ELF is the first that must not change
chmod +x "$dir/step2.elf"
"$dir/step2.elf" <"$dir/compiler.sx" >"$dir/compiler.elf"
cmp -- "$dir/step2.elf" "$dir/compiler.elf"
chmod +x "$dir/compiler.elf"
rm -- "$dir"/step{0,1,2}.elf
(cd "$dir" && sha256sum compiler.sx compiler.elf)
[[ -z $certify ]] || bash cmd/sxv.sh "$dir/compiler.sx" "$dir/certified.elf" "$dir/run" --says bootstrap/sx-compiler/top/self-says
[[ -z $certify ]] || cmp -- "$dir/compiler.elf" "$dir/certified.elf"
