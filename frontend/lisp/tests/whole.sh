#!/usr/bin/env bash
# The compiler of the Lisp as a program of SX (../self/whole.scm), compiled by SXC, an ELF of the SX compiler: for both targets it
# gives the same octets as ya-lisp, and refuses a text without output. Not a part of ../check.sh
# Memory: 1.5 GB for SXC. The compilers never free anything, 13 GB for the text of self.sh, 0.5 GB for the texts here
# Usage: whole.sh SXC [YA-ELAB [DIR]], where DIR keeps TARGET.sx and TARGET.elf. `cmd/sxv-bootstrap.sh` makes SXC
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
sxc=$(realpath -e -- "$1") lisp=${2:-ya-elab}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
out=${3:-$dir}
fail() { echo "whole: $*" >&2; exit 1; }
echo '(define main (typed (#quote pure) (#quote 1)))' >"$dir/tiny"
{ cat frontend/lisp/self/nat.core "$dir/tiny"; } >"$dir/nat"
for target in amd64 wasm; do
	"$lisp" -I elab -I . frontend/lisp/self/whole-text.scm "$target" "$out/$target.sx"
	"$sxc" <"$out/$target.sx" >"$out/$target.elf" || fail "$target: exit $? of the SX compiler"
	chmod +x "$out/$target.elf"
	for name in tiny nat; do
		"$lisp" -I elab -I . frontend/lisp/self/compile.scm "$target" "$dir/$name" "$dir/want"
		"$out/$target.elf" <"$dir/$name" >"$dir/got" || fail "$target, $name: exit $?"
		cmp "$dir/want" "$dir/got" || fail "$target, $name: not what ya-lisp gives"
	done
	got=0
	"$out/$target.elf" <<<'(define main nothing)' >"$dir/got" || got=$?
	[[ $got == 1 && ! -s $dir/got ]] || fail "$target, a name that is not there: exit $got"
	echo "whole: the compiler for $target by the SX compiler: OK"
done
