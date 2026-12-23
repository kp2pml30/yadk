#!/usr/bin/env bash
# The compiler from the text of YAIR (bootstrap/yair-compiler/main.scm): its reader and its check on small texts, against a printer
# of random programs, and its ELF, which the SX compiler makes, on example/yair
# Usage: yair-text.sh YA-ELAB SCRATCH, behind sx-text.sh, which leaves the ELF of the SX compiler in SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
sxc=$(realpath "$2")/sx-text/self.elf
s=$(realpath "$2")/yair-text
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
fail() { echo "yair-text: $*" >&2; exit 1; }

# the compiler that the proofs are about is the one of its source
"$lisp" -I . -I elab bootstrap/yair-compiler/mm0.scm
"$lisp" -I . elab/tests/yair-text/cases.scm
"$lisp" -I . elab/tests/yair-text/random.scm 40 1

"$lisp" -I . elab/tests/sx-text/elf.scm bootstrap/yair-compiler/main.scm sx-yair-compiler yc-main "$s/yc" text
"$sxc" <"$s/yc.sx" >"$s/yc.elf"
chmod +x "$s/yc.elf"
for p in hello cat sum; do
	"$s/yc.elf" <"example/yair/$p.yair" >"$s/$p"
	"$lisp" -I . cmd/yc.scm "example/yair/$p.yair" "$s/$p.lisp"
	cmp "$s/$p" "$s/$p.lisp"
	chmod +x "$s/$p"
done
[[ $("$s/hello") == Hello ]] || fail "hello"
head -c 200000 "$s/yc.elf" >"$s/big"
"$s/cat" <"$s/big" | cmp - "$s/big"
cat "$s/big" | "$s/cat" | cmp - "$s/big"
"$s/cat" </dev/null | cmp - /dev/null
# ends N COMMAND: the exit status is N
ends() { local n=$1 got=0; shift; "$@" >"$s/out" 2>"$s/err" || got=$?; ((got == n)) || fail "exit $got, not $n: $*"; }
ends 1 "$s/cat" <&-
ends 2 "$s/sum" < <(printf '\001\002\377')
ends 0 "$s/sum" </dev/null

"$lisp" -I . cmd/yair-erase.scm elab/tests/yair-text/checked.yair "$s/raw"
"$s/yc.elf" <"$s/raw" | cmp - "$s/sum"

# a refusal: status 1, no output, and in ya-lisp the item in its own words
{ sed 's/(int_eq n zero)/(int_eq n stdin2)/' example/yair/cat.yair; } >"$s/bad1"
sed 's/(jump put (p size q2 n2))/(jump put (p size q2 bad))/' example/yair/cat.yair >"$s/bad2"
echo '(' >"$s/bad3"
for i in 1 2 3; do
	ends 1 "$s/yc.elf" <"$s/bad$i"
	[[ ! -s $s/out ]] || fail "an output for bad$i"
	ends 1 "$lisp" -I . cmd/yc.scm "$s/bad$i" "$s/none"
	cat "$s/err"
done >"$s/errors"
cat >"$s/errors.want" <<END
$s/bad1: no such op, name or block here, or not the operands of this op: (copy (let end (int_eq n stdin2)))
$s/bad2: not the arguments that the block takes: put: (jump put (p size q2 bad))
$s/bad3: not a text of datums
END
diff "$s/errors.want" "$s/errors"
echo "yair-text: OK, the compiler is $(stat -c %s "$s/yc.elf") octets, hello $(stat -c %s "$s/hello")"
