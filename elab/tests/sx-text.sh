#!/usr/bin/env bash
# The SX compiler from text (bootstrap/sx-compiler/src/sx/verified.scm): its reader on small texts and against the reader of
# checked programs on every `define-sx` of the tree, programs that it compiles, and the compiler compiling itself
# Usage: sx-text.sh YA-ELAB SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$(realpath "$2")/sx-text
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
fail() { echo "sx-text: $*" >&2; exit 1; }

# the reader and the compiler that the proofs are about are the ones of their sources
"$lisp" -I . -I elab frontend/sx/text/export/mm0.scm
"$lisp" -I . -I elab frontend/sx/baseline/export/mm0.scm
"$lisp" -I . -I elab frontend/sx/link/mm0.scm
"$lisp" -I . -I elab frontend/lisp/push/export/mm0.scm
"$lisp" -I . elab/tests/sx-text/cases.scm

grep -rno '^[[:space:]]*(define-sx [a-z0-9-]*' --include='*.scm' backend bootstrap/arena bootstrap/sx bootstrap/sx-compiler cmd elab \
	frontend model | sed -E 's/:[0-9]+:[[:space:]]*\(define-sx / /' >"$s/programs"
mapfile -t programs < <(tr ' ' '\n' <"$s/programs")
"$lisp" -I . elab/tests/sx-text/same.scm "${programs[@]}" >"$s/same"
ok=$(grep -c ': OK, ' "$s/same") refused=$(grep -c ': refused, ' "$s/same")
((ok >= 35 && refused >= 15 && 2 * (ok + refused) == ${#programs[@]})) || fail "$ok programs and $refused refused of ${#programs[@]}"

elf() { "$lisp" -I . elab/tests/sx-text/elf.scm "$@"; }
elf bootstrap/sx-compiler/src/sx/verified.scm sx-top-verified sxv-main "$s/self"
chmod +x "$s/self.elf"
"$s/self.elf" <"$s/self.sx" >"$s/self2.elf"
cmp "$s/self.elf" "$s/self2.elf"
# the compiler with registers: compiled by the one above, then by itself, and that one again
elf elab/tests/sx-text/regs.scm sx-top-regs bl-main "$s/regs"
chmod +x "$s/regs.elf"
"$s/regs.elf" <"$s/regs.sx" >"$s/regs2.elf"
chmod +x "$s/regs2.elf"
"$s/regs2.elf" <"$s/regs.sx" | cmp - "$s/regs2.elf"
# from an ELF, which here is the one it gives, then from the result itself; a first ELF that fails leaves that as it is
bootstrap() { YA_ELAB=$lisp bash cmd/sxv-bootstrap.sh "$s/boot" "$1"; }
booted() { [[ $(ls "$s/boot") == $'compiler.elf\ncompiler.sx' ]] && cmp "$s/self.sx" "$s/boot/compiler.sx" && cmp "$s/self.elf" "$s/boot/compiler.elf"; }
bootstrap "$s/self.elf"
booted || fail "bootstrap"
bootstrap "$s/boot/compiler.elf"
booted || fail "bootstrap from its own result"
printf '#!/usr/bin/env bash\nexit 1\n' >"$s/bad.elf"
! bootstrap "$s/bad.elf" 2>"$s/boot.err" || fail "a bootstrap from a program that fails"
[[ $(<"$s/boot.err") == *'exit 1 of step0.elf' ]] || fail "bootstrap: $(<"$s/boot.err")"
booted || fail "a bootstrap that failed changed its directory"
# today's compiler, compiled: by the ELF as by ya-lisp
elf bootstrap/sx-compiler/src/sx/main.scm sx-top-main sxc-main "$s/old"
"$s/self.elf" <"$s/old.sx" | cmp - "$s/old.elf"
sed 's/^# .*//' cmd/sx/cat.scm | grep -o '(define-\(type\|fn\).*' | sed '$s/)))$//' >"$s/cat.sx"
"$s/self.elf" <"$s/cat.sx" >"$s/cat.elf"
chmod +x "$s/cat.elf"
head -c 200000 "$lisp" >"$s/big"
"$s/cat.elf" <"$s/big" | cmp - "$s/big"
got=0
head -c -3 "$s/self.sx" | "$s/self.elf" >"$s/out" || got=$?
[[ $got == 1 && ! -s $s/out ]] || fail "exit $got, not 1, for a text that is cut"
echo "sx-text: OK, $ok programs, the compiler compiles its text of $(stat -c %s "$s/self.sx") octets to $(stat -c %s "$s/self.elf")"
