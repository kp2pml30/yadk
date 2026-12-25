#!/usr/bin/env bash
# The SX compiler from text (bootstrap/sx-compiler/src/sx/verified.scm): its reader on small texts and against the reader of
# checked programs on every `define-sx` of the tree, programs that it compiles, and the compiler compiling itself
# Usage: sx-text.sh YA-ELAB SCRATCH
set -euo pipefail
source "$(dirname "$0")/../limited.sh"
limit_script 8G "$@"
lisp=$(realpath "$1")
s=$(realpath "$2")/sx-text
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
fail() { echo "sx-text: $*" >&2; exit 1; }
# the commit of the last certified ELF (cmd/README.md), which makes it again; without it the bootstrap below starts from the
# compiler's own ELF, or it is an error if YA_NEED_CERTIFIED is set
certified=34117c9c42857d58e5ee0d4189f40abc583895d2 certifies=
if git cat-file -e "$certified^{commit}" 2>/dev/null; then
	certifies=1
elif [[ -n ${YA_NEED_CERTIFIED:-} ]]; then
	fail "commit $certified of the certified ELF isn't here"
fi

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
first=$s/self.elf from="itself, as commit ${certified::8} isn't here"
if [[ -n $certifies ]]; then
	first=$s/certified.elf from="the last certified ELF"
	mkdir -p "$s/certified"
	git archive "$certified" | tar -C "$s/certified" -xf -
	(cd "$s/certified" && elf bootstrap/sx-compiler/src/sx/verified.scm sx-top-verified sxv-main "$s/certified")
	sha256sum --quiet -c - <<<"02e8c9495fc67ac79a18d54f4d7a200064290028e149a21a1ecab6026e56e321  $first" || fail "not the certified ELF"
fi
# from that ELF, then from the result itself; a first ELF that fails leaves that as it is
bootstrap() { YA_ELAB=$lisp bash cmd/sxv-bootstrap.sh "$s/boot" "$1"; }
booted() { [[ $(ls "$s/boot") == $'compiler.elf\ncompiler.sx' ]] && cmp "$s/self.sx" "$s/boot/compiler.sx" && cmp "$s/self.elf" "$s/boot/compiler.elf"; }
bootstrap "$first" || fail "bootstrap from $from"
booted || fail "bootstrap from $from: another compiler"
bootstrap "$s/boot/compiler.elf"
booted || fail "bootstrap from its own result"
printf '#!/usr/bin/env bash\nexit 1\n' >"$s/bad.elf"
! bootstrap "$s/bad.elf" 2>"$s/boot.err" || fail "a bootstrap from a program that fails"
[[ $(<"$s/boot.err") == *'exit 1 of step0.elf' ]] || fail "bootstrap: $(<"$s/boot.err")"
booted || fail "a bootstrap that failed changed its directory"
sed 's/^# .*//' cmd/sx/cat.scm | grep -o '(define-\(type\|fn\).*' | sed '$s/)))$//' >"$s/cat.sx"
"$s/self.elf" <"$s/cat.sx" >"$s/cat.elf"
chmod +x "$s/cat.elf"
head -c 200000 "$lisp" >"$s/big"
"$s/cat.elf" <"$s/big" | cmp - "$s/big"
got=0
head -c -3 "$s/self.sx" | "$s/self.elf" >"$s/out" || got=$?
[[ $got == 1 && ! -s $s/out ]] || fail "exit $got, not 1, for a text that is cut"
got=0
"$s/self.elf" </dev/null >"$s/out" || got=$?
[[ $got == 1 && ! -s $s/out ]] || fail "exit $got, not 1, for no text"
echo "sx-text: OK, $ok programs, the compiler compiles its text of $(stat -c %s "$s/self.sx") octets to $(stat -c %s "$s/self.elf"), from $from"
