#!/usr/bin/env bash
# The gate of `ya-prove sx`: each case's output file, read back from the theorem mm0-c accepted, is the
# expected one; then the negative controls, each refused for its reason with no output written: the
# claim states another value than the run (out), the evaluator claims a wrong value under the honest
# proof (result), the run's octets differ from the theorem's (differ), the theorem is about another
# input (input), a fact is not about the theorem's argument (cat-fact-*), the kept MMB judged against a
# joined .mm0 whose theorem states another value (spec) or 1 of whose pieces is another (piece), and the
# pruned pair with an axiom dropped, added or weakened (ax-*). YA_PROVE is the ya-prove to run, else the
# flake's; the times and sizes of each run go to the log of the case in the scratch directory
set -euo pipefail
cd "$(dirname "$0")/.."
source elab/signals.sh
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
source elab/roots.sh
t=cmd
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() { echo "FAIL: $*" >&2; exit 1; }

# case NAME RUNNER INPUT EXPECTED: the output of RUNNER on the text INPUT is the text EXPECTED
case_() {
	printf '%s\n' "$3" >"$s/$1.in"
	"$prove" sx "$2" "$s/$1.in" "$s/$1.out" --keep "$s/$1" >"$s/$1.log" 2>&1 || { cat "$s/$1.log" >&2; fail "$1"; }
	[[ $(<"$s/$1.out") == "$4" ]] || fail "$1: $(<"$s/$1.out"), not $4"
	echo "ok: $1"
}
case_ demo "$t/demo.scm" 20 5
case_ demo-zero "$t/demo.scm" 0 0
case_ demo-big "$t/demo.scm" 1000003 250000
# a result 298 deep, stated in pieces sx_cmd_opK
case_ demo-deep "$t/demo.scm" "$(python3 -c 'print(2**300 + 5)')" "$(python3 -c 'print((2**300 + 5) // 4)')"
grep -q '^def sx_cmd_op3: ' "$s/demo-deep/joined.mm0" || fail "demo-deep: not in pieces"
# the pilot: isqrt by structural recursion, exported by track E
case_ sqrt "$t/sqrt.scm" 998001 "(Some 999)"
case_ sqrt-none "$t/sqrt.scm" 1000003 None
# a compiler stage, exported under bootstrap/sx-compiler/export: r34-tabs on the octet example module
printf '%s\n' "$(<elab/tests/sx/data/mods/ex.sxv)" '(SCons 1 SNil) 9 5' >"$s/tabs.in"
"$prove" sx "$t/tabs.scm" "$s/tabs.in" "$s/tabs.out" --keep "$s/tabs" >"$s/tabs.log" 2>&1 || { cat "$s/tabs.log" >&2; fail tabs; }
grep -q '^theorem sx_cmd_result: \$ c_r34_tabs ' "$s/tabs/joined.mm0" || fail "tabs: not about c_r34_tabs"
echo "ok: tabs"

# rejected NAME REASON COMMAND ...: COMMAND fails, its output has REASON and no output file is written
rejected() {
	local name=$1 reason=$2
	shift 2
	if "$@" >"$s/$name.log" 2>&1; then fail "control $name accepted"; fi
	grep -qF -- "$reason" "$s/$name.log" || { cat "$s/$name.log" >&2; fail "control $name rejected for another reason"; }
	[[ ! -e $s/$name.out ]] || fail "control $name wrote its output"
	echo "ok: control $name rejected"
}
# judged NAME REASON [PLACE]: control NAME, which the prover refused for REASON, mm0-c rejected at PLACE with the honest proofs
judged() {
	grep -qF -- "$2" "$s/$1.log" || { cat "$s/$1.log" >&2; fail "control $1 refused by the prover for another reason"; }
	grep -qF -- 'sx: control: mm0-c rejects the claim with the honest proofs' "$s/$1.log" || { cat "$s/$1.log" >&2; fail "control $1 not judged by mm0-c"; }
	grep -q "^at ${3:-sx_cmd_result}: " "$s/$1.log" || { cat "$s/$1.log" >&2; fail "control $1: mm0-c rejects another theorem"; }
	echo "ok: control $1 rejected by mm0-c"
}
rejected out 'error[statement] in sx_cmd_result' "$prove" sx "$t/demo.scm" "$s/demo.in" "$s/out.out" --control out
judged out 'error[statement] in sx_cmd_result'
rejected result 'error[unify] in sx_cmd_result' "$prove" sx "$t/demo.scm" "$s/demo.in" "$s/result.out" --control result
judged result 'error[unify] in sx_cmd_result'
rejected differ "the theorem's output differs from the run's" "$prove" sx "$t/demo.scm" "$s/demo.in" "$s/differ.out" --control differ
printf '998001\n' >"$s/sqrt.in"
rejected sqrt-out 'error[statement] in sx_cmd_result' "$prove" sx "$t/sqrt.scm" "$s/sqrt.in" "$s/sqrt-out.out" --control out
judged sqrt-out 'error[statement] in sx_cmd_result'
rejected input "the theorem's arguments are not the values of" "$prove" sx "$t/demo.scm" "$s/demo.in" "$s/input.out" --control input
mm0c=$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c
# --strip: the MMB without its index, which mm0-c accepts against the claim and, as spec-strip below,
# rejects against a wrong one
printf '20\n' >"$s/strip.in"
"$prove" sx "$t/demo.scm" "$s/strip.in" "$s/strip.out" --keep "$s/strip" --strip >"$s/strip.log" 2>&1 || { cat "$s/strip.log" >&2; fail strip; }
[[ $(<"$s/strip.out") == 5 ]] || fail "strip: $(<"$s/strip.out"), not 5"
[[ $(wc -c <"$s/strip/proof.mmb") -lt $(wc -c <"$s/demo/proof.mmb") ]] || fail "strip: an MMB no smaller than with the index"
"$mm0c" "$s/strip/proof.mmb" <"$s/strip/joined.mm0" >/dev/null || fail "strip: mm0-c rejects the stripped MMB"
echo "ok: strip, $(wc -c <"$s/strip/proof.mmb") of $(wc -c <"$s/demo/proof.mmb") bytes"
sed 's|^\(theorem sx_cmd_result: .*\) = .* \$;$|\1 = sx_B0 (sx_B1 sx_Z) $;|' "$s/demo/joined.mm0" >"$s/spec.mm0"
! cmp -s "$s/demo/joined.mm0" "$s/spec.mm0" || fail "spec control unchanged"
rejected spec 'at sx_cmd_result: expression mismatch' "$mm0c" "$s/demo/proof.mmb" <"$s/spec.mm0"
rejected spec-strip 'expression mismatch' "$mm0c" "$s/strip/proof.mmb" <"$s/spec.mm0"
# a piece of the result one bit off
sed '/^def sx_cmd_op0: /s/sx_B0 (/sx_B1 (/' "$s/demo-deep/joined.mm0" >"$s/piece.mm0"
! cmp -s "$s/demo-deep/joined.mm0" "$s/piece.mm0" || fail "piece control unchanged"
rejected piece 'sx_cmd_op0' "$mm0c" "$s/demo-deep/proof.mmb" <"$s/piece.mm0"
# the pruned pair's axiom list tampered: 1 dropped, 1 added, 1 weakened
[[ $(wc -c <"$s/sqrt/joined.mm0") -lt $(wc -c <"$s/sqrt/full.mm0") ]] || fail "sqrt: not pruned"
grep -q '^axiom ax_mp (ph ps: wff): \$ ph \$ > \$ ph -> ps \$ > \$ ps \$;$' "$s/sqrt/joined.mm0" || fail "sqrt: no ax_mp to tamper"
sed '/^axiom ax_mp /d' "$s/sqrt/joined.mm0" >"$s/ax-drop.mm0"
rejected ax-drop 'at ax_mp: expecting a theorem' "$mm0c" "$s/sqrt/proof.mmb" <"$s/ax-drop.mm0"
sed 's/^\(axiom ax_mp .*\)$/\1\naxiom ax_extra (ph: wff): $ ph $;/' "$s/sqrt/joined.mm0" >"$s/ax-add.mm0"
rejected ax-add 'expecting an axiom' "$mm0c" "$s/sqrt/proof.mmb" <"$s/ax-add.mm0"
sed 's/^axiom ax_mp (ph ps: wff): \$ ph \$ > /axiom ax_mp (ph ps: wff): /' "$s/sqrt/joined.mm0" >"$s/ax-weak.mm0"
rejected ax-weak 'at ax_mp: hypothesis number mismatch' "$mm0c" "$s/sqrt/proof.mmb" <"$s/ax-weak.mm0"
# the extractor on its own: the .mm0 it reads must be the shipped files' and the claim's, with ZF's axioms
# and the expected numerals and pairs
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
# the shipped files are the roots (roots.sh) next to the ya-elab sources ya-prove runs (sx.sh), not this checkout's
root=$(realpath -e -- "$(sed -n 's/^runtime=//p' "$prove")/..")
mapfile -t request <"$s/sqrt/request"
extract() { "$lisp" -I elab -I . cmd/driver/extract.scm "$1" "$2" "$3" "${request[0]}" "${request[1]}" "$s/sqrt.in" "$s/sqrt/untrusted.out" "$s/$4.out"; }
extract "$s/sqrt/joined.mm0" "$s/sqrt/trusted.mm0" "$root" x-ok >"$s/x-ok.log" || { cat "$s/x-ok.log" >&2; fail x-ok; }
cmp -s "$s/x-ok.out" "$s/sqrt.out" || fail "x-ok: another output"
echo "ok: x-ok"
rejected x-spec 'not declarations of' extract "$s/ax-weak.mm0" "$s/sqrt/trusted.mm0" "$root" x-spec
sed 's/^theorem sx_cmd_result:/def sx_other: class = $ mz $;\n&/' "$s/sqrt/trusted.mm0" >"$s/x-claim.mm0"
"$lisp" elab/mm0-join.scm "$s/x-claim.mm0" "$s/x-claim.joined.mm0"
rejected x-claim "its own declarations are not a claim's" extract "$s/x-claim.joined.mm0" "$s/x-claim.mm0" "$root" x-claim
# tree NAME: a copy of the shipped tree as $s/NAME, and NAME.mm0 the sqrt claim importing it
tree() {
	mkdir -p "$s/$1/elab"
	cp elab/roots "$s/$1/elab/"
	copy_sources "$s/$1"
	local claim
	claim=$(<"$s/sqrt/trusted.mm0")
	printf '%s\n' "${claim//\"$root\//\"$s/$1/}" >"$s/$1.mm0"
}
tree x-axiom
printf 'axiom ax_bad (ph: wff): $ ph $;\n' >>"$s/x-axiom/bootstrap/sx/eval/lemmas.mm0"
"$lisp" elab/mm0-join.scm "$s/x-axiom.mm0" "$s/x-axiom.joined.mm0"
rejected x-axiom 'axiom ax_bad is not 1 of ZF' extract "$s/x-axiom.joined.mm0" "$s/x-axiom.mm0" "$s/x-axiom" x-axiom
rejected x-root ', not under ' extract "$s/sqrt/joined.mm0" "$s/sqrt/trusted.mm0" "$s/x-axiom" x-root
# a file of the tree, in none of its roots
tree x-other
mkdir "$s/x-other/other"
printf 'import "../bootstrap/sx/eval/lemmas.mm0";\n' >"$s/x-other/other/all.mm0"
sed -i "1i import \"$s/x-other/other/all.mm0\";" "$s/x-other.mm0"
"$lisp" elab/mm0-join.scm "$s/x-other.mm0" "$s/x-other.joined.mm0"
rejected x-other ', not under ' extract "$s/x-other.joined.mm0" "$s/x-other.mm0" "$s/x-other" x-other
tree x-pinned
find "$s/x-pinned" -name '*.mm0' -exec sed -i 's/^def Tb0 (A:class): class = \$ pAdd A A \$;$/def Tb0 (A:class): class = $ pAdd A (ms A) $;/' {} +
"$lisp" elab/mm0-join.scm "$s/x-pinned.mm0" "$s/x-pinned.joined.mm0"
grep -q '^def Tb0 (A:class): class = \$ pAdd A (ms A) \$;$' "$s/x-pinned.joined.mm0" || fail "x-pinned: unchanged"
rejected x-pinned 'def Tb0 is not the expected one' extract "$s/x-pinned.joined.mm0" "$s/x-pinned.mm0" "$s/x-pinned" x-pinned
# the SX compiler on the Core of cat: both premises of sxc_mainElf, and the ELF runs
printf '%s\n' '(Cons 3 (Cons 5 (Cons 0 (Cons 5 (Cons 6 (Cons 5 (Cons 7 (Cons 11 (Cons 1 (Cons 14 (Cons 16 Nil)))))))))))' >"$s/cat.in"
"$prove" sx "$t/sxc.scm" "$s/cat.in" "$s/cat.elf" --keep "$s/cat" >"$s/cat.log" 2>&1 || { cat "$s/cat.log" >&2; fail cat; }
chmod +x "$s/cat.elf"
echo hello | "$s/cat.elf" | cmp - <(echo hello) || fail "cat: not its input, or not exit 0"
grep -q '^theorem sx_cmd_t0: \$ sx_isList sxt_Nat (' "$s/cat/joined.mm0" || fail "cat: no typing of its input"
grep -q '^theorem sx_cmd_result: \$ sxc_main (' "$s/cat/joined.mm0" || fail "cat: not about sxc_main"
echo "ok: cat"
rejected cat-out 'error[statement] in sx_cmd_op' "$prove" sx "$t/sxc.scm" "$s/cat.in" "$s/cat-out.out" --control out
judged cat-out 'error[statement] in sx_cmd_op' 'sx_cmd_op[0-9]*'
rejected cat-result 'error[unify] in sx_cmd_result' "$prove" sx "$t/sxc.scm" "$s/cat.in" "$s/cat-result.out" --control result
judged cat-result 'error[unify] in sx_cmd_result'
rejected cat-differ "the theorem's output differs from the run's" "$prove" sx "$t/sxc.scm" "$s/cat.in" "$s/cat-differ.out" --control differ
rejected cat-input "the theorem's arguments are not the values of" "$prove" sx "$t/sxc.scm" "$s/cat.in" "$s/cat-input.out" --control input
# fact NAME SED [RUN MAIN INPUT ROOT]: the claim of RUN, that of cat unless given, about the files of ROOT, with its fact changed
# by SED, which the extractor alone refuses
fact() {
	local run=${3:-$s/cat} main=${4:-sxc_main} input=${5:-$s/cat.in} root=${6:-$root}
	sed "/^theorem sx_cmd_t0: /$2" "$run/trusted.mm0" >"$s/$1.mm0"
	! cmp -s "$run/trusted.mm0" "$s/$1.mm0" || fail "$1: unchanged"
	"$lisp" elab/mm0-join.scm "$s/$1.mm0" "$s/$1.joined.mm0"
	rejected "$1" "is not a fact of the argument of $main" "$lisp" -I elab -I . cmd/driver/extract.scm "$s/$1.joined.mm0" "$s/$1.mm0" "$root" "$main" octets-ok "$input" "$run/untrusted.out" "$s/$1.out"
}
fact cat-fact-input 's/(sx_B1 (sx_B1 sx_Z))/(sx_B0 (sx_B1 sx_Z))/'
fact cat-fact-number 's/sx_cmd_t0/sx_cmd_t1/'
fact cat-fact-hyp 's/: \$/: $ sx_isNat sx_Z $ > $/'
# what the ELF of cat does, a closed theorem; the same of another ELF, input or in the other direction is rejected
YA_ELAB=$lisp MM0_C=$mm0c bash "$t/sxc-elf.sh" "$s/cat" "$s/cat-elf" >"$s/cat-elf.log" 2>&1 || { cat "$s/cat-elf.log" >&2; fail cat-elf; }
grep -q '^theorem sxc_elf {k p b: set}:$' "$s/cat-elf/joined.mm0" || fail "cat-elf: no sxc_elf"
echo "ok: cat-elf"
# elf NAME SED PLACE [DIR]: the theorem of DIR, cat-elf unless given, changed by SED
elf() {
	local dir=$s/${4:-cat-elf}
	sed "$2" "$dir/joined.mm0" >"$s/$1.mm0"
	! cmp -s "$dir/joined.mm0" "$s/$1.mm0" || fail "$1: unchanged"
	rejected "$1" "at $3" "$mm0c" "$dir/proof.mmb" <"$s/$1.mm0"
}
elf cat-elf-out '/^def sxc_out: /s/sx_cmd_o127/sx_cmd_o69/' sxc_out
elf cat-elf-in '/^def sxc_in: /s/(sx_B1 (sx_B1 sx_Z))/(sx_B0 (sx_B1 sx_Z))/' sxc_in
elf cat-elf-refines 's/refines (elf_traces (sxd_bytes sxc_out)) (yb_traces (sxd_prog b))/refines (yb_traces (sxd_prog b)) (elf_traces (sxd_bytes sxc_out))/' sxc_elf
# sxv-bootstrap.sh --certify: the compiler from its sources, by it the text of cat to its ELF, and by sxv.sh that this ELF copies,
# a theorem without premises about the run
"$lisp" -I elab -I . "$t/sxtext.scm" "$t/sx/cat.scm" cat "$s/copy.sx"
YA_ELAB=$lisp MM0_C=$mm0c bash "$t/sxv-bootstrap.sh" "$s/boot" --certify "$s/copy.sx" bootstrap/sx-compiler/top/cat-says >"$s/copy.log" 2>&1 || { cat "$s/copy.log" >&2; fail copy; }
mv "$s/boot/run" "$s/copy"
mv "$s/boot/program.elf" "$s/copy.elf"
echo hello | "$s/copy.elf" | cmp - <(echo hello) || fail "copy: not its input, or not exit 0"
grep -A 1 '^theorem sxv_cat_says ' "$s/copy/joined.mm0" | grep -q '^  \$ sx_isList abs_byte X -> (h ec\. elf_regTraces (sxd_bytes sxv_out) ' || fail "copy: no sxv_cat_says"
echo "ok: copy"
sxv_run() { "$prove" sx "$t/sxv.scm" "$s/copy/in" "$s/$1.out" --control "$2"; }
rejected run-out 'error[statement] in sx_cmd_op' sxv_run run-out out
judged run-out 'error[statement] in sx_cmd_op' 'sx_cmd_op[0-9]*'
rejected run-result 'error[unify] in sx_cmd_result' sxv_run run-result result
judged run-result 'error[unify] in sx_cmd_result'
rejected run-differ "the theorem's output differs from the run's" sxv_run run-differ differ
# the control changes the last octet: that of a comment, so that the text is still a program
sed 's/Nil/(Cons 35 (Cons 32 (Cons 97 Nil)))/' "$s/copy/in" >"$s/comment.in"
rejected run-input "the theorem's arguments are not the values of" "$prove" sx "$t/sxv.scm" "$s/comment.in" "$s/run-input.out" --control input
copy_run=("$s/copy/run" sxv_main "$s/copy/in" "$(realpath -e .)")
fact run-fact-input 's/(sx_B1 (sx_B1 sx_Z))/(sx_B0 (sx_B1 sx_Z))/' "${copy_run[@]}"
fact run-fact-number 's/sx_cmd_t0/sx_cmd_t1/' "${copy_run[@]}"
fact run-fact-hyp 's/: \$/: $ sx_isNat sx_Z $ > $/' "${copy_run[@]}"
elf copy-out '/^def sxv_out: /s/sx_cmd_o127/sx_cmd_o69/' sxv_out copy
elf copy-refines 's/refines (elf_regTraces (sxd_bytes sxv_out)) (sxm_traces (srd_prog p))/refines (sxm_traces (srd_prog p)) (elf_regTraces (sxd_bytes sxv_out))/' sxv_elf copy
elf copy-text '/^def sxv_text: /s/(sx_B1 (sx_B1 sx_Z))/(sx_B0 (sx_B1 sx_Z))/' sxv_text copy
elf copy-exit '/^theorem sxv_cat_says /,/;$/s/~ io_exits h u1/~ io_exits h u2/' sxv_cat_says copy
elf copy-whole '/^theorem sxv_cat_says /,/;$/s/io_exits h mz -> io_allRead h/io_exits h u2 -> io_allRead h/' sxv_cat_says copy
elf copy-read '/^theorem sxv_cat_says /,/;$/s/(~ b = mz -> io_allRead h /(io_allRead h /' sxv_cat_says copy
# sxv NAME TEXT [ARGUMENT ...]: sxv.sh for a control; the octets that the theorem names are not those of another file; a run
# kept elsewhere or a unit out of the tree is refused at once
sxv() { YA_ELAB=$lisp MM0_C=${judge:-$mm0c} bash "$t/sxv.sh" "$2" "$s/$1.elf" "$s/$1" "${@:3}"; }
says=(--says bootstrap/sx-compiler/top/cat-says)
rejected copy-other-text 'not the octets of the file' "$lisp" -I elab -I . "$t/sxoctets.scm" "$s/copy/joined.mm0" sxv_text "$s/cat.in" sxv_out "$s/copy.elf"
rejected copy-keep 'not where --keep says' sxv copy-keep "$s/copy.sx" "${says[@]}" --keep "$s/elsewhere"
rejected copy-dots 'no unit' sxv copy-dots "$s/copy.sx" --says cmd/../bootstrap/sx-compiler/top/cat-says
# OUT changed after the run, by the mm0-c that judges the final theorem
mkdir "$s/judge"
printf '#!/usr/bin/env bash\n"%s" "$@" || exit\n[[ ! -e "%s" ]] || printf x >>"%s"\n' "$mm0c" "$s/copy-changed.elf" "$s/copy-changed.elf" >"$s/judge/mm0-c"
chmod +x "$s/judge/mm0-c"
judge=$s/judge/mm0-c rejected copy-changed 'not the octets of the file' sxv copy-changed "$s/copy.sx" "${says[@]}"
# the text of another program, 1 variable of which has another name; no theorem of an older run stays
sed 's/\binput\b/inpux/g' "$s/copy.sx" >"$s/copy-program.sx"
! cmp -s "$s/copy.sx" "$s/copy-program.sx" || fail "copy-program: unchanged"
mkdir "$s/copy-program"
cp "$s/copy/joined.mm0" "$s/copy/proof.mmb" "$s/copy-program/"
rejected copy-program 'another value than the expected one' sxv copy-program "$s/copy-program.sx" "${says[@]}"
[[ ! -e $s/copy-program/joined.mm0 && ! -e $s/copy-program/proof.mmb ]] || fail "copy-program: an older theorem is left"
# a unit with an axiom of its own, in a copy of this tree
mkdir "$s/x-says"
git ls-files -z | tar --null -T - -cf - | tar -C "$s/x-says" -xf -
cp -r "$s/copy/run" "$s/x-says.run"
here=$(realpath -e .)
sed -i "s|^import \"$here/|import \"$s/x-says/|" "$s/x-says.run/claim.mm0"
cat >"$s/x-says/bootstrap/sx-compiler/top/bad-says.mm0" <<'END'
import "cat-says.mm0";
axiom ax_bad (ph: wff): $ ph $;
theorem bad_says (Text Elf: class) (x: set)
  (t: $ sx_isList abs_byte Text $) (r: $ sxv_main Text = sx_ok Elf $) (p: $ ex_program (sx_arg1 (rd_text Text)) = sx_Some cat_prog $):
  $ ~ x = x $;
END
cat >"$s/x-says/bootstrap/sx-compiler/top/bad-says.scm" <<'END'
(define-library (bootstrap sx-compiler top bad-says)
	(import (owl toplevel) (core file) (prefix (only (bootstrap sx-compiler top cat-says) F) says:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/bad-says"))
		(import-unit F says:F)
		(axiom F ax_bad ((ph wff)) #"ph")
		(theorem F pub bad_says
			((Text Elf class) (x set) (t #"sx_isList abs_byte Text") (r #"sxv_main Text = sx_ok Elf") (p #"ex_program (sx_arg1 (rd_text Text)) = sx_Some cat_prog"))
			#"~ x = x" 'ax_bad)))
END
rejected x-says 'trusts other primitives' env YA_ELAB="$lisp" MM0_C="$mm0c" bash "$s/x-says/$t/sxc-elf.sh" "$s/x-says.run" "$s/x-says.elf" bootstrap/sx-compiler/top/bad-says
grep -q '^> axiom ax_bad ' "$s/x-says.log" || fail "x-says: another primitive"
# the end to end theorems the commands rest on: sxc_e2e (sx-prem's premises to R3), sxc_bk_e2e (yaircc's)
for u in e2e bke2e; do
	"$prove" "$t/$u.scm" "$t/$u.mm0" >"$s/$u.log" 2>&1 || { cat "$s/$u.log" >&2; fail "$u"; }
	echo "ok: $u"
done
# driver/check.sh: how the runs of both commands end and hold their directory
YA_PROVE=$prove bash "$t/driver/check.sh"
# prem/check.sh: sx-prem's premises, decoders and controls
YA_ELAB=$lisp YA_PROVE=$prove bash "$t/prem/check.sh"
# wasmcc.sh: its decoder; its end to end run with WASMCC_E2E=1
YA_PROVE=$prove bash "$t/wasmcc-check.sh"
# yaircc.sh: its translation and refusals, the backend's ELFs on the CPU; its end to end runs with YAIRCC_E2E=1
YA_ELAB=$lisp YA_PROVE=$prove bash "$t/yair/check.sh" ${YAIRCC_E2E:+--e2e}
echo OK
