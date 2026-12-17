#!/usr/bin/env bash
# Run from the repository root with the packaged verifier and a private directory
set -euo pipefail
prove=$1
d=$2
mkdir -p "$d/out"
cp ya-elab/out/demo/unnamed.mm0 "$d/out/model.mm0"
printf '(define-library (mm0-join) (import (owl toplevel)) (export witness) (begin (define witness #t)))\n' >"$d/mm0-join.scm"
{
	printf '(import (only (mm0-join) witness))\n'
	sed 's|out/demo/unnamed.mm0|out/model.mm0|' ya-elab/unnamed-hyp.scm
} >"$d/main.scm"
# TL is a label of the gates, and nothing to ya-prove
for mode in direct ours mm0-rs; do (cd "$d" && TL=mine YA_MMB=$mode "$prove" main.scm out/model.mm0); done
status=0
YA_MMB=mmu "$prove" "$d/main.scm" "$d/out/model.mm0" >"$d/mode.log" 2>&1 || status=$?
[[ $status == 2 && $(<"$d/mode.log") == 'YA_MMB is direct, ours or mm0-rs, not mmu' ]] || { cat "$d/mode.log" >&2; exit 1; }
echo 'ya-prove: accepts with each YA_MMB, refuses another'
# The program still proves its own model, but the independent verdict has a different theorem
sed 's/(a -> a) -> b/(b -> b) -> a/' "$d/out/model.mm0" >"$d/wrong.mm0"
status=0
"$prove" "$d/main.scm" "$d/wrong.mm0" >"$d/wrong.log" 2>&1 || status=$?
[[ $status == 255 ]] || { cat "$d/wrong.log" >&2; exit 1; }
status=0
"$prove" "$d/main.scm" "$d/out/model.mm0" --allow /dev/null >"$d/audit.log" 2>&1 || status=$?
[[ $status == 1 ]] && grep -q '^+axiom ax1 ' "$d/audit.log" || { cat "$d/audit.log" >&2; exit 1; }
echo 'ya-prove: different theorem rejected by mm0-c; unlisted axiom rejected by --allow'
# The certificate a tactic finds is printed as the source takes it
{
	printf '(import (only (mm0-join) witness))\n'
	sed -n '/^(theorem P pub twice/q; p' "$d/main.scm" | sed 1d
	cat <<-'SCM'
		(tactic P named (λ (goal ctx args cert)
			(let ((h (or cert (find (λ (h) (equal? (cadr h) goal)) (get ctx 'hyps #f)))))
				(values (and h (car h)) (and h (list (car h)))))))
		(theorem P pub twice ((a b wff) (_ #"a") (hyp1 #"b")) #"(a -> a) -> b" (proof (h #"b" (by named)) (mp ax1 h)))
		(define main (proof-main P))
	SCM
} >"$d/steps.scm"
status=0
"$prove" "$d/steps.scm" "$d/out/model.mm0" >"$d/steps.log" 2>&1 || status=$?
cert=$(sed -n 's/.*: error\[uncertified\] in twice at h: .*; the one found is \(:cert .*\)$/\1/p' "$d/steps.log")
[[ $status == 1 && $cert == ':cert (hyp1)' ]] || { cat "$d/steps.log" >&2; exit 1; }
status=0
"$prove" "$d/steps.scm" "$d/out/model.mm0" --errors sexp >"$d/steps.log" 2>&1 || status=$?
[[ $status == 1 ]] && grep -q '^(error (kind uncertified) .* (cert (hyp1)) ' "$d/steps.log" || { cat "$d/steps.log" >&2; exit 1; }
sed "s/(by named)/(by named $cert)/" "$d/steps.scm" >"$d/certified.scm"
"$prove" "$d/certified.scm" "$d/out/model.mm0"
echo 'ya-prove: a missing certificate is printed, and accepted once in the source'
# The command an error names works as it is
"$prove" "$d/steps.scm" "$d/out/model.mm0" >"$d/steps.log" 2>&1 && exit 1
command=$(sed -n 's/^fix: .*, run `\(.*\)`$/\1/p' "$d/steps.log")
cp "$d/steps.scm" "$d/it's here.scm"
bash -c "$command" >"$d/fix.log" 2>&1 && cmp "$d/steps.scm" "$d/certified.scm" || { cat "$d/steps.log" "$d/fix.log" >&2; exit 1; }
"$prove" "$d/it's here.scm" "$d/out/model.mm0" >"$d/steps.log" 2>&1 && exit 1
command=$(sed -n 's/^fix: .*, run `\(.*\)`$/\1/p' "$d/steps.log")
bash -c "$command" >"$d/fix.log" 2>&1 && cmp "$d/it's here.scm" "$d/certified.scm" || { cat "$d/steps.log" "$d/fix.log" >&2; exit 1; }
echo 'ya-prove: the fix command that an error names writes the certificate'
# A source that cannot be read is an error with its place, also in a library
sed 's/^(theorem P pub twice/(define (open)\n&/' "$d/certified.scm" >"$d/open.scm"
status=0
"$prove" "$d/open.scm" "$d/out/model.mm0" >"$d/open.log" 2>&1 || status=$?
[[ $status == 1 ]] && grep -q "^$d/open.scm:[0-9]*:1: error\[read\]: an unexpected )\|^$d/open.scm:[0-9]*:1: error\[read\]: an unclosed (: (define" "$d/open.log" || { cat "$d/open.log" >&2; exit 1; }
echo 'ya-prove: a source that cannot be read is an error with its place'
