# `ya-prove sx-prem`, which elab/prove.sh runs: the main theorem's premises (work/SX/cmd/e2e.mm0's `sxc_e2e`)
# for a literal module, by a proof that prem.scm generates and mm0-c checks:
#   1. gen    MODULE (1 SX value datum of type Module) → claim.mm0 (def sxp_mod, theorem sxp_premises) and proof.scm
#   2. prove  the proof program, results cached per unit (ya-elab check), the MMB pruned to what sxp_premises
#             refers to (check --prune)
#   3. judge  the MMB with mm0-c against the claim joined with the shipped .mm0 files (the roots next to this
#             ya-elab) and cut to the MMB's declarations (mm0-prune.scm)
#   4. check  that the judged .mm0 is the shipped files' and states the premises of MODULE, B, K and the ARGs
#             (prem-check.scm, which reads sxp_mod back)
# B is the budget, K the table exponent, ARG... function 0's arguments. --keep DIR keeps the files in DIR, 1 run at
# a time; --control claim|row is a negative control (prem.scm), for gates: refused by the prover, then judged by
# mm0-c: claim, the honest run's MMB against the control's claim; row, the control's proof with the honest proofs of
# the theorems that fail (by MMU: the first such run is cold). --decoders proves the decoders on the inputs and their
# types instead of the premises (prem.scm), apart as their units are of another world (bootstrap/sx/eval/lemmas); control claim
# only. --unit PATH, a path under a root without extension, writes the claim and its proof as the unit PATH (unit.sh). It needs
# ya-elab, mm0-c and the proof libraries of a tree (roots.sh): TREE, else the first above the current directory,
# else ya-elab's own
set -euo pipefail
here=$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")
runtime=${runtime:-$here}
libraries=${libraries:-$runtime}
# shellcheck source=../roots.sh
source "$here/roots.sh"
spec=$(realpath -m -- "$here/..")
tree=${TREE:-}
if [[ -z $tree ]]; then
	d=$PWD
	while [[ $d != / && ! -f $d/work/SX/cmd/prem/lemmas.mm0 ]]; do d=$(dirname "$d"); done
	tree=$([[ $d != / ]] && echo "$d" || echo "$spec")
fi
tree=$(realpath -m -- "$tree")

usage() {
	echo 'usage: ya-prove sx-prem MODULE B K [ARG...] [--decoders] [--keep DIR] [--cold] [--control claim|row] [--unit PATH]' >&2
	exit 2
}
(($# >= 3)) || usage
module=$(realpath -e -- "$1")
b=$2 k=$3
shift 3
[[ $b =~ ^[0-9]+$ && $k =~ ^[0-9]+$ ]] || usage
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
keep= args=() control=- unit= decoders=
while (($#)); do
	case $1 in
	--decoders) decoders=decoders ;;
	--keep) (($# >= 2)) || usage; keep=$(realpath -m -- "$2"); shift ;;
	--unit) (($# >= 2)) || usage; unit=$(realpath -m -- "$2"); shift ;;
	--cold) cache= ;;
	--control) [[ ${2-} =~ ^(claim|row)$ ]] || usage; control=$2; shift ;;
	[0-9]*) [[ $1 =~ ^[0-9]+$ ]] || usage; args+=("$1") ;;
	*) usage ;;
	esac
	shift
done
[[ -z $decoders || $control != row ]] || usage
[[ -f $spec/work/SX/cmd/prem/lemmas.mm0 ]] || { echo "sx-prem: no shipped $spec/work/SX/cmd/prem/lemmas.mm0" >&2; exit 2; }
[[ -f $tree/work/SX/cmd/prem/lemmas.mm0 ]] || { echo "sx-prem: no $tree/work/SX/cmd/prem/lemmas.mm0" >&2; exit 2; }
if [[ -n $keep ]]; then
	mkdir -p -- "$keep"
	mkdir -- "$keep/.lock" 2>/dev/null || { echo "sx-prem: $keep is in use by another run (else delete $keep/.lock)" >&2; exit 2; }
	s=$keep
	trap 'rmdir -- "$s/.lock"' EXIT
	rm -f -- "$s/honest/proof.mmb" "$s/honest/proof.mmu" "$s/control.mmu" "$s/control.mmb" "$s/claim.mm0" "$s/trusted.mm0" "$s/full.mm0" "$s/joined.mm0" "$s/proof.mmb" "$s/proof.mmb.keep" "$s/proof.scm" "$s/control.mm0"
else
	s=$(mktemp -d)
	trap 'rm -rf -- "$s"' EXIT
fi
export RUST_MIN_STACK=67108864
# a cold run elaborates a unit per thread, each with its own heap: at the 16 cores' default ex took 10.5 GB
export YA_LISP_JOBS=${YA_LISP_JOBS:-4}
lisp=$(command -v ya-elab)

now() { date +%s.%N; }
# timed NAME COMMAND...: COMMAND, its time on stderr as NAME, its status
timed() {
	local name=$1 t0 status=0
	shift
	t0=$(now)
	"$@" || status=$?
	awk -v n="$name" -v a="$t0" -v b="$(now)" 'BEGIN { printf "sx-prem: time %s %.2f s\n", n, b - a }' >&2
	return "$status"
}
# the steps run where set -e does not hold (timed's caller tests them): each status is tested
# gen DIR CONTROL: the claim and the proof program into DIR
gen() { "$lisp" -I "$here" "$s/gen.scm" "$module" "$1" "$tree" "$2" "${decoders:--}" "$b" "$k" ${args[@]+"${args[@]}"} || return 1; }
if [[ -n $decoders ]]; then roots=sxp_decMod,sxp_decArgs,sxp_decB,sxp_decK,sxp_tyMod,sxp_tyArgs,sxp_tyB,sxp_tyK; else roots=sxp_premises; fi
# check_ DIR OUT [OPTION...]: the proof program of DIR checked, written to OUT
check_() {
	local dir=$1 out=$2 opts=()
	shift 2
	[[ -z $cache ]] || opts+=(--cache "$cache")
	"$lisp" -I "$libraries" -I "$tree/work" -I "$tree" -I "$dir" -I "$runtime" "$dir/proof.scm" check --base "$dir" --errors line --out "$out" "$@" "${opts[@]}"
}
prove() { check_ "$s" "$s/proof.mmb" --prune "$roots" >"$s/prove.log" 2>&1 || { cat "$s/prove.log" >&2; return 1; }; }
# join_trusted: trusted.mm0, the claim importing the shipped files, and full.mm0 joined of it
join_trusted() {
	local claim
	claim=$(<"$s/claim.mm0") || return 1
	printf '%s\n' "${claim//\"$tree\//\"$spec/}" >"$s/trusted.mm0" || return 1
	"$lisp" "$runtime/mm0-join.scm" "$s/trusted.mm0" "$s/full.mm0" || return 1
}
judge() {
	join_trusted || return 1
	"$lisp" "$runtime/mm0-prune.scm" "$s/full.mm0" "$s/proof.mmb.keep" "$s/joined.mm0" >"$s/prune.log" || return 1
	mm0-c "$s/proof.mmb" <"$s/joined.mm0" >"$s/judge.log" 2>&1 || { cat "$s/judge.log" >&2; return 1; }
}
read_back() {
	"$lisp" -I "$runtime" "$runtime/sx-cmd/prem-check.scm" ${decoders:+--decoders} "$s/joined.mm0" "$s/trusted.mm0" "$spec" "$module" "$b" "$k" ${args[@]+"${args[@]}"} >&2 || return 1
}
# the honest run's MMB judged by mm0-c against the control's claim, cut as that MMB: status 0 when mm0-c rejects
control_judge() {
	mkdir -p -- "$s/honest" || return 1
	gen "$s/honest" - || return 1
	check_ "$s/honest" "$s/honest/proof.mmb" --prune "$roots" >"$s/honest/prove.log" 2>&1 || { cat "$s/honest/prove.log" >&2; return 1; }
	join_trusted || return 1
	"$lisp" "$runtime/mm0-prune.scm" "$s/full.mm0" "$s/honest/proof.mmb.keep" "$s/control.mm0" >"$s/prune.log" || return 1
	if mm0-c "$s/honest/proof.mmb" <"$s/control.mm0" >"$s/judge.log" 2>&1; then
		echo "sx-prem: mm0-c accepts the control" >&2
		return 1
	fi
	cat "$s/judge.log" >&2
}
# row: the control's proof with the honest run's proofs of the theorems that failed (check --negative-control, MMU
# only, so cold the first time), its MMB judged by mm0-c against the joined claim: status 0 when mm0-c rejects
control_judge_row() {
	mkdir -p -- "$s/honest" || return 1
	gen "$s/honest" - || return 1
	check_ "$s/honest" "$s/honest/proof.mmu" >"$s/honest/prove.log" 2>&1 || { cat "$s/honest/prove.log" >&2; return 1; }
	check_ "$s" "$s/control.mmu" --negative-control "$s/honest/proof.mmu" >"$s/control.log" 2>&1 || true
	[[ -s $s/control.mmu ]] || { cat "$s/control.log" >&2; return 1; }
	grep -q '[1-9][0-9]* failed theorems with the proofs of' "$s/control.log" || { cat "$s/control.log" >&2; return 1; }
	"$lisp" "$runtime/mmu-mmb.scm" "$s/control.mmu" "$s/control.mmb" || return 1
	join_trusted || return 1
	if mm0-c "$s/control.mmb" <"$s/full.mm0" >"$s/judge.log" 2>&1; then
		echo "sx-prem: mm0-c accepts the control" >&2
		return 1
	fi
	cat "$s/judge.log" >&2
}

cat >"$s/gen.scm" <<'EOF'
(import (owl toplevel) (ya sys) (sx-cmd prem))
(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (dir (cadr args))
			(src (read-file-string fs (car args)))
			(data (and src (read-ll src)))
			(data (and data (force-ll data)))
			(num (λ (s) (string->number s 10)))
			(decoders (equal? (list-ref args 4) "decoders"))
			(r (cond
					((not src) (string-append "cannot read " (car args)))
					((not data) (string-append (car args) ": not read as data"))
					((not (= (length data) 1)) (string-append (car args) ": " (number->string (length data) 10) " data, not 1"))
					(else
						(sx-prem (car data) (num (list-ref args 5)) (num (list-ref args 6)) (map num (list-tail args 7))
							(if (equal? (list-ref args 3) "-") #false (string->symbol (list-ref args 3))) decoders))))
			# the units the claim imports, by path, and their libraries' names
			(units (if decoders '(("bootstrap/sx/eval/lemmas" . "bootstrap sx eval lemmas") ("work/SX/cmd/dec" . "SX cmd dec")) '(("work/SX/cmd/prem/lemmas" . "SX cmd prem lemmas"))))
			(each (λ (f) (string-concatenate (map f units)))))
		(if (pair? r)
			(lets ((claim (car r)) (proof (cdr r)))
				(if (not (and
							(write-file fs (string-append dir "/claim.mm0")
								(string->bytes (string-append (each (λ (u) (string-append "import \"" (list-ref args 2) "/" (car u) ".mm0\";\n"))) claim)))
							(write-file fs (string-append dir "/proof.scm")
								(string->bytes
									(string-append "(import (owl toplevel) (core file) (core main) (core mm1)" (if decoders " (only (sx-cmd dec) sx-cmd-dec)" "")
										(each (λ (u) (string-append " (prefix (only (" (cdr u) ") F) " (car u) ":)"))) ")\n"
										"(define P (proof-file \"claim.mm0\"))\n" (each (λ (u) (string-append "(import-unit P " (car u) ":F)\n")))
										proof "\n(define main (proof-main P))\n")))))
					(begin (write-stderr sys "sx-prem: cannot write the claim\n") 1)
					0))
			(begin (write-stderr sys (string-append "sx-prem: refused: " r "\n")) 1))))
EOF
timed gen gen "$s" "$control" || { echo "sx-prem: no claim" >&2; exit 1; }
if ! timed prove prove; then
	echo "sx-prem: no proof of the premises" >&2
	if [[ $control == claim ]]; then
		timed control control_judge && echo "sx-prem: control: mm0-c rejects the claim with the honest proofs" >&2
	elif [[ $control == row ]]; then
		timed control control_judge_row && echo "sx-prem: control: mm0-c rejects the proof with its wrong row" >&2
	fi
	exit 1
fi
timed judge judge || { echo "sx-prem: mm0-c rejects the proof" >&2; exit 1; }
timed check read_back || { echo "sx-prem: the theorem is not the premises asked for" >&2; exit 1; }
if [[ -n $unit ]]; then
	# shellcheck source=unit.sh
	source "$here/sx-cmd/unit.sh"
	write_unit "$s" "$tree" "$unit" || { echo "sx-prem: the unit $unit not written" >&2; exit 1; }
	echo "sx-prem: unit $unit.scm, $unit.mm0" >&2
fi
echo "sx-prem: MMB $(stat -c %s "$s/proof.mmb") bytes, joined .mm0 $(stat -c %s "$s/joined.mm0") bytes" >&2
echo OK
