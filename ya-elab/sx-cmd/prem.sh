# `ya-prove sx-prem`, which ya-elab/prove.sh runs: the main theorem's premises (work/SX/cmd/e2e.mm0's `sxc_e2e`)
# for a literal module, by a proof that prem.scm generates and mm0-c checks:
#   1. gen    MODULE (an SX value datum of type Module) → claim.mm0 (def sxp_mod, theorem sxp_premises) and proof.scm
#   2. prove  the proof program, results cached per unit (ya-elab check), the MMB pruned to what sxp_premises
#             refers to (check --prune)
#   3. judge  the MMB against the joined claim cut to the same declarations (mm0-prune.scm) with mm0-c
# B is the budget, K the table exponent, ARG... function 0's arguments. --keep DIR keeps the files in DIR; --control
# claim|row is a negative control (prem.scm), for gates. It needs ya-elab, mm0-c and the repository's work/: WORK,
# else the first above the current directory, else next to ya-elab
set -euo pipefail
here=$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")
runtime=${runtime:-$here}
libraries=${libraries:-$runtime}
work=${WORK:-}
if [[ -z $work ]]; then
	d=$PWD
	while [[ $d != / && ! -f $d/work/SX/cmd/prem/lemmas.mm0 ]]; do d=$(dirname "$d"); done
	work=$([[ $d != / ]] && echo "$d/work" || realpath -m "$here/../work")
fi

usage() {
	echo 'usage: ya-prove sx-prem MODULE B K [ARG...] [--keep DIR] [--cold] [--control claim|row]' >&2
	exit 2
}
(($# >= 3)) || usage
module=$(realpath -e -- "$1")
b=$2 k=$3
shift 3
[[ $b =~ ^[0-9]+$ && $k =~ ^[0-9]+$ ]] || usage
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
keep= args=() control=-
while (($#)); do
	case $1 in
	--keep) (($# >= 2)) || usage; keep=$(realpath -m -- "$2"); shift ;;
	--cold) cache= ;;
	--control) [[ ${2-} =~ ^(claim|row)$ ]] || usage; control=$2; shift ;;
	[0-9]*) [[ $1 =~ ^[0-9]+$ ]] || usage; args+=("$1") ;;
	*) usage ;;
	esac
	shift
done
[[ -f $work/SX/cmd/prem/lemmas.mm0 ]] || { echo "sx-prem: no $work/SX/cmd/prem/lemmas.mm0" >&2; exit 2; }
if [[ -n $keep ]]; then
	mkdir -p -- "$keep"
	s=$keep
else
	s=$(mktemp -d)
	trap 'rm -rf -- "$s"' EXIT
fi
rm -f -- "$s/claim.mm0" "$s/full.mm0" "$s/joined.mm0" "$s/proof.mmb" "$s/proof.mmb.keep" "$s/proof.scm"
export RUST_MIN_STACK=67108864
lisp=$(command -v ya-elab)

now() { date +%s.%N; }
timed() {
	local name=$1 t0 status=0
	shift
	t0=$(now)
	"$@" || status=$?
	awk -v n="$name" -v a="$t0" -v b="$(now)" 'BEGIN { printf "sx-prem: time %s %.2f s\n", n, b - a }' >&2
	return "$status"
}
gen() { "$lisp" -I "$here" "$s/gen.scm" "$module" "$s" "$work/SX/cmd/prem/lemmas.mm0" "$control" "$b" "$k" ${args[@]+"${args[@]}"}; }
prove() {
	local opts=()
	[[ -z $cache ]] || opts+=(--cache "$cache")
	"$lisp" -I "$libraries" -I "$work" -I "$s" -I "$runtime" "$s/proof.scm" check --base "$s" --errors line --out "$s/proof.mmb" --prune sxp_premises "${opts[@]}" >"$s/prove.log" 2>&1 || { cat "$s/prove.log" >&2; return 1; }
}
judge() {
	"$lisp" "$runtime/mm0-join.scm" "$s/claim.mm0" "$s/full.mm0"
	"$lisp" "$runtime/mm0-prune.scm" "$s/full.mm0" "$s/proof.mmb.keep" "$s/joined.mm0" >"$s/prune.log"
	mm0-c "$s/proof.mmb" <"$s/joined.mm0" >"$s/judge.log" 2>&1 || { cat "$s/judge.log" >&2; return 1; }
}

cat >"$s/gen.scm" <<'EOF'
(import (owl toplevel) (ya sys) (sx-cmd prem))
(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (dir (cadr args))
			(src (read-file-string fs (car args)))
			(num (λ (s) (string->number s 10)))
			(r (sx-prem (car (force-ll (read-ll src))) (num (list-ref args 4)) (num (list-ref args 5)) (map num (list-tail args 6))
				(if (equal? (list-ref args 3) "-") #false (string->symbol (list-ref args 3))))))
		(if (pair? r)
			(lets ((claim (car r)) (proof (cdr r)))
				(write-file fs (string-append dir "/claim.mm0") (string->bytes (string-append "import \"" (list-ref args 2) "\";\n" claim)))
				(write-file fs (string-append dir "/proof.scm")
					(string->bytes
						(string-append "(import (owl toplevel) (core file) (core main) (core mm1) (prefix (only (SX cmd prem lemmas) F) lemmas:))\n"
							"(define P (proof-file \"claim.mm0\"))\n(import-unit P lemmas:F)\n" proof "\n(define main (proof-main P))\n")))
				0)
			(begin (write-stderr sys (string-append "sx-prem: refused: " r "\n")) 1))))
EOF
timed gen gen || { echo "sx-prem: no claim" >&2; exit 1; }
timed prove prove || { echo "sx-prem: no proof of the premises" >&2; exit 1; }
timed judge judge || { echo "sx-prem: mm0-c rejects the proof" >&2; exit 1; }
echo "sx-prem: MMB $(stat -c %s "$s/proof.mmb") bytes, joined .mm0 $(stat -c %s "$s/joined.mm0") bytes" >&2
echo OK
