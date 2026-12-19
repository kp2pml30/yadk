# `ya-prove sx`, which ya-elab/prove.sh runs: a certifying run of an SX function. RUNNER is a library
# under work/ whose `cmd` says the function, its program and export unit and how its result is
# written (stage.scm). The run is untrusted; the output file is written from the theorem
# `sx_cmd_result: F IN = OUT` that mm0-c accepts, refused when it differs from the run's:
#   1. run    F on the values of IN in ya-lisp (stage.scm): the claim .mm0 and the proof program
#   2. prove  the claim by (SX eval eval) over the export unit, results cached per unit (ya-elab check),
#             the MMB pruned to what sx_cmd_result refers to (check --prune)
#   3. judge  the MMB against the joined claim cut to the same declarations (mm0-prune.scm) with mm0-c
#   4. read   the output back from the joined .mm0 (extract.scm) and write OUT
# --keep DIR keeps claim.mm0, joined.mm0, proof.mmb and the logs in DIR; --control C is a negative
# control (stage.scm), for gates; --cold as for ya-prove. It needs ya-elab and mm0-c
set -euo pipefail
runtime=${runtime:-$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")}
libraries=${libraries:-$runtime}

usage() {
	echo 'usage: ya-prove sx RUNNER.scm IN OUT [--keep DIR] [--cold] [--control out|result|differ|input]' >&2
	exit 2
}
(($# >= 3)) || usage
runner=$(realpath -e -- "$1")
in=$(realpath -e -- "$2")
out=$(realpath -m -- "$3")
shift 3
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
keep= control=
while (($#)); do
	case $1 in
	--keep) (($# >= 2)) || usage; keep=$(realpath -m -- "$2"); shift ;;
	--cold) cache= ;;
	--control) [[ ${2-} =~ ^(out|result|differ|input)$ ]] || usage; control=$2; shift ;;
	*) usage ;;
	esac
	shift
done
work=$runner
while [[ $work != / && ! ( $(basename "$work") == work && -d $(dirname "$work")/ya-elab ) ]]; do work=$(dirname "$work"); done
[[ $work != / ]] || { echo "sx: $runner is not under a work/ directory" >&2; exit 2; }
rel=${runner#"$work"/}
rel=${rel%.scm}
[[ $rel =~ ^[A-Za-z0-9_.+/-]+$ ]] || { echo "sx: not a library name: $rel" >&2; exit 2; }
lib=${rel//\// }
if [[ -n $keep ]]; then
	mkdir -p -- "$keep"
	s=$keep
else
	s=$(mktemp -d)
	trap 'rm -rf -- "$s"' EXIT
fi
rm -f -- "$s/claim.mm0" "$s/full.mm0" "$s/joined.mm0" "$s/proof.mmb" "$s/proof.mmb.keep" "$s/untrusted.out" "$s/request"
export RUST_MIN_STACK=67108864
lisp=$(command -v ya-elab)

now() { date +%s.%N; }
# timed NAME COMMAND...: COMMAND, its time on stderr as NAME
timed() {
	local name=$1 t0 status=0
	shift
	t0=$(now)
	"$@" || status=$?
	awk -v n="$name" -v a="$t0" -v b="$(now)" 'BEGIN { printf "sx: time %s %.2f s\n", n, b - a }' >&2
	return "$status"
}
run() { "$lisp" -I "$runtime" -I "$work" "$s/stage.scm" "$in" "$s" "$work" ${control:+"$control"}; }
prove() {
	local opts=()
	[[ -z $cache ]] || opts+=(--cache "$cache")
	"$lisp" -I "$libraries" -I "$work" -I "$s" -I "$runtime" "$s/proof.scm" check --base "$s" --errors line --out "$s/proof.mmb" --prune sx_cmd_result "${opts[@]}" >"$s/prove.log" 2>&1 || { cat "$s/prove.log" >&2; return 1; }
}
judge() {
	"$lisp" "$runtime/mm0-join.scm" "$s/claim.mm0" "$s/full.mm0"
	"$lisp" "$runtime/mm0-prune.scm" "$s/full.mm0" "$s/proof.mmb.keep" "$s/joined.mm0" >"$s/prune.log"
	mm0-c "$s/proof.mmb" <"$s/joined.mm0" >"$s/judge.log" 2>&1 || { cat "$s/judge.log" >&2; return 1; }
}
read_back() {
	mapfile -t request <"$s/request"
	"$lisp" -I "$runtime" "$runtime/sx-cmd/extract.scm" "$s/joined.mm0" "${request[0]}" "${request[1]}" "$in" "$s/untrusted.out" "$out"
}

printf '(import (owl toplevel) (sx-cmd stage) (only (%s) cmd))\n(define (main sys) (sx-stage sys cmd))\n' "$lib" >"$s/stage.scm"
timed run run || { echo "sx: the run failed" >&2; exit 1; }
timed prove prove || { echo "sx: no proof of the claim" >&2; exit 1; }
timed judge judge || { echo "sx: mm0-c rejects the proof" >&2; exit 1; }
timed read read_back || { echo "sx: nothing written" >&2; exit 1; }
echo "sx: MMB $(stat -c %s "$s/proof.mmb") bytes, joined .mm0 $(stat -c %s "$s/joined.mm0") bytes" >&2
echo OK
