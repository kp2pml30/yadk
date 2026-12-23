# `ya-prove sx`, which elab/prove.sh runs: a certifying run of an SX function. RUNNER is a library
# of a root (roots.sh) whose `cmd` says the function, its program and export unit and how its result is
# written (stage.scm). The run is untrusted; the output file is written from the theorem
# `sx_cmd_result: F IN = OUT` that mm0-c accepts, refused when it differs from the run's:
#   1. run    F on the values of IN in ya-lisp (stage.scm): the claim .mm0 and the proof program
#   2. prove  the claim by (bootstrap sx eval eval) over the export unit, results cached per unit (ya-elab check),
#             the MMB pruned to what the claim's theorems refer to (check --prune)
#   3. judge  the MMB with mm0-c against the claim joined with the shipped .mm0 files (the roots next to
#             this ya-elab, not RUNNER's) and cut to the MMB's declarations (mm0-prune.scm)
#   4. read   the output back from the judged .mm0 (extract.scm, which checks it against the shipped
#             files itself) and write OUT, by a rename
# --keep DIR keeps claim.mm0, joined.mm0, proof.mmb and the logs in DIR, 1 run at a time; --control C is
# a negative control (stage.scm), for gates; --cold as for ya-prove; --strip writes the MMB without its
# index (names for debuggers), which mm0-c judges the same; --unit PATH, a path under a root of RUNNER's tree
# without extension, writes the claim and its proof as the unit PATH (unit.sh) once OUT is written. It needs
# ya-elab and mm0-c. YA_PROVE_PROGRESS=N reports to prove.log each N theorems proven (check --progress).
# YA_LISP_JOBS=N, 4 unless set, threads elaborate the units and prove the generated theorems, which the
# result cache keeps as each batch of them ends: a run that was killed goes on there when it is started again.
# --long runs it in a systemd scope of its own with at most YA_PROVE_MEMORY, 16G unless set, and no
# swap, so that running out of memory ends this run only; INT, TERM or HUP to this script stops the scope
set -euo pipefail
args=("$@")
driver=$(realpath "$(dirname "${BASH_SOURCE[0]}")")
spec=$(realpath "$driver/../..")
runtime=${runtime:-$spec/elab}
libraries=${libraries:-$runtime}
# shellcheck source=../../elab/roots.sh
source "$runtime/roots.sh"
me=sx
# shellcheck source=steps.sh
source "$driver/steps.sh"

usage() {
	echo 'usage: ya-prove sx RUNNER.scm IN OUT [--keep DIR] [--cold] [--strip] [--control out|result|differ|input] [--unit PATH] [--long]' >&2
	exit 2
}
(($# >= 3)) || usage
runner=$(realpath -e -- "$1")
in=$(realpath -e -- "$2")
out=$(realpath -m -- "$3")
shift 3
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
keep= control= unit= strip= long=
while (($#)); do
	case $1 in
	--strip) strip=--strip ;;
	--keep) (($# >= 2)) || usage; keep=$(realpath -m -- "$2"); shift ;;
	--unit) (($# >= 2)) || usage; unit=$(realpath -m -- "$2"); shift ;;
	--cold) cache= ;;
	--long) long=1 ;;
	--control) [[ ${2-} =~ ^(out|result|differ|input)$ ]] || usage; control=$2; shift ;;
	*) usage ;;
	esac
	shift
done
[[ -f $spec/bootstrap/sx/eval/lemmas.mm0 ]] || { echo "sx: no shipped .mm0 files in $spec" >&2; exit 2; }
tree=$(source_tree "$runner") || { echo "sx: $runner is not in a root of a tree (roots.sh)" >&2; exit 2; }
rel=${runner#"$tree"/}
rel=${rel%.scm}
[[ $rel =~ ^[A-Za-z0-9_.+/-]+$ ]] || { echo "sx: not a library name: $rel" >&2; exit 2; }
lib=${rel//\// }
if [[ -n $long && -z ${YA_PROVE_SCOPE:-} ]]; then
	[[ -n $cache ]] || { echo 'sx: --long needs the result cache, not --cold' >&2; exit 2; }
	scope=ya-prove-sx-$$-$(date +%s).scope
	# leave STATUS: the end of this process, which leaves nothing of the scope
	leave() {
		trap '' INT TERM HUP
		systemctl --user stop "$scope" 2>/dev/null || true
		! killed "$1" || echo "sx: ended by signal $(($1 - 128)); the same command goes on with the theorems in $cache" >&2
		exit "$1"
	}
	# stopped STATUS: leave, by a signal, once the scope, which may not be made yet, is stopped
	stopped() {
		trap '' INT TERM HUP
		until systemctl --user stop "$scope" 2>/dev/null; do
			kill -0 %1 2>/dev/null || break
			sleep 0.05
		done
		leave "$1"
	}
	trap 'stopped 130' INT
	trap 'stopped 143' TERM
	trap 'stopped 129' HUP
	YA_PROVE_SCOPE=1 systemd-run --user --scope --quiet --collect --unit="$scope" -p "MemoryMax=${YA_PROVE_MEMORY:-16G}" -p MemorySwapMax=0 -p TimeoutStopSec=10 -- bash "$0" "${args[@]}" &
	status=0
	wait "$!" || status=$?
	leave "$status"
fi
tmp= s=
# clean: the end of a run, which no signal cuts off
clean() {
	trap '' INT TERM HUP
	[[ -z $tmp ]] || rm -f -- "$tmp"
	[[ -n $keep || -z $s ]] || rm -rf -- "$s"
}
trap clean EXIT
[[ -z $keep ]] || hold_dir "$keep"
[[ -z $cache ]] || hold_cache "$cache"
rm -f -- "$out"
tmp=$(mktemp "$out.XXXXXX")
if [[ -n $keep ]]; then
	s=$keep
	rm -f -- "$s/claim.mm0" "$s/trusted.mm0" "$s/full.mm0" "$s/joined.mm0" "$s/proof.mmb" "$s/proof.mmb.keep" "$s/untrusted.out" "$s/request" "$s/honest/proof.mmb" "$s/control.mm0"
else
	s=$(mktemp -d)
fi
export RUST_MIN_STACK=67108864
# a cold run elaborates a unit per thread, each with its own heap: at the 16 cores' default ex's premises took 10.5 GB
export YA_LISP_JOBS=${YA_LISP_JOBS:-4}
lisp=$(command -v ya-elab)

# the steps run where set -e does not hold (timed's caller tests them): each status is tested
run() { "$lisp" -I "$runtime" -I "$tree" -I "$spec" "$s/stage.scm" "$in" "$s" "$tree" ${control:+"$control"}; }
# theorems CLAIM: the names of its own, for --prune
theorems() { grep -oE '^theorem sx_cmd_[A-Za-z0-9]+' "$1" | cut -d ' ' -f 2 | paste -sd ,; }
prove() {
	local opts=() status=0 names
	names=$(theorems "$s/claim.mm0") || return
	[[ -z $cache ]] || opts+=(--cache "$cache")
	[[ -z $strip ]] || opts+=(--strip)
	[[ -z ${YA_PROVE_PROGRESS:-} ]] || opts+=(--progress "$YA_PROVE_PROGRESS")
	"$lisp" -I "$libraries" -I "$tree" -I "$s" -I "$runtime" -I "$spec" "$s/proof.scm" check --base "$s" --errors line --out "$s/proof.mmb" --prune "$names" "${opts[@]}" >"$s/prove.log" 2>&1 || status=$?
	((status == 0)) || cat "$s/prove.log" >&2
	return "$status"
}
judge() {
	local status=0
	join_trusted || return
	"$lisp" "$runtime/mm0-prune.scm" "$s/full.mm0" "$s/proof.mmb.keep" "$s/joined.mm0" >"$s/prune.log" || return
	mm0-c "$s/proof.mmb" <"$s/joined.mm0" >"$s/judge.log" 2>&1 || status=$?
	((status == 0)) || cat "$s/judge.log" >&2
	return "$status"
}
# join_trusted: trusted.mm0, the claim importing the shipped files, and full.mm0 joined of it
join_trusted() {
	local claim
	claim=$(<"$s/claim.mm0") || return 1
	printf '%s\n' "${claim//\"$tree\//\"$spec/}" >"$s/trusted.mm0" || return 1
	"$lisp" "$runtime/mm0-join.scm" "$s/trusted.mm0" "$s/full.mm0"
}
# a control the prover refused (out, result): the honest run's MMB judged by mm0-c against the control's
# claim, cut as that MMB: status 0 when mm0-c rejects
control_judge() {
	local opts=()
	[[ -z $cache ]] || opts+=(--cache "$cache")
	[[ -z $strip ]] || opts+=(--strip)
	mkdir -p -- "$s/honest" || return 1
	"$lisp" -I "$runtime" -I "$tree" -I "$spec" "$s/stage.scm" "$in" "$s/honest" "$tree" || return 1
	"$lisp" -I "$libraries" -I "$tree" -I "$s/honest" -I "$runtime" -I "$spec" "$s/honest/proof.scm" check --base "$s/honest" --errors line --out "$s/honest/proof.mmb" --prune "$(theorems "$s/honest/claim.mm0")" "${opts[@]}" >"$s/honest/prove.log" 2>&1 || { cat "$s/honest/prove.log" >&2; return 1; }
	join_trusted || return 1
	"$lisp" "$runtime/mm0-prune.scm" "$s/full.mm0" "$s/honest/proof.mmb.keep" "$s/control.mm0" >"$s/prune.log" || return 1
	if mm0-c "$s/honest/proof.mmb" <"$s/control.mm0" >"$s/judge.log" 2>&1; then
		echo "sx: mm0-c accepts the control" >&2
		return 1
	fi
	cat "$s/judge.log" >&2
}
read_back() {
	local request
	mapfile -t request <"$s/request" || return 1
	((${#request[@]} == 2)) || return 1
	"$lisp" -I "$runtime" -I "$spec" "$driver/extract.scm" "$s/joined.mm0" "$s/trusted.mm0" "$spec" "${request[0]}" "${request[1]}" "$in" "$s/untrusted.out" "$tmp" || return
	mv -f -- "$tmp" "$out" || return 1
}

printf '(import (owl toplevel) (cmd driver stage) (only (%s) cmd))\n(define (main sys) (sx-stage sys cmd))\n' "$lib" >"$s/stage.scm"
timed run run || give_up $? "the run failed"
status=0
timed prove prove || status=$?
if ((status != 0)); then
	if ! killed "$status" && [[ $control == out || $control == result ]]; then
		timed control control_judge && echo "sx: control: mm0-c rejects the claim with the honest proofs" >&2
	fi
	give_up "$status" "no proof of the claim"
fi
timed judge judge || give_up $? "mm0-c does not accept the proof"
timed read read_back || give_up $? "nothing written"
if [[ -n $unit ]]; then
	# shellcheck source=unit.sh
	source "$driver/unit.sh"
	write_unit "$s" "$tree" "$unit" || { echo "sx: the unit $unit not written" >&2; exit 1; }
	echo "sx: unit $unit.scm, $unit.mm0" >&2
fi
echo "sx: MMB $(stat -c %s "$s/proof.mmb") bytes, joined .mm0 $(stat -c %s "$s/joined.mm0") bytes" >&2
echo OK
