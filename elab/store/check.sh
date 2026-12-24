#!/usr/bin/env bash
# The E8.4 gate: ya-lisp's own gate (VM, entry with the C store's errors, fixed point, tests),
# ya-lisp against its meaning, the prototype's 120-goal workload on the C store against the
# prototype's totals, the same goals on the C store and the reference in lockstep, split over
# processes, randomized small cases, random definitions up to a refused one, and the C store's
# metavariable limit
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash elab/store/check.sh
fi

bash bootstrap/lisp/check.sh
bash frontend/lisp/check.sh
bash elab/store/lifetime.sh
package=$(nix build --no-link --print-out-paths .#ya-lisp)
lisp=$package/bin/ya-lisp
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

goals=120
python3 elab/store/gen.py "$goals" "$scratch/env.sexp"

start=$SECONDS
"$lisp" elab/store/agree.scm "$scratch/env.sexp" 0 "$goals" c >"$scratch/c.log" &
c=$!
# 3 goals per process: the reference takes ~0.2 ms per proof node
seq 0 3 $((goals - 1)) | xargs -P "$(nproc)" -I{} sh -c \
	'"$1" elab/store/agree.scm "$2" "$3" $(($3 + 3 < $4 ? $3 + 3 : $4)) both >"$5/both-$3.log" 2>&1' \
	_ "$lisp" "$scratch/env.sexp" {} "$goals" "$scratch" || {
	cat "$scratch"/both-*.log
	exit 1
}
wait "$c" || {
	cat "$scratch/c.log"
	exit 1
}
cat "$scratch/c.log"
# every goal was compared and nothing disagreed
cat "$scratch"/both-*.log | awk -v goals="$goals" '
	/^agree: / { compared += $5 - $3; bad += $NF }
	END {
		printf "agree: %d of %d goals on both stores, %d disagreements\n", compared, goals, bad
		exit !(compared == goals && bad == 0)
	}'
echo "store: workload took $((SECONDS - start)) s"

"$lisp" elab/store/cases.scm 2000 20261210

# both stores refuse the same definition for the same reason; a term prints as another in each. Each reason comes up
defines() { "$lisp" elab/store/defines.scm "$1" "$2" 2>&1 | sed 's/\(a metavariable:\) .*/\1/' || true; }
for seed in $(seq 400); do
	defines c "$seed" >"$scratch/defines.c"
	defines reference "$seed" >"$scratch/defines.reference"
	diff "$scratch/defines.c" "$scratch/defines.reference" >&2 || { echo "defines: the stores differ, seed $seed" >&2; exit 1; }
	tail -n 1 "$scratch/defines.c"
done >"$scratch/defines"
for why in 'define: a head defined already' 'define: a definition with a metavariable' 'define: a definition that mentions its head' \
	'define: a head an earlier definition mentions' 'close: a head defined already' 'close: a head an earlier definition mentions'; do
	n=$(grep -c "^error: store-$why:" "$scratch/defines") || { echo "defines: no store-$why" >&2; exit 1; }
	echo "defines: $n refused, store-$why"
done

# metavariable indices are fixnums: the 2^24th is the last
code=0
"$lisp" elab/store/metas.scm 2>"$scratch/metas.err" || code=$?
[[ $code == 1 && $(<"$scratch/metas.err") == $'the 2^24th metavariable: (0 0 16777216 16777216)\nerror: store-fresh: more than 16777216 metavariables: (#<userdata> . 2)' ]] || {
	echo "metas: $code" >&2
	cat "$scratch/metas.err" >&2
	exit 1
}
# an unfolding's dummy past the last index: refused by store-unify naming the state, as the reference
code=0
"$lisp" elab/store/metas-unfold.scm 2>"$scratch/metas-unfold.err" || code=$?
[[ $code == 1 && $(<"$scratch/metas-unfold.err") == $'metavariables: (0 0 16777216 16777222)\nerror: store-unify: more than 16777216 metavariables: (#<userdata> . 9)' ]] || {
	echo "metas-unfold: $code" >&2
	cat "$scratch/metas-unfold.err" >&2
	exit 1
}
echo OK
