#!/usr/bin/env bash
# Simplify on the real logic library: discover and replay certificates, reject bad configurations
# and proofs, and check that the unit importing the tactic replays from the cache.
# Usage: simplify.sh YA-LISP SCRATCH
set -euo pipefail
export YA_LISP_JOBS=1
lisp=$(realpath "$1")
s=$(realpath "$2")/simplify
cd "$(dirname "$0")/../.."
fixtures=ya-elab/tests/simplify
tree=$s/tree
mkdir -p "$tree/t"
ln -s "$PWD"/ya-elab/{core,mm0,out} "$PWD/work/R0.2b" "$tree/"
cp "$fixtures/main.scm" "$tree/main.scm"
cp "$fixtures/setup.scm" "$tree/t/setup.scm"
cp "$fixtures/consumer.scm" "$tree/t/consumer.scm"

fail() {
	printf 'simplify: %s\n' "$@" >&2
	exit 1
}

check() {
	local name=$1
	shift
	log=$s/$name.log
	code=0
	"$lisp" "$tree/main.scm" check "$@" >"$log" 2>&1 || code=$?
}

for run in cold warm; do
	check "$run" --cache "$s/cache" --cache-trace --out "$s/$run.mmb"
	[[ $code == 0 ]] || fail "$run: exit $code" "$(<"$log")"
	if [[ $run == cold ]]; then state=miss; else state=hit; fi
	grep -qE "^cache-unit simplify/consumer .+ $state\$" "$log" || fail "consumer: not a cache $state" "$(<"$log")"
done
cmp "$s/cold.mmb" "$s/warm.mmb" || fail 'warm MMB differs'

printf '\n# A consumer-only edit.\n' >>"$tree/t/consumer.scm"
check edited --cache "$s/cache" --cache-trace --out "$s/edited.mmb"
[[ $code == 0 ]] || fail "edited: exit $code" "$(<"$log")"
grep -qE '^cache-unit simplify/setup .+ hit$' "$log" || fail 'edited: setup did not hit' "$(<"$log")"
grep -qE '^cache-unit simplify/consumer .+ miss$' "$log" || fail 'edited: consumer did not miss' "$(<"$log")"
cmp "$s/cold.mmb" "$s/edited.mmb" || fail 'edited MMB differs'
check ref --store ref --out "$s/ref.mmb"
[[ $code == 0 ]] || fail "ref: exit $code" "$(<"$log")"
cmp "$s/cold.mmb" "$s/ref.mmb" || fail 'ref MMB differs'
mm0-c "$s/cold.mmb" <"$tree/R0.2b/basis/set.mm0" >"$s/mm0-c.log" 2>&1 || fail "mm0-c: exit $?" "$(<"$s/mm0-c.log")"

# Every failed proof/configuration must remove a preexisting output file.
reject() {
	local name=$1
	echo stale >"$s/$name.mmb"
	check "$name" --out "$s/$name.mmb" --errors sexp
	[[ $code == 1 && ! -e $s/$name.mmb ]] || fail "$name: exit $code or output left behind" "$(<"$log")"
}

error() {
	grep -F "(error (kind $1)" "$log" | grep -F "(decl $2)" | grep -F -- "$3" >/dev/null ||
		fail "$2: missing $1 diagnostic: $3" "$(<"$log")"
}

cp "$fixtures/bad.scm" "$tree/t/consumer.scm"
reject proofs
error uncertified discovery '(cert ((left (1) anidm) (left (2) anidm) (left () anidm) (right () oridm)))'
error uncertified discover_rev '(cert ((left () (rev k)) (right () h)))'
error uncertified order_h '(cert ((left () h)))'
error uncertified order_k '(cert ((left () k)))'
error stale malformed 'malformed certificate'
error stale disabled 'certificate rule is not enabled'
error stale mismatch 'certificate rewrite does not match or change the term'
error stale incomplete 'certificate sides are unequal'
error uncertified discover_unfold '(cert ((left (1 1) (unfold wb simp_twice)) (left (1 1) (unfold wb simp_swap)) (left (1 1) anidm) (right (1 2) (unfold wb simp_truth))))'
error tactic unfold_expanding 'step limit exhausted (4)'
error stale unfold_malformed 'malformed certificate'
error stale unfold_reversed 'malformed certificate'
error stale unfold_disabled 'certificate rule is not enabled'
error stale unfold_mismatch 'certificate rewrite does not match or change the term'
error stale unfold_incomplete 'certificate sides are unequal'
error stale unfold_opaque_parent 'missing congruence for wb / wb'
error tactic unfold_extra 'not a local rewrite'
error stale unfold_shadow 'local fact shadows configured proof Lbiid'
error tactic loop 'step limit exhausted (4) at rule h after rule (rev h)'
error tactic missing 'missing congruence'
error stale missing_cert 'missing congruence'
error tactic unequal 'unequal normal forms'
error tactic bad_local 'unknown local rewrite'
error tactic collision 'shadow'
error tactic refl_collision 'shadow'
error stale helper_collision 'shadow'

# Discovery takes three steps on the left and one on the right. A budget of three, shared by
# both sides, must reject the very same proof that reported a certificate with a budget of four.
sed 's/simp-rules 4))/simp-rules 3))/' "$fixtures/setup.scm" >"$tree/t/setup.scm"
reject limit
error tactic discovery 'step limit exhausted'
error tactic discover_unfold 'step limit exhausted (3) at rule (unfold wb simp_truth)'

cp "$fixtures/consumer.scm" "$tree/t/consumer.scm"
reject replay_limit
error stale simp_unfold_mixed 'step limit exhausted (3) at rule (unfold wb simp_truth)'

# With no invocation of simplify, invalid rule setups must still fail at the generator.
sed '/^[[:space:]]*(theorem F /,$d' "$fixtures/bad.scm" >"$tree/t/consumer.scm"
printf '))\n' >>"$tree/t/consumer.scm"
sed '/^[[:space:]]*(theorem F /,$d' "$fixtures/setup.scm" >"$s/unused.scm"
printf '))\n' >>"$s/unused.scm"
for rule in does_not_exist noteqi notnot df_tru Lid; do
	sed "s/anidm oridm (rev notnot)/$rule/" "$s/unused.scm" >"$tree/t/setup.scm"
	reject invalid
	case $rule in
	does_not_exist) error syntax generate 'unknown rewrite theorem' ;;
	noteqi) error syntax generate 'rewrite theorem has premises' ;;
	notnot) error syntax generate 'rewrite theorem has a bare variable on the left side' ;;
	Lid) error syntax generate 'rewrite theorem has no configured relation' ;;
	df_tru) error syntax generate 'rewrite binder is not determined by the left side' ;;
	esac
done
while IFS='|' read -r rule diagnostic; do
	sed "s/anidm oridm (rev notnot)/$rule/" "$s/unused.scm" >"$tree/t/setup.scm"
	reject invalid_unfold
	error syntax generate "$diagnostic"
done <<'EOF'
(unfold wb)|not an unfold rule
(unfold missing wa)|unfold rule has no configured relation
(unfold wb missing)|unfold rule requires a transparent definition
(unfold wb wtru)|unfold rule requires a transparent definition
(unfold wb weu)|unfold definition uses a dummy binder
(unfold wb wex)|unfold definition uses bound or dependent syntax
(unfold weq wa)|unfold definition has the wrong return sort
(unfold wb simp_fst)|unfold definition projects a parameter; use a rewrite theorem for simp_fst
EOF

# A generated theorem can have duplicate binder names. Its apparent symmetry signature
# must not reach explicit instantiation during a right-side unfold.
cat >"$s/badsym.scm" <<'EOF'
		(generate F (lambda (env param)
			'((local (theorem badsym ((reg a wff ()) (reg a wff ()))
				((h (wb a (wtru)))) (wb (wtru) a)) (bicom h)))))
EOF
sed -e "/(import-unit F logic:F)/r $s/badsym.scm" \
	-e 's/(wb Lbiid bicom bitr)/(wb Lbiid badsym bitr)/' "$fixtures/setup.scm" >"$tree/t/setup.scm"
cp "$fixtures/consumer.scm" "$tree/t/consumer.scm"
reject duplicate_binders
error syntax generate 'simplify: wrong signature for proof combinator badsym'

# oreqi is a real congruence for disjunction, but does not justify lifting through wn.
sed 's/(wb wn noteqi wb)/(wb wn oreqi wb)/' "$s/unused.scm" >"$tree/t/setup.scm"
reject congruence
error syntax generate 'simplify: wrong signature for proof combinator oreqi'

sed 's/(generate F check-simplify)/(generate F (lambda (env param) 42))/' "$s/unused.scm" >"$tree/t/setup.scm"
reject generator
error syntax generate 'a generator returns ((VIS DECL PROOF) ...), not 42'

echo 'simplify: certificates discovered and replayed, bad proofs and setups rejected; mm0-c, ref and warm consumer agree'
