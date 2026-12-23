#!/usr/bin/env bash
# The result cache under both formats of --out (core/main.scm), on a tree of 3 units:
# - MMU and MMB runs on 1 cache, in either order: each format's second run only hits and gives the
#   bytes of a run with no cache; a run with no --out hits the MMB entries
# - an entry of objects that is damaged, or malformed with its sum right, is made again; one citing a
#   theorem that is not there is an error
# - no .mmb is left where a declaration failed
# - a run killed in its last unit leaves the entries of those before it
#   elab/r111/unit-mmb.sh LISP DIR
set -euo pipefail
lisp=$(realpath "$1")
s=$2
mkdir -p "$s/t"
ln -s "$PWD"/elab/{core,mm0,out} "$s/"

fail() {
	printf 'unit MMB: %s\n' "$@" >&2
	exit 1
}

cat >"$s/model.mm0" <<'MM0'
delimiter $ ( $ $ ) $;
strict provable sort wff;
term im (p q: wff): wff;
infixr im: $->$ prec 25;
axiom ax1 (a b: wff): $ a -> b -> a $;
axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
def tw (a: wff): wff = $ a -> a $;
theorem both (a: wff) (h: $ a $): $ (a -> a) -> a -> a $;
theorem last (a b: wff) (h: $ a $): $ b -> b -> a $;
MM0
cat >"$s/t/a.scm" <<'SCM'
(define-library (t a) (import (owl toplevel) (core file)) (export F) (begin
	(define F (unit "a"))
	(delimiter F #"(" #")")
	(sort F wff strict provable)
	(term F im ((p q wff)) wff)
	(infixr F im #"->" 25)
	(axiom F ax1 ((a b wff)) #"a -> b -> a")
	(axiom F mp ((a b wff) (h1 #"a -> b") (h2 #"a")) #"b")))
SCM
cat >"$s/t/b.scm" <<'SCM'
(define-library (t b) (import (owl toplevel) (core file) (prefix (t a) a:)) (export F) (begin
	(define F (unit "b"))
	(import-unit F a:F)
	(def F tw ((a wff)) wff #"a -> a")
	(theorem F local weaken ((a b wff) (_ #"a") (h #"b")) #"a -> b" '(mp ax1 h))
	(theorem F pub both ((a wff) (h #"a")) #"(a -> a) -> a -> a" '(weaken (weaken h h) (weaken h h)))))
SCM
cat >"$s/t/c.scm" <<'SCM'
(define-library (t c) (import (owl toplevel) (core file) (prefix (t b) b:)) (export F) (begin
	(define F (unit "c"))
	(import-unit F b:F)
	(theorem F pub last ((a b wff) (h #"a")) #"b -> b -> a" '(mp ax1 (mp ax1 h)))))
SCM
printf '(import (core file) (core main) (prefix (t c) c:))\n(define P (proof-file "model.mm0"))\n(import-unit P c:F)\n(define main (proof-main P))\n' >"$s/top.scm"

# check NAME [ARG]...: the tree's check, its output in NAME.log
check() {
	local name=$1
	shift
	"$lisp" "$s/top.scm" check "$@" >"$s/$name.log" 2>&1 || fail "$name:" "$(<"$s/$name.log")"
}

counts() { grep -Fxq "cache: $2 hits, $3 misses" "$s/$1.log" || fail "$1: not $2 hits, $3 misses" "$(<"$s/$1.log")"; }

for format in mmu mmb; do check "plain-$format" --out "$s/plain.$format"; done
grep -q ' 1 shared subproofs$' "$s/plain-mmb.log" || fail 'no shared subproof' "$(<"$s/plain-mmb.log")"
for order in 'mmu mmb' 'mmb mmu'; do
	cache=$s/cache-${order% *}
	for hits in 0 3; do
		for format in $order; do
			check $format --cache "$cache" --out "$s/out.$format"
			counts $format $hits $((3 - hits))
			cmp "$s/out.$format" "$s/plain.$format" || fail "$order: a wrong .$format with $hits hits"
		done
	done
	check none --cache "$cache"
	counts none 3 0
done
echo 'unit MMB: MMU and MMB runs on 1 cache hit their own entries, in either order'

cache=$s/cache-mmb
check trace --cache "$cache" --cache-trace --out "$s/out.mmb"
key=$(awk '$1 == "cache-unit" && $2 == "c" { print $3 }' "$s/trace.log")
cp "$cache/$key" "$s/good"
# rebuilt HOW: the run on the entry changed makes it again
rebuilt() {
	! cmp -s "$cache/$key" "$s/good" || fail "$1: the entry was not changed"
	check "bad-$1" --cache "$cache" --out "$s/out.mmb"
	counts "bad-$1" 2 1
	cmp "$s/out.mmb" "$s/plain.mmb" || fail "$1: another MMB"
	cmp "$cache/$key" "$s/good" || fail "$1: another entry"
}
perl -0777 -pi -e 's/last/lost/ or die "no name in the entry"' "$cache/$key"
rebuilt flipped
truncate -s 40 "$cache/$key"
rebuilt truncated
changes=(missing name kind sort short atom chunk improper ref-op ref-name no-refs nargs ret data zero statement body vars hyps)
for how in "${changes[@]}"; do
	"$lisp" elab/r111/alter-entry.scm "$cache" "$key" "$how"
	rebuilt "$how"
done
"$lisp" elab/r111/alter-entry.scm "$cache" "$key" cites
code=0
"$lisp" "$s/top.scm" check --cache "$cache" --out "$s/out.mmb" >"$s/cites.log" 2>&1 || code=$?
[[ $code == 1 && ! -e $s/out.mmb ]] &&
	grep -q "^out: .*out.mmb not written: last: not a .*: nowhere; last is from the result cache $cache: run with no cache, or delete that directory to have it made again$" "$s/cites.log" ||
	fail "cites: exit $code" "$(<"$s/cites.log")"
check cites-none --out "$s/out.mmb"
cmp "$s/out.mmb" "$s/plain.mmb" || fail 'cites, with no cache: another MMB'
echo "unit MMB: a damaged entry and ${#changes[@]} malformed ones are made again, 1 citing nothing is an error that names the cache"

cp "$s/t/c.scm" "$s/c.scm"
sed -i -e "s/'(mp ax1 (mp ax1 h))/(proof (by hang))/" -e 's/^\t(theorem F pub last/\t(tactic F hang (λ (goal ctx args cert) (let loop () (loop))))\n&/' "$s/t/c.scm"
for jobs in 1 3; do
	cache=$s/cache-killed-$jobs
	YA_LISP_JOBS=$jobs "$lisp" "$s/top.scm" check --cache "$cache" --out "$s/out.mmb" >"$s/killed.log" 2>&1 &
	pid=$!
	for ((i = 0; i < 600; i++)); do
		(($(find "$cache/elab/unit" -type f ! -name '.*' 2>/dev/null | wc -l) < 2)) && kill -0 "$pid" 2>/dev/null || break
		sleep 0.1
	done
	kill -9 "$pid" || fail "killed: the run ended" "$(<"$s/killed.log")"
	wait "$pid" 2>/dev/null || true
	cp "$s/t/c.scm" "$s/hang.scm"
	cp "$s/c.scm" "$s/t/c.scm"
	check resumed --cache "$cache" --out "$s/out.mmb"
	counts resumed 2 1
	cmp "$s/out.mmb" "$s/plain.mmb" || fail 'resumed: another MMB'
	cp "$s/hang.scm" "$s/t/c.scm"
done
cp "$s/c.scm" "$s/t/c.scm"
cache=$s/cache-mmb
echo 'unit MMB: a run killed in its last unit leaves the entries of the others'

sed -i "s/'(mp ax1 (mp ax1 h))/'(mp ax1 h)/" "$s/t/c.scm"
echo stale >"$s/failed.mmb"
for jobs in 1 3; do
	code=0
	YA_LISP_JOBS=$jobs "$lisp" "$s/top.scm" check --cache "$cache" --out "$s/failed.mmb" >"$s/failed.log" 2>&1 || code=$?
	[[ $code == 1 && ! -e $s/failed.mmb ]] && grep -q 'failed.mmb not written, 1 errors$' "$s/failed.log" || fail "a failed theorem: exit $code" "$(<"$s/failed.log")"
done
echo 'unit MMB: a failed theorem leaves no .mmb'
