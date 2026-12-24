#!/usr/bin/env bash
set -euo pipefail
lisp=$(realpath "$1")
s=$2
mkdir -p "$s/t"
ln -s "$PWD"/elab/{core,mm0,out} "$s/"
printf 'provable sort wff;\n' >"$s/model.mm0"
printf '(define-library (t a) (import (owl toplevel) (core file)) (export F) (begin (define F (unit "a")) (sort F wff provable)))\n' >"$s/t/a.scm"
printf '(define-library (t b) (import (owl toplevel) (core file) (prefix (t a) a:)) (export F) (begin (define F (unit "b")) (import-unit F a:F)))\n' >"$s/t/b.scm"
printf '(define-library (t c) (import (owl toplevel) (core file)) (export F) (begin (define F (unit "c"))))\n' >"$s/t/c.scm"
printf '(import (core file) (core main) (prefix (t b) b:) (prefix (t c) c:))\n(define P (proof-file "model.mm0"))\n(import-unit P b:F)\n(import-unit P c:F)\n(define main (proof-main P))\n' >"$s/top.scm"
for run in cold warm; do
	"$lisp" "$s/top.scm" check --cache "$s/cache" --out "$s/$run.mmu" >"$s/$run.log"
done
grep -Fx 'cache: 3 hits, 0 misses' "$s/warm.log"
cmp "$s/cold.mmu" "$s/warm.mmu"
memos=("$s/cache/mm0/"*)
[[ ${#memos[@]} == 1 ]]
cp "${memos[0]}" "$s/good.memo"
perl -0777 -pi -e 's/wff/bad/ or die "missing sort in parsed model"' "${memos[0]}"
"$lisp" "$s/top.scm" check --cache "$s/cache" --out "$s/repaired.mmu" >"$s/repaired.log"
cmp "$s/good.memo" "${memos[0]}"
cmp "$s/cold.mmu" "$s/repaired.mmu"
cp "$lisp" "$s/other-vm"
chmod u+w "$s/other-vm"
printf 'different native build' >>"$s/other-vm"
"$s/other-vm" "$s/top.scm" check --store c --cache "$s/cache" --out "$s/native.mmu" >"$s/native.log"
grep -Fx 'cache: 0 hits, 3 misses' "$s/native.log"
cmp "$s/native.mmu" "$s/cold.mmu"
printf '\n' >>"$s/t/a.scm"
"$lisp" "$s/top.scm" check --cache "$s/cache" --cache-trace --out "$s/edit.mmu" >"$s/edit.log"
grep -Fx 'cache: 2 hits, 1 misses' "$s/edit.log"
grep -Eq '^cache-unit a [^ ]+ miss$' "$s/edit.log"
cmp "$s/cold.mmu" "$s/edit.mmu"
root=$s/cache/elab/unit/00/00
mkdir -p "$root"
old=$root/$(printf '%048d' 0)
orphan=$s/cache/elab/imports/00/00/$(printf '%048d' 1)
mkdir -p "${orphan%/*}"
truncate -s 2M "$old" "$orphan"
touch -d '2 days ago' "$orphan"
touch -d '2 days ago' "$root/.tmp.123456789abcdef0"
touch -d '2 hours ago' "$old"
touch "$root/.tmp.0123456789abcdef"
hot=$s/cache/$(awk '$1 == "cache-unit" && $2 == "c" {print $3}' "$s/edit.log")
touch -d '3 days ago' "$hot"
YA_ELAB_CACHE_MIB=1 "$lisp" "$s/top.scm" check --cache "$s/cache" --out "$s/swept.mmu" >"$s/sweep.log" 2>"$s/sweep.err"
# of the 2 entries over the limit only $old is of the last day
grep -Fx "cache $s/cache: over its limit of 1 MiB, so 1 entries of the last day are gone, 2048 KiB" "$s/sweep.err"
[[ ! -e $old && ! -e $root/.tmp.123456789abcdef0 && -e $root/.tmp.0123456789abcdef ]] || { echo 'cache sweep did not respect size and temp age' >&2; exit 1; }
[[ ! -e $orphan ]] || { echo 'orphaned import memo escaped budget' >&2; exit 1; }
[[ -f $hot ]] || { echo 'evicted a just-read unit before a stale entry' >&2; exit 1; }
cmp "$s/swept.mmu" "$s/cold.mmu"
touch -d '2 days ago' "$root/.tmp.123456789abcdef0"
# as if the last sweep had ended in 1970: the next takes 16 runs and 10 minutes
printf '\0\0\0\0\0\0\0\0' | dd of="$s/cache/elab/unit/.sweep-count" bs=1 seek=16 conv=notrunc status=none
for ((i=1; i<=16; i++)); do
	YA_ELAB_CACHE_MIB=1 "$lisp" "$s/top.scm" check --cache "$s/cache" >"$s/period.log"
	if (( i < 16 )); then [[ -e $root/.tmp.123456789abcdef0 ]] || { echo 'swept before the interval elapsed' >&2; exit 1; }; fi
done
[[ ! -e $root/.tmp.123456789abcdef0 ]] || { echo 'scheduled sweep did not run' >&2; exit 1; }
# Without a limit nothing goes, even at a sweep, which is due when the limit is another than at the last one
truncate -s 2M "$old"
touch -d '9 days ago' "$old" "$root/.tmp.123456789abcdef0"
"$lisp" "$s/top.scm" check --cache "$s/cache" >"$s/share.log" 2>"$s/share.err"
[[ -e $old && ! -e $root/.tmp.123456789abcdef0 && ! -s $s/share.err ]] || { echo 'the default limit deletes entries' >&2; exit 1; }
# A library may construct F as plain data without importing the elaborator.
mkdir -p "$s/source/core" "$s/source/t"
cp "$PWD"/elab/core/*.scm "$s/source/core/"
cp "$s/model.mm0" "$s/source/"
printf '(define-library (t data) (import (owl toplevel)) (export F) (begin (define F (put empty (quote name) "data"))))\n' >"$s/source/t/data.scm"
printf '(import (core file) (core main) (prefix (t data) d:))\n(define P (proof-file "model.mm0"))\n(import-unit P d:F)\n(define main (proof-main P))\n' >"$s/source/top.scm"
for run in first changed; do
	printf '\n' >>"$s/source/core/elab.scm"
	"$lisp" -I "$s/source" -I "$PWD/elab" "$s/source/top.scm" check --cache "$s/parser-cache" >"$s/$run.log"
	grep -Fxq 'cache: 0 hits, 1 misses' "$s/$run.log"
done
[[ $(find "$s/parser-cache/mm0" -type f | wc -l) == 2 ]] || { echo 'parsed model survived a source build change' >&2; exit 1; }
