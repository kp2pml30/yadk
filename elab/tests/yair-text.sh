#!/usr/bin/env bash
# The compiler from the text of YAIR (bootstrap/yair-compiler/main.scm): its reader and its check on small texts, against a printer
# of random programs, and its ELF, which the SX compiler makes, on example/yair
# Usage: yair-text.sh YA-ELAB SCRATCH, behind sx-text.sh, which leaves the ELF of the SX compiler in SCRATCH
set -euo pipefail
source "$(dirname "$0")/../limited.sh"
limit_script 8G "$@"
lisp=$(realpath "$1")
sxc=$(realpath "$2")/sx-text/self.elf
s=$(realpath "$2")/yair-text
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
fail() { echo "yair-text: $*" >&2; exit 1; }

# the compiler that the proofs are about is the one of its source
"$lisp" -I . -I elab bootstrap/yair-compiler/mm0.scm
"$lisp" -I . elab/tests/yair-text/cases.scm
"$lisp" -I . elab/tests/yair-text/random.scm 40 1

"$lisp" -I . elab/tests/sx-text/elf.scm bootstrap/yair-compiler/main.scm sx-yair-compiler yc-main "$s/yc" text
"$sxc" <"$s/yc.sx" >"$s/yc.elf"
chmod +x "$s/yc.elf"
for p in hello cat sum reverse; do
	"$s/yc.elf" <"example/yair/$p.yair" >"$s/$p"
	"$lisp" -I . cmd/yc.scm "example/yair/$p.yair" "$s/$p.lisp"
	cmp "$s/$p" "$s/$p.lisp"
	chmod +x "$s/$p"
done
# ends N COMMAND: the exit status is N
ends() { local n=$1 got=0; shift; "$@" >"$s/out" 2>"$s/err" || got=$?; ((got == n)) || fail "exit $got, not $n: $*"; }
ends 0 "$s/hello"
printf 'Hello\n' | cmp - "$s/out"
head -c 200000 "$s/yc.elf" >"$s/big"
"$s/cat" <"$s/big" | cmp - "$s/big"
cat "$s/big" | "$s/cat" | cmp - "$s/big"
"$s/cat" </dev/null | cmp - /dev/null
ends 1 "$s/cat" <&-
ends 2 "$s/sum" < <(printf '\001\002\377')
ends 0 "$s/sum" </dev/null
ends 1 "$s/sum" <&-
"$s/reverse" <"$s/big" | "$s/reverse" | cmp - "$s/big"
ends 1 "$s/reverse" <&-

# sizes of ref_new that no store has: it takes the second target
while read -r r b; do
	echo "(dialect ref) (dialect linux_amd64) (block a () (let r (const 64 $r)) (let b (const 64 $b)) (ref_new r b (ok ()) (fail (b))))
(block ok ((o any)) (let x (const 64 1)) (linux_amd64_exit x)) (block fail ((b (bv 64))) (let x (const 64 7)) (linux_amd64_exit x))" >"$s/huge.yair"
	"$s/yc.elf" <"$s/huge.yair" >"$s/huge"
	chmod +x "$s/huge"
	ends 7 "$s/huge"
done <<END
18446744073709551615 0
0 18446744073709551615
2305843009213693952 0
2305843009213693951 8
1 18446744073709551608
4611686018427387904 9223372036854775808
END

# each op of `int` with an edge of its own, and mem_raw_forget; then random programs, without objects against eval.scm
"$s/yc.elf" <elab/tests/yair-text/ops.yair >"$s/ops"
chmod +x "$s/ops"
ends 0 "$s/ops"
"$lisp" -I . elab/tests/yair-text/ints.scm "$s/ints.yair"
"$s/yc.elf" <"$s/ints.yair" >"$s/ints"
chmod +x "$s/ints"
ends 0 "$s/ints"
rm -f "$s"/run/*.{yair,status}
mkdir -p "$s/run"
"$lisp" -I . elab/tests/yair-text/random.scm 200 2 "$s/run"
"$lisp" -I . elab/tests/yair-text/objects.scm 200 2 "$s/run"
for t in "$s"/run/*.yair; do
	"$s/yc.elf" <"$t" >"${t%.yair}"
	chmod +x "${t%.yair}"
	ends "$(<"${t%.yair}.status")" "${t%.yair}"
done

# the raw text of a checked one, and forms that the eraser must not take or cut
"$lisp" -I . cmd/yair-erase.scm elab/tests/yair-text/checked.yair "$s/raw"
"$s/yc.elf" <"$s/raw" | cmp - "$s/sum"
# erase ITEMS: the status of the eraser on a block of them
erase() { echo "(block a () (ghost) (pre #\"true\") $1)" >"$s/checked"; "$lisp" -I . cmd/yair-erase.scm "$s/checked" "$s/raw" 2>"$s/err"; }
erase '(let x (const 64 #x1F)) (jump-indirect x (x) thm)' || fail "the eraser refuses a good block"
[[ $(<"$s/raw") == '(block a () (let x (const 64 31)) (jump-indirect x (x)))' ]] || fail "erased: $(<"$s/raw")"
erase '(let x (int_mul a b)) (let y (int_divu x b thm)) (let z (int_remu x b thm)) (linux_amd64_exit z)' || fail "the eraser refuses arithmetic"
[[ $(<"$s/raw") == '(block a () (let x (int_mul a b)) (let y (int_divu x b)) (let z (int_remu x b)) (linux_amd64_exit z))' ]] || fail "erased: $(<"$s/raw")"
erase '(let x (int_shlBy a b)) (let y (int_divs x b thm)) (let z (int_rems x b thm)) (linux_amd64_exit z)' || fail "the eraser refuses signs"
[[ $(<"$s/raw") == '(block a () (let x (int_shlBy a b)) (let y (int_divs x b)) (let z (int_rems x b)) (linux_amd64_exit z))' ]] || fail "erased: $(<"$s/raw")"
erase '(let y (cast (code any) x thm)) (any-write-octets 8 x y y thm) (ref_new x y (ok (x) () thm) (fail () (g) thm))' || fail "the eraser refuses objects"
[[ $(<"$s/raw") == '(block a () (let y (cast (code any) x)) (any-write-octets 8 x y y) (ref_new x y (ok (x)) (fail ())))' ]] || fail "erased: $(<"$s/raw")"
end='(linux_amd64_exit x)'
while read -r items; do
	! erase "$items" || fail "the eraser takes $items"
	grep -q 'yair-erase: ' "$s/err" || fail "the eraser on $items: $(<"$s/err")"
done <<END
(let x (int_divu a b)) $end
(let x (int_mul a b thm)) $end
(let x (int_rems a b)) $end
(let x (int_ashrBy a b thm)) $end
(branch c ($end) ($end) ((z)) junk)
(branch c ($end) ($end) ($end))
(branch c ($end) ($end)) $end
(branch c ($end))
(branch c () ($end))
(let x (int_add a b) junk more) $end
(let x (int_add a b junk)) $end
(let x (choose 64 #"x => true" thm)) $end
(jump b (x) () thm junk (y))
(jump b (x) thm)
(jump-indirect b (x) () thm)
(linux_amd64_exit x thm)
(have #"true") $end
(have true thm) $end
(assume #"true" thm) $end
(mem_raw_forget a b thm junk) $end
(ref_new x y (ok (x) () thm) (fail () ()))
(ref_new x y (ok (x) () thm junk) (fail () () thm))
(ref_new x y (ok (x) thm) (fail () () thm))
(ref_new x y (ok (x) () thm) (fail () () thm)) $end
(any-write-slot a b c) $end
(let x (cast code a thm)) $end
(mem_raw_load a 8 na) $end
(int_add a (int_add b c)) $end
(let x (const 64 "s")) $end
(let x (const 64 #"s")) $end
(let x (const 64 1e3)) $end
(let x (const 64 10/2)) $end
(let x (const 64 2.0)) $end
(let x (const 64 -1)) $end
(let x (const 64 #b1)) $end
(let x (const 64 #x)) $end
(let x (const 64 '1)) $end
(let x (const (bv 64) 1)) $end
junk $end
$end)
($end
END

# a refusal: status 1, no output, and in ya-lisp the item in its own words
{ sed 's/(int_eq n zero)/(int_eq n stdin2)/' example/yair/cat.yair; } >"$s/bad1"
sed 's/(jump put (p size q2 n2))/(jump put (p size q2 bad))/' example/yair/cat.yair >"$s/bad2"
echo '(' >"$s/bad3"
sed 's/ref_new/ref_newOpaque/' example/yair/reverse.yair >"$s/bad4"
sed 's/(any-eq last none)/(any-get-kind last)/' example/yair/reverse.yair >"$s/bad5"
for i in 1 2 3 4 5; do
	ends 1 "$s/yc.elf" <"$s/bad$i"
	[[ ! -s $s/out ]] || fail "an output for bad$i"
	ends 1 "$lisp" -I . cmd/yc.scm "$s/bad$i" "$s/none"
	cat "$s/err"
done >"$s/errors"
cat >"$s/errors.want" <<END
$s/bad1: no such op, name or block here, or not the operands of this op: (copy (let end (int_eq n stdin2)))
$s/bad2: not the arguments that the block takes: put: (jump put (p size q2 bad))
$s/bad3: not a text of datums
$s/bad4: this compiler does not have this op yet: (keep (ref_newOpaque one one (link (p size i n last)) (full ())))
$s/bad5: this compiler does not have this op yet: put: (let end (any-get-kind last))
END
diff "$s/errors.want" "$s/errors"
echo "yair-text: OK, the compiler is $(stat -c %s "$s/yc.elf") octets, hello $(stat -c %s "$s/hello")"
