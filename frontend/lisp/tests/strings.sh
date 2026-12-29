#!/usr/bin/env bash
# Texts, and symbols made at run time, as ELF and as WASM, and with a collector that has little room, so that it runs inside of each
# operation; what is refused; and which octets are UTF-8, against Python
# Usage: strings.sh [YA-ELAB [WASMTIME]]
set -euo pipefail
YA_ELAB=$(command -v -- "${1:-ya-elab}") WASMTIME=$(command -v -- "${2:-wasmtime}")
cd "$(dirname "$0")/../../.."
source elab/limited.sh
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
export YA_ELAB WASMTIME YA_LISPC=$dir/none
fail() { echo "strings: $*" >&2; exit 1; }
# made FILE: $dir/elf and $dir/wasm; small FILE: $dir/small, whose collector has halves of 4 MiB and runs at each 2 KiB
made() {
	cmd/lispc.sh "$1" "$dir/elf" --target amd64 2>"$dir/err" || fail "$1: $(<"$dir/err")"
	cmd/lispc.sh "$1" "$dir/wasm" 2>"$dir/err" || fail "$1: $(<"$dir/err")"
}
small() {
	"$YA_ELAB" -I . frontend/lisp/expand/main.scm --called-lambdas frontend/lisp/library/{list,io}.scm "$1" >"$dir/core"
	"$YA_ELAB" -I elab -I . frontend/lisp/tests/core-elf.scm --room $((4 << 20)) 2048 "$dir/core" "$dir/small"
	chmod +x "$dir/small"
}
for name in symbols strings; do
	made "frontend/lisp/tests/programs/$name.scm"
	small "frontend/lisp/tests/programs/$name.scm"
	for run in "$dir/elf" "$WASMTIME $dir/wasm" "$dir/small"; do
		limited_to 1G 120 $run >"$dir/out" 2>"$dir/err" </dev/null || fail "$name: $run: exit $?, $(<"$dir/err")"
		cmp "frontend/lisp/tests/programs/$name.out" "$dir/out" || fail "$name: $run: other output"
	done
done
# refused EXPRESSION [MESSAGE]: it ends the program, which has all of them and does the one whose number it reads
count=0 cases='' messages=()
refused() {
	cases+="(($count) $1) " messages+=("${2:-wrong value}") count=$((count + 1))
}
for e in '(symbol->string "a")' "(symbol->string '())" '(symbol->string 1)' '(symbol->string car)' '(string-ref "abc" 3)' '(string-ref "" 0)' '(string-ref "a" -1)' \
	'(string-ref "a" (<< 1 64))' "(string-ref \"a\" 'a)" "(substring \"abc\" 'a 1)" "(string-map (lambda (c) 'a) \"a\")" "(bytes->string '(a))"; do
	refused "$e"
done
for e in '(string->symbol 5)' "(string->symbol 'a)" '(string->symbol #u8(97))' "(string-length 'a)" '(string-length #u8(97))' '(string-ref 5 0)' "(substring '() 0 0)" \
	'(string-append "a" 5)' '(string-append #u8(97))' '(string=? "a" 5)' "(string=? 'a \"a\")" '(string=? "a" "b" 5)' '(string-fold + 0 5)' "(string-foldr + 0 '())" \
	'(string-map (lambda (c) c) 5)' '(string->bytes #u8(97))'; do
	refused "$e" "not a text"
done
for e in '"abc" 0 4' '"abc" -1 2' '"abc" 2 1' '"" 0 1' '"abc" 0 (<< 1 64)' '"abc" 4 4'; do refused "(substring $e)" "substring: no such positions"; done
for e in '"é" 0 1' '"é" 1 2' '"é" 1 1' '"€" 0 2' '"€" 1 3' '"a𐍈" 1 4' '"𐍈b" 2 5'; do refused "(substring $e)" "substring: inside of a character"; done
for c in -1 55296 57343 1114112 '(<< 1 64)'; do refused "(string-map (lambda (c) $c) \"a\")" "string-map: not a character"; done
for l in -1 '97 -1' 128 255 256 '195' '195 97' '192 128' '193 191' '224 159 191' '237 160 128' '240 143 191 191' '244 144 128 128' '245 128 128 128' '240 144 128' '97 226 130'; do
	refused "(bytes->string '($l))" "bytes->string: not UTF-8"
done
refused '(symbol->string (octets->symbol #u8(195 97)))' "bytes->string: not UTF-8"
echo "(define main (do (<- l read-all) (print (length l)) (print (equal? 0 (case (length l) $cases)))))" >"$dir/refused.scm"
made "$dir/refused.scm"
for ((n = 0; n < count; n++)); do
	for run in "$dir/elf" "$WASMTIME $dir/wasm"; do
		got=0
		head -c "$n" /dev/zero | limited $run >"$dir/out" 2>"$dir/err" || got=$?
		[[ $got == 1 && $(<"$dir/out") == "$n" && $(<"$dir/err") == "error: ${messages[n]}" ]] ||
			fail "expression $n of $cases: $run: exit $got, $(<"$dir/out") $(<"$dir/err")"
	done
done
# all of 1 and 2 octets that are not both ASCII, with 1 and 2 more behind the ones that matter, and characters cut anywhere
python3 -I - "$dir/in" "$dir/want" <<'EOF'
import sys
edge = [0, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xFF]
runs = [bytes([a]) for a in range(256)] + [bytes([a, b]) for a in range(0xBF, 256) for b in edge]
runs += [bytes([a, b, c]) for a in (0xC2, 0xDF, *range(0xE0, 0xF0)) for b in edge for c in (0x7F, 0x80, 0xBF, 0xC0)]
runs += [bytes([a, b, c, d]) for a in (0xE1, *range(0xF0, 0xF9), 0xFF) for b in edge for c in (0x7F, 0x80, 0xBF, 0xC0) for d in (0x7F, 0x80, 0xBF, 0xC0)]
whole = "aé€𐍈b𐍈€éa".encode()
runs += [whole[i:j] for i in range(len(whole)) for j in range(i, len(whole) + 1)]
with open(sys.argv[1], "w") as f, open(sys.argv[2], "w") as g:
    for r in runs:
        print(*r, file=f)
        try: print("yes", *map(ord, r.decode()), file=g)
        except UnicodeDecodeError: print("no", file=g)
EOF
made frontend/lisp/tests/programs/utf8.scm
for run in "$dir/elf" "$WASMTIME $dir/wasm"; do
	limited_to 1G 120 $run <"$dir/in" >"$dir/out" 2>"$dir/err" || fail "utf8: $run: exit $?, $(<"$dir/err")"
	cmp "$dir/want" "$dir/out" || fail "utf8: $run: other output"
done
echo "strings: $(grep -c yes "$dir/want") runs of octets that are UTF-8 and $(grep -c no "$dir/want") that are not: OK"
echo "strings: the programs as ELF, as WASM and with little room, and $count errors: OK"
