#!/usr/bin/env bash
# model/wasm/wasm32/binary.mm0, as elab/tests/wasm-binary/decode.scm follows it, against wasm-tools: files that both take are the same
# module, and a file that only wasm-tools takes has something that the definitions leave out. Not a gate: wasm-tools is not in the flake
# Usage: wasm-binary.sh YA-ELAB SCRATCH, with WASM_TOOLS or `wasm-tools` on the PATH
set -euo pipefail
lisp=$(realpath "$1")
s=$(mktemp -d "$(realpath "$2")/wasm-binary.XXXXXX")
trap 'rm -rf -- "$s"' EXIT
cd "$(dirname "$0")/../.."
tools=${WASM_TOOLS:-wasm-tools}
fail() { echo "wasm-binary: $*" >&2; exit 1; }

"$tools" parse elab/tests/wasm-binary/all.wat | "$tools" strip --all -o "$s/all.wasm"
"$lisp" -I elab/tests elab/tests/wasm-binary/cases.scm "$s/all.wasm" "$s" >"$s/list"

# what the definitions leave out, in the text that wasm-tools prints: types, sections, instructions, names, forms of `if`
outside='(param|result|local)[^)]* (f32|f64|v128|[a-z]*ref)|\((global|data|start|tag|@custom|rec|sub|struct|array)|(table|memory) \(;0;\) [0-9]+ [0-9]|\(ref |(null|nullfunc|nullextern|nullexn|extern|exn|any|eq|i31|struct|array)ref\)|shared|i64 [0-9]+\)$|\\[89a-f]|^ +if \(|^ +(memory\.grow|return_call_indirect|i[36][24]\.(load|store)[0-9_su]*) [0-9]|\(import .* \((global|memory|table|tag) |elem \(;[0-9]+;\) (func|declare|\([^i]|\(i[^3]|\(i32\.[^c])|^ +(nop|return|drop|select|block|loop|br|br_if|br_table|call_indirect|call_ref|return_call_ref|throw|throw_ref|local\.tee|global\.[gs]et|table\.[a-z]+|ref\.[a-z_]+|memory\.(size|copy|fill|init)|[fv][0-9]+\.[a-z0-9_]+|i(32|64)\.(trunc|reinterpret|atomic)[a-z0-9_.]*|i32\.(clz|ctz|popcnt|load8(_s|_u)|load16(_s|_u)|store8|store16|extend(8|16)_s)|i64\.(clz|ctz|popcnt|load8_s|load16(_s|_u)|load32(_s|_u)|store16|store32|extend(8_s|16_s|32_s|_i32_s)))( |$)'
"$tools" print "$s/all.wasm" -o "$s/all.txt"
! grep -E -- "$outside" "$s/all.txt" || fail "the pattern of what is left out matches a module that has nothing of it"
same=0 bad=0 left=0
while read -r name want taken; do
	f=$s/$name
	read=refused
	if "$tools" print "$f.wasm" -o "$f.txt" 2>"$f.err" && "$tools" parse "$f.txt" -o "$f.theirs" 2>>"$f.err"; then read=taken; fi
	case $taken,$read in
		taken,taken)
			"$tools" parse "$f.wat" -o "$f.ours" || fail "$name: our text is no module"
			cmp -s "$f.ours" "$f.theirs" || fail "$name: another module"
			got=same; ((++same)) ;;
		refused,refused) got=bad; ((++bad)) ;;
		refused,taken) got=outside; ((++left))
			# or an `if` has no `else`; one that is not valid has no traces in any case
			[[ $want == outside ]] || ! "$tools" validate "$f.wasm" 2>/dev/null || grep -qE -- "$outside" "$f.txt" ||
				(($(grep -cE '^ +if' "$f.txt") > $(grep -cE '^ +else' "$f.txt"))) ||
				fail "$name: only wasm-tools takes it: $(diff "$s/all.txt" "$f.txt" | head -6)" ;;
		taken,refused) fail "$name: wasm-tools refuses it: $(head -3 "$f.err")" ;;
	esac
	[[ $want == mutant || $got == "$want" ]] || fail "$name: $got, not $want"
done <"$s/list"
((same >= 500 && bad >= 500)) || fail "only $same the same and $bad bad"
echo "wasm-binary: OK, $same the same, $bad refused by both, $left outside"
