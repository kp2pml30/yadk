#!/usr/bin/env bash
# tools/mkmm0.scm against tools/tests/mkmm0.py: same output bytes, stderr and exit status on every
# tracked .mm1 of the roots and on the corner cases below, then tools/tests/test_mkmm0.py on the port
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash tools/tests/mkmm0-compare.sh
fi
if ! command -v ya-lisp >/dev/null; then
	PATH="$(nix build --no-link --print-out-paths .#ya-lisp)/bin:$PATH"
fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/cases" "$scratch/rejected"
export scratch

compare() {
	local n=$1 input=$2 dir="$scratch/cases/$1"
	mkdir -p "$dir/python" "$dir/lisp"
	python3 tools/tests/mkmm0.py "$input" "$dir/python/out" 2>"$dir/python/err" || echo $? >"$dir/python/status"
	ya-lisp tools/mkmm0.scm "$input" "$dir/lisp/out" 2>"$dir/lisp/err" || echo $? >"$dir/lisp/status"
	# Python reports bad UTF-8 with a traceback; the port with 1 line
	if grep -q '^UnicodeDecodeError: ' "$dir/python/err"; then
		echo "$input: cannot read the file as UTF-8" >"$dir/python/err"
	fi
	if diff -r "$dir/python" "$dir/lisp" >"$dir/diff"; then
		if [[ -e $dir/python/status ]]; then
			touch "$scratch/rejected/$n"
		fi
		rm -r -- "$dir"
	else
		{
			echo "mismatch: $input"
			cat "$dir/diff"
		} >&2
	fi
}
export -f compare

# Corner cases, written here because the hooks would fix their line endings and final newlines
edge=$scratch/edge
mkdir "$edge"
printf '' >"$edge/empty"
printf -- '--| first\r\n--| second\r\ndef a: wff = $ T $;\r\n--| lone\rdef b: wff = $ F $;\rdelimiter $ ( ) $;\r\nimport "x.mm1";\r\n' >"$edge/newlines"
printf -- 'do "abc\\\n--| doc\nimport "a.mm1";\n' >"$edge/string-escape-newline"
printf -- 'do "a \\" --| b" $ x --| y $ "c\\\\" ;\n--| fine\ndef d: wff = $ T $;\nterm $ unclosed\n--| doc\nimport "a.mm1";\n' >"$edge/literals"
printf -- '\t--| tabbed\n\n  -- note\nimport "a.mm1";\n' >"$edge/tab-doc-import"
printf -- '--| a\nimportant "x";\n--| b\nimport_x;\n--| c\nimportx\n--| d\nimporté\n--| e\n  -- note\n\nimport\n' >"$edge/import-word"
printf -- 'import "a\nb.mm1"; trailing\nimport "c.mm1"\nimport "d.mm2";\nimport "e.mm1";import "f.mm1";\n  import "g.mm1";\ndef x\n  : wff = $ T\n  $; tail def y = $ T $;\npub theorem t\n  (h: $ a $): $ b $ = proof;\npub theorem u: $ c $  =x\ntheorem v: $ d $ = p;\ndelimiter $ ( ) $; -- trailing\ndelimiters\ndef z = no end\n' >"$edge/forms"
printf -- '--| kept\n--|\n\n  -- note\n\ndef a = $ T $;\n--| dropped indented\n  def b = $ T $;\n--| dropped theorem\ntheorem c: $ T $ = p;\n  --| kept 1\n--| kept 2\n  -- note\npub theorem d: $ T $ = p;\n--| run\n--| not\nterm e;\n--| eof without newline\ndef f = $ T $;' >"$edge/docs"
printf -- '--| ∀ doc\ndef é: wff = $ ∀ x $;\ndelimiter $ ∧ $;\nimport "é.mm1";\n' >"$edge/unicode"
printf -- '--| doc at eof\n--| no newline' >"$edge/doc-eof"
printf -- 'def a = $ T $;\n--| last line doc\n' >"$edge/trailing-doc"
# After import: em dash and no-break space are not word characters, ª and superscript 0 are, × is not
printf -- '--| x\nimport\xe2\x80\x94 y\n' >"$edge/import-em-dash"
printf -- '--| x\nimport\xc2\xa0y\n' >"$edge/import-no-break-space"
printf -- '--| x\nimport\xc2\xaa\n--| y\nimport\xc3\x97\n' >"$edge/import-latin-1"
printf -- '--| x\nimport\xe2\x81\xb0\n' >"$edge/import-superscript"
printf -- 'def \xed\xa0\x80 = $ T $;\n' >"$edge/surrogate"
printf -- 'def \xf4\x90\x80\x80 = $ T $;\n' >"$edge/past-unicode"
printf -- 'def \xc0\x80 = $ T $;\n' >"$edge/overlong"
printf -- 'def \xe2\x82 = $ T $;\n' >"$edge/truncated"

source elab/roots.sh
git ls-files -- "${source_roots[@]/%//*.mm1}" >"$scratch/inputs"
printf '%s\n' "$edge"/* >>"$scratch/inputs"
awk '{ printf "%d\0%s\0", NR, $0 }' "$scratch/inputs" | xargs -0 -n 2 -P "$(nproc)" bash -c 'compare "$@"' _
total=$(wc -l <"$scratch/inputs")
failed=$(find "$scratch/cases" -mindepth 1 -maxdepth 1 | wc -l)
rejected=$(find "$scratch/rejected" -mindepth 1 | wc -l)
if ((failed > 0)); then
	echo "mkmm0: $failed of $total inputs differ" >&2
	exit 1
fi
echo "mkmm0: $total inputs byte-identical, $rejected of them rejected by both"
python3 tools/tests/mkmm0_unittest.py
