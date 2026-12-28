#!/usr/bin/env bash
# programs/files.scm as an ELF in an empty directory: what each operation on files gives, and what is in the files then. In WASM the
# first ones fail, and the program ends where it takes a file that it didn't get
# Usage: files.sh [YA-ELAB [WASMTIME]]
set -euo pipefail
YA_ELAB=$(command -v -- "${1:-ya-elab}") WASMTIME=$(command -v -- "${2:-wasmtime}")
cd "$(dirname "$0")/../../.."
source elab/limited.sh
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
export YA_ELAB YA_LISPC=$dir/none
fail() { echo "files: $*" >&2; exit 1; }
cmd/lispc.sh frontend/lisp/tests/programs/files.scm "$dir/files" --target amd64
mkdir "$dir/in"
: >"$dir/in/closed"
chmod 0 "$dir/in/closed"
(cd "$dir/in" && printf 'from stdin' | limited_to 1G 60 ../files >../out 2>../err) || fail "exit $?, $(cat "$dir/err")"
[[ $(<"$dir/err") == 'done' ]] || fail "stderr $(<"$dir/err")"
diff "$PWD/frontend/lisp/tests/programs/files.out" "$dir/out" || fail 'other output'
[[ $(<"$dir/in/e") == '' && $(<"$dir/in/f") == kept && $(head -c 29 "$dir/in/d" | tail -c 3) == abc ]] || fail 'other files'
cmd/lispc.sh frontend/lisp/tests/programs/files.scm "$dir/files.wasm"
got=0
(cd "$dir/in" && limited_to 1G 60 "$WASMTIME" --dir=. ../files.wasm </dev/null) >"$dir/out" 2>"$dir/err" || got=$?
[[ $got == 1 && $(<"$dir/err") == 'error: wrong value' && $(head -n 2 "$dir/out") == $'read what is not there: (Err io)\nwrite: (Err io)' ]] ||
	fail "WASM: exit $got, $(head -c 500 "$dir/out" "$dir/err")"
# with a closed stdin `get` fails on Linux, while wasmtime gives an empty one; with a directory it fails on both
cmd/lispc.sh frontend/lisp/tests/programs/no-stdin.scm "$dir/no-stdin" --target amd64
cmd/lispc.sh frontend/lisp/tests/programs/no-stdin.scm "$dir/no-stdin.wasm"
says() { [[ $1 == 7 && $(<"$dir/out") == "$2" ]] || fail "no stdin: exit $1, $(<"$dir/out")"; }
got=0; (cd "$dir/in" && limited_to 1G 60 ../no-stdin <&-) >"$dir/out" || got=$?; says "$got" $'get: kind\nopen: none'
got=0; (cd "$dir/in" && limited_to 1G 60 ../no-stdin <.) >"$dir/out" || got=$?; says "$got" $'get: kind\nopen: none'
got=0; limited_to 1G 60 "$WASMTIME" "$dir/no-stdin.wasm" <&- >"$dir/out" || got=$?; says "$got" $'get: Ok\nopen: io'
got=0; limited_to 1G 60 "$WASMTIME" "$dir/no-stdin.wasm" <"$dir" >"$dir/out" || got=$?; says "$got" $'get: kind\nopen: io'
# without any stream a file gets the number of none
cmd/lispc.sh frontend/lisp/tests/programs/closed-streams.scm "$dir/closed-streams" --target amd64
got=0; (cd "$dir/in" && limited_to 1G 60 bash -c 'exec ../closed-streams <&- >&- 2>&-') || got=$?
[[ $got == 0 && $(<"$dir/in/kept") == mine ]] || fail "closed streams: exit $got, $(<"$dir/in/kept")"
echo 'files: OK'
