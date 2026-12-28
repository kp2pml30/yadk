#!/usr/bin/env bash
# A program of the Lisp (docs/spec/lisp, frontend/lisp/README.md) to a WASM module for a WASIp1 host, or to an ELF for Linux on
# amd64: the expander with the library, then the compiler
# Usage: lispc.sh IN.scm OUT [--target wasm|amd64], wasm if not given
# The compiler is the one that compiled itself, wasm.wasm in wasmtime or amd64.elf, in YA_LISPC (default ~/.cache/ya-lispc), where
#   frontend/lisp/tests/self.sh YA-ELAB DIR WASMTIME
# leaves both. Without it, or if the sources have changed since, ya-lisp runs the same passes, which takes some seconds more. Where
# systemd-run works, the compiler has at most YA_LISPC_MEMORY of memory (default 8G, `none` for no limit)
# Exit 0: OUT is written; 1: the program is refused, `error: FILE:LINE: REASON` on stderr; 2: usage; 3: a tool failed. OUT is only
# replaced at 0
# YA_ELAB and WASMTIME are the ya-elab and the wasmtime to run, else the flake's and that of PATH
set -euo pipefail
usage() { sed -n 's/^# Usage: /usage: /p' "${BASH_SOURCE[0]}" >&2; exit 2; }
err() { echo "error: $1" >&2; exit "$2"; }
target=wasm files=()
while (($#)); do
	case $1 in
		--target) (($# >= 2)) || usage; target=$2; shift ;;
		-*) usage ;;
		*) files+=("$1") ;;
	esac
	shift
done
((${#files[@]} == 2)) && [[ $target == wasm || $target == amd64 ]] || usage
in=${files[0]} out=${files[1]}
[[ -f $in && -r $in ]] || err "cannot read $in" 1
[[ -d $(dirname -- "$out") && ! -d $out ]] || err "cannot write $out" 2
[[ ! $in -ef $out ]] || err "$out is the program itself" 2
root=$(realpath -- "$(dirname "${BASH_SOURCE[0]}")/..")
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths "$root#ya-elab")/bin/ya-elab} || err "no ya-elab" 3
wasmtime=${WASMTIME:-wasmtime} built=${YA_LISPC:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-lispc}
dir=$(mktemp -d)
new=
trap 'rm -rf -- "$dir"; [[ -z $new ]] || rm -f -- "$new"' EXIT

library=("$root"/frontend/lisp/library/{list,io}.scm)
status=0
"$lisp" -I "$root" "$root/frontend/lisp/expand/main.scm" --called-lambdas "${library[@]}" "$in" >"$dir/core" || status=$?
((status <= 1)) || err "the expander ended with $status" 3
((status == 0)) || exit 1

case $target in
	wasm) compiler=("$wasmtime" "$built/wasm.wasm") ;;
	amd64) compiler=("$built/amd64.elf") ;;
esac
why=
if [[ ! -f $built/sources || ! -f ${compiler[-1]} ]]; then
	why="no compiler in $built"
elif ! cmp -s "$built/sources" <(bash "$root/frontend/lisp/self/sources.sh"); then
	why="the compiler in $built is of other sources"
elif ! command -v -- "${compiler[0]}" >/dev/null; then
	why="no ${compiler[0]}"
fi
memory=${YA_LISPC_MEMORY:-8G} limit=()
if [[ $memory != none ]] && systemd-run --user --scope -q true 2>/dev/null; then
	limit=(systemd-run --user --scope -q -p "MemoryMax=$memory" -p MemorySwapMax=0 --)
fi
if [[ -z $why ]]; then
	"${limit[@]}" "${compiler[@]}" <"$dir/core" >"$dir/out" 2>"$dir/err" || status=$?
else
	echo "lispc: $why, so ya-lisp compiles" >&2
	(cd "$root" && "${limit[@]}" "$lisp" -I elab -I . frontend/lisp/self/compile.scm "$target" "$dir/core" "$dir/out") 2>"$dir/err" || status=$?
fi
((status != 137 || ${#limit[@]} == 0)) || err "the compiler needs more memory than $memory, see YA_LISPC_MEMORY" 3
if ((status == 1)) && grep -q '^error: .*refused' "$dir/err"; then
	err "$in: the compiler refuses the program behind the expander" 1
fi
if ((status != 0)) || [[ ! -s $dir/out ]]; then
	cat "$dir/err" >&2
	err "the compiler ended with $status" 3
fi
new=$(mktemp -- "$out.XXXXXX" 2>/dev/null) || err "cannot write $out" 2
cat "$dir/out" >"$new"
mode=666
[[ $target == wasm ]] || mode=777
chmod "$(printf '%o' $((0$mode & ~0$(umask))))" "$new"
mv -f -- "$new" "$out"
new=
