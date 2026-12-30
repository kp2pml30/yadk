#!/usr/bin/env bash
# The hashes against the official vectors, hashlib, openssl and b3sum: as an ELF of the baseline compiler, as WASM in wasmtime, and a few in the
# machine of the model, which sees each op whose obligation is false. With `all` more of these, in 9 minutes; with `speed` MB/s instead
# Usage: check.sh [YA-ELAB [all|speed]]
# BASELINE is the compiler of backend/baseline, built for each run if there is none; WASMTIME, B3SUM and OPENSSL are else those of the flake's nixpkgs
set -euo pipefail
lisp=${1:-ya-elab} what=${2:-}
cd "$(dirname "$0")/../../../.."
dir=$(mktemp -d)
trap 'rm -f -- "$dir"/{run.yair,run.wasm,baseline.yair,baseline,records,run,model,script,out} && rmdir -- "$dir"' EXIT
tests=libs/yair/hash/tests
of_nixpkgs() { nix build --no-link --print-out-paths --inputs-from . "nixpkgs#$1"; }
export B3SUM=${B3SUM:-$(of_nixpkgs b3sum)/bin/b3sum} OPENSSL=${OPENSSL:-$(of_nixpkgs openssl.bin)/bin/openssl}
wasmtime=${WASMTIME:-$(of_nixpkgs wasmtime)/bin/wasmtime}
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "$@"; }
build() { "$lisp" -I elab -I . $tests/build.scm "$@"; }
check() { python3 -B $tests/check.py "$@"; }

expand $tests/run.myair libs/yair/hash/{octets,frame,sha2,sponge,blake3}.myair >"$dir/run.yair"
baseline=${BASELINE:-$dir/baseline}
if [[ ! -x $baseline ]]; then
	expand libs/yair/yart/heap_v01/classes.myair backend/baseline/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair >"$dir/baseline.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$baseline"
	chmod +x "$baseline"
fi
build records "$dir/run.yair" "$dir/records"
"$baseline" <"$dir/records" >"$dir/run"
chmod +x "$dir/run"
# with the collector, as a module without one keeps all memory for objects, and nothing is left for `mmap`
"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/run.yair" libs/yair/yart/heap_v01/wasip1.yair "$dir/records"
{ head -c 24 "$dir/records"; printf '\x03'; tail -c +26 "$dir/records"; } | "$baseline" >"$dir/run.wasm"
if [[ $what == speed ]]; then
	echo "ELF:" && check speed "$dir/run"
	echo "WASM:" && check speed "$wasmtime" "$dir/run.wasm"
	exit 0
fi
check vectors,monte-carlo,lengths,again,bad,far "$dir/run"
check vectors,monte-carlo,lengths,again,bad,far "$wasmtime" "$dir/run.wasm"
# WAY: a run of the script from stdin by the model
cat >"$dir/model" <<'END'
#!/usr/bin/env bash
set -euo pipefail
cat >"$3/script"
"$1" -I elab -I . libs/yair/hash/tests/build.scm "$2" "$3/run.yair" "$3/out" "$3/script"
cat "$3/out"
END
check "$([[ $what == all ]] && echo tiny,small || echo tiny)" "$BASH" "$dir/model" "$lisp" model "$dir"
if [[ $what == all ]]; then
	n=$(check memory "$BASH" "$dir/model" "$lisp" memory "$dir")
	# the environment, the chunk, and 5 for each of 4 hashes
	((n == 22)) || { echo "hash: $n new objects, not 22" >&2; exit 1; }
	echo "hash: no memory for each of $n objects: OK"
fi
