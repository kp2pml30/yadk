#!/usr/bin/env bash
# Optional Linux smoke test, not part of the proof or build gates.
set -euo pipefail
source "$(dirname "$0")/../../../../elab/limited.sh"
limit_script 8G "$@"
here=$(cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export GOMAXPROCS=1 GOWORK=off GOTOOLCHAIN=local RAYON_NUM_THREADS=1 TOKIO_WORKER_THREADS=1
wt=${WASMTIME:-wasmtime}
version=$("$wt" --version)
echo "$version"
[[ $version == 'wasmtime 35.0.0' || $version == 'wasmtime 35.0.0 ('* ]] || { echo 'Expected Wasmtime 35.0.0' >&2; exit 1; }
for name in hi echo oob; do
	"${WAT2WASM:-wat2wasm}" "$here/$name.wat" -o "$tmp/$name.wasm"
done

# Invoke the empty-name export directly; never treat a link or lookup error as a trap.
cat >"$tmp/go.mod" <<'MOD'
module example.org/wasm32-smoke

go 1.22.0

require github.com/tetratelabs/wazero v1.9.0
MOD
cat >"$tmp/go.sum" <<'SUM'
github.com/tetratelabs/wazero v1.9.0 h1:IcZ56OuxrtaEz8UYNRHBrUa9bYeX9oVY93KspZZBf/I=
github.com/tetratelabs/wazero v1.9.0/go.mod h1:TSbcXCfFP0L2FGkRPxHphadXPjo1T6W+CseNNY7EkjM=
SUM
cat >"$tmp/main.go" <<'GO'
package main

import (
	"context"
	"log"
	"os"
	"strings"

	"github.com/tetratelabs/wazero"
	"github.com/tetratelabs/wazero/imports/wasi_snapshot_preview1"
	"github.com/tetratelabs/wazero/sys"
)

func main() {
	ctx := context.Background()
	r := wazero.NewRuntime(ctx)
	defer r.Close(ctx)
	wasi_snapshot_preview1.MustInstantiate(ctx, r)
	code, err := os.ReadFile(os.Args[1])
	if err != nil {
		log.Fatal(err)
	}
	cfg := wazero.NewModuleConfig().WithStartFunctions().WithStdin(os.Stdin).
		WithStdout(os.Stdout).WithStderr(os.Stderr)
	m, err := r.InstantiateWithConfig(ctx, code, cfg)
	if err != nil {
		log.Fatal(err)
	}
	name := os.Args[2]
	f := m.ExportedFunction(name)
	if f == nil {
		log.Fatalf("missing export %q", name)
	}
	_, err = f.Call(ctx)
	if name == "" {
		if err != nil && strings.HasPrefix(err.Error(), "wasm error: out of bounds memory access\nwasm stack trace:\n") {
			return
		}
	} else if exit, ok := err.(*sys.ExitError); ok && exit.ExitCode() == 0 {
		return
	}
	log.Fatalf("unexpected call result for %q: %v", name, err)
}
GO
(cd "$tmp" && go build -mod=readonly -p 1 -o wz . && go list -m github.com/tetratelabs/wazero)

printf 'hi\n' >"$tmp/hi"
printf A >"$tmp/A"
: >"$tmp/empty"
check() {
	local name=$1 in=$2 want=$3
	local -a cmd=("$wt" run --invoke _start "$tmp/$name.wasm")
	if [[ $engine == wazero ]]; then cmd=("$tmp/wz" "$tmp/$name.wasm" _start); fi
	timeout 10 "${cmd[@]}" <"$tmp/$in" >"$tmp/out"
	cmp "$tmp/out" "$tmp/$want"
	echo "ok: $engine $name stdin=$in status=0 stdout=$want"
}

for engine in wasmtime wazero; do
	check hi empty hi
	check echo A A
	check echo empty empty
	if [[ $engine == wasmtime ]]; then
		rc=0
		timeout 10 "$wt" run --invoke '' "$tmp/oob.wasm" </dev/null >"$tmp/out" 2>"$tmp/err" || rc=$?
		if [[ $rc != 134 ]] || ! grep -Fq 'failed to invoke ``' "$tmp/err" ||
			! grep -Fq 'wasm trap: out of bounds memory access' "$tmp/err"; then
			cat "$tmp/err" >&2
			echo "expected Wasmtime OOB trap (134), got status $rc" >&2
			exit 1
		fi
	else
		timeout 10 "$tmp/wz" "$tmp/oob.wasm" '' </dev/null >"$tmp/out"
	fi
	cmp "$tmp/out" "$tmp/empty"
	echo "ok: $engine oob memory trap stdout=empty"
done
