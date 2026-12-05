#!/usr/bin/env bash
# Fresh replay of R3.3.1: stage sources, compile, join, audit, stock mm0-c, controls, byte comparison
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=$(realpath ../../tools/bin)
mkdir -p build
b=$(mktemp -d build/replay.XXXXXX)
printf 'Fresh replay: %s\n' "$b"
mkdir "$b/gen"
cp writer/image.mm1 "$b/gen/image.mm1"
(cd writer && python3 -I gen_image.py "../$b/gen/image.mm1")
cmp writer/image.mm1 "$b/gen/image.mm1"
(cd hello && python3 -I gen.py "../$b/gen")
cmp hello/hello.mm0 "$b/gen/hello.mm0"; cmp hello/hello.mm1 "$b/gen/hello.mm1"
echo 'Generated image.mm1, hello.mm0, hello.mm1 reproduce byte for byte'
python3 snapshot.py r331 "$b/work"
shopt -s globstar nullglob
libs=("$b"/work/R0.2b/**/*.mm{0,1}); ((${#libs[@]} > 0))
for src in "${libs[@]}"; do cmp "$src" "../R0.2b/${src#"$b/work/R0.2b/"}"; done
printf '%s R0.2b files byte-identical to the single library copy\n' "${#libs[@]}"
(cd "$b/work" && sha256sum --check --quiet manifest.sha256)
w=$b/work/R3.3.1
for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  "$T/mm0-rs" compile "${opts[@]}" "$w/r331.mm1" "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 ||
    { printf 'Compile failed: %s\n' "$b/$flavor.compile.log"; tail -20 "$b/$flavor.compile.log"; exit 1; }
done
"$T/mm0-rs" join "$w/r331.mm0" "$b/all.flat.mm0"
python3 audit.py "$b"
for flavor in normal stripped; do
  /run/current-system/sw/bin/time -f "mm0-c $flavor: %e s, %M KiB" "$T/mm0-c" "$b/$flavor.mmb" < "$b/all.flat.mm0"
done
for f in "$b"/negative/*.mm0; do
  rc=0; "$T/mm0-c" "$b/normal.mmb" < "$f" > "${f%.mm0}.log" 2>&1 || rc=$?
  [[ $rc == 255 ]] || { printf 'Unexpected checker exit %s: %s\n' "$rc" "$f"; exit 1; }
  printf 'Rejected %s (exit %s)\n' "${f##*/}" "$rc"
done
for pair in hello:wr_helloElf two-writes:wr_twoElf; do
  python3 -I hello/flatten.py "$b/all.flat.mm0" "${pair#*:}" "$b/${pair%%:*}.elf"
  cmp "$b/${pair%%:*}.elf" "../M-hello.0/out/${pair%%:*}"
  printf 'Checked endpoint %s equals M-hello.0/out/%s (%s octets)\n' "${pair#*:}" "${pair%%:*}" "$(wc -c < "$b/${pair%%:*}.elf")"
done
wc -c "$b"/{normal.mmb,stripped.mmb,all.flat.mm0}
echo OK
