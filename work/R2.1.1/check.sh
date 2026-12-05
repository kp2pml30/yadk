#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=$(realpath ../../tools/bin)
mkdir -p build
b=$(mktemp -d build/replay.XXXXXX)
printf 'Fresh replay: %s\n' "$b"
python3 snapshot.py "$b/work"
shopt -s globstar nullglob
libs=("$b"/work/R0.2b/**/*.mm{0,1}); ((${#libs[@]} > 0))
shared=0
for src in "${libs[@]}"; do
  rel=${src#"$b/work/R0.2b/"}
  cmp "$src" "../R0.2b/$rel"
  if [[ -f ../R2.3/lib/$rel ]]; then cmp "$src" "../R2.3/lib/$rel"; ((++shared)); fi
done
((shared > 0))
(cd "$b/work" && sha256sum --check --quiet manifest.sha256)
python3 loader/test_profile.py "$b/work/R2.1.1/loader/loader.mm0"
for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  "$T/mm0-rs" compile "${opts[@]}" "$b/work/R2.1.1/slice.mm1" "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 || { printf 'Compile failed: %s\n' "$b/$flavor.compile.log"; exit 1; }
done
"$T/mm0-rs" join "$b/work/R2.1.1/slice.mm0" "$b/slice.flat.mm0"
python3 audit.py "$b"
for flavor in normal stripped; do "$T/mm0-c" "$b/$flavor.mmb" < "$b/slice.flat.mm0"; done
for f in "$b"/negative/*.mm0; do
  rc=0; "$T/mm0-c" "$b/normal.mmb" < "$f" > "${f%.mm0}.log" 2>&1 || rc=$?
  [[ $rc == 255 ]] || { printf 'Unexpected checker exit %s: %s\n' "$rc" "$f"; exit 1; }
  printf 'Rejected %s (exit %s)\n' "${f##*/}" "$rc"
done
wc -c "$b"/{normal.mmb,stripped.mmb,slice.flat.mm0}
echo OK
