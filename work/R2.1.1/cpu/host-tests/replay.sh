#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
bin=../../../../tools/bin
bash gate.sh
"$bin/mm0-rs" join ../host.mm0 host.flat.mm0
for m in normal stripped; do
  args=(-W); if [[ $m == stripped ]]; then args+=(-s); fi
  "$bin/mm0-rs" compile "${args[@]}" ../host.mm1 "$m.mmb" > "$m.log" 2>&1
  "$bin/mm0-c" "$m.mmb" < host.flat.mm0 > "$m-c.log" 2>&1
done
awk '$1=="axiom" {n++; if($2=="ax_ac")exit 1} END{if(n!=23)exit 1; print n " axioms"}' host.flat.mm0
negative() {
  local name=$1 target=$2 pattern=$3 replacement=$4
  awk -v t="$target" -v p="$pattern" -v r="$replacement" '$2==t{changed=sub(p,r)} {print} END{if(!changed)exit 1}' host.flat.mm0 > "bad-$name.mm0"
  if "$bin/mm0-c" stripped.mmb < "bad-$name.mm0" > "bad-$name.log" 2>&1; then echo "Accepted mutation: $name"; exit 1; fi
  printf 'Rejected %s\n' "$name"
}
negative buffer x_writeBytes x_rsi x_rdi
negative count x_writeArgs x_rdx x_rdi
negative clobber x_writeRegs 'x_reg S x_rax = Z' 'x_reg R x_rax = Z'
negative error x_writeError ' S B Z bytes_empty' ' S B Z B'
negative short x_writeShort 'bytes_slice B mz Z' 'bytes_slice B Z Z'
negative exit x_faultNotExit '~ x_exitStep' 'x_exitStep'
wc -c normal.mmb stripped.mmb host.flat.mm0
echo OK
