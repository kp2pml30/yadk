#!/usr/bin/env bash
# A certified compile by the verified SX compiler: TEXT, a program as SX text, to the ELF OUT, UNIT's theorems sx_cmd_t0 and
# sx_cmd_result of the run (cmd/sxv.scm), and in DIR the closed theorem sxv_elf of what OUT does (cmd/sxc-elf.sh)
# Usage: sxv.sh TEXT OUT UNIT DIR [OPTION of ya-prove sx ...]
# YA_ELAB and MM0_C are the programs to run, else the flake's
set -euo pipefail
(($# >= 4)) || { sed -n 's/^# Usage: /usage: /p' "${BASH_SOURCE[0]}" >&2; exit 2; }
root=$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")
text=$(realpath -e -- "$1") out=$(realpath -m -- "$2") unit=$(realpath -m -- "$3") dir=$(realpath -m -- "$4")
shift 4
cd "$root"
YA_ELAB=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
MM0_C=${MM0_C:-$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c}
export YA_ELAB MM0_C PATH="$(dirname "$YA_ELAB"):$(dirname "$MM0_C"):$PATH"
mkdir -p -- "$dir"
od -An -v -tu1 -w1 "$text" | awk '{ printf "(Cons %d ", $1 } END { printf "Nil"; while (NR--) printf ")"; print "" }' >"$dir/in"
bash cmd/driver/sx.sh cmd/sxv.scm "$dir/in" "$out" --keep "$dir/run" --unit "$unit" "$@"
bash cmd/sxc-elf.sh "$unit" "$dir"
