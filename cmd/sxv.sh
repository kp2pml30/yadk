#!/usr/bin/env bash
# A certified compile by the verified SX compiler: TEXT, a program as SX text, to the ELF OUT, in DIR/run the theorems
# sx_cmd_t0 and sx_cmd_result of the run (cmd/sxv.scm), and in DIR the closed theorem sxv_elf of what OUT does (cmd/sxc-elf.sh).
# With --says UNIT also those that UNIT, about this program, has: for cat, bootstrap/sx-compiler/top/cat-says
# Usage: sxv.sh TEXT OUT DIR [--says UNIT] [OPTION of ya-prove sx ...]
# YA_ELAB and MM0_C are the programs to run, else the flake's
set -euo pipefail
usage() { sed -n 's/^# Usage: /usage: /p' "${BASH_SOURCE[0]}" >&2; exit 2; }
(($# >= 3)) || usage
root=$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")
text=$(realpath -e -- "$1") out=$(realpath -m -- "$2") dir=$(realpath -m -- "$3")
shift 3
says=()
if [[ ${1-} == --says ]]; then
	(($# >= 2)) || usage
	says=("$2")
	shift 2
fi
cd "$root"
[[ ${#says[@]} == 0 || -f ${says[0]}.mm0 ]] || { echo "sxv: no unit ${says[0]} in $root" >&2; exit 2; }
YA_ELAB=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
MM0_C=${MM0_C:-$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c}
export YA_ELAB MM0_C PATH="$(dirname "$YA_ELAB"):$(dirname "$MM0_C"):$PATH"
mkdir -p -- "$dir"
# shellcheck source=driver/steps.sh
source cmd/driver/steps.sh
# sxc-elf.sh takes the run's theorems from it
hold_cache "$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")"
od -An -v -tu1 -w1 "$text" | awk '{ printf "(Cons %d ", $1 } END { printf "Nil"; while (NR--) printf ")"; print "" }' >"$dir/in"
bash cmd/driver/sx.sh cmd/sxv.scm "$dir/in" "$out" --keep "$dir/run" "$@"
bash cmd/sxc-elf.sh "$dir/run" "$dir" "${says[@]}"
