#!/usr/bin/env bash
# A program of the Lisp to an ELF through the baseline compiler: the expander and the 1st pass of today, then the compiler in M-YAIR
# Usage: lisp.sh IN.scm OUT [DIR], where DIR gets the records of each rank as text: rank-2, rank-1 and rank-0
# BASELINE is the compiler, built first if there is none yet, else it is built for each run; YA_ELAB is the ya-elab, else the flake's
# HEAP is the text of the collector, or `none`, if not that of yart/heap
set -euo pipefail
(($# == 2 || $# == 3)) || { sed -n 's/^# Usage: /usage: /p' "$0" >&2; exit 2; }
in=$(realpath -- "$1") out=$(realpath -m -- "$2") show=${3:+$(realpath -m -- "$3")}
heap=$(realpath -m -- "${HEAP:-$(dirname "$0")/../../yart/heap/linux_amd64.yair}")
[[ ${HEAP:-} != none ]] || heap=none
cd "$(dirname "$0")/../.."
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
src=backend/baseline
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
baseline=$(realpath -m -- "${BASELINE:-$dir/baseline}")
if [[ ! -x $baseline ]]; then
	"$lisp" -I elab -I . frontend/myair/main.scm $src/{parts,arena,start,alone,main,loop,amd64,objects,lisp}.myair >"$dir/baseline.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$dir/built"
	chmod +x "$dir/built"
	mv -- "$dir/built" "$baseline"
fi
"$lisp" -I . frontend/lisp/expand/main.scm --called-lambdas frontend/lisp/library/{list,io}.scm "$in" >"$dir/core"
"$lisp" -I elab -I . $src/records.scm make "$dir/core" "$heap" "$dir/2"
from=${EPOCHREALTIME/[.,]/}
"$baseline" <"$dir/2" >"$dir/elf"
took=$((${EPOCHREALTIME/[.,]/} - from))
chmod +x "$dir/elf"
mv -T -- "$dir/elf" "$out"
echo "$(stat -c %s "$dir/2") octets of records to $(stat -c %s "$out") octets of ELF in $((took / 1000)).$(printf %03d $((took % 1000))) ms" >&2
[[ -n $show ]] || exit 0
mkdir -p -- "$show"
# the 4th word of the header says what comes out
for rank in 1 0; do
	{ head -c 24 "$dir/2"; printf '%b' "\\x0$((rank + 1))"; tail -c +26 "$dir/2"; } | "$baseline" >"$dir/$rank"
done
for rank in 2 1 0; do "$lisp" -I elab -I . $src/records.scm show "$dir/$rank" >"$show/rank-$rank"; done
