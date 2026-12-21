#!/usr/bin/env bash
# SX to an amd64 ELF, untrusted, for tests: FUNCTION is a function without parameters, giving a Bool, of PROGRAM, a
# define-sx that the library LIB.scm exports. The ELF exits 0 on 'True and 1 on 'False, and faults when an arena of 2^K
# cells is full. LIB.scm is named by its path from this repository's root
# Usage: sxcc.sh LIB.scm PROGRAM FUNCTION OUT.elf [K [OUT.yair]]
# K defaults to 12. OUT.yair is the backend's input, which cmd/yaircc.sh compiles with a proof
# YA_ELAB: the ya-elab to run, else the flake's. Exit 1 refused, 2 usage
set -euo pipefail
(($# >= 4 && $# <= 6)) || { sed -n 's/^# Usage: /usage: /p' "${BASH_SOURCE[0]}" >&2; exit 2; }
root=$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")
lib=$(realpath --relative-to="$root" -e -- "$1") program=$2 function=$3
out=$(realpath -m -- "$4") k=${5:-12} yair=${6:+$(realpath -m -- "$6")}
[[ $lib == *.scm && $lib != ../* ]] || { echo "sxcc: $1 is not a .scm of $root" >&2; exit 2; }
[[ -z ${YA_ELAB:-} ]] || YA_ELAB=$(realpath -e -- "$YA_ELAB")
cd "$root"
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
lib=${lib%.scm}
printf '(import (owl toplevel) (cmd sxcc) (only (%s) %s))\n(define (main sys) (sxcc sys %s (quote %s)))\n' \
	"${lib//\// }" "$program" "$program" "$function" >"$s/main.scm"
"$lisp" -I . "$s/main.scm" "$out" "$k" ${yair:+"$yair"}
chmod +x "$out"
