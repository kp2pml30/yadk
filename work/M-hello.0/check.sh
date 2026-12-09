#!/usr/bin/env bash
# M-hello.0 L0 smoke check; prints OK last on success
set -euo pipefail

if ! command -v readelf >/dev/null; then
	exec nix shell nixpkgs#binutils -c bash "$0" "$@"
fi

here=$(cd "$(dirname "$0")" && pwd)
out="$here/out"
rm -rf "$out"
mkdir -p "$out"

fail() {
	echo "FAIL: $*" >&2
	exit 1
}

emit() {
	python3 -I "$here/emit.py" "$here/fixtures/$1.yair" "$out/$1"
}

# field checks against readelf -hl, independent of the emitter's own constants
check_elf() {
	local bin="$out/$1" size hl load
	size=$(stat -c %s "$bin")
	readelf -hl "$bin" >"$out/$1.readelf" 2>"$out/$1.readelf.err"
	cat "$out/$1.readelf"
	[ ! -s "$out/$1.readelf.err" ] || fail "$1: readelf warnings: $(cat "$out/$1.readelf.err")"
	hl="$out/$1.readelf"
	grep -Eq '^ +Class: +ELF64$' "$hl" || fail "$1: class"
	grep -Eq '^ +Data: +2.s complement, little endian$' "$hl" || fail "$1: endianness"
	grep -Eq '^ +Type: +EXEC ' "$hl" || fail "$1: type"
	grep -Eq '^ +Machine: +Advanced Micro Devices X86-64$' "$hl" || fail "$1: machine"
	grep -Eq '^ +Entry point address: +0x400078$' "$hl" || fail "$1: entry"
	grep -Eq '^ +OS/ABI: +UNIX - System V$' "$hl" || fail "$1: osabi"
	grep -Eq '^ +Version: +1 \(current\)$' "$hl" || fail "$1: ident version"
	grep -Eq '^ +Start of program headers: +64 ' "$hl" || fail "$1: phoff"
	grep -Eq '^ +Size of this header: +64 ' "$hl" || fail "$1: ehsize"
	grep -Eq '^ +Size of program headers: +56 ' "$hl" || fail "$1: phentsize"
	grep -Eq '^ +Number of program headers: +1$' "$hl" || fail "$1: phnum"
	grep -Eq '^ +Number of section headers: +0$' "$hl" || fail "$1: shnum"
	load=$(awk '$1 == "LOAD" { getline n; print $2, $3, n }' "$hl")
	read -r off vaddr filesz memsz flags1 flags2 align <<<"$load"
	[ "$off" = 0x0000000000000000 ] || fail "$1: p_offset $off"
	[ "$vaddr" = 0x0000000000400000 ] || fail "$1: p_vaddr $vaddr"
	[ $((filesz)) -eq "$size" ] && [ $((memsz)) -eq "$size" ] || fail "$1: filesz/memsz $filesz/$memsz vs $size"
	[ "$flags1 $flags2" = "R E" ] || fail "$1: flags $flags1 $flags2"
	[ "$align" = 0x1000 ] || fail "$1: align $align"
}

# run $1, compare raw stdout bytes with $2, require empty stderr and exit status $3
run_matches() {
	local bin="$out/$1" status=0
	"$bin" >"$out/$1.stdout" 2>"$out/$1.stderr" || status=$?
	cmp -s "$out/$1.stdout" "$2" && [ ! -s "$out/$1.stderr" ] && [ "$status" -eq "$3" ]
}

printf 'hello world\n' >"$out/hello.expected"
printf 'head tail\n' >"$out/two-writes.expected"
[ "$(od -An -tx1 "$out/hello.expected" | tr -d ' \n')" = 68656c6c6f20776f726c640a ] || fail "hello fixture bytes"

for name in hello two-writes; do
	emit "$name"
	check_elf "$name"
	run_matches "$name" "$out/$name.expected" "$([ "$name" = hello ] && echo 0 || echo 1)" \
		|| fail "$name: stdout/stderr/status mismatch, see $out/$name.{stdout,stderr}"
	echo "$name: stdout, stderr and exit status match"
done

emit exit-only
check_elf exit-only
! run_matches exit-only "$out/hello.expected" 0 || fail "exit-only image passed the hello stdout check"
run_matches exit-only /dev/null 0 || fail "exit-only: expected empty stdout and status 0"
echo "exit-only: rejected by the hello stdout check"

emit empty-slices
run_matches empty-slices /dev/null 0 || fail "empty-slices: expected empty stdout and status 0"
echo "empty-slices: count 0 and end-of-D slice accepted, no output"

for bad in "$here"/fixtures/bad/*.yair; do
	if python3 -I "$here/emit.py" "$bad" "$out/bad" 2>"$out/bad.err"; then
		fail "accepted out-of-profile fixture $bad"
	fi
	[ ! -e "$out/bad" ] || fail "$bad left an output file"
	grep -q "^emit: $bad:[0-9]*: " "$out/bad.err" || fail "$bad: not a located emitter error: $(cat "$out/bad.err")"
	if [[ $bad == */count-over-linux-bound.yair ]]; then
		grep -q 'exceeds Linux write bound' "$out/bad.err" || fail "$bad: write limit not checked before slice bounds"
	fi
	echo "rejected $(basename "$bad"): $(cat "$out/bad.err")"
done

echo OK
