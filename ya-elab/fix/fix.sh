# `ya-prove fix`, which ya-elab/prove.sh runs: writes the statements and the certificates that the
# (proof ...) forms of sources lack (fix/main.scm). It needs ya-elab and coreutils
# Exit status: 0 when nothing is left to do, 1 when something is, 2 for a wrong command line
set -euo pipefail
runtime=$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")

usage() {
	echo 'usage: ya-prove fix [--check] [--limit N] [--cold] FILE.scm...
Writes computed statements and certificates into (proof ...) forms; --check only says what it would write' >&2
	exit 2
}

# the new file before it is FILE, while there is one
part=

# replace FILE OLD NEW: FILE, whose bytes are OLD, has those of NEW, at once and with its mode
replace() {
	local to=$1 old=$2 new=$3
	part=$(mktemp "$(dirname "$to")/.$(basename "$to").fix.XXXXXX") || return 1
	if cp -p -- "$to" "$part" && cat -- "$new" >"$part" && cmp -s -- "$old" "$to" && mv -fT -- "$part" "$to"; then part=; return 0; fi
	rm -f -- "$part"
	part=
	return 1
}

# fix FILE: → 0, or 1 when something is left
fix() {
	local file=$1 to layout roots status=0
	to=$(realpath -e -- "$file") || return 1
	cp -- "$to" "$s/old" && chmod u+w "$s/old" || return 1
	rm -f -- "$s/new"
	ya-elab -I "$runtime" "$runtime/fix/prepare.scm" "$to" "$s/old" "$s/entry.scm" >"$s/layout" || { cat "$s/layout" >&2; return 1; }
	mapfile -d '' -t layout <"$s/layout"
	roots=(-I "$s/libraries" -I "${layout[0]}")
	# as ya-elab/prove-input.py has it for the programs of ya-elab/
	[[ ${layout[0]} != */ya-elab || ! -d ${layout[0]}/../work ]] || roots+=(-I "${layout[0]}/../work")
	ya-elab "${roots[@]}" "$s/entry.scm" "$file" "$s/old" "$s/new" "${layout[0]}" "${layout[1]}" "$mode" "$limit" "$cache" >"$s/log" || status=$?
	if ((status != 0 && status != 3)); then
		# what does not load may not read
		ya-elab -I "$runtime" "$runtime/fix/syntax.scm" "$to" -- "${layout[0]}" >&2 || true
		echo "$file: nothing written, it does not load or a tactic ends the run" >&2
		return 1
	fi
	if [[ -e $s/new ]] && ! replace "$to" "$s/old" "$s/new"; then
		echo "$file: nothing written, the file changed meanwhile or cannot be replaced" >&2
		return 1
	fi
	cat "$s/log"
	((status == 0))
}

main() {
	mode=write limit=400 cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
	local files=() file left=0
	while (($#)); do
		case $1 in
		--check) mode=check ;;
		--cold) cache= ;;
		--limit) [[ ${2-} =~ ^[0-9]+$ ]] || usage; limit=$2; shift ;;
		--) shift; files+=("$@"); break ;;
		-*) usage ;;
		*) files+=("$1") ;;
		esac
		shift
	done
	((${#files[@]})) || usage
	for file in "${files[@]}"; do
		[[ $file != *.mm0 ]] || { echo "$file: fix takes the proofs only, not the model" >&2; exit 2; }
	done
	s=$(mktemp -d)
	trap 'rm -rf -- "$s"; [[ -z $part ]] || rm -f -- "$part"' EXIT
	# the programs of runtime are no libraries of the sources
	mkdir "$s/libraries"
	ln -s "$runtime"/{core,mm0,out,fix} "$s/libraries/"
	for file in "${files[@]}"; do fix "$file" || left=1; done
	return "$left"
}

[[ ${BASH_SOURCE[0]} != "$0" ]] || main "$@"
