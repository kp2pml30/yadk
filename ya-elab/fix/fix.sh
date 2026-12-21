# `ya-prove fix`, which ya-elab/prove.sh runs: writes the statements and the certificates that the
# (proof ...) forms of sources lack (fix/main.scm). It needs ya-elab, sed and coreutils
# Exit status: 0 when nothing is left to do, 1 when something is, 2 for a wrong command line
set -euo pipefail
runtime=$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")
# shellcheck source=../roots.sh
source "$runtime/roots.sh"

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

# prepare TO SOURCE: makes entry.scm and layout, as fix/prepare.scm has them, for the file TO with the
# text of SOURCE, and dirs, the directories of its libraries
prepare() {
	ya-elab -I "$runtime" "$runtime/fix/prepare.scm" "$1" "$2" "$s/entry.scm" >"$s/layout" || { cat "$s/layout" >&2; return 1; }
	mapfile -d '' -t layout <"$s/layout"
	dirs=("${layout[0]}")
	# as ya-elab/prove-input.py has it: a program outside ya-elab/ has the libraries of its own directory only
	local tree
	if [[ ${layout[0]} == */ya-elab ]]; then tree=${layout[0]%/*}
	elif [[ ${layout[1]} == '#false' ]] || ! tree=$(source_tree "$1"); then return 0
	fi
	dirs+=("$tree/work" "$tree")
}

# entry SOURCE MODE LEFT [ROOT...]: runs entry.scm as fix/main.scm's fix-main says
entry() {
	local source=$1 run=$2 left=$3 status=0 dir include=(-I "$s/libraries")
	shift 3
	for dir in "${dirs[@]}"; do include+=(-I "$dir"); done
	ya-elab "$@" "${include[@]}" "$s/entry.scm" "$file" "$source" "$s/new" "${layout[@]}" "$run" "$limit" "$cache" "($left)" >"$s/log" 2>"$s/errors" || status=$?
	# the entry is the text of a program
	sed "s|$s/entry.scm|${file//[\\&|]/\\&}|g" "$s/errors" >&2
	return "$status"
}

# the names of the theorems that the edits in new do not change, though their forms were edited
others() {
	local to=$1 overlay status=0
	overlay=$(mktemp -d "$s/overlay.XXXXXX")
	if [[ ${layout[1]} == '#false' ]]; then
		prepare "$to" "$s/new" || return 1
	else
		mkdir -p "$overlay/$(dirname "${to#"${layout[0]}/"}")"
		cp -- "$s/new" "$overlay/${to#"${layout[0]}/"}"
	fi
	cp -- "$s/log" "$s/report"
	entry "$s/new" verify "$(<"$s/new.names")" -I "$overlay" || return 1
	wrong=$(<"$s/log")
	cp -- "$s/report" "$s/log"
}

# fix FILE: → 0, or 1 when something is left
fix() {
	local file=$1 to layout dirs status left='' wrong
	to=$(realpath -e -- "$file") || return 1
	if (($(stat -c %h -- "$to") > 1)); then
		echo "$file: nothing written, it has more than 1 hard link, which a new file in its place would part" >&2
		return 1
	fi
	cp -- "$to" "$s/old" && chmod u+w "$s/old" || return 1
	while true; do
		rm -f -- "$s/new" "$s/new.names"
		prepare "$to" "$s/old" || return 1
		status=0 wrong=
		entry "$s/old" "$mode" "$left" || status=$?
		if ((status != 0 && status != 3)); then
			# what does not load may not read
			ya-elab -I "$runtime" "$runtime/fix/syntax.scm" "$to" -- "${dirs[@]}" >&2 || true
			echo "$file: nothing written, it does not load or a tactic ends the run" >&2
			return 1
		fi
		[[ -e $s/new ]] || break
		if ! others "$to"; then
			echo "$file: nothing written, it does not load with the edits" >&2
			return 1
		fi
		[[ -n $wrong ]] || break
		left+=" $wrong"
	done
	if [[ $mode == write && -e $s/new ]] && ! replace "$to" "$s/old" "$s/new"; then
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
