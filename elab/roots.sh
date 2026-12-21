# Sourced by ya-prove and the gates. The file roots lists the directories of proof sources of a tree (this
# repository or a copy of it). A library is named by its path in the tree, so -I TREE finds them all.
# .gitattributes repeats the list
mapfile -t source_roots <"$(dirname -- "${BASH_SOURCE[0]}")/roots"

# source_tree PATH: the tree, with a elab/ of its own, one of whose roots PATH is in
source_tree() {
	local d r
	d=$(dirname -- "$1")
	while [[ $d != / ]]; do
		if [[ -d $d/elab ]]; then
			for r in "${source_roots[@]}"; do
				[[ $1 != "$d/$r"/* ]] || { printf '%s\n' "$d"; return; }
			done
		fi
		d=$(dirname -- "$d")
	done
	return 1
}

# copy_sources OUT: the tracked files of this repository's roots, copied to OUT
copy_sources() { git ls-files -z -- "${source_roots[@]}" | tar --null -T - -cf - | tar -C "$1" -xf -; }

# link_sources TREE OUT: OUT gets links to the roots TREE has
link_sources() {
	local r
	for r in "${source_roots[@]%%/*}"; do
		[[ ! -e $1/$r || -e $2/$r ]] || ln -s "$1/$r" "$2/$r"
	done
}
