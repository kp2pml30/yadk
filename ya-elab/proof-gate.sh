# Common options for the proof gates; leave task selection to the corpus gate
proof_options() {
	local arg
	test_mode= cold=() rest=()
	for arg do
		case $arg in
		--test) test_mode=1 ;;
		--cold) cold=(--cold) ;;
		*) rest+=("$arg") ;;
		esac
	done
}

# The limit of our MMB writer, far slower than mm0-rs
ours_limit=(timeout 3600)

# mmb_command MMU MMB: into the array mmb the command writing MMU's MMB, `mm0-rs compile` ($rs), or
# with YA_MMB=ours ya-elab/mmu-mmb.scm ($lisp)
mmb_command() {
	case ${YA_MMB:-mm0-rs} in
	mm0-rs) mmb=("${rs[@]}" compile -q "$1" "$2") ;;
	ours) mmb=("${ours_limit[@]}" "$lisp" ya-elab/mmu-mmb.scm "$1" "$2") ;;
	*) echo "YA_MMB is mm0-rs or ours, not $YA_MMB" >&2; exit 2 ;;
	esac
}

# Require a normal rejection and the selected converter's diagnostic for this proof
mmb_rejected() {
	local expected=$4
	[[ ${YA_MMB:-mm0-rs} != ours ]] || expected=$3
	[[ $2 == 1 ]] && grep -Fq -- "$expected" "$1"
}

# compare_stripped_mmb MMU: our stripped MMB is mm0-rs's byte for byte; says which step failed
compare_stripped_mmb() (
	dir=$(mktemp -d) || return 1
	trap 'rm -rf -- "$dir"' EXIT
	step() {
		local what=$1 code=0
		shift
		"$@" || code=$?
		((code == 0)) || echo "stripped MMB: $what failed: exit $code$( ((code != 124)) || echo ' (timeout)')" >&2
		return "$code"
	}
	step 'our writer' "${ours_limit[@]}" "$lisp" ya-elab/mmu-mmb.scm "$1" "$dir/ours.mmb" --strip &&
		step mm0-rs "${rs[@]}" compile -q -s "$1" "$dir/reference.mmb" &&
		step comparison cmp "$dir/ours.mmb" "$dir/reference.mmb"
)

proof_command() {
	local out
	out=$(nix build --no-link --print-out-paths .#ya-prove) || return
	printf '%s/bin/ya-prove\n' "$out"
}
