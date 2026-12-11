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

# mmb_command MMU MMB: into the array mmb the command writing MMU's MMB, `mm0-rs compile` ($rs), or
# with YA_MMB=ours ya-elab/mmu-mmb.scm ($lisp)
mmb_command() {
	case ${YA_MMB:-mm0-rs} in
	mm0-rs) mmb=("$rs" compile -q "$1" "$2") ;;
	ours) mmb=("$lisp" ya-elab/mmu-mmb.scm "$1" "$2") ;;
	*) echo "YA_MMB is mm0-rs or ours, not $YA_MMB" >&2; exit 2 ;;
	esac
}

proof_command() {
	local out
	out=$(nix build --no-link --print-out-paths .#ya-prove) || return
	printf '%s/bin/ya-prove\n' "$out"
}
