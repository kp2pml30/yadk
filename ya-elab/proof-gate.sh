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

proof_command() {
	if [[ -x .local/prove/bin/ya-prove ]]; then
		printf '%s\n' "$PWD/.local/prove/bin/ya-prove"
	else
		local out
		out=$(nix build --no-link --print-out-paths .#ya-prove) || return
		printf '%s/bin/ya-prove\n' "$out"
	fi
}
