# Common functions of the proof gates and ya-prove; leave task selection to the corpus gate. The
# functions on proofs read lisp (ya-elab), rs (mm0-rs, an array), c (mm0-c) and a caller's TL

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

# a label is a caller's, for 1 command, not the environment's
unset TL

# YA_MMB, how the MMB mm0-c judges is made: direct (the default), written by ya-elab from the proofs
# in memory; ours, from ya-elab's MMU by mmu-mmb.scm; mm0-rs, from that MMU by `mm0-rs compile`
YA_MMB=${YA_MMB:-direct}
case $YA_MMB in
direct) out_format=mmb mmb_origin='written by ya-elab' ;;
ours | mm0-rs) out_format=mmu mmb_origin="converted by $YA_MMB (exit 0) from our MMU" ;;
*) echo "YA_MMB is direct, ours or mm0-rs, not $YA_MMB" >&2; exit 2 ;;
esac
# A run writes BASE.$out_format; `out_format=mmu FUNCTION ...` is for a run whose MMU is what is tested
elab_dir=$(dirname "${BASH_SOURCE[0]}")
# shellcheck source=roots.sh
source "$elab_dir/roots.sh"

# The limit of our MMB writer, far slower than mm0-rs
ours_limit=(timeout 3600)

# convert_mmu BASE: BASE.mmb made of BASE.mmu by mmu-mmb.scm with YA_MMB=ours, else by mm0-rs; TL
# labels its time for the gate's `timed`. mm0-rs must count as many declarations as the MMU has
convert_mmu() {
	local pre=() code=0 made
	[[ -z ${TL:-} ]] || pre=(timed "$TL")
	rm -f -- "$1.mmb"
	if [[ $YA_MMB == ours ]]; then
		"${pre[@]}" "${ours_limit[@]}" "$lisp" "$elab_dir/mmu-mmb.scm" "$1.mmu" "$1.mmb"
		return
	fi
	"${pre[@]}" "${rs[@]}" compile "$1.mmu" "$1.mmb" >"$1.count" 2>&1 || code=$?
	((code == 0)) || { cat "$1.count" >&2; return "$code"; }
	made=$(awk '/^[0-9]+ sorts, [0-9]+ term\/def, [0-9]+ ax\/thm$/ { n = $1 + $3 + $5 } END { print n + 0 }' "$1.count")
	[[ $made == "$(grep -cE '^\((local )?(sort|term|def|axiom|theorem) ' "$1.mmu")" ]] ||
		{ echo "mm0-rs has $made declarations, another number than $1.mmu" >&2; return 1; }
}

# judge BASE MM0: 0 when mm0-c accepts BASE.mmb, converted from BASE.mmu unless ya-elab wrote it, 1
# when it rejects, 2 when the conversion fails (it may still write an MMB, which is not used), 3 when
# it times out; judge_status is the exit status of the step that failed
judge() {
	judge_status=0
	: >"$1.rs.log"
	: >"$1.c.log"
	if [[ $out_format == mmu ]]; then
		convert_mmu "$1" >"$1.rs.log" 2>&1 || judge_status=$?
		((judge_status != 124)) || return 3
		((judge_status == 0)) || return 2
	fi
	"$c" "$1.mmb" <"$2" >"$1.c.log" 2>&1 || { judge_status=$?; return 1; }
}

# strip_mmb BASE: BASE.stripped.mmb, the judged BASE.mmb without its index, the same bytes for each
# YA_MMB
strip_mmb() { python3 -IB "$elab_dir/strip-mmb.py" "$1.mmb" "$1.stripped.mmb"; }

# pinned DIR PIN FILE...: PIN has the sha256 of each FILE of DIR. An indexed MMB, whose index has the
# names audits read, is left out with YA_MMB=mm0-rs: mm0-rs writes another index
pinned() {
	local dir=$1 pin=$2 file files=() line
	shift 2
	for file do
		[[ $YA_MMB == mm0-rs && $file == *.mmb && $file != *.stripped.mmb ]] || files+=("$file")
	done
	(cd "$dir" && sha256sum "${files[@]}") >"$dir/pinned" || return
	while read -r line; do
		grep -Fxq -- "$line" "$pin" || { echo "not in $pin: $line" >&2; return 1; }
	done <"$dir/pinned"
}

# write_key TASK BEFORE DIR: elab/corpus/TASK.key after a passing run, if the inputs and tools are those of BEFORE, its key when the
# run began, and its pins on disk what the run made: DIR/expect and DIR/pinned
write_key() {
	local pins=elab/corpus/$1 now=$3/key part=elab/corpus/.$1.key.$$
	python3 -I -B "$elab_dir/corpus/keys.py" "$lisp" key "$1" >"$now" || return
	cmp -s <(grep -v '^pins ' "$2") <(grep -v '^pins ' "$now") || { echo "$1: no key: other inputs or tools than when the run began" >&2; return 1; }
	cmp -s "$3/expect" "$pins.expect" && cmp -s "$3/pinned" "$pins.sha256" || { echo "$1: no key: other pins than the run made" >&2; return 1; }
	cp "$now" "$part" && mv -T "$part" "$pins.key"
}

# same_again BASE COMMAND...: the run COMMAND, which takes --out, writes BASE.$out_format again
same_again() {
	local base=$1
	shift
	"$@" --out "$base.warm.$out_format" >"$base.warm.log" 2>&1 && cmp "$base.$out_format" "$base.warm.$out_format"
}

# Require a normal rejection and the diagnostic of convert_mmu's converter for this proof
mmb_rejected() {
	local expected=$4
	[[ $YA_MMB != ours ]] || expected=$3
	[[ $2 == 1 ]] && grep -Fq -- "$expected" "$1"
}

# compare_stripped_mmb MMU [MMB]: mm0-rs's stripped MMB of MMU is MMB, by default the one mmu-mmb.scm
# makes of MMU, byte for byte; says which step failed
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
	local compared=${2:-$dir/ours.mmb}
	{ [[ -n ${2:-} ]] || step 'our writer' "${ours_limit[@]}" "$lisp" "$elab_dir/mmu-mmb.scm" "$1" "$compared" --strip; } &&
		step mm0-rs "${rs[@]}" compile -q -s "$1" "$dir/reference.mmb" &&
		step comparison cmp "$compared" "$dir/reference.mmb"
)

# The times of negative controls by kind, for `time:` lines. lap starts the clock; lap KIND [LOG]
# adds the time since the last lap to KIND, and the units LOG, a run of ya-elab, did not have in the
# cache; laps LABEL prints the kinds since the last laps on a line, and adds them to laps_total
declare -A lap_us=() lap_made=()
lap_kinds=() lap_total=0
lap() {
	local now=${EPOCHREALTIME/[.,]/} made
	if (($#)); then
		[[ -n ${lap_us[$1]:-} ]] || lap_kinds+=("$1")
		lap_us[$1]=$((${lap_us[$1]:-0} + now - lap_at))
		if [[ -n ${2:-} ]] && made=$(grep -oP '^cache: \d+ hits, \K\d+' "$2"); then
			lap_made[$1]=$((${lap_made[$1]:-0} + made))
		fi
	fi
	lap_at=$now
}
seconds() { printf '%d.%02d s' $(($1 / 1000000)) $(($1 % 1000000 / 10000)); }
laps() {
	local kind line=
	for kind in "${lap_kinds[@]}"; do
		line+="${line:+, }$kind $(seconds "${lap_us[$kind]}")${lap_made[$kind]:+ (${lap_made[$kind]} units made)}"
		lap_total=$((lap_total + lap_us[$kind]))
	done
	echo "time: $1: ${line:-none}"
	lap_us=() lap_made=() lap_kinds=()
}
laps_total() { echo "time: controls: $(seconds "$lap_total")"; }

proof_command() {
	local out
	out=$(nix build --no-link --print-out-paths .#ya-prove) || return
	printf '%s/bin/ya-prove\n' "$out"
}
