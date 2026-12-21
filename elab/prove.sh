usage() {
	echo 'usage: ya-prove PROOF.scm MODEL.mm0 [--allow FILE] [--cold] [--errors line|sexp]' >&2
	echo '   or: ya-prove fix [--check] [--limit N] [--cold] PROOF.scm...' >&2
	echo '   or: ya-prove sx RUNNER.scm IN OUT [--keep DIR] [--cold] [--strip] [--control out|result|differ|input] [--unit PATH]' >&2
	echo '   or: ya-prove sx-prem MODULE B K [ARG...] [--decoders] [--keep DIR] [--cold] [--control claim|row] [--unit PATH]' >&2
	exit 2
}
if [[ ${1-} == fix ]]; then
	shift
	exec bash "$runtime/fix/fix.sh" "$@"
fi
if [[ ${1-} == sx ]]; then
	shift
	export runtime libraries
	exec bash "$runtime/../cmd/driver/sx.sh" "$@"
fi
if [[ ${1-} == sx-prem ]]; then
	shift
	export runtime libraries
	exec bash "$runtime/../cmd/driver/prem.sh" "$@"
fi
(($# >= 2)) || usage
out_format=
# shellcheck source=/dev/null
source "$runtime/proof-gate.sh"
proof=$(realpath -e -- "$1")
model=$(realpath -e -- "$2")
shift 2
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
allow=
errors=line
while (($#)); do
	case $1 in
	--allow) (($# >= 2)) && [[ -z $allow ]] || usage; allow=$(realpath -e -- "$2"); shift ;;
	--cold) cache= ;;
	--errors) [[ ${2-} == line || ${2-} == sexp ]] || usage; errors=$2; shift ;;
	*) usage ;;
	esac
	shift
done
export RUST_MIN_STACK=67108864
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
absolute=$(realpath "$s")
s=$absolute
lisp=$(command -v ya-elab)
# unreadable ROOT...: names the sources that cannot be read, if that is why the proof does not load
unreadable() { ! "$lisp" -I "$runtime" "$runtime/fix/syntax.scm" "$proof" -- "$@" >&2; }
if ! python3 "$runtime/prove-input.py" "$proof" "$model" "$s" "$runtime" "$cache" >"$s/layout" 2>"$s/why"; then
	roots=("$(dirname "$proof")")
	! tree=$(source_tree "$proof") || roots+=("$tree/work" "$tree")
	unreadable "${roots[@]}" || cat "$s/why" >&2
	exit 1
fi
mapfile -d '' -t layout <"$s/layout"
# shellcheck disable=SC2034
rs=(mm0-rs) ours_limit=()
roots=(-I "$libraries")
for dir in "${layout[@]:2}"; do roots+=(-I "$dir"); done
self=$0
[[ ! $(command -v ya-prove) -ef $0 ]] || self=ya-prove
opts=(--fix-command "$(printf '%q fix' "$self")")
[[ -z $cache ]] || opts+=(--cache "$cache")
"$lisp" "${roots[@]}" "${layout[0]}" check --base "${layout[1]}" --errors "$errors" --out "$s/proof.$out_format" "${opts[@]}" | tee "$s/report" || {
	status=$?
	[[ -s $s/report ]] || unreadable "${layout[@]:2}" || true
	exit "$status"
}
[[ $out_format == mmb ]] || convert_mmu "$s/proof"
"$lisp" "$runtime/mm0-join.scm" "$model" "$s/joined.mm0"
mm0-c "$s/proof.mmb" <"$s/joined.mm0"
if [[ -n $allow ]]; then
	"$lisp" "$runtime/hello-audit.scm" "$s/joined.mm0" >"$s/primitives" || { cat "$s/primitives" >&2; exit 1; }
	diff -u "$allow" "$s/primitives"
fi
echo OK
