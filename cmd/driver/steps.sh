# What sx.sh and prem.sh share; me is the name in their messages

# hold_dir DIR: DIR, made when missing, is this run's until its processes, which hold the lock, are dead
hold_dir() {
	mkdir -p -- "$1/.lock" || return
	exec {lock}<"$1/.lock"
	flock -n "$lock" || { echo "$me: $1 is in use by another run" >&2; return 2; }
}

now() { date +%s.%N; }
# timed NAME COMMAND...: COMMAND, its time on stderr as NAME, its status
timed() {
	local name=$1 t0 status=0
	shift
	t0=$(now)
	"$@" || status=$?
	awk -v me="$me" -v n="$name" -v a="$t0" -v b="$(now)" 'BEGIN { printf "%s: time %s %.2f s\n", me, n, b - a }' >&2
	return "$status"
}

# killed STATUS: whether a command ended with STATUS by a signal, as one out of memory does; mm0-c rejects with 255
killed() { (($1 > 128 && $1 <= 192)); }

# give_up STATUS MESSAGE: the end of a run whose step ended with STATUS
give_up() {
	echo "$me: $2" >&2
	! killed "$1" || { echo "$me: killed by signal $(($1 - 128))" >&2; exit "$1"; }
	exit 1
}
