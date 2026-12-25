# To be sourced. A compiled program without a collector may take all memory of the PC, so none runs without a limit

# MEMORY SECONDS COMMAND ...: status 137 is no memory, 124 no time. `ulimit -v` and `prlimit --data` can't do it, as they count all the
# addresses that a program reserves
limited_to() { systemd-run --user --scope -q -p "MemoryMax=$1" -p MemorySwapMax=0 -- timeout "$2" "${@:3}"; }
limited() { limited_to 1G 10 "$@"; }
# otherwise a program that never ran would have the status 1 of systemd-run
limited true || { echo "limited: no systemd-run to limit memory with, so no compiled program may run" >&2; exit 1; }
