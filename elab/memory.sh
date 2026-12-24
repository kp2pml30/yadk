# memory_left: the kB of memory left, by the machine and each cgroup above
memory_left() {
	local kb dir limit left
	kb=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
	dir=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)
	while [[ $dir == /sys/fs/cgroup* ]]; do
		if [[ -r $dir/memory.max && -r $dir/memory.current ]] && limit=$(<"$dir/memory.max") && [[ $limit != max ]]; then
			left=$((limit - $(<"$dir/memory.current")))
			if ((left / 1024 < kb)); then kb=$((left < 0 ? 0 : left / 1024)); fi
		fi
		dir=${dir%/*}
	done
	echo "$kb"
}
