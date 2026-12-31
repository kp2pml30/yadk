# To be sourced in the root of the repository, with `lisp` as the ya-elab: what builds the parts of the compiler

wasmcc=frontend/wasmcc
# OUT FILE ...: M-YAIR to an ELF
build_elf() {
	"$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$1.yair" && "$lisp" -I elab -I . cmd/yc.scm "$1.yair" "$1.elf" \
		&& chmod +x "$1.elf" && mv -- "$1.elf" "$1" && rm -- "$1.yair"
}
# OUT
build_front() { build_elf "$1" backend/baseline/start.myair $wasmcc/{reasons,instance,state,read,sections,control,ops,finish,main}.myair; }
build_baseline() { build_elf "$1" libs/yair/yart/heap_v01/classes.myair backend/baseline/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair; }
# OUT EXPORT FILE ...: the runtime, with the FILEs as the start of the program, which runs the function EXPORT
build_runtime() {
	"$lisp" -I elab -I . frontend/myair/main.scm $wasmcc/{instance,runtime,link}.myair "${@:3}" >"$1.yair" \
		&& "$lisp" -I elab -I . $wasmcc/runtime.scm $wasmcc/instance.myair "$1.yair" "$2" "$1.records" && mv -- "$1.records" "$1" && rm -- "$1.yair"
}
# OUT: the one of wasmcc.sh, with WASIp1 on the streams of YART
build_program() {
	build_runtime "$1" _start libs/yair/yart/copy/copy.myair libs/yair/yart/files/{layout,linux_amd64,files}.myair libs/yair/wasip1/wasip1.myair $wasmcc/program.myair
}
# DIR: what is missing of the parts `front`, `program` and `baseline`. Each comes to its place by `mv`, so 2 runs at the same time do no harm
build_parts() {
	local dir part
	if [[ -x $1/front && -s $1/program && -x $1/baseline ]]; then return; fi
	lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
	dir=$(mktemp -d -p "$1")
	for part in front program baseline; do
		[[ -s $1/$part ]] || { "build_$part" "$dir/$part" && mv -T -- "$dir/$part" "$1/$part"; } || { rm -rf -- "$dir"; return 1; }
	done
	rm -rf -- "$dir"
}
# FRONT RUNTIME BASELINE IN OUT [NAME]: the status of the first one that fails; a refusal is a line on stderr, about the NAME
compile_module() {
	local line at why got=0
	cat -- "$2" "$4" | "$1" >"$5.records" 2>"$5.refused" || got=$?
	if ((got == 1)); then
		line=$(<"$5.refused") at=$((16#${line:0:14})) why=$((16#${line:14:2}))
		echo "${6:-$4}: octet $at: $(sed -n "s/^(define [^ ]* $why) # //p" $wasmcc/reasons.myair)" >&2
	elif ((got != 0)); then cat -- "$5.refused" >&2; fi
	((got != 0)) || "$3" <"$5.records" >"$5" || got=$?
	rm -f -- "$5.records" "$5.refused"
	((got == 0)) || { rm -f -- "$5"; return "$got"; }
	chmod +x -- "$5"
}
