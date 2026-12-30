# To be sourced in the root of the repository, with `lisp` as the ya-elab: what builds the parts of the compiler

wasmcc=frontend/wasmcc
# OUT FILE ...: M-YAIR to an ELF
build_elf() {
	"$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$1.yair" && "$lisp" -I elab -I . cmd/yc.scm "$1.yair" "$1.elf" \
		&& chmod +x "$1.elf" && mv -- "$1.elf" "$1" && rm -- "$1.yair"
}
# OUT
build_front() { build_elf "$1" backend/baseline/start.myair $wasmcc/{reasons,instance,state,read,sections,control,ops,finish,main}.myair; }
build_baseline() { build_elf "$1" backend/baseline/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair; }
# OUT EXPORT FILE ...: the runtime, with the FILEs as the start of the program, which runs the function EXPORT
build_runtime() {
	"$lisp" -I elab -I . frontend/myair/main.scm $wasmcc/{instance,runtime,link}.myair "${@:3}" >"$1.yair" \
		&& "$lisp" -I elab -I . $wasmcc/runtime.scm $wasmcc/instance.myair "$1.yair" "$2" "$1.records" && mv -- "$1.records" "$1" && rm -- "$1.yair"
}
# OUT: the one of wasmcc.sh, with WASIp1 on the streams of YART
build_program() {
	build_runtime "$1" _start libs/yair/yart/copy/copy.myair libs/yair/yart/files/{layout,linux_amd64,files}.myair libs/yair/wasip1/wasip1.myair $wasmcc/program.myair
}
# FRONT RUNTIME BASELINE IN OUT: the status of the first one that fails; a refusal is a line on stderr
compile_module() {
	local line at why got=0
	cat -- "$2" "$4" | "$1" >"$5.records" 2>"$5.refused" || got=$?
	if ((got == 1)); then
		line=$(<"$5.refused") at=$((16#${line:0:14})) why=$((16#${line:14:2}))
		echo "$4: octet $at: $(sed -n "s/^(define [^ ]* $why) # //p" $wasmcc/reasons.myair)" >&2
	elif ((got != 0)); then cat -- "$5.refused" >&2; fi
	((got != 0)) || "$3" <"$5.records" >"$5" || got=$?
	rm -f -- "$5.records" "$5.refused"
	((got == 0)) || { rm -f -- "$5"; return "$got"; }
	chmod +x -- "$5"
}
