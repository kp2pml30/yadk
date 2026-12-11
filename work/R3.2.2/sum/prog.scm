# Transpiled once from R3.2.2/sum/prog.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 sum prog)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk defs) F) R3.2.2/bk/defs:))
	(export F)
	(begin
		(define F (unit "R3.2.2/sum/prog"))
		(import-unit F R3.2.2/bk/defs:F)
		# `sum` (namespace `sx_`): `main` jumps to `loop(3, 0)`; `loop(n, acc)` goes to `done(acc)` if `n = 0`, else to
		# `step(n, acc)`; `step(n, acc)` jumps to `loop(n - 1, acc + n)`; `done(acc)` exits with `acc = 6`. Code values 0..3
		(def F sx_w () class #"ir_tWord ir_w64")
		(def F sx_sigL () class #"ir_l2 sx_w sx_w")
		(def F sx_sigD () class #"ir_l1 sx_w")
		(def F sx_main () class
			#"ir_op (ir_fConst64 c3) cz (ir_op (ir_fConst64 cz) cz (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n1 ir_n2))))")
		(def F sx_loop () class
			#"ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_op (ir_fAddr ir_n3 sx_sigD) cz (ir_op (ir_fAddr ir_n2 sx_sigL) cz (ir_br ir_n2 (ir_jmp ir_n1 (ir_l1 ir_n5)) (ir_jmp cz (ir_l2 ir_n5 ir_n4))))))")
		(def F sx_step () class
			#"ir_op ir_fAdd64 (ir_l2 ir_n1 cz) (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_l2 ir_n2 cz) (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n3 ir_n1)))))")
		(def F sx_done () class #"ir_op (ir_fConst64 c6) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz))")
		(def F sx_L () class
			#"ir_pair (ir_block cz cz sx_main) (ir_pair (ir_block ir_n1 sx_sigL sx_loop) (ir_pair (ir_block ir_n2 sx_sigL sx_step) (ir_pair (ir_block ir_n3 sx_sigD sx_done) cz)))")))
