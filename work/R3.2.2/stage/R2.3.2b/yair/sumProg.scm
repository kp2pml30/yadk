# Transpiled once from R3.2.2/stage/R2.3.2b/yair/sumProg.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.3.2b yair sumProg)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.3.2b yair irDefs) F) R3.2.2/stage/R2.3.2b/yair/irDefs:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R2.3.2b/yair/sumProg"))
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irDefs:F)
		# `sum` and its continuation as one program term. Indices count back from the latest result; the entry
		# `p n acc ret` is the initial environment
		(def F sum_sigRet () class #"ir_l1 (ir_tWord ir_w64)")
		(def F sum_sig () class
			#"ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_l1 (ir_tCode sum_sigRet))))")
		# `n = 0`: return `acc` through `ret`
		(def F sum_arm1 () class #"ir_jmp ir_n5 (ir_l1 ir_n4)")
		# Loop: `x = load heap p`, `acc2 = acc + zext x`, `p2 = p + 1`, `n2 = n - 1`, `jump sum(p2, n2, acc2, ret)`
		(def F sum_jump2 () class #"ir_jmp cz (ir_pair ir_n13 (ir_pair ir_n4 (ir_pair ir_n1 (ir_l1 ir_n2))))")
		(def F sum_arm2 ((heap asum set)) class
			#"ir_op (ir_fMem heap) cz (ir_op ir_fLoad8 (ir_l2 cz ir_n3) (ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op ir_fSub64 (ir_l2 ir_n9 ir_n1) (ir_op (ir_fAddr asum sum_sig) cz sum_jump2)))))))")
		(def F sum_body ((heap asum set)) class
			#"ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_l2 ir_n2 cz) (ir_br cz sum_arm1 (sum_arm2 heap asum)))")
		(def F sum_retBody () class #"ir_op (ir_fConst1 cz) cz (ir_exit cz)")
		(def F sum_prog ((heap asum aret set) (dummy b set)) class
			#"{b | b = ir_block asum sum_sig (sum_body heap asum) \/ b = ir_block aret sum_sigRet sum_retBody}")
		# Ill-typed variants: the recursive jump drops `p2`; the return jump passes `ret` instead of `acc`
		(def F sum_jumpShort () class #"ir_jmp cz (ir_pair ir_n13 (ir_pair ir_n4 (ir_l1 ir_n1)))")
		(def F sum_arm2Short ((heap asum set)) class
			#"ir_op (ir_fMem heap) cz (ir_op ir_fLoad8 (ir_l2 cz ir_n3) (ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_l2 ir_n7 cz) (ir_op ir_fSub64 (ir_l2 ir_n9 ir_n1) (ir_op (ir_fAddr asum sum_sig) cz sum_jumpShort)))))))")
		(def F sum_progArity ((heap asum aret set) (dummy b set)) class
			#"{b | b = ir_block asum sum_sig (ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_l2 ir_n2 cz) (ir_br cz sum_arm1 (sum_arm2Short heap asum)))) \/ b = ir_block aret sum_sigRet sum_retBody}")
		(def F sum_arm1Code () class #"ir_jmp ir_n5 (ir_l1 ir_n5)")
		(def F sum_progType ((heap asum aret set) (dummy b set)) class
			#"{b | b = ir_block asum sum_sig (ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_l2 ir_n2 cz) (ir_br cz sum_arm1Code (sum_arm2 heap asum)))) \/ b = ir_block aret sum_sigRet sum_retBody}")
		# Tables of code values: read a continuation from a table and call it; store `addr ret` first, then call it
		(def F table_callBody () class
			#"ir_op (ir_fGet (ir_tCode sum_sigRet)) (ir_l2 cz ir_n1) (ir_jmp cz (ir_l1 ir_n3))")
		(def F table_callSig () class
			#"ir_l3 (ir_tTable ir_w64 (ir_tCode sum_sigRet)) (ir_tWord ir_w64) (ir_tWord ir_w64)")
		(def F table_setBody ((aret set)) class
			#"ir_op (ir_fAddr aret sum_sigRet) cz (ir_eff (ir_eSet (ir_tCode sum_sigRet)) (ir_l3 ir_n1 ir_n2 cz) (ir_op (ir_fGet (ir_tCode sum_sigRet)) (ir_l2 ir_n1 ir_n2) (ir_jmp cz (ir_l1 ir_n3))))")
		(def F table_setSig () class #"ir_l2 (ir_tTable ir_w64 (ir_tCode sum_sigRet)) (ir_tWord ir_w64)")
		(def F table_prog ((acall aset aret set) (dummy b set)) class
			#"{b | b = ir_block acall table_callSig table_callBody \/ b = ir_block aset table_setSig (table_setBody aret) \/ b = ir_block aret sum_sigRet sum_retBody}")))
