# Transpiled once from R2.3.4/yair/anyProg.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any anyProg)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair any irDefs) F) model/yair/any/irDefs:))
	(export F)
	(begin
		(define F (unit "model/yair/any/anyProg"))
		(import-unit F model/yair/any/irDefs:F)
		# `f1` takes one bit and `f2` two bits; both exit with their first argument
		(def F any_sig1 () class #"ir_l1 (ir_tWord ir_w1)")
		(def F any_sig2 () class #"ir_l2 (ir_tWord ir_w1) (ir_tWord ir_w1)")
		(def F any_sigMain () class #"ir_l1 (ir_tWord ir_w64)")
		(def F any_exitBody () class #"ir_exit cz")
		# On a table `th` of `any`: store `to-any (addr f1)` at 0 and `to-any (addr f2)` at 1, read the entry at the argument
		# `i`, then the checked cast: if it came from `code (bv 1)`, cast it and jump there with the bit 1, else trap (exit 0)
		(def F any_check () class
			#"ir_op (ir_fGet ir_tAny) (ir_l2 ir_n6 ir_n7) (ir_op (ir_fIs (ir_tCode any_sig1)) (ir_l1 cz) (ir_br cz (ir_op (ir_fCast (ir_tCode any_sig1)) (ir_l1 ir_n1) (ir_jmp cz (ir_l1 ir_n1))) (ir_exit cz)))")
		(def F any_mainBody ((th a1 a2 set)) class
			#"ir_op (ir_fTable th ir_tAny) cz (ir_op (ir_fAddr a1 any_sig1) cz (ir_op (ir_fToAny (ir_tCode any_sig1)) (ir_l1 cz) (ir_op (ir_fConst64 cz) cz (ir_eff (ir_eSet ir_tAny) (ir_l3 ir_n3 cz ir_n1) (ir_op (ir_fAddr a2 any_sig2) cz (ir_op (ir_fToAny (ir_tCode any_sig2)) (ir_l1 cz) (ir_op (ir_fConst64 c1) cz (ir_eff (ir_eSet ir_tAny) (ir_l3 ir_n6 cz ir_n1) any_check))))))))")
		(def F any_prog ((th a0 a1 a2 set) (dummy b set)) class
			#"{b | b = ir_block a0 any_sigMain (any_mainBody th a1 a2) \/ b = ir_block a1 any_sig1 any_exitBody \/ b = ir_block a2 any_sig2 any_exitBody}")))
