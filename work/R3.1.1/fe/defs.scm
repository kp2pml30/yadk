# Transpiled once from R3.1.1/fe/defs.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 fe defs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b zf1b) F) R3.1.1/stage/R2.2-zf.1b/zf1b:)
		(prefix (only (R3.1.1 stage R2.3.2b yair verified) F) R3.1.1/stage/R2.3.2b/yair/verified:))
	(export F)
	(begin
		(define F (unit "R3.1.1/fe/defs"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/zf1b:F)
		(import-unit F R3.1.1/stage/R2.3.2b/yair/verified:F)
		# De Bruijn indices beyond `ir_n13`
		(def F fe_i14 () class #"ir_s ir_n13")
		(def F fe_i15 () class #"ir_s fe_i14")
		(def F fe_i16 () class #"ir_s fe_i15")
		(def F fe_i17 () class #"ir_s fe_i16")
		(def F fe_i18 () class #"ir_s fe_i17")
		(def F fe_i19 () class #"ir_s fe_i18")
		(def F fe_i20 () class #"ir_s fe_i19")
		(def F fe_i21 () class #"ir_s fe_i20")
		(def F fe_i22 () class #"ir_s fe_i21")
		(def F fe_i23 () class #"ir_s fe_i22")
		# Every WASM value is a `(bv 64)`: an i64 as itself, an i32 `v` as `v * 2^32`, so 64-bit add, sub and eq act as
		# the i32 ones. Block signature `sp fp cp u`: operand stack top, locals base, control stack top, used slots
		(def F fe_S0 () class
			#"ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) cz)))")
		# Zero fill `p n` then enter `k` with `sp fp cp u`; copy `n` values `src` to `dst` then enter `k`
		(def F fe_sZf () class
			#"ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_pair (ir_tWord ir_w64) (ir_pair (ir_tCode fe_S0) cz))))))")
		(def F fe_sCp () class #"ir_pair (ir_tWord ir_w64) fe_sZf")
		# Tables of the instance: operand stack and locals; control records (kind 0 block, 1 loop, 2 frame; arity;
		# operand base; caller locals base; caller used slots; body or resume code; code after); budget bits
		(def F fe_hOS () class #"cz")
		(def F fe_hK () class #"ir_n1")
		(def F fe_hN () class #"ir_n2")
		(def F fe_hB () class #"ir_n3")
		(def F fe_hF () class #"ir_n4")
		(def F fe_hU () class #"ir_n5")
		(def F fe_hC1 () class #"ir_n6")
		(def F fe_hC2 () class #"ir_n7")
		(def F fe_hBT () class #"ir_n8")
		# Code values of the helper blocks; WASM code lists are their own code values
		(def F fe_aEntry () class #"ir_pair cz cz")
		(def F fe_aZf () class #"ir_pair cz ir_n1")
		(def F fe_aCp () class #"ir_pair cz ir_n2")
		(def F fe_aRet () class #"ir_pair cz ir_n3")
		(def F fe_cInvoke () class #"ws_cons (ws_inst ws_tCall mz) mz")
		(def F fe_cRet () class #"ws_cons (ws_inst ws_tRet mz) mz")
		(def F fe_brCode ((D R class)) class #"ws_cons (ws_inst ws_tBr D) R")
		# `A` if it is a set, else `mz`
		(def F fe_set ((A class)) class #"ws_if (ws_isSet A) A mz")
		(def F fe_op ((C class)) class #"ws_fst (ws_fst C)")
		(def F fe_imm ((C class)) class #"ws_snd (ws_fst C)")
		(def F fe_rest ((C class)) class #"ws_snd C")
		(def F fe_l32 ((V class)) class #"ws_if (pNat V) (pMul V u100000000) mz")
		# Templates, one per instruction; push stores at `sp`, the top is at `sp - 1`
		(def F fe_tConst ((L R class)) class
			#"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 L) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair cz cz))) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_pair ir_n3 (ir_pair cz cz)) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz))))))))))")
		(def F fe_tGet ((I R class)) class
			#"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 I) cz (ir_op ir_fAdd64 (ir_pair ir_n3 (ir_pair cz cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n3 (ir_pair ir_n4 (ir_pair cz cz))) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_pair ir_n5 (ir_pair cz cz)) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n1 cz))))))))))))")
		(def F fe_tSet ((I R class)) class
			#"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fConst64 I) cz (ir_op ir_fAdd64 (ir_pair ir_n6 (ir_pair cz cz)) (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n5 (ir_pair cz (ir_pair ir_n2 cz))) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz))))))))))))")
		(def F fe_tAdd ((R class)) class
			#"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) (ir_op ir_fSub64 (ir_pair ir_n1 (ir_pair ir_n2 cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n4 (ir_pair cz cz)) (ir_op ir_fAdd64 (ir_pair cz (ir_pair ir_n2 cz)) (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n6 (ir_pair ir_n2 (ir_pair cz cz))) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n5 cz)))))))))))))")
		(def F fe_tSub ((R class)) class
			#"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) (ir_op ir_fSub64 (ir_pair ir_n1 (ir_pair ir_n2 cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n4 (ir_pair cz cz)) (ir_op ir_fSub64 (ir_pair cz (ir_pair ir_n2 cz)) (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n6 (ir_pair ir_n2 (ir_pair cz cz))) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n5 cz)))))))))))))")
		# `eq` and `eqz` push `L` (the i32 boolean 1, `2^32`, for both widths: the result is i32) or 0
		(def F fe_tEq ((L R class)) class
			#"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) (ir_op ir_fSub64 (ir_pair ir_n1 (ir_pair ir_n2 cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n4 (ir_pair cz cz)) (ir_op ir_fEq64 (ir_pair cz (ir_pair ir_n2 cz)) (ir_br cz (ir_op (ir_fConst64 L) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n7 (ir_pair ir_n3 (ir_pair cz cz))) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n6 cz)))))))) (ir_op (ir_fConst64 cz) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n7 (ir_pair ir_n3 (ir_pair cz cz))) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n6 cz)))))))))))))))")
		(def F fe_tEqz ((L R class)) class
			#"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) (ir_br cz (ir_op (ir_fConst64 L) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n6 (ir_pair ir_n4 (ir_pair cz cz))) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 cz)))))))) (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n5 (ir_pair ir_n3 (ir_pair ir_n1 cz))) (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))))))))))))")
		# `block` (kind 0) and `loop` (kind 1): push the label `Kd N sp Bd R`, enter the body
		(def F fe_tBlock ((Kd N Bd R class)) class
			#"ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 Kd) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n4 (ir_pair cz cz))) (ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 N) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n6 (ir_pair cz cz))) (ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n7 (ir_pair ir_n5 cz))) (ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz (ir_op (ir_fAddr Bd fe_S0) cz (ir_eff (ir_eSet (ir_tCode fe_S0)) (ir_pair ir_n1 (ir_pair ir_n9 (ir_pair cz cz))) (ir_op (ir_fTable fe_hC2 (ir_tCode fe_S0)) cz (ir_op (ir_fAddr R fe_S0) cz (ir_eff (ir_eSet (ir_tCode fe_S0)) (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair cz cz))) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_pair ir_n12 (ir_pair cz cz)) (ir_jmp ir_n4 (ir_pair fe_i14 (ir_pair cz (ir_pair ir_n12 (ir_pair ir_n11 cz))))))))))))))))))))")
		# `br_if`: pop; 0 falls through to `R`, else continue with `br` before `R`
		(def F fe_tBrIf ((R Br class)) class
			#"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) (ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) (ir_br cz (ir_op (ir_fAddr R fe_S0) cz (ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))))) (ir_op (ir_fAddr Br fe_S0) cz (ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz))))))))))))")
		# `return`: a frame on top returns; a label is popped and `return` runs again
		(def F fe_tRet () class
			#"ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n3 (ir_pair cz cz)) (ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n1 cz)) (ir_op (ir_fConst64 c2) cz (ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) (ir_br cz (ir_op (ir_fAddr fe_aRet fe_S0) cz (ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))))) (ir_op (ir_fAddr fe_cRet fe_S0) cz (ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n5 (ir_pair ir_n8 (ir_pair ir_n7 cz))))))))))))")
		# `br 0`: a frame returns, a loop restarts its body, a block copies its results down and continues after it
		(def F fe_tBr0 () class
			#"ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n3 (ir_pair cz cz)) (ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n1 cz)) (ir_op (ir_fConst64 c2) cz (ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) (ir_br cz (ir_op (ir_fAddr fe_aRet fe_S0) cz (ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))))) (ir_op ir_fEq64 (ir_pair ir_n2 (ir_pair ir_n5 cz)) (ir_br cz (ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n6 cz)) (ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz (ir_op (ir_fGet (ir_tCode fe_S0)) (ir_pair cz (ir_pair ir_n8 cz)) (ir_jmp cz (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n2 cz))))))))) (ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n6 cz)) (ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n8 cz)) (ir_op (ir_fTable fe_hC2 (ir_tCode fe_S0)) cz (ir_op (ir_fGet (ir_tCode fe_S0)) (ir_pair cz (ir_pair ir_n10 cz)) (ir_op ir_fSub64 (ir_pair ir_n13 (ir_pair ir_n4 cz)) (ir_op ir_fAdd64 (ir_pair ir_n3 (ir_pair ir_n5 cz)) (ir_op (ir_fAddr fe_aCp fe_sCp) cz (ir_jmp cz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz))))))))))))))))))))))))))")
		# `br (d + 1)`: pop the label and continue with `br d`
		(def F fe_tBrUp ((Br class)) class
			#"ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n3 (ir_pair cz cz)) (ir_op (ir_fAddr Br fe_S0) cz (ir_jmp cz (ir_pair ir_n6 (ir_pair ir_n1 (ir_pair ir_n4 (ir_pair ir_n3 cz)))))))")
		# End of code: an empty control stack exits 0 (the root returns), a frame returns, a label continues after it
		(def F fe_tEnd () class
			#"ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_pair ir_n3 (ir_pair cz cz)) (ir_br cz (ir_op (ir_fConst1 cz) cz (ir_exit cz)) (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n5 (ir_pair cz cz)) (ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n1 cz)) (ir_op (ir_fConst64 c2) cz (ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) (ir_br cz (ir_op (ir_fAddr fe_aRet fe_S0) cz (ir_jmp cz (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 cz)))))) (ir_op (ir_fTable fe_hC2 (ir_tCode fe_S0)) cz (ir_op (ir_fGet (ir_tCode fe_S0)) (ir_pair cz (ir_pair ir_n5 cz)) (ir_jmp cz (ir_pair ir_n13 (ir_pair ir_n6 (ir_pair ir_n11 (ir_pair ir_n10 cz))))))))))))))))")
		# `call`: budget bit at `u + C - 1` (WF6: `u + C <= B`; the host's table stands in for a missing compare op),
		# else exit 1; push the frame `2 Nr (sp - Np) fp u R`, zero `Nl` locals, enter `Bd` with `u + C` used
		(def F fe_tCall ((Np Nl Nr C Cm Bd R class)) class
			#"ir_op (ir_fTable fe_hBT (ir_tWord ir_w1)) cz (ir_op (ir_fConst64 Cm) cz (ir_op ir_fAdd64 (ir_pair ir_n5 (ir_pair cz cz)) (ir_op (ir_fGet (ir_tWord ir_w1)) (ir_pair ir_n2 (ir_pair cz cz)) (ir_br cz (ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 c2) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n8 (ir_pair cz cz))) (ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 Nr) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n10 (ir_pair cz cz))) (ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz (ir_op (ir_fConst64 Np) cz (ir_op ir_fSub64 (ir_pair ir_n10 (ir_pair cz cz)) (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair ir_n13 (ir_pair cz cz))) (ir_op (ir_fTable fe_hF (ir_tWord ir_w64)) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair fe_i14 (ir_pair ir_n13 cz))) (ir_op (ir_fTable fe_hU (ir_tWord ir_w64)) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair fe_i15 (ir_pair fe_i16 cz))) (ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz (ir_op (ir_fAddr R fe_S0) cz (ir_eff (ir_eSet (ir_tCode fe_S0)) (ir_pair ir_n1 (ir_pair fe_i17 (ir_pair cz cz))) (ir_op (ir_fConst64 Nl) cz (ir_op ir_fAdd64 (ir_pair fe_i16 (ir_pair cz cz)) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_pair fe_i20 (ir_pair cz cz)) (ir_op (ir_fConst64 C) cz (ir_op ir_fAdd64 (ir_pair fe_i23 (ir_pair cz cz)) (ir_op (ir_fAddr Bd fe_S0) cz (ir_op (ir_fAddr fe_aZf fe_sZf) cz (ir_jmp cz (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))))))))))))))))))))))))))))) (ir_op (ir_fConst1 c1) cz (ir_exit cz))))))")
		# A trap; also a missing callee, a memory access and any malformed code
		(def F fe_tTrap () class #"ir_op (ir_fConst1 c1) cz (ir_exit cz)")
		(def F fe_tZf () class
			#"ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_pair ir_n2 (ir_pair cz cz)) (ir_br cz (ir_jmp ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 (ir_pair ir_n4 cz))))) (ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n3 (ir_pair ir_n2 cz))) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_pair ir_n4 (ir_pair cz cz)) (ir_op ir_fSub64 (ir_pair ir_n6 (ir_pair ir_n1 cz)) (ir_op (ir_fAddr fe_aZf fe_sZf) cz (ir_jmp cz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz))))))))))))))))")
		(def F fe_tCp () class
			#"ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_pair ir_n3 (ir_pair cz cz)) (ir_br cz (ir_jmp ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 cz))))) (ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n3 cz)) (ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n5 (ir_pair cz cz))) (ir_op (ir_fConst64 c1) cz (ir_op ir_fAdd64 (ir_pair ir_n5 (ir_pair cz cz)) (ir_op ir_fAdd64 (ir_pair ir_n7 (ir_pair ir_n1 cz)) (ir_op ir_fSub64 (ir_pair ir_n9 (ir_pair ir_n2 cz)) (ir_op (ir_fAddr fe_aCp fe_sCp) cz (ir_jmp cz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))))))))))))))")
		# Return through the frame on top: its `N` results go to its operand base, the caller registers come back
		(def F fe_tHRet () class
			#"ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_pair ir_n3 (ir_pair cz cz)) (ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n1 cz)) (ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n3 cz)) (ir_op (ir_fTable fe_hF (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n5 cz)) (ir_op (ir_fTable fe_hU (ir_tWord ir_w64)) cz (ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n7 cz)) (ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz (ir_op (ir_fGet (ir_tCode fe_S0)) (ir_pair cz (ir_pair ir_n9 cz)) (ir_op ir_fSub64 (ir_pair ir_n12 (ir_pair ir_n8 cz)) (ir_op ir_fAdd64 (ir_pair ir_n7 (ir_pair ir_n9 cz)) (ir_op (ir_fAddr fe_aCp fe_sCp) cz (ir_jmp cz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))))))))))))))))))")
		(def F fe_tInvoke () class
			#"ir_op (ir_fAddr fe_cInvoke fe_S0) cz (ir_jmp cz (ir_pair ir_n4 (ir_pair ir_n3 (ir_pair ir_n2 (ir_pair ir_n1 cz)))))")
		# Function `I` of `M`; `mz` if there is none
		(def F fe_fn ((M I class)) class #"ws_at (ws_funcs M) I")
		# `C - 1` of the frame cost `C` (`ws_cost`, at least 2)
		(def F fe_costM1 ((Fn class)) class
			#"pAdd (pAdd (pAdd (ws_len (ws_params Fn)) (ws_len (ws_locals Fn))) (ws_peak Fn)) (ms mz)")
		(def F fe_tCallOf ((M I R class)) class
			#"ws_if (fe_fn M I = mz) fe_tTrap (fe_tCall (fe_set (ws_len (ws_params (fe_fn M I)))) (fe_set (ws_len (ws_locals (fe_fn M I)))) (fe_set (ws_len (ws_results (fe_fn M I)))) (fe_set (ws_cost (fe_fn M I))) (fe_set (fe_costM1 (fe_fn M I))) (fe_set (ws_body (fe_fn M I))) R)")
		# The block of code `C` of module `M`: dispatch on the tag as `ws_exec`; `load` and `store` trap (rejected)
		(def F fe_tmpl ((M C class)) class
			#"ws_if (C = mz) fe_tEnd ( ws_if (fe_op C = ws_tC32) (fe_tConst (fe_set (fe_l32 (fe_imm C))) (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tC64) (fe_tConst (fe_set (fe_imm C)) (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tA32 \/ fe_op C = ws_tA64) (fe_tAdd (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tS32 \/ fe_op C = ws_tS64) (fe_tSub (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tE32) (fe_tEq u100000000 (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tE64) (fe_tEq u100000000 (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tZ32) (fe_tEqz u100000000 (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tZ64) (fe_tEqz u100000000 (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tGet) (fe_tGet (fe_set (fe_imm C)) (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tSet) (fe_tSet (fe_set (fe_imm C)) (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tBlock) (fe_tBlock cz (fe_set (ws_len (ws_fst (fe_imm C)))) (fe_set (ws_snd (fe_imm C))) (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tLoop) (fe_tBlock c1 (fe_set (ws_len (ws_fst (fe_imm C)))) (fe_set (ws_snd (fe_imm C))) (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tBr) (ws_if (fe_imm C = mz) fe_tBr0 (fe_tBrUp (fe_set (fe_brCode (ws_pred (fe_imm C)) mz)))) ( ws_if (fe_op C = ws_tBrIf) (fe_tBrIf (fe_set (fe_rest C)) (fe_set (fe_brCode (fe_imm C) (fe_rest C)))) ( ws_if (fe_op C = ws_tCall) (fe_tCallOf M (fe_set (fe_imm C)) (fe_set (fe_rest C))) ( ws_if (fe_op C = ws_tRet) fe_tRet ( ws_if (fe_op C = ws_tSize) (fe_tConst (fe_set (fe_l32 (ws_pages M))) (fe_set (fe_rest C))) fe_tTrap)))))))))))))))))")
		# Code lists the run can reach: the invocation, empty code, `return` alone and every function body; then the
		# rest of a code, the body of a block or loop, `br d` before the rest of a `br_if d`, `br d` for a `br (d + 1)`
		(def F fe_root ((M class) (d set) (dummy i set)) wff
			#"d = fe_cInvoke \/ d = mz \/ d = fe_cRet \/ E. i d = fe_set (ws_body (fe_fn M i))")
		(def F fe_succ ((C class) (d set)) wff
			#"d = fe_set (fe_rest C) \/ ((fe_op C = ws_tBlock \/ fe_op C = ws_tLoop) /\ d = fe_set (ws_snd (fe_imm C))) \/ (fe_op C = ws_tBrIf /\ d = fe_set (fe_brCode (fe_imm C) (fe_rest C))) \/ (fe_op C = ws_tBr /\ ~ fe_imm C = mz /\ d = fe_set (fe_brCode (ws_pred (fe_imm C)) mz))")
		(def F fe_closed ((M class) (x set) (dummy c d set)) wff
			#"A. d (fe_root M d -> d es. x) /\ A. c A. d (c es. x -> fe_succ c d -> d es. x)")
		(def F fe_sub ((M class) (dummy c x set)) class #"{c | A. x (fe_closed M x -> c es. x)}")
		# The program: one block per reachable code list, all of signature `fe_S0`, and the helper blocks
		(def F fe_prog ((M class) (dummy b c set)) class
			#"{b | E. c (c ec. fe_sub M /\ b = ir_block c fe_S0 (fe_tmpl M c)) \/ b = ir_block fe_aEntry fe_S0 (ws_if (ws_fits M) fe_tInvoke fe_tTrap) \/ b = ir_block fe_aZf fe_sZf fe_tZf \/ b = ir_block fe_aCp fe_sCp fe_tCp \/ b = ir_block fe_aRet fe_S0 fe_tHRet}")
		# Memory access is not compiled: the YAIR core has no compare for the bounds check and no octet truncation
		(def F fe_noMem ((M class) (dummy c set)) wff
			#"A. c (c ec. fe_sub M -> ~ c = mz -> ~ fe_op c = ws_tLoad /\ ~ fe_op c = ws_tStore)")
		(def F fe_ok ((P class)) class #"ws_pr mz P")
		(def F fe_error () class #"ws_pr (ms mz) mz")
		(def F fe_compile ((M class)) class #"ws_if (ws_valid M /\ fe_noMem M) (fe_ok (fe_prog M)) fe_error")))
