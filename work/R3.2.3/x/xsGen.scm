# Transpiled once from R3.2.3/x/xsGen.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 x xsGen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 x xsPf) F) R3.2.3/x/xsPf:)
		(prefix (only (R3.1.1 fe xblocks) F) R3.1.1/fe/xblocks:)
		(prefix (only (R3.1.1 fe kit) F) R3.1.1/fe/kit:)
		(only (R3.1.1 fe xblocks) fex-bs fex-cs fex-gs)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 x xiLib) xic-cong xic-w)
		(only (R3.2.3 x xsLib) xic-tab)
		(only (R3.2.3 x xsLib) xs-dbody)
		(only (R3.2.3 x xsPf) xf-pf))
	(export F xs-Lp xs-sig-fe_S0 xs-sig-fe_sZf xs-sig-fe_sCp xs-Dp xs-fdisj)
	(begin
		(define F (unit "R3.2.3/x/xsGen"))
		(import-unit F R3.2.3/x/xsPf:F)
		(import-unit F R3.1.1/fe/xblocks:F)
		(import-unit F R3.1.1/fe/kit:F)
		# Copies of `xc_L`, `xc_D` (x/prog.mm1), definitionally equal
		(def F xs_L () class
			#"ir_pair (ir_block fe_aEntry fe_S0 fe_tInvoke) (ir_pair (ir_block fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz)) (ir_pair (ir_block mz fe_S0 fe_tEnd) (ir_pair (ir_block ws_xRet fe_S0 fe_tRet) (ir_pair (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)) (ir_pair (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)) (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))))))))))))")
		(def F xs_c16 ((A B C D E F G H I J K L M N O P class)) class
			#"ir_pair A (ir_pair B (ir_pair C (ir_pair D (ir_pair E (ir_pair F (ir_pair G (ir_pair H (ir_pair I (ir_pair J (ir_pair K (ir_pair L (ir_pair M (ir_pair N (ir_pair O (ir_pair P cz)))))))))))))))")
		(def F xs_z16 () class #"xs_c16 mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz")
		(def F xs_D ((BT class)) class
			#"ir_pair u4 (ir_pair (ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz)))) (ir_pair (ir_pair fe_hOS (ir_pair (ir_tWord ir_w64) (xs_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz))) (ir_pair (ir_pair fe_hK (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz))))))))))")
		(def F xs_D8 () class #"xs_D (xs_c16 c1 c1 c1 c1 c1 c1 c1 c1 cz cz cz cz cz cz cz cz)")
		(def F xs_D7 () class #"xs_D (xs_c16 c1 c1 c1 c1 c1 c1 c1 cz cz cz cz cz cz cz cz cz)")
		# De Bruijn indices as `bk_num` of binary numerals
		(theorem F xs_num0 () #"bk_num mz = cz"
			'xi_numZero)
		(theorem F xs_num1 () #"bk_num (Tb1 mz) = ir_n1"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 0)))
						(Teqtr (xi_numSucc (NAT 0)) (xi_k_ir_pair_1 xs_num0))))))
		(theorem F xs_num2 () #"bk_num (Tb0 (Tb1 mz)) = ir_n2"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 1)))
						(Teqtr (xi_numSucc (NAT 1)) (xi_k_ir_pair_1 xs_num1))))))
		(theorem F xs_num3 () #"bk_num (Tb1 (Tb1 mz)) = ir_n3"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 2)))
						(Teqtr (xi_numSucc (NAT 2)) (xi_k_ir_pair_1 xs_num2))))))
		(theorem F xs_num4 () #"bk_num (Tb0 (Tb0 (Tb1 mz))) = ir_n4"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 3)))
						(Teqtr (xi_numSucc (NAT 3)) (xi_k_ir_pair_1 xs_num3))))))
		(theorem F xs_num5 () #"bk_num (Tb1 (Tb0 (Tb1 mz))) = ir_n5"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 4)))
						(Teqtr (xi_numSucc (NAT 4)) (xi_k_ir_pair_1 xs_num4))))))
		(theorem F xs_num6 () #"bk_num (Tb0 (Tb1 (Tb1 mz))) = ir_n6"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 5)))
						(Teqtr (xi_numSucc (NAT 5)) (xi_k_ir_pair_1 xs_num5))))))
		(theorem F xs_num7 () #"bk_num (Tb1 (Tb1 (Tb1 mz))) = ir_n7"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 6)))
						(Teqtr (xi_numSucc (NAT 6)) (xi_k_ir_pair_1 xs_num6))))))
		(theorem F xs_num8 () #"bk_num (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = ir_n8"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 7)))
						(Teqtr (xi_numSucc (NAT 7)) (xi_k_ir_pair_1 xs_num7))))))
		(theorem F xs_num9 () #"bk_num (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = ir_n9"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 8)))
						(Teqtr (xi_numSucc (NAT 8)) (xi_k_ir_pair_1 xs_num8))))))
		(theorem F xs_num10 () #"bk_num (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = ir_n10"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 9)))
						(Teqtr (xi_numSucc (NAT 9)) (xi_k_ir_pair_1 xs_num9))))))
		(theorem F xs_num11 () #"bk_num (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = ir_n11"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 10)))
						(Teqtr (xi_numSucc (NAT 10)) (xi_k_ir_pair_1 xs_num10))))))
		(theorem F xs_num12 () #"bk_num (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = ir_n12"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 11)))
						(Teqtr (xi_numSucc (NAT 11)) (xi_k_ir_pair_1 xs_num11))))))
		(theorem F xs_num13 () #"bk_num (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = ir_n13"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 12)))
						(Teqtr (xi_numSucc (NAT 12)) (xi_k_ir_pair_1 xs_num12))))))
		(theorem F xs_num14 () #"bk_num (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = fe_i14"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 13)))
						(Teqtr (xi_numSucc (NAT 13)) (xi_k_ir_pair_1 xs_num13))))))
		(theorem F xs_num15 () #"bk_num (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = fe_i15"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 14)))
						(Teqtr (xi_numSucc (NAT 14)) (xi_k_ir_pair_1 xs_num14))))))
		(theorem F xs_num16 () #"bk_num (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = fe_i16"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 15)))
						(Teqtr (xi_numSucc (NAT 15)) (xi_k_ir_pair_1 xs_num15))))))
		(theorem F xs_num17 () #"bk_num (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = fe_i17"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 16)))
						(Teqtr (xi_numSucc (NAT 16)) (xi_k_ir_pair_1 xs_num16))))))
		(theorem F xs_num18 () #"bk_num (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = fe_i18"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 17)))
						(Teqtr (xi_numSucc (NAT 17)) (xi_k_ir_pair_1 xs_num17))))))
		(theorem F xs_num19 () #"bk_num (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = fe_i19"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 18)))
						(Teqtr (xi_numSucc (NAT 18)) (xi_k_ir_pair_1 xs_num18))))))
		(theorem F xs_num20 () #"bk_num (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = fe_i20"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 19)))
						(Teqtr (xi_numSucc (NAT 19)) (xi_k_ir_pair_1 xs_num19))))))
		(theorem F xs_num21 () #"bk_num (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = fe_i21"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 20)))
						(Teqtr (xi_numSucc (NAT 20)) (xi_k_ir_pair_1 xs_num20))))))
		(theorem F xs_num22 () #"bk_num (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = fe_i22"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 21)))
						(Teqtr (xi_numSucc (NAT 21)) (xi_k_ir_pair_1 xs_num21))))))
		(theorem F xs_num23 () #"bk_num (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = fe_i23"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_numCong (Teqcom (SUC 22)))
						(Teqtr (xi_numSucc (NAT 22)) (xi_k_ir_pair_1 xs_num22))))))
		# The block list
		(theorem F xs_bis0 () #"ir_isSet (ir_block fe_aEntry fe_S0 fe_tInvoke)"
			(mm1-proof
				(let* ((k 11))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis1 ()
			#"ir_isSet (ir_block fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz))"
			(mm1-proof
				(let* ((k 1))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis2 () #"ir_isSet (ir_block mz fe_S0 fe_tEnd)"
			(mm1-proof
				(let* ((k 2))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis3 () #"ir_isSet (ir_block ws_xRet fe_S0 fe_tRet)"
			(mm1-proof
				(let* ((k 3))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis4 () #"ir_isSet (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail))"
			(mm1-proof
				(let* ((k 4))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis5 () #"ir_isSet (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall))"
			(mm1-proof
				(let* ((k 5))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis6 ()
			#"ir_isSet (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet))"
			(mm1-proof
				(let* ((k 6))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis7 () #"ir_isSet (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond))"
			(mm1-proof
				(let* ((k 7))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis8 ()
			#"ir_isSet (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven)))"
			(mm1-proof
				(let* ((k 8))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis9 ()
			#"ir_isSet (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet))"
			(mm1-proof
				(let* ((k 9))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis10 () #"ir_isSet (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0)"
			(mm1-proof
				(let* ((k 10))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis11 () #"ir_isSet (ir_block fe_aZf fe_sZf fe_tZf)"
			(mm1-proof
				(let* ((k 12))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis12 () #"ir_isSet (ir_block fe_aCp fe_sCp fe_tCp)"
			(mm1-proof
				(let* ((k 13))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_bis13 () #"ir_isSet (ir_block fe_aRet fe_S0 fe_tHRet)"
			(mm1-proof
				(let* ((k 14))
					(refine (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))))))
		(theorem F xs_tis14 () #"ir_isSet cz"
			'ir_czIsSet)
		(theorem F xs_tis13 () #"ir_isSet (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)"
			'(ir_pairIsSet xs_bis13 xs_tis14))
		(theorem F xs_tis12 ()
			#"ir_isSet (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz))"
			'(ir_pairIsSet xs_bis12 xs_tis13))
		(theorem F xs_tis11 ()
			#"ir_isSet (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))"
			'(ir_pairIsSet xs_bis11 xs_tis12))
		(theorem F xs_tis10 ()
			#"ir_isSet (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz))))"
			'(ir_pairIsSet xs_bis10 xs_tis11))
		(theorem F xs_tis9 ()
			#"ir_isSet (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))))"
			'(ir_pairIsSet xs_bis9 xs_tis10))
		(theorem F xs_tis8 ()
			#"ir_isSet (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz))))))"
			'(ir_pairIsSet xs_bis8 xs_tis9))
		(theorem F xs_tis7 ()
			#"ir_isSet (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))))))"
			'(ir_pairIsSet xs_bis7 xs_tis8))
		(theorem F xs_tis6 ()
			#"ir_isSet (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz))))))))"
			'(ir_pairIsSet xs_bis6 xs_tis7))
		(theorem F xs_tis5 ()
			#"ir_isSet (ir_pair (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)) (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))))))))"
			'(ir_pairIsSet xs_bis5 xs_tis6))
		(theorem F xs_tis4 ()
			#"ir_isSet (ir_pair (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)) (ir_pair (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)) (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz))))))))))"
			'(ir_pairIsSet xs_bis4 xs_tis5))
		(theorem F xs_tis3 ()
			#"ir_isSet (ir_pair (ir_block ws_xRet fe_S0 fe_tRet) (ir_pair (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)) (ir_pair (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)) (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))))))))))"
			'(ir_pairIsSet xs_bis3 xs_tis4))
		(theorem F xs_tis2 ()
			#"ir_isSet (ir_pair (ir_block mz fe_S0 fe_tEnd) (ir_pair (ir_block ws_xRet fe_S0 fe_tRet) (ir_pair (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)) (ir_pair (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)) (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz))))))))))))"
			'(ir_pairIsSet xs_bis2 xs_tis3))
		(theorem F xs_tis1 ()
			#"ir_isSet (ir_pair (ir_block fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz)) (ir_pair (ir_block mz fe_S0 fe_tEnd) (ir_pair (ir_block ws_xRet fe_S0 fe_tRet) (ir_pair (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)) (ir_pair (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)) (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz)))))))))))))"
			'(ir_pairIsSet xs_bis1 xs_tis2))
		(theorem F xs_tis0 ()
			#"ir_isSet (ir_pair (ir_block fe_aEntry fe_S0 fe_tInvoke) (ir_pair (ir_block fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz)) (ir_pair (ir_block mz fe_S0 fe_tEnd) (ir_pair (ir_block ws_xRet fe_S0 fe_tRet) (ir_pair (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)) (ir_pair (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)) (ir_pair (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)) (ir_pair (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)) (ir_pair (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))) (ir_pair (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)) (ir_pair (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0) (ir_pair (ir_block fe_aZf fe_sZf fe_tZf) (ir_pair (ir_block fe_aCp fe_sCp fe_tCp) (ir_pair (ir_block fe_aRet fe_S0 fe_tHRet) cz))))))))))))))"
			'(ir_pairIsSet xs_bis0 xs_tis1))
		(define xs-Lp
			'((xs_bis0 xs_bis1 xs_bis2 xs_bis3 xs_bis4 xs_bis5 xs_bis6 xs_bis7 xs_bis8 xs_bis9 xs_bis10
					xs_bis11 xs_bis12 xs_bis13)
				(xs_tis0 xs_tis1 xs_tis2 xs_tis3 xs_tis4 xs_tis5 xs_tis6 xs_tis7 xs_tis8 xs_tis9 xs_tis10
					xs_tis11 xs_tis12 xs_tis13 xs_tis14)))
		(theorem F xs_Llist () #"bk_list xs_L (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf `(LSTP ,xs-Lp 14)))))
		(theorem F xs_nb () #"bk_nb xs_L = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(xi_listLen xs_Llist))
		(theorem F xs_at0 () #"bk_at xs_L mz = ir_block fe_aEntry fe_S0 fe_tInvoke"
			(mm1-proof (mm1-with-dummies (aux1) (xf-pf `(ATP ,xs-Lp 0)))))
		(theorem F xs_at1 ()
			#"bk_at xs_L (Tb1 mz) = ir_block fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xf-pf `(ATP ,xs-Lp 1)))))
		(theorem F xs_at2 () #"bk_at xs_L (Tb0 (Tb1 mz)) = ir_block mz fe_S0 fe_tEnd"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xf-pf `(ATP ,xs-Lp 2)))))
		(theorem F xs_at3 () #"bk_at xs_L (Tb1 (Tb1 mz)) = ir_block ws_xRet fe_S0 fe_tRet"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xf-pf `(ATP ,xs-Lp 3)))))
		(theorem F xs_at4 ()
			#"bk_at xs_L (Tb0 (Tb0 (Tb1 mz))) = ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xf-pf `(ATP ,xs-Lp 4)))))
		(theorem F xs_at5 ()
			#"bk_at xs_L (Tb1 (Tb0 (Tb1 mz))) = ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xf-pf `(ATP ,xs-Lp 5)))))
		(theorem F xs_at6 ()
			#"bk_at xs_L (Tb0 (Tb1 (Tb1 mz))) = ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xf-pf `(ATP ,xs-Lp 6)))))
		(theorem F xs_at7 () #"bk_at xs_L (Tb1 (Tb1 (Tb1 mz))) = ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xf-pf `(ATP ,xs-Lp 7)))))
		(theorem F xs_at8 ()
			#"bk_at xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (xf-pf `(ATP ,xs-Lp 8)))))
		(theorem F xs_at9 ()
			#"bk_at xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (xf-pf `(ATP ,xs-Lp 9)))))
		(theorem F xs_at10 ()
			#"bk_at xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (xf-pf `(ATP ,xs-Lp 10)))))
		(theorem F xs_at11 () #"bk_at xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = ir_block fe_aZf fe_sZf fe_tZf"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf `(ATP ,xs-Lp 11)))))
		(theorem F xs_at12 () #"bk_at xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = ir_block fe_aCp fe_sCp fe_tCp"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf `(ATP ,xs-Lp 12)))))
		(theorem F xs_at13 () #"bk_at xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = ir_block fe_aRet fe_S0 fe_tHRet"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf `(ATP ,xs-Lp 13)))))
		# Signatures
		(define xs-sig-fe_S0
			'((ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tWord (ir_w64))))
		(theorem F xs_sl_fe_S0 () #"bk_list fe_S0 (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xf-pf `(LST ,xs-sig-fe_S0)))))
		(theorem F xs_slen_fe_S0 () #"bk_len fe_S0 = (Tb0 (Tb0 (Tb1 mz)))"
			'(xi_listLen xs_sl_fe_S0))
		(theorem F xs_sn_fe_S0_0 () #"bk_nth fe_S0 mz (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1) (xf-pf `(NTH ,xs-sig-fe_S0 0)))))
		(theorem F xs_sn_fe_S0_1 () #"bk_nth fe_S0 (Tb1 mz) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xf-pf `(NTH ,xs-sig-fe_S0 1)))))
		(theorem F xs_sn_fe_S0_2 () #"bk_nth fe_S0 (Tb0 (Tb1 mz)) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xf-pf `(NTH ,xs-sig-fe_S0 2)))))
		(theorem F xs_sn_fe_S0_3 () #"bk_nth fe_S0 (Tb1 (Tb1 mz)) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xf-pf `(NTH ,xs-sig-fe_S0 3)))))
		(theorem F xs_sok_fe_S0 () #"xs_sigOk fe_S0 (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf `(SIGOK fe_S0 ,xs-sig-fe_S0)))))
		(define xs-sig-fe_sZf
			'((ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tWord (ir_w64))
				(ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tCode (fe_S0))))
		(theorem F xs_sl_fe_sZf () #"bk_list fe_sZf (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xf-pf `(LST ,xs-sig-fe_sZf)))))
		(theorem F xs_slen_fe_sZf () #"bk_len fe_sZf = (Tb1 (Tb1 (Tb1 mz)))"
			'(xi_listLen xs_sl_fe_sZf))
		(theorem F xs_sn_fe_sZf_0 () #"bk_nth fe_sZf mz (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1) (xf-pf `(NTH ,xs-sig-fe_sZf 0)))))
		(theorem F xs_sn_fe_sZf_1 () #"bk_nth fe_sZf (Tb1 mz) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xf-pf `(NTH ,xs-sig-fe_sZf 1)))))
		(theorem F xs_sn_fe_sZf_2 () #"bk_nth fe_sZf (Tb0 (Tb1 mz)) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xf-pf `(NTH ,xs-sig-fe_sZf 2)))))
		(theorem F xs_sn_fe_sZf_3 () #"bk_nth fe_sZf (Tb1 (Tb1 mz)) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xf-pf `(NTH ,xs-sig-fe_sZf 3)))))
		(theorem F xs_sn_fe_sZf_4 () #"bk_nth fe_sZf (Tb0 (Tb0 (Tb1 mz))) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xf-pf `(NTH ,xs-sig-fe_sZf 4)))))
		(theorem F xs_sn_fe_sZf_5 () #"bk_nth fe_sZf (Tb1 (Tb0 (Tb1 mz))) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xf-pf `(NTH ,xs-sig-fe_sZf 5)))))
		(theorem F xs_sn_fe_sZf_6 () #"bk_nth fe_sZf (Tb0 (Tb1 (Tb1 mz))) (ir_tCode fe_S0)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xf-pf `(NTH ,xs-sig-fe_sZf 6)))))
		(theorem F xs_sok_fe_sZf () #"xs_sigOk fe_sZf (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37)
					(xf-pf `(SIGOK fe_sZf ,xs-sig-fe_sZf)))))
		(define xs-sig-fe_sCp
			'((ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tWord (ir_w64))
				(ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tWord (ir_w64)) (ir_tCode (fe_S0))))
		(theorem F xs_sl_fe_sCp () #"bk_list fe_sCp (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (xf-pf `(LST ,xs-sig-fe_sCp)))))
		(theorem F xs_slen_fe_sCp () #"bk_len fe_sCp = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xi_listLen xs_sl_fe_sCp))
		(theorem F xs_sn_fe_sCp_0 () #"bk_nth fe_sCp mz (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1) (xf-pf `(NTH ,xs-sig-fe_sCp 0)))))
		(theorem F xs_sn_fe_sCp_1 () #"bk_nth fe_sCp (Tb1 mz) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xf-pf `(NTH ,xs-sig-fe_sCp 1)))))
		(theorem F xs_sn_fe_sCp_2 () #"bk_nth fe_sCp (Tb0 (Tb1 mz)) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xf-pf `(NTH ,xs-sig-fe_sCp 2)))))
		(theorem F xs_sn_fe_sCp_3 () #"bk_nth fe_sCp (Tb1 (Tb1 mz)) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xf-pf `(NTH ,xs-sig-fe_sCp 3)))))
		(theorem F xs_sn_fe_sCp_4 () #"bk_nth fe_sCp (Tb0 (Tb0 (Tb1 mz))) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xf-pf `(NTH ,xs-sig-fe_sCp 4)))))
		(theorem F xs_sn_fe_sCp_5 () #"bk_nth fe_sCp (Tb1 (Tb0 (Tb1 mz))) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xf-pf `(NTH ,xs-sig-fe_sCp 5)))))
		(theorem F xs_sn_fe_sCp_6 () #"bk_nth fe_sCp (Tb0 (Tb1 (Tb1 mz))) (ir_tWord ir_w64)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xf-pf `(NTH ,xs-sig-fe_sCp 6)))))
		(theorem F xs_sn_fe_sCp_7 () #"bk_nth fe_sCp (Tb1 (Tb1 (Tb1 mz))) (ir_tCode fe_S0)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xf-pf `(NTH ,xs-sig-fe_sCp 7)))))
		(theorem F xs_sok_fe_sCp () #"xs_sigOk fe_sCp (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46)
					(xf-pf `(SIGOK fe_sCp ,xs-sig-fe_sCp)))))
		# Data: the table declarations of `xs_D BT`
		(theorem F xs_dis0 ()
			#"ir_isSet (ir_pair fe_hOS (ir_pair (ir_tWord ir_w64) (xs_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz)))"
			(mm1-proof
				(xf-pf
					'(ISS
						(ir_pair (fe_hOS)
							(ir_pair (ir_tWord (ir_w64))
								(xs_c16 (pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))))))))
		(theorem F xs_dis1 () #"ir_isSet (ir_pair fe_hK (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof (xf-pf '(ISS (ir_pair (fe_hK) (ir_pair (ir_tWord (ir_w64)) (xs_z16)))))))
		(theorem F xs_dis2 () #"ir_isSet (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof (xf-pf '(ISS (ir_pair (fe_hN) (ir_pair (ir_tWord (ir_w64)) (xs_z16)))))))
		(theorem F xs_dis3 () #"ir_isSet (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof (xf-pf '(ISS (ir_pair (fe_hB) (ir_pair (ir_tWord (ir_w64)) (xs_z16)))))))
		(theorem F xs_dis4 () #"ir_isSet (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof (xf-pf '(ISS (ir_pair (fe_hF) (ir_pair (ir_tWord (ir_w64)) (xs_z16)))))))
		(theorem F xs_dis5 () #"ir_isSet (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof (xf-pf '(ISS (ir_pair (fe_hU) (ir_pair (ir_tWord (ir_w64)) (xs_z16)))))))
		(theorem F xs_dis6 () #"ir_isSet (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16))"
			(mm1-proof (xf-pf '(ISS (ir_pair (fe_hC1) (ir_pair (ir_tCode (fe_S0)) (xs_z16)))))))
		(theorem F xs_dis7 () #"ir_isSet (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16))"
			(mm1-proof (xf-pf '(ISS (ir_pair (fe_hC2) (ir_pair (ir_tCode (fe_S0)) (xs_z16)))))))
		(theorem F xs_dis8 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT))"
			(mm1-proof (xf-pf '(ir_pairIsSet (ISS (fe_hBT)) (ir_pairIsSet (ISS (ir_tWord (ir_w1))) sBT)))))
		(theorem F xs_dts9 () #"ir_isSet cz"
			'ir_czIsSet)
		(theorem F xs_dts8 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz)"
			'(ir_pairIsSet (xs_dis8 sBT) xs_dts9))
		(theorem F xs_dts7 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz))"
			'(ir_pairIsSet xs_dis7 (xs_dts8 sBT)))
		(theorem F xs_dts6 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz)))"
			'(ir_pairIsSet xs_dis6 (xs_dts7 sBT)))
		(theorem F xs_dts5 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz))))"
			'(ir_pairIsSet xs_dis5 (xs_dts6 sBT)))
		(theorem F xs_dts4 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz)))))"
			'(ir_pairIsSet xs_dis4 (xs_dts5 sBT)))
		(theorem F xs_dts3 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz))))))"
			'(ir_pairIsSet xs_dis3 (xs_dts4 sBT)))
		(theorem F xs_dts2 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz)))))))"
			'(ir_pairIsSet xs_dis2 (xs_dts3 sBT)))
		(theorem F xs_dts1 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hK (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz))))))))"
			'(ir_pairIsSet xs_dis1 (xs_dts2 sBT)))
		(theorem F xs_dts0 ((BT class) (sBT #"ir_isSet BT"))
			#"ir_isSet (ir_pair (ir_pair fe_hOS (ir_pair (ir_tWord ir_w64) (xs_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz))) (ir_pair (ir_pair fe_hK (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz)))))))))"
			'(ir_pairIsSet xs_dis0 (xs_dts1 sBT)))
		(define xs-Dp
			'((xs_dis0 xs_dis1 xs_dis2 xs_dis3 xs_dis4 xs_dis5 xs_dis6 xs_dis7 (xs_dis8 sBT))
				((xs_dts0 sBT) (xs_dts1 sBT) (xs_dts2 sBT) (xs_dts3 sBT) (xs_dts4 sBT) (xs_dts5 sBT)
					(xs_dts6 sBT) (xs_dts7 sBT) (xs_dts8 sBT) xs_dts9)))
		(theorem F xs_dt ((BT class) (sBT #"ir_isSet BT"))
			#"bk_dt (xs_D BT) = (ir_pair (ir_pair fe_hOS (ir_pair (ir_tWord ir_w64) (xs_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz))) (ir_pair (ir_pair fe_hK (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz)))))))))"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(xi_snd (ISS (u4))
								(ir_pairIsSet (ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz)))))) (xs_dts0 sBT))))
						(xi_snd (ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz))))))
							(xs_dts0 sBT))))))
		(theorem F xs_dlist ((BT class) (sBT #"ir_isSet BT"))
			#"bk_list (ir_pair (ir_pair fe_hOS (ir_pair (ir_tWord ir_w64) (xs_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz))) (ir_pair (ir_pair fe_hK (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16)) (ir_pair (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16)) (ir_pair (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT)) cz))))))))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (xf-pf `(LSTP ,xs-Dp 9)))))
		(theorem F xs_nt ((BT class) (sBT #"ir_isSet BT")) #"bk_nt (xs_D BT) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(Teqtr (xi_k_bk_len_0 (xs_dt sBT)) (xi_listLen (xs_dlist sBT))))
		(theorem F xs_tat0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) mz = (ir_pair fe_hOS (ir_pair (ir_tWord ir_w64) (xs_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz)))"
			(mm1-proof (mm1-with-dummies (aux1) (xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 0))))))
		(theorem F xs_th0 ((BT class) (sBT #"ir_isSet BT")) #"bk_th (xs_D BT) mz = fe_hOS"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat0 sBT))
						(xi_fst (ISS (fe_hOS))
							(ir_pairIsSet (ISS (ir_tWord (ir_w64)))
								(ISS (xs_c16 (pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_te0 ((BT class) (sBT #"ir_isSet BT")) #"bk_te (xs_D BT) mz = (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat0 sBT))
								(xi_snd (ISS (fe_hOS)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_c16 (pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))
						(xi_fst (ISS (ir_tWord (ir_w64)))
							(ISS
								(xs_c16 (pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))))))))
		(theorem F xs_tc0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_tc (xs_D BT) mz = (xs_c16 (pMul (ms mz) u100000000) mz mz mz mz mz mz mz mz mz mz mz mz mz mz mz)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat0 sBT))
								(xi_snd (ISS (fe_hOS)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_c16 (pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))
						(xi_snd (ISS (ir_tWord (ir_w64)))
							(ISS
								(xs_c16 (pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))))))))
		(theorem F xs_tat1 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) (Tb1 mz) = (ir_pair fe_hK (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 1))))))
		(theorem F xs_th1 ((BT class) (sBT #"ir_isSet BT")) #"bk_th (xs_D BT) (Tb1 mz) = fe_hK"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat1 sBT))
						(xi_fst (ISS (fe_hK)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))))
		(theorem F xs_te1 ((BT class) (sBT #"ir_isSet BT")) #"bk_te (xs_D BT) (Tb1 mz) = (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat1 sBT))
								(xi_snd (ISS (fe_hK)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_fst (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tc1 ((BT class) (sBT #"ir_isSet BT")) #"bk_tc (xs_D BT) (Tb1 mz) = xs_z16"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat1 sBT))
								(xi_snd (ISS (fe_hK)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_snd (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tat2 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) (Tb0 (Tb1 mz)) = (ir_pair fe_hN (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 2))))))
		(theorem F xs_th2 ((BT class) (sBT #"ir_isSet BT")) #"bk_th (xs_D BT) (Tb0 (Tb1 mz)) = fe_hN"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat2 sBT))
						(xi_fst (ISS (fe_hN)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))))
		(theorem F xs_te2 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_te (xs_D BT) (Tb0 (Tb1 mz)) = (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat2 sBT))
								(xi_snd (ISS (fe_hN)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_fst (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tc2 ((BT class) (sBT #"ir_isSet BT")) #"bk_tc (xs_D BT) (Tb0 (Tb1 mz)) = xs_z16"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat2 sBT))
								(xi_snd (ISS (fe_hN)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_snd (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tat3 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) (Tb1 (Tb1 mz)) = (ir_pair fe_hB (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 3))))))
		(theorem F xs_th3 ((BT class) (sBT #"ir_isSet BT")) #"bk_th (xs_D BT) (Tb1 (Tb1 mz)) = fe_hB"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat3 sBT))
						(xi_fst (ISS (fe_hB)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))))
		(theorem F xs_te3 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_te (xs_D BT) (Tb1 (Tb1 mz)) = (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat3 sBT))
								(xi_snd (ISS (fe_hB)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_fst (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tc3 ((BT class) (sBT #"ir_isSet BT")) #"bk_tc (xs_D BT) (Tb1 (Tb1 mz)) = xs_z16"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat3 sBT))
								(xi_snd (ISS (fe_hB)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_snd (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tat4 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) (Tb0 (Tb0 (Tb1 mz))) = (ir_pair fe_hF (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 4))))))
		(theorem F xs_th4 ((BT class) (sBT #"ir_isSet BT")) #"bk_th (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) = fe_hF"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat4 sBT))
						(xi_fst (ISS (fe_hF)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))))
		(theorem F xs_te4 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_te (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) = (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat4 sBT))
								(xi_snd (ISS (fe_hF)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_fst (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tc4 ((BT class) (sBT #"ir_isSet BT")) #"bk_tc (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) = xs_z16"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat4 sBT))
								(xi_snd (ISS (fe_hF)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_snd (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tat5 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) (Tb1 (Tb0 (Tb1 mz))) = (ir_pair fe_hU (ir_pair (ir_tWord ir_w64) xs_z16))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 5))))))
		(theorem F xs_th5 ((BT class) (sBT #"ir_isSet BT")) #"bk_th (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) = fe_hU"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat5 sBT))
						(xi_fst (ISS (fe_hU)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))))
		(theorem F xs_te5 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_te (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) = (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat5 sBT))
								(xi_snd (ISS (fe_hU)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_fst (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tc5 ((BT class) (sBT #"ir_isSet BT")) #"bk_tc (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) = xs_z16"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat5 sBT))
								(xi_snd (ISS (fe_hU)) (ir_pairIsSet (ISS (ir_tWord (ir_w64))) (ISS (xs_z16))))))
						(xi_snd (ISS (ir_tWord (ir_w64))) (ISS (xs_z16)))))))
		(theorem F xs_tat6 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) (Tb0 (Tb1 (Tb1 mz))) = (ir_pair fe_hC1 (ir_pair (ir_tCode fe_S0) xs_z16))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 6))))))
		(theorem F xs_th6 ((BT class) (sBT #"ir_isSet BT")) #"bk_th (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) = fe_hC1"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat6 sBT))
						(xi_fst (ISS (fe_hC1)) (ir_pairIsSet (ISS (ir_tCode (fe_S0))) (ISS (xs_z16))))))))
		(theorem F xs_te6 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_te (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) = (ir_tCode fe_S0)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat6 sBT))
								(xi_snd (ISS (fe_hC1)) (ir_pairIsSet (ISS (ir_tCode (fe_S0))) (ISS (xs_z16))))))
						(xi_fst (ISS (ir_tCode (fe_S0))) (ISS (xs_z16)))))))
		(theorem F xs_tc6 ((BT class) (sBT #"ir_isSet BT")) #"bk_tc (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) = xs_z16"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat6 sBT))
								(xi_snd (ISS (fe_hC1)) (ir_pairIsSet (ISS (ir_tCode (fe_S0))) (ISS (xs_z16))))))
						(xi_snd (ISS (ir_tCode (fe_S0))) (ISS (xs_z16)))))))
		(theorem F xs_tat7 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) (Tb1 (Tb1 (Tb1 mz))) = (ir_pair fe_hC2 (ir_pair (ir_tCode fe_S0) xs_z16))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 7))))))
		(theorem F xs_th7 ((BT class) (sBT #"ir_isSet BT")) #"bk_th (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) = fe_hC2"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat7 sBT))
						(xi_fst (ISS (fe_hC2)) (ir_pairIsSet (ISS (ir_tCode (fe_S0))) (ISS (xs_z16))))))))
		(theorem F xs_te7 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_te (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) = (ir_tCode fe_S0)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat7 sBT))
								(xi_snd (ISS (fe_hC2)) (ir_pairIsSet (ISS (ir_tCode (fe_S0))) (ISS (xs_z16))))))
						(xi_fst (ISS (ir_tCode (fe_S0))) (ISS (xs_z16)))))))
		(theorem F xs_tc7 ((BT class) (sBT #"ir_isSet BT")) #"bk_tc (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) = xs_z16"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat7 sBT))
								(xi_snd (ISS (fe_hC2)) (ir_pairIsSet (ISS (ir_tCode (fe_S0))) (ISS (xs_z16))))))
						(xi_snd (ISS (ir_tCode (fe_S0))) (ISS (xs_z16)))))))
		(theorem F xs_tat8 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_at (bk_dt (xs_D BT)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (ir_pair fe_hBT (ir_pair (ir_tWord ir_w1) BT))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf `(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp 8))))))
		(theorem F xs_th8 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_th (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = fe_hBT"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_fst_0 (xs_tat8 sBT))
						(xi_fst (ISS (fe_hBT)) (ir_pairIsSet (ISS (ir_tWord (ir_w1))) sBT))))))
		(theorem F xs_te8 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_te (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (ir_tWord ir_w1)"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat8 sBT))
								(xi_snd (ISS (fe_hBT)) (ir_pairIsSet (ISS (ir_tWord (ir_w1))) sBT))))
						(xi_fst (ISS (ir_tWord (ir_w1))) sBT)))))
		(theorem F xs_tc8 ((BT class) (sBT #"ir_isSet BT")) #"bk_tc (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = BT"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_snd_0
							(Teqtr (xi_k_bk_snd_0 (xs_tat8 sBT))
								(xi_snd (ISS (fe_hBT)) (ir_pairIsSet (ISS (ir_tWord (ir_w1))) sBT))))
						(xi_snd (ISS (ir_tWord (ir_w1))) sBT)))))
		# Block 0: `fe_aEntry`
		(def F xs_n0_1_0 () class
			#"ir_jmp cz (ir_pair ir_n4 (ir_pair ir_n3 (ir_pair ir_n2 (ir_pair ir_n1 cz))))")
		(theorem F xs_s0_1_0 () #"ir_isSet xs_n0_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n4) (ir_pair (ir_n3) (ir_pair (ir_n2) (ir_pair (ir_n1) (cz)))))))))))
		(def F xs_n0_0_0 () class #"ir_op (ir_fAddr fe_cInvoke fe_S0) cz xs_n0_1_0")
		(theorem F xs_s0_0_0 () #"ir_isSet xs_n0_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_cInvoke) (fe_S0)))
							(ir_pairIsSet (ISS (cz)) xs_s0_1_0))))))
		(theorem F xs_sig0 () #"bk_sig xs_L mz = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 11) (GS 11) (BS 11) xs_at0))))
		(theorem F xs_k0 () #"bk_k xs_L mz = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig0 xs_sl_fe_S0))
		(theorem F xs_d0_0_0 () #"bk_node xs_L mz mz mz = xs_n0_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 11) (GS 11) xs_s0_0_0 xs_at0) xs_s0_0_0))))
		(theorem F xs_iop0_0_0 () #"bk_isOp (bk_node xs_L mz mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d0_0_0)
						(xi_isOpI (ISS (ir_fAddr (fe_cInvoke) (fe_S0))) (ISS (cz)) xs_s0_1_0)))))
		(theorem F xs_d0_1_0 () #"bk_node xs_L mz (Tb1 mz) mz = xs_n0_1_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fAddr (fe_cInvoke) (fe_S0))) (ISS (cz)) xs_s0_1_0
						xs_d0_0_0))))
		(theorem F xs_iend0_1_0 () #"bk_isEnd (bk_node xs_L mz (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d0_1_0)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n4) (ir_pair (ir_n3) (ir_pair (ir_n2) (ir_pair (ir_n1) (cz)))))))))))
		(theorem F xs_e0_0_0 () #"bk_en xs_L mz mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k0))))
		(theorem F xs_r0_0_0 () #"bk_resTy (bk_node xs_L mz mz mz) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_cInvoke)) (ISS (fe_S0)) (ISS (cz)) xs_s0_1_0 xs_d0_0_0))))
		(theorem F xs_e0_1_0 () #"bk_en xs_L mz (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop0_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e0_0_0) (SUC 4)))))))
		(theorem F xs_o0_0_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) mz mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_cInvoke)) (ISS (fe_S0)) xs_s0_1_0 (BS 1) (NAT 1)
							(mpbir (ordLtCongR xs_nb) (LT 1 14)) xs_at1 xs_d0_0_0
							(xs_ltFs xs_e0_0_0 (LT 4 64))) orl))))
		(theorem F xs_q0_1_0_0 ()
			#"xs_jP xs_L mz (Tb1 mz) mz (ir_pair ir_n4 (ir_pair ir_n3 (ir_pair ir_n2 (ir_pair ir_n1 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n4))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n4) (ir_n3) (ir_n2) (ir_n1)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e0_1_0 (LT 4 5)
								(xs_tyP (NAT 3) (LT 3 4) xs_k0 xs_e0_1_0 (Teqtr (ADD 5 3) (Teqcom (ADD 4 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_3))))))))
		(theorem F xs_q0_1_0_1 ()
			#"xs_jP xs_L mz (Tb1 mz) mz (ir_pair ir_n4 (ir_pair ir_n3 (ir_pair ir_n2 (ir_pair ir_n1 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n3)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n4) (ir_n3) (ir_n2) (ir_n1)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e0_1_0 (LT 3 5)
								(xs_tyP (NAT 2) (LT 2 4) xs_k0 xs_e0_1_0 (Teqtr (ADD 5 2) (Teqcom (ADD 3 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_2))))))))
		(theorem F xs_q0_1_0_2 ()
			#"xs_jP xs_L mz (Tb1 mz) mz (ir_pair ir_n4 (ir_pair ir_n3 (ir_pair ir_n2 (ir_pair ir_n1 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n2))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n4) (ir_n3) (ir_n2) (ir_n1)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e0_1_0 (LT 2 5)
								(xs_tyP (NAT 1) (LT 1 4) xs_k0 xs_e0_1_0 (Teqtr (ADD 5 1) (Teqcom (ADD 2 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_1))))))))
		(theorem F xs_q0_1_0_3 ()
			#"xs_jP xs_L mz (Tb1 mz) mz (ir_pair ir_n4 (ir_pair ir_n3 (ir_pair ir_n2 (ir_pair ir_n1 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n1))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n4) (ir_n3) (ir_n2) (ir_n1)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e0_1_0 (LT 1 5)
								(xs_tyP (NAT 0) (LT 0 4) xs_k0 xs_e0_1_0 (Teqtr (ADD 5 0) (Teqcom (ADD 1 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_0))))))))
		(theorem F xs_o0_1_0 () #"bk_endOk xs_L mz (Tb1 mz) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n4) (ir_pair (ir_n3) (ir_pair (ir_n2) (ir_pair (ir_n1) (cz))))))
							(ISS (fe_S0)) xs_d0_1_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e0_1_0 (LT 0 5)
								(xs_tyS (NAT 0) (LT 0 1) xs_r0_0_0 xs_e0_0_0 xs_e0_1_0 (ADD1 4 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n4) (ir_n3) (ir_n2) (ir_n1))))
							(xs_nfs xs_e0_1_0 xs_slen_fe_S0 (ADD 5 4) (NAT 9) (LT 9 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (mz) (Tb1 (mz)) (mz) (ir_pair (ir_n4) (ir_pair (ir_n3) (ir_pair (ir_n2) (ir_pair (ir_n1) (cz))))) (fe_S0) (cv t)) xs_q0_1_0_0 xs_q0_1_0_1 xs_q0_1_0_2 xs_q0_1_0_3))))))))
		(theorem F xs_g0_0 ((BT class)) #"bk_grpOk xs_L (xs_D BT) mz mz"
			'(xs_grpMid xs_o0_0_0))
		(theorem F xs_gl0_0 () #"bk_gl xs_L mz mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d0_0_0)) (xi_nBrO (ISS (ir_fAddr (fe_cInvoke) (fe_S0))) (ISS (cz)) xs_s0_1_0))
									mEqId) orl))))))
		(theorem F xs_gl0_1 () #"bk_gl xs_L mz (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d0_1_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n4) (ir_pair (ir_n3) (ir_pair (ir_n2) (ir_pair (ir_n1) (cz))))))))
									mEqId) orl))))))
		(theorem F xs_ch0 () #"bk_chain xs_L mz (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 1)
							(iani xs_iend0_1_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (mz) (cv i) (mz))) (bk_isEff (bk_node xs_L (mz) (cv i) (mz)))) (bk_isBr (bk_node xs_L (mz) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop0_0_0 orl) orl))))))))
		(theorem F xs_nsp0 () #"bk_n xs_L mz = (Tb1 mz)"
			'(xi_nUniq xs_ch0))
		(theorem F xs_G0 ((bound m set) (BT class))
			#"A. m (word_below (Tb1 mz) m -> bk_grpOk xs_L (xs_D BT) mz m)"
			(mm1-proof (xf-pf '(BALL m (bk_grpOk xs_L (xs_D BT) (mz) (cv m)) xs_g0_0))))
		(theorem F xs_B0 ((BT class)) #"bk_blockOk xs_L (xs_D BT) mz"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 11) (GS 11) xs_s0_0_0 xs_at0 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch0 xs_o0_1_0
							xs_G0)))))
		# Block 1: `fe_cInvoke`
		(def F xs_n1_4_26 () class
			#"ir_jmp cz (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz)))))))")
		(theorem F xs_s1_4_26 () #"ir_isSet xs_n1_4_26"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n4) (ir_pair (ir_n12) (ir_pair (ir_n6) (ir_pair (ir_n7) (ir_pair (fe_i23) (cz))))))))))))))
		(def F xs_n1_4_25 () class #"ir_op (ir_fAddr fe_aZf fe_sZf) cz xs_n1_4_26")
		(theorem F xs_s1_4_25 () #"ir_isSet xs_n1_4_25"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ir_pairIsSet (ISS (cz)) xs_s1_4_26))))))
		(def F xs_n1_4_24 () class #"ir_op (ir_fAddr ws_xBody fe_S0) cz xs_n1_4_25")
		(theorem F xs_s1_4_24 () #"ir_isSet xs_n1_4_24"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xBody) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s1_4_25))))))
		(def F xs_n1_4_23 () class #"ir_op ir_fAdd64 (ir_pair fe_i23 (ir_pair cz cz)) xs_n1_4_24")
		(theorem F xs_s1_4_23 () #"ir_isSet xs_n1_4_23"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (fe_i23) (ir_pair (cz) (cz)))) xs_s1_4_24))))))
		(def F xs_n1_4_22 () class #"ir_op (ir_fConst64 ws_n4) cz xs_n1_4_23")
		(theorem F xs_s1_4_22 () #"ir_isSet xs_n1_4_22"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (ws_n4))) (ir_pairIsSet (ISS (cz)) xs_s1_4_23))))))
		(def F xs_n1_4_21 () class #"ir_op ir_fAdd64 (ir_pair fe_i20 (ir_pair cz cz)) xs_n1_4_22")
		(theorem F xs_s1_4_21 () #"ir_isSet xs_n1_4_21"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (fe_i20) (ir_pair (cz) (cz)))) xs_s1_4_22))))))
		(def F xs_n1_4_20 () class #"ir_op (ir_fConst64 c1) cz xs_n1_4_21")
		(theorem F xs_s1_4_20 () #"ir_isSet xs_n1_4_20"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s1_4_21))))))
		(def F xs_n1_4_19 () class #"ir_op ir_fAdd64 (ir_pair fe_i16 (ir_pair cz cz)) xs_n1_4_20")
		(theorem F xs_s1_4_19 () #"ir_isSet xs_n1_4_19"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (fe_i16) (ir_pair (cz) (cz)))) xs_s1_4_20))))))
		(def F xs_n1_4_18 () class #"ir_op (ir_fConst64 mz) cz xs_n1_4_19")
		(theorem F xs_s1_4_18 () #"ir_isSet xs_n1_4_18"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (mz))) (ir_pairIsSet (ISS (cz)) xs_s1_4_19))))))
		(def F xs_n1_4_17 () class
			#"ir_eff (ir_eSet (ir_tCode fe_S0)) (ir_pair ir_n1 (ir_pair fe_i17 (ir_pair cz cz))) xs_n1_4_18")
		(theorem F xs_s1_4_17 () #"ir_isSet xs_n1_4_17"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (fe_i17) (ir_pair (cz) (cz)))))
								xs_s1_4_18))))))
		(def F xs_n1_4_16 () class #"ir_op (ir_fAddr mz fe_S0) cz xs_n1_4_17")
		(theorem F xs_s1_4_16 () #"ir_isSet xs_n1_4_16"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (mz) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s1_4_17))))))
		(def F xs_n1_4_15 () class #"ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz xs_n1_4_16")
		(theorem F xs_s1_4_15 () #"ir_isSet xs_n1_4_15"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (cz)) xs_s1_4_16))))))
		(def F xs_n1_4_14 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair fe_i15 (ir_pair fe_i16 cz))) xs_n1_4_15")
		(theorem F xs_s1_4_14 () #"ir_isSet xs_n1_4_14"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (fe_i15) (ir_pair (fe_i16) (cz)))))
								xs_s1_4_15))))))
		(def F xs_n1_4_13 () class #"ir_op (ir_fTable fe_hU (ir_tWord ir_w64)) cz xs_n1_4_14")
		(theorem F xs_s1_4_13 () #"ir_isSet xs_n1_4_13"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s1_4_14))))))
		(def F xs_n1_4_12 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair fe_i14 (ir_pair ir_n13 cz))) xs_n1_4_13")
		(theorem F xs_s1_4_12 () #"ir_isSet xs_n1_4_12"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (fe_i14) (ir_pair (ir_n13) (cz)))))
								xs_s1_4_13))))))
		(def F xs_n1_4_11 () class #"ir_op (ir_fTable fe_hF (ir_tWord ir_w64)) cz xs_n1_4_12")
		(theorem F xs_s1_4_11 () #"ir_isSet xs_n1_4_11"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s1_4_12))))))
		(def F xs_n1_4_10 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair ir_n13 (ir_pair cz cz))) xs_n1_4_11")
		(theorem F xs_s1_4_10 () #"ir_isSet xs_n1_4_10"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (ir_n13) (ir_pair (cz) (cz)))))
								xs_s1_4_11))))))
		(def F xs_n1_4_9 () class #"ir_op ir_fSub64 (ir_pair ir_n10 (ir_pair cz cz)) xs_n1_4_10")
		(theorem F xs_s1_4_9 () #"ir_isSet xs_n1_4_9"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n10) (ir_pair (cz) (cz)))) xs_s1_4_10))))))
		(def F xs_n1_4_8 () class #"ir_op (ir_fConst64 (ms mz)) cz xs_n1_4_9")
		(theorem F xs_s1_4_8 () #"ir_isSet xs_n1_4_8"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (ms (mz)))) (ir_pairIsSet (ISS (cz)) xs_s1_4_9))))))
		(def F xs_n1_4_7 () class #"ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz xs_n1_4_8")
		(theorem F xs_s1_4_7 () #"ir_isSet xs_n1_4_7"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s1_4_8))))))
		(def F xs_n1_4_6 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n10 (ir_pair cz cz))) xs_n1_4_7")
		(theorem F xs_s1_4_6 () #"ir_isSet xs_n1_4_6"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n10) (ir_pair (cz) (cz)))))
								xs_s1_4_7))))))
		(def F xs_n1_4_5 () class #"ir_op (ir_fConst64 (ms mz)) cz xs_n1_4_6")
		(theorem F xs_s1_4_5 () #"ir_isSet xs_n1_4_5"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (ms (mz)))) (ir_pairIsSet (ISS (cz)) xs_s1_4_6))))))
		(def F xs_n1_4_4 () class #"ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz xs_n1_4_5")
		(theorem F xs_s1_4_4 () #"ir_isSet xs_n1_4_4"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s1_4_5))))))
		(def F xs_n1_4_3 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n8 (ir_pair cz cz))) xs_n1_4_4")
		(theorem F xs_s1_4_3 () #"ir_isSet xs_n1_4_3"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n8) (ir_pair (cz) (cz)))))
								xs_s1_4_4))))))
		(def F xs_n1_4_2 () class #"ir_op (ir_fConst64 c2) cz xs_n1_4_3")
		(theorem F xs_s1_4_2 () #"ir_isSet xs_n1_4_2"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c2))) (ir_pairIsSet (ISS (cz)) xs_s1_4_3))))))
		(def F xs_n1_4_1 () class #"ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz xs_n1_4_2")
		(theorem F xs_s1_4_1 () #"ir_isSet xs_n1_4_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s1_4_2))))))
		(def F xs_n1_6_0 () class #"ir_exit cz")
		(theorem F xs_s1_6_0 () #"ir_isSet xs_n1_6_0"
			(mm1-proof (xf-pf '(ir_pairIsSet ir_n4IsSet (ISS (cz))))))
		(def F xs_n1_5_0 () class #"ir_op (ir_fConst1 c1) cz xs_n1_6_0")
		(theorem F xs_s1_5_0 () #"ir_isSet xs_n1_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst1 (c1))) (ir_pairIsSet (ISS (cz)) xs_s1_6_0))))))
		(def F xs_n1_4_0 () class #"ir_br cz xs_n1_4_1 xs_n1_5_0")
		(theorem F xs_s1_4_0 () #"ir_isSet xs_n1_4_0"
			(mm1-proof
				(xf-pf '(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s1_4_1 xs_s1_5_0))))))
		(def F xs_n1_3_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w1)) (ir_pair ir_n2 (ir_pair cz cz)) xs_n1_4_0")
		(theorem F xs_s1_3_0 () #"ir_isSet xs_n1_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w1))))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s1_4_0))))))
		(def F xs_n1_2_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n5 (ir_pair cz cz)) xs_n1_3_0")
		(theorem F xs_s1_2_0 () #"ir_isSet xs_n1_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s1_3_0))))))
		(def F xs_n1_1_0 () class #"ir_op (ir_fConst64 (ms (ms (ms mz)))) cz xs_n1_2_0")
		(theorem F xs_s1_1_0 () #"ir_isSet xs_n1_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (ms (ms (ms (mz))))))
							(ir_pairIsSet (ISS (cz)) xs_s1_2_0))))))
		(def F xs_n1_0_0 () class #"ir_op (ir_fTable fe_hBT (ir_tWord ir_w1)) cz xs_n1_1_0")
		(theorem F xs_s1_0_0 () #"ir_isSet xs_n1_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hBT) (ir_tWord (ir_w1))))
							(ir_pairIsSet (ISS (cz)) xs_s1_1_0))))))
		(theorem F xs_sig1 () #"bk_sig xs_L (Tb1 mz) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 1) (GS 1) (BS 1) xs_at1))))
		(theorem F xs_k1 () #"bk_k xs_L (Tb1 mz) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig1 xs_sl_fe_S0))
		(theorem F xs_d1_0_0 () #"bk_node xs_L (Tb1 mz) mz mz = xs_n1_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 1) (GS 1) xs_s1_0_0 xs_at1) xs_s1_0_0))))
		(theorem F xs_iop1_0_0 () #"bk_isOp (bk_node xs_L (Tb1 mz) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_0_0)
						(xi_isOpI (ISS (ir_fTable (fe_hBT) (ir_tWord (ir_w1)))) (ISS (cz)) xs_s1_1_0)))))
		(theorem F xs_d1_1_0 () #"bk_node xs_L (Tb1 mz) (Tb1 mz) mz = xs_n1_1_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fTable (fe_hBT) (ir_tWord (ir_w1)))) (ISS (cz))
						xs_s1_1_0 xs_d1_0_0))))
		(theorem F xs_iop1_1_0 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_1_0)
						(xi_isOpI (ISS (ir_fConst64 (ms (ms (ms (mz)))))) (ISS (cz)) xs_s1_2_0)))))
		(theorem F xs_d1_2_0 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb1 mz)) mz = xs_n1_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fConst64 (ms (ms (ms (mz)))))) (ISS (cz)) xs_s1_2_0
						xs_d1_1_0))))
		(theorem F xs_iop1_2_0 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_2_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s1_3_0)))))
		(theorem F xs_d1_3_0 () #"bk_node xs_L (Tb1 mz) (Tb1 (Tb1 mz)) mz = xs_n1_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 2) (SUC 2) (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz))))
						xs_s1_3_0 xs_d1_2_0))))
		(theorem F xs_iop1_3_0 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_3_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w1))))
							(ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s1_4_0)))))
		(theorem F xs_d1_4_0 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n1_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fGet (ir_tWord (ir_w1))))
						(ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s1_4_0 xs_d1_3_0))))
		(theorem F xs_ibr1_4_0 () #"bk_isBr (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d1_4_0) (xi_isBrI (ISS (cz)) xs_s1_4_1 xs_s1_5_0)))))
		(theorem F xs_nop1_4_0 () #"~ bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d1_4_0)) (xi_nOpB (ISS (cz)) xs_s1_4_1 xs_s1_5_0)))))
		(theorem F xs_d1_4_1 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) = xs_n1_4_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s1_5_0 xs_s1_4_1 xs_d1_4_0))))
		(theorem F xs_iop1_4_1 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_1)
						(xi_isOpI (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s1_4_2)))))
		(theorem F xs_d1_4_2 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) = xs_n1_4_2"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 1) (SUC 1) (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s1_4_2 xs_d1_4_1))))
		(theorem F xs_iop1_4_2 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_2)
						(xi_isOpI (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s1_4_3)))))
		(theorem F xs_d1_4_3 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) = xs_n1_4_3"
			(mm1-proof
				(xf-pf '(xi_nodeTO (NAT 2) (SUC 2) (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s1_4_3 xs_d1_4_2))))
		(theorem F xs_ieff1_4_3 () #"bk_isEff (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d1_4_3)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n8) (ir_pair (cz) (cz))))) xs_s1_4_4)))))
		(theorem F xs_nop1_4_3 () #"~ bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d1_4_3))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n8) (ir_pair (cz) (cz))))) xs_s1_4_4)))))
		(theorem F xs_d1_4_4 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) = xs_n1_4_4"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 3) (SUC 3) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n8) (ir_pair (cz) (cz))))) xs_s1_4_4 xs_d1_4_3))))
		(theorem F xs_iop1_4_4 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_4)
						(xi_isOpI (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s1_4_5)))))
		(theorem F xs_d1_4_5 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = xs_n1_4_5"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 4) (SUC 4) (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s1_4_5 xs_d1_4_4))))
		(theorem F xs_iop1_4_5 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_5)
						(xi_isOpI (ISS (ir_fConst64 (ms (mz)))) (ISS (cz)) xs_s1_4_6)))))
		(theorem F xs_d1_4_6 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = xs_n1_4_6"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 5) (SUC 5) (ISS (ir_fConst64 (ms (mz)))) (ISS (cz)) xs_s1_4_6 xs_d1_4_5))))
		(theorem F xs_ieff1_4_6 ()
			#"bk_isEff (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d1_4_6)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n10) (ir_pair (cz) (cz))))) xs_s1_4_7)))))
		(theorem F xs_nop1_4_6 ()
			#"~ bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d1_4_6))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n10) (ir_pair (cz) (cz))))) xs_s1_4_7)))))
		(theorem F xs_d1_4_7 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) = xs_n1_4_7"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 6) (SUC 6) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n10) (ir_pair (cz) (cz))))) xs_s1_4_7 xs_d1_4_6))))
		(theorem F xs_iop1_4_7 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_7)
						(xi_isOpI (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s1_4_8)))))
		(theorem F xs_d1_4_8 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = xs_n1_4_8"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 7) (SUC 7) (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s1_4_8 xs_d1_4_7))))
		(theorem F xs_iop1_4_8 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_8)
						(xi_isOpI (ISS (ir_fConst64 (ms (mz)))) (ISS (cz)) xs_s1_4_9)))))
		(theorem F xs_d1_4_9 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = xs_n1_4_9"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 8) (SUC 8) (ISS (ir_fConst64 (ms (mz)))) (ISS (cz)) xs_s1_4_9 xs_d1_4_8))))
		(theorem F xs_iop1_4_9 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_9)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n10) (ir_pair (cz) (cz)))) xs_s1_4_10)))))
		(theorem F xs_d1_4_10 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = xs_n1_4_10"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 9) (SUC 9) (ISS (ir_fSub64)) (ISS (ir_pair (ir_n10) (ir_pair (cz) (cz))))
						xs_s1_4_10 xs_d1_4_9))))
		(theorem F xs_ieff1_4_10 ()
			#"bk_isEff (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d1_4_10)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n2) (ir_pair (ir_n13) (ir_pair (cz) (cz))))) xs_s1_4_11)))))
		(theorem F xs_nop1_4_10 ()
			#"~ bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d1_4_10))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n2) (ir_pair (ir_n13) (ir_pair (cz) (cz))))) xs_s1_4_11)))))
		(theorem F xs_d1_4_11 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = xs_n1_4_11"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 10) (SUC 10) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n2) (ir_pair (ir_n13) (ir_pair (cz) (cz))))) xs_s1_4_11 xs_d1_4_10))))
		(theorem F xs_iop1_4_11 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_11)
						(xi_isOpI (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s1_4_12)))))
		(theorem F xs_d1_4_12 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = xs_n1_4_12"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 11) (SUC 11) (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s1_4_12 xs_d1_4_11))))
		(theorem F xs_ieff1_4_12 ()
			#"bk_isEff (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d1_4_12)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (fe_i14) (ir_pair (ir_n13) (cz))))) xs_s1_4_13)))))
		(theorem F xs_nop1_4_12 ()
			#"~ bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d1_4_12))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (fe_i14) (ir_pair (ir_n13) (cz))))) xs_s1_4_13)))))
		(theorem F xs_d1_4_13 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = xs_n1_4_13"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 12) (SUC 12) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (fe_i14) (ir_pair (ir_n13) (cz))))) xs_s1_4_13 xs_d1_4_12))))
		(theorem F xs_iop1_4_13 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_13)
						(xi_isOpI (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s1_4_14)))))
		(theorem F xs_d1_4_14 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = xs_n1_4_14"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 13) (SUC 13) (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s1_4_14 xs_d1_4_13))))
		(theorem F xs_ieff1_4_14 ()
			#"bk_isEff (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d1_4_14)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (fe_i15) (ir_pair (fe_i16) (cz))))) xs_s1_4_15)))))
		(theorem F xs_nop1_4_14 ()
			#"~ bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d1_4_14))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (fe_i15) (ir_pair (fe_i16) (cz))))) xs_s1_4_15)))))
		(theorem F xs_d1_4_15 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = xs_n1_4_15"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 14) (SUC 14) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (fe_i15) (ir_pair (fe_i16) (cz))))) xs_s1_4_15 xs_d1_4_14))))
		(theorem F xs_iop1_4_15 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_15)
						(xi_isOpI (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s1_4_16)))))
		(theorem F xs_d1_4_16 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = xs_n1_4_16"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 15) (SUC 15) (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz))
						xs_s1_4_16 xs_d1_4_15))))
		(theorem F xs_iop1_4_16 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_16)
						(xi_isOpI (ISS (ir_fAddr (mz) (fe_S0))) (ISS (cz)) xs_s1_4_17)))))
		(theorem F xs_d1_4_17 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = xs_n1_4_17"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 16) (SUC 16) (ISS (ir_fAddr (mz) (fe_S0))) (ISS (cz)) xs_s1_4_17
						xs_d1_4_16))))
		(theorem F xs_ieff1_4_17 ()
			#"bk_isEff (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d1_4_17)
						(xi_isEffI (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ISS (ir_pair (ir_n1) (ir_pair (fe_i17) (ir_pair (cz) (cz))))) xs_s1_4_18)))))
		(theorem F xs_nop1_4_17 ()
			#"~ bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d1_4_17))
						(xi_nOpE (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ISS (ir_pair (ir_n1) (ir_pair (fe_i17) (ir_pair (cz) (cz))))) xs_s1_4_18)))))
		(theorem F xs_d1_4_18 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = xs_n1_4_18"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 17) (SUC 17) (ISS (ir_eSet (ir_tCode (fe_S0))))
						(ISS (ir_pair (ir_n1) (ir_pair (fe_i17) (ir_pair (cz) (cz))))) xs_s1_4_18 xs_d1_4_17))))
		(theorem F xs_iop1_4_18 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_18)
						(xi_isOpI (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s1_4_19)))))
		(theorem F xs_d1_4_19 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = xs_n1_4_19"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 18) (SUC 18) (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s1_4_19 xs_d1_4_18))))
		(theorem F xs_iop1_4_19 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_19)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (fe_i16) (ir_pair (cz) (cz)))) xs_s1_4_20)))))
		(theorem F xs_d1_4_20 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = xs_n1_4_20"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 19) (SUC 19) (ISS (ir_fAdd64))
						(ISS (ir_pair (fe_i16) (ir_pair (cz) (cz)))) xs_s1_4_20 xs_d1_4_19))))
		(theorem F xs_iop1_4_20 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_20)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s1_4_21)))))
		(theorem F xs_d1_4_21 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = xs_n1_4_21"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 20) (SUC 20) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s1_4_21 xs_d1_4_20))))
		(theorem F xs_iop1_4_21 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_21)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (fe_i20) (ir_pair (cz) (cz)))) xs_s1_4_22)))))
		(theorem F xs_d1_4_22 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = xs_n1_4_22"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 21) (SUC 21) (ISS (ir_fAdd64))
						(ISS (ir_pair (fe_i20) (ir_pair (cz) (cz)))) xs_s1_4_22 xs_d1_4_21))))
		(theorem F xs_iop1_4_22 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_22)
						(xi_isOpI (ISS (ir_fConst64 (ws_n4))) (ISS (cz)) xs_s1_4_23)))))
		(theorem F xs_d1_4_23 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = xs_n1_4_23"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 22) (SUC 22) (ISS (ir_fConst64 (ws_n4))) (ISS (cz)) xs_s1_4_23 xs_d1_4_22))))
		(theorem F xs_iop1_4_23 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_23)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (fe_i23) (ir_pair (cz) (cz)))) xs_s1_4_24)))))
		(theorem F xs_d1_4_24 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = xs_n1_4_24"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 23) (SUC 23) (ISS (ir_fAdd64))
						(ISS (ir_pair (fe_i23) (ir_pair (cz) (cz)))) xs_s1_4_24 xs_d1_4_23))))
		(theorem F xs_iop1_4_24 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_24)
						(xi_isOpI (ISS (ir_fAddr (ws_xBody) (fe_S0))) (ISS (cz)) xs_s1_4_25)))))
		(theorem F xs_d1_4_25 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = xs_n1_4_25"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 24) (SUC 24) (ISS (ir_fAddr (ws_xBody) (fe_S0))) (ISS (cz)) xs_s1_4_25
						xs_d1_4_24))))
		(theorem F xs_iop1_4_25 ()
			#"bk_isOp (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_4_25)
						(xi_isOpI (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ISS (cz)) xs_s1_4_26)))))
		(theorem F xs_d1_4_26 ()
			#"bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) = xs_n1_4_26"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 25) (SUC 25) (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ISS (cz)) xs_s1_4_26
						xs_d1_4_25))))
		(theorem F xs_iend1_4_26 ()
			#"bk_isEnd (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d1_4_26)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n4) (ir_pair (ir_n12) (ir_pair (ir_n6) (ir_pair (ir_n7) (ir_pair (fe_i23) (cz))))))))))))))
		(theorem F xs_d1_5_0 () #"bk_node xs_L (Tb1 mz) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n1_5_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 4) (SUC 4) (ISS (cz)) xs_s1_4_1 xs_s1_5_0 xs_d1_4_0))))
		(theorem F xs_iop1_5_0 () #"bk_isOp (bk_node xs_L (Tb1 mz) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d1_5_0) (xi_isOpI (ISS (ir_fConst1 (c1))) (ISS (cz)) xs_s1_6_0)))))
		(theorem F xs_d1_6_0 () #"bk_node xs_L (Tb1 mz) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n1_6_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fConst1 (c1))) (ISS (cz)) xs_s1_6_0 xs_d1_5_0))))
		(theorem F xs_iend1_6_0 () #"bk_isEnd (bk_node xs_L (Tb1 mz) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isEnd_0 xs_d1_6_0) (xi_isExitI (ISS (cz)))))))
		(theorem F xs_e1_0_0 () #"bk_en xs_L (Tb1 mz) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k1))))
		(theorem F xs_r1_0_0 () #"bk_resTy (bk_node xs_L (Tb1 mz) mz mz) (ir_tTable ir_w64 (ir_tWord ir_w1))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hBT)) (ISS (ir_tWord (ir_w1))) (ISS (cz)) xs_s1_1_0 xs_d1_0_0))))
		(theorem F xs_e1_1_0 () #"bk_en xs_L (Tb1 mz) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop1_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e1_0_0) (SUC 4)))))))
		(theorem F xs_r1_1_0 () #"bk_resTy (bk_node xs_L (Tb1 mz) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (ms (ms (ms (mz))))) (ISS (cz)) xs_s1_2_0 xs_d1_1_0))))
		(theorem F xs_e1_2_0 () #"bk_en xs_L (Tb1 mz) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop1_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e1_1_0) (SUC 5)))))))
		(theorem F xs_r1_2_0 () #"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s1_3_0 xs_d1_2_0))))
		(theorem F xs_e1_3_0 () #"bk_en xs_L (Tb1 mz) (Tb1 (Tb1 mz)) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop1_2_0 (ax_mp (NAT 2) bkS_enOpS))
							(Teqtr (Tsuceq xs_e1_2_0) (SUC 6)))))))
		(theorem F xs_r1_3_0 () #"bk_resTy (bk_node xs_L (Tb1 mz) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w1)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w1))) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s1_4_0
						xs_d1_3_0))))
		(theorem F xs_e1_4_0 () #"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop1_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e1_3_0) (SUC 7)))))))
		(theorem F xs_e1_4_1 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop1_4_0 (ax_mp (NAT 0) (ax_mp (NAT 4) bkS_enKeepT))) xs_e1_4_0)))))
		(theorem F xs_r1_4_1 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz)) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s1_4_2 xs_d1_4_1))))
		(theorem F xs_e1_4_2 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop1_4_1 (ax_mp (NAT 1) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_1) (SUC 8)))))))
		(theorem F xs_r1_4_2 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c2)) (ISS (cz)) xs_s1_4_3 xs_d1_4_2))))
		(theorem F xs_e1_4_3 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop1_4_2 (ax_mp (NAT 2) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_2) (SUC 9)))))))
		(theorem F xs_e1_4_4 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_nop1_4_3 (ax_mp (NAT 3) (ax_mp (NAT 4) bkS_enKeepT))) xs_e1_4_3)))))
		(theorem F xs_r1_4_4 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz)))) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s1_4_5 xs_d1_4_4))))
		(theorem F xs_e1_4_5 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop1_4_4 (ax_mp (NAT 4) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_4) (SUC 10)))))))
		(theorem F xs_r1_4_5 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (ms (mz))) (ISS (cz)) xs_s1_4_6 xs_d1_4_5))))
		(theorem F xs_e1_4_6 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop1_4_5 (ax_mp (NAT 5) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_5) (SUC 11)))))))
		(theorem F xs_e1_4_7 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_nop1_4_6 (ax_mp (NAT 6) (ax_mp (NAT 4) bkS_enKeepT))) xs_e1_4_6)))))
		(theorem F xs_r1_4_7 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz)))) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s1_4_8 xs_d1_4_7))))
		(theorem F xs_e1_4_8 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop1_4_7 (ax_mp (NAT 7) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_7) (SUC 12)))))))
		(theorem F xs_r1_4_8 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (ms (mz))) (ISS (cz)) xs_s1_4_9 xs_d1_4_8))))
		(theorem F xs_e1_4_9 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 8)))
						(Teqtr (ax_mp xs_iop1_4_8 (ax_mp (NAT 8) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_8) (SUC 13)))))))
		(theorem F xs_r1_4_9 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resSub (ISS (ir_pair (ir_n10) (ir_pair (cz) (cz)))) xs_s1_4_10 xs_d1_4_9))))
		(theorem F xs_e1_4_10 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 9)))
						(Teqtr (ax_mp xs_iop1_4_9 (ax_mp (NAT 9) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_9) (SUC 14)))))))
		(theorem F xs_e1_4_11 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 10)))
						(Teqtr (ax_mp xs_nop1_4_10 (ax_mp (NAT 10) (ax_mp (NAT 4) bkS_enKeepT))) xs_e1_4_10)))))
		(theorem F xs_r1_4_11 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hF)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s1_4_12 xs_d1_4_11))))
		(theorem F xs_e1_4_12 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 11)))
						(Teqtr (ax_mp xs_iop1_4_11 (ax_mp (NAT 11) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_11) (SUC 15)))))))
		(theorem F xs_e1_4_13 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 12)))
						(Teqtr (ax_mp xs_nop1_4_12 (ax_mp (NAT 12) (ax_mp (NAT 4) bkS_enKeepT))) xs_e1_4_12)))))
		(theorem F xs_r1_4_13 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hU)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s1_4_14 xs_d1_4_13))))
		(theorem F xs_e1_4_14 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 13)))
						(Teqtr (ax_mp xs_iop1_4_13 (ax_mp (NAT 13) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_13) (SUC 16)))))))
		(theorem F xs_e1_4_15 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 14)))
						(Teqtr (ax_mp xs_nop1_4_14 (ax_mp (NAT 14) (ax_mp (NAT 4) bkS_enKeepT))) xs_e1_4_14)))))
		(theorem F xs_r1_4_15 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz))))) (ir_tTable ir_w64 (ir_tCode fe_S0))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) (ISS (cz)) xs_s1_4_16 xs_d1_4_15))))
		(theorem F xs_e1_4_16 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 15)))
						(Teqtr (ax_mp xs_iop1_4_15 (ax_mp (NAT 15) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_15) (SUC 17)))))))
		(theorem F xs_r1_4_16 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (mz)) (ISS (fe_S0)) (ISS (cz)) xs_s1_4_17 xs_d1_4_16))))
		(theorem F xs_e1_4_17 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 16)))
						(Teqtr (ax_mp xs_iop1_4_16 (ax_mp (NAT 16) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_16) (SUC 18)))))))
		(theorem F xs_e1_4_18 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 17)))
						(Teqtr (ax_mp xs_nop1_4_17 (ax_mp (NAT 17) (ax_mp (NAT 4) bkS_enKeepT))) xs_e1_4_17)))))
		(theorem F xs_r1_4_18 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (mz)) (ISS (cz)) xs_s1_4_19 xs_d1_4_18))))
		(theorem F xs_e1_4_19 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 18)))
						(Teqtr (ax_mp xs_iop1_4_18 (ax_mp (NAT 18) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_18) (SUC 19)))))))
		(theorem F xs_r1_4_19 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (fe_i16) (ir_pair (cz) (cz)))) xs_s1_4_20 xs_d1_4_19))))
		(theorem F xs_e1_4_20 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 19)))
						(Teqtr (ax_mp xs_iop1_4_19 (ax_mp (NAT 19) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_19) (SUC 20)))))))
		(theorem F xs_r1_4_20 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s1_4_21 xs_d1_4_20))))
		(theorem F xs_e1_4_21 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 20)))
						(Teqtr (ax_mp xs_iop1_4_20 (ax_mp (NAT 20) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_20) (SUC 21)))))))
		(theorem F xs_r1_4_21 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (fe_i20) (ir_pair (cz) (cz)))) xs_s1_4_22 xs_d1_4_21))))
		(theorem F xs_e1_4_22 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 21)))
						(Teqtr (ax_mp xs_iop1_4_21 (ax_mp (NAT 21) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_21) (SUC 22)))))))
		(theorem F xs_r1_4_22 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (ws_n4)) (ISS (cz)) xs_s1_4_23 xs_d1_4_22))))
		(theorem F xs_e1_4_23 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 22)))
						(Teqtr (ax_mp xs_iop1_4_22 (ax_mp (NAT 22) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_22) (SUC 23)))))))
		(theorem F xs_r1_4_23 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (fe_i23) (ir_pair (cz) (cz)))) xs_s1_4_24 xs_d1_4_23))))
		(theorem F xs_e1_4_24 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 23)))
						(Teqtr (ax_mp xs_iop1_4_23 (ax_mp (NAT 23) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_23) (SUC 24)))))))
		(theorem F xs_r1_4_24 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xBody)) (ISS (fe_S0)) (ISS (cz)) xs_s1_4_25 xs_d1_4_24))))
		(theorem F xs_e1_4_25 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 24)))
						(Teqtr (ax_mp xs_iop1_4_24 (ax_mp (NAT 24) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_24) (SUC 25)))))))
		(theorem F xs_r1_4_25 ()
			#"bk_resTy (bk_node xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) (ir_tCode fe_sZf)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aZf)) (ISS (fe_sZf)) (ISS (cz)) xs_s1_4_26 xs_d1_4_25))))
		(theorem F xs_e1_4_26 ()
			#"bk_en xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 25)))
						(Teqtr (ax_mp xs_iop1_4_25 (ax_mp (NAT 25) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e1_4_25) (SUC 26)))))))
		(theorem F xs_e1_5_0 () #"bk_en xs_L (Tb1 mz) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_nop1_4_0 (ax_mp (NAT 4) bkS_enKeepS)) xs_e1_4_0)))))
		(theorem F xs_r1_5_0 () #"bk_resTy (bk_node xs_L (Tb1 mz) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resC1 (ISS (c1)) (ISS (cz)) xs_s1_6_0 xs_d1_5_0))))
		(theorem F xs_e1_6_0 () #"bk_en xs_L (Tb1 mz) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop1_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e1_5_0) (SUC 8)))))))
		(theorem F xs_o1_0_0 ((BT class) (sBT #"ir_isSet BT")) #"bk_midOk xs_L (xs_D BT) (Tb1 mz) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hBT)) (ISS (ir_tWord (ir_w1))) xs_s1_1_0 (NAT 8)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 8 9)) (xs_th8 sBT) (xs_te8 sBT) xs_d1_0_0
							(xs_ltFs xs_e1_0_0 (LT 4 64))) orl))))
		(theorem F xs_o1_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (ms (ms (ms (mz))))) xs_s1_2_0 xs_d1_1_0 (xs_ltFs xs_e1_1_0 (LT 5 64))
							(CLT (ms (ms (ms (mz)))) 18446744073709551616)) orl))))
		(theorem F xs_o1_2_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n5)) (ISS (cz)) xs_s1_3_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d1_2_0 (xs_ltFs xs_e1_2_0 (LT 6 64))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e1_2_0 (LT 5 6)
								(xs_tyP (NAT 3) (LT 3 4) xs_k1 xs_e1_2_0 (Teqtr (ADD 6 3) (Teqcom (ADD 5 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_3)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_2_0 (LT 0 6)
								(xs_tyS (NAT 1) (LT 1 2) xs_r1_1_0 xs_e1_1_0 xs_e1_2_0 (ADD1 5 0)))) orl))))
		(theorem F xs_o1_3_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w1))) (ISS (ir_n2)) (ISS (cz)) xs_s1_4_0 xs_d1_3_0
							(xs_ltFs xs_e1_3_0 (LT 7 64))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e1_3_0 (LT 2 7)
								(xs_tyS (NAT 0) (LT 0 3) xs_r1_0_0 xs_e1_0_0 xs_e1_3_0 (ADD1 4 2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_3_0 (LT 0 7)
								(xs_tyS (NAT 2) (LT 2 3) xs_r1_2_0 xs_e1_2_0 xs_e1_3_0 (ADD1 6 0)))) orl))))
		(theorem F xs_o1_4_1 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) xs_s1_4_2 (NAT 1)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 1 9)) (xs_th1 sBT) (xs_te1 sBT) xs_d1_4_1
							(xs_ltFs xs_e1_4_1 (LT 8 64))) orl))))
		(theorem F xs_o1_4_2 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c2)) xs_s1_4_3 xs_d1_4_2 (xs_ltFs xs_e1_4_2 (LT 9 64))
							(CLT (c2) 18446744073709551616)) orl))))
		(theorem F xs_o1_4_3 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n8)) (ISS (cz)) xs_s1_4_4
							xs_d1_4_3
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e1_4_3 (LT 1 10)
								(xs_tyT (NAT 1) (LT 1 3) xs_r1_4_1 xs_e1_4_1 xs_e1_4_3 (ADD1 8 1)))
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e1_4_3 (LT 8 10)
								(xs_tyP (NAT 2) (LT 2 4) xs_k1 xs_e1_4_3 (Teqtr (ADD 10 2) (Teqcom (ADD 8 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_3 (LT 0 10)
								(xs_tyT (NAT 2) (LT 2 3) xs_r1_4_2 xs_e1_4_2 xs_e1_4_3 (ADD1 9 0)))) orr))))
		(theorem F xs_o1_4_4 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) xs_s1_4_5 (NAT 2)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 2 9)) (xs_th2 sBT) (xs_te2 sBT) xs_d1_4_4
							(xs_ltFs xs_e1_4_4 (LT 10 64))) orl))))
		(theorem F xs_o1_4_5 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (ms (mz))) xs_s1_4_6 xs_d1_4_5 (xs_ltFs xs_e1_4_5 (LT 11 64))
							(CLT (ms (mz)) 18446744073709551616)) orl))))
		(theorem F xs_o1_4_6 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n10)) (ISS (cz)) xs_s1_4_7
							xs_d1_4_6
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e1_4_6 (LT 1 12)
								(xs_tyT (NAT 4) (LT 4 6) xs_r1_4_4 xs_e1_4_4 xs_e1_4_6 (ADD1 10 1)))
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e1_4_6 (LT 10 12)
								(xs_tyP (NAT 2) (LT 2 4) xs_k1 xs_e1_4_6 (Teqtr (ADD 12 2) (Teqcom (ADD 10 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_6 (LT 0 12)
								(xs_tyT (NAT 5) (LT 5 6) xs_r1_4_5 xs_e1_4_5 xs_e1_4_6 (ADD1 11 0)))) orr))))
		(theorem F xs_o1_4_7 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) xs_s1_4_8 (NAT 3)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 3 9)) (xs_th3 sBT) (xs_te3 sBT) xs_d1_4_7
							(xs_ltFs xs_e1_4_7 (LT 12 64))) orl))))
		(theorem F xs_o1_4_8 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (ms (mz))) xs_s1_4_9 xs_d1_4_8 (xs_ltFs xs_e1_4_8 (LT 13 64))
							(CLT (ms (mz)) 18446744073709551616)) orl))))
		(theorem F xs_o1_4_9 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n10)) (ISS (cz)) xs_s1_4_10 (ax_mp mEqId orr)
							xs_d1_4_9 (xs_ltFs xs_e1_4_9 (LT 14 64))
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e1_4_9 (LT 10 14)
								(xs_tyP (NAT 0) (LT 0 4) xs_k1 xs_e1_4_9 (Teqtr (ADD 14 0) (Teqcom (ADD 10 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_9 (LT 0 14)
								(xs_tyT (NAT 8) (LT 8 9) xs_r1_4_8 xs_e1_4_8 xs_e1_4_9 (ADD1 13 0)))) orl))))
		(theorem F xs_o1_4_10 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n2)) (ISS (ir_n13)) (ISS (cz))
							xs_s1_4_11 xs_d1_4_10
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e1_4_10 (LT 2 15)
								(xs_tyT (NAT 7) (LT 7 10) xs_r1_4_7 xs_e1_4_7 xs_e1_4_10 (ADD1 12 2)))
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e1_4_10 (LT 13 15)
								(xs_tyP (NAT 2) (LT 2 4) xs_k1 xs_e1_4_10 (Teqtr (ADD 15 2) (Teqcom (ADD 13 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_10 (LT 0 15)
								(xs_tyT (NAT 9) (LT 9 10) xs_r1_4_9 xs_e1_4_9 xs_e1_4_10 (ADD1 14 0)))) orr))))
		(theorem F xs_o1_4_11 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hF)) (ISS (ir_tWord (ir_w64))) xs_s1_4_12 (NAT 4)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 4 9)) (xs_th4 sBT) (xs_te4 sBT) xs_d1_4_11
							(xs_ltFs xs_e1_4_11 (LT 15 64))) orl))))
		(theorem F xs_o1_4_12 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (fe_i14)) (ISS (ir_n13))
							xs_s1_4_13 xs_d1_4_12
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_12 (LT 0 16)
								(xs_tyT (NAT 11) (LT 11 12) xs_r1_4_11 xs_e1_4_11 xs_e1_4_12 (ADD1 15 0)))
							(xs_argI (NAT 14) (Teqcom xs_num14) xs_e1_4_12 (LT 14 16)
								(xs_tyP (NAT 2) (LT 2 4) xs_k1 xs_e1_4_12 (Teqtr (ADD 16 2) (Teqcom (ADD 14 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_2)))
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e1_4_12 (LT 13 16)
								(xs_tyP (NAT 1) (LT 1 4) xs_k1 xs_e1_4_12 (Teqtr (ADD 16 1) (Teqcom (ADD 13 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_1))))
						orr))))
		(theorem F xs_o1_4_13 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hU)) (ISS (ir_tWord (ir_w64))) xs_s1_4_14 (NAT 5)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 5 9)) (xs_th5 sBT) (xs_te5 sBT) xs_d1_4_13
							(xs_ltFs xs_e1_4_13 (LT 16 64))) orl))))
		(theorem F xs_o1_4_14 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (fe_i15)) (ISS (fe_i16))
							xs_s1_4_15 xs_d1_4_14
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_14 (LT 0 17)
								(xs_tyT (NAT 13) (LT 13 14) xs_r1_4_13 xs_e1_4_13 xs_e1_4_14 (ADD1 16 0)))
							(xs_argI (NAT 15) (Teqcom xs_num15) xs_e1_4_14 (LT 15 17)
								(xs_tyP (NAT 2) (LT 2 4) xs_k1 xs_e1_4_14 (Teqtr (ADD 17 2) (Teqcom (ADD 15 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_2)))
							(xs_argI (NAT 16) (Teqcom xs_num16) xs_e1_4_14 (LT 16 17)
								(xs_tyP (NAT 3) (LT 3 4) xs_k1 xs_e1_4_14 (Teqtr (ADD 17 3) (Teqcom (ADD 16 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_3))))
						orr))))
		(theorem F xs_o1_4_15 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) xs_s1_4_16 (NAT 6)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 6 9)) (xs_th6 sBT) (xs_te6 sBT) xs_d1_4_15
							(xs_ltFs xs_e1_4_15 (LT 17 64))) orl))))
		(theorem F xs_o1_4_16 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (mz)) (ISS (fe_S0)) xs_s1_4_17 (BS 2) (NAT 2)
							(mpbir (ordLtCongR xs_nb) (LT 2 14)) xs_at2 xs_d1_4_16
							(xs_ltFs xs_e1_4_16 (LT 18 64))) orl))))
		(theorem F xs_o1_4_17 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tCode (fe_S0))) (ISS (ir_n1)) (ISS (fe_i17)) (ISS (cz)) xs_s1_4_18
							xs_d1_4_17
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e1_4_17 (LT 1 19)
								(xs_tyT (NAT 15) (LT 15 17) xs_r1_4_15 xs_e1_4_15 xs_e1_4_17 (ADD1 17 1)))
							(xs_argI (NAT 17) (Teqcom xs_num17) xs_e1_4_17 (LT 17 19)
								(xs_tyP (NAT 2) (LT 2 4) xs_k1 xs_e1_4_17 (Teqtr (ADD 19 2) (Teqcom (ADD 17 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_17 (LT 0 19)
								(xs_tyT (NAT 16) (LT 16 17) xs_r1_4_16 xs_e1_4_16 xs_e1_4_17 (ADD1 18 0))))
						orr))))
		(theorem F xs_o1_4_18 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (mz)) xs_s1_4_19 xs_d1_4_18 (xs_ltFs xs_e1_4_18 (LT 19 64))
							(CLT (mz) 18446744073709551616)) orl))))
		(theorem F xs_o1_4_19 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (fe_i16)) (ISS (cz)) xs_s1_4_20
							(ax_mp (ax_mp mEqId orr) orl) xs_d1_4_19 (xs_ltFs xs_e1_4_19 (LT 20 64))
							(xs_argI (NAT 16) (Teqcom xs_num16) xs_e1_4_19 (LT 16 20)
								(xs_tyP (NAT 0) (LT 0 4) xs_k1 xs_e1_4_19 (Teqtr (ADD 20 0) (Teqcom (ADD 16 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_19 (LT 0 20)
								(xs_tyT (NAT 18) (LT 18 19) xs_r1_4_18 xs_e1_4_18 xs_e1_4_19 (ADD1 19 0))))
						orl))))
		(theorem F xs_o1_4_20 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s1_4_21 xs_d1_4_20 (xs_ltFs xs_e1_4_20 (LT 21 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o1_4_21 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (fe_i20)) (ISS (cz)) xs_s1_4_22
							(ax_mp (ax_mp mEqId orr) orl) xs_d1_4_21 (xs_ltFs xs_e1_4_21 (LT 22 64))
							(xs_argI (NAT 20) (Teqcom xs_num20) xs_e1_4_21 (LT 20 22)
								(xs_tyP (NAT 2) (LT 2 4) xs_k1 xs_e1_4_21 (Teqtr (ADD 22 2) (Teqcom (ADD 20 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_21 (LT 0 22)
								(xs_tyT (NAT 20) (LT 20 21) xs_r1_4_20 xs_e1_4_20 xs_e1_4_21 (ADD1 21 0))))
						orl))))
		(theorem F xs_o1_4_22 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (ws_n4)) xs_s1_4_23 xs_d1_4_22 (xs_ltFs xs_e1_4_22 (LT 23 64))
							(CLT (ws_n4) 18446744073709551616)) orl))))
		(theorem F xs_o1_4_23 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (fe_i23)) (ISS (cz)) xs_s1_4_24
							(ax_mp (ax_mp mEqId orr) orl) xs_d1_4_23 (xs_ltFs xs_e1_4_23 (LT 24 64))
							(xs_argI (NAT 23) (Teqcom xs_num23) xs_e1_4_23 (LT 23 24)
								(xs_tyP (NAT 3) (LT 3 4) xs_k1 xs_e1_4_23 (Teqtr (ADD 24 3) (Teqcom (ADD 23 4))) (mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_3)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_23 (LT 0 24)
								(xs_tyT (NAT 22) (LT 22 23) xs_r1_4_22 xs_e1_4_22 xs_e1_4_23 (ADD1 23 0))))
						orl))))
		(theorem F xs_o1_4_24 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xBody)) (ISS (fe_S0)) xs_s1_4_25 (BS 4) (NAT 4)
							(mpbir (ordLtCongR xs_nb) (LT 4 14)) xs_at4 xs_d1_4_24
							(xs_ltFs xs_e1_4_24 (LT 25 64))) orl))))
		(theorem F xs_o1_4_25 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aZf)) (ISS (fe_sZf)) xs_s1_4_26 (BS 12) (NAT 11)
							(mpbir (ordLtCongR xs_nb) (LT 11 14)) xs_at11 xs_d1_4_25
							(xs_ltFs xs_e1_4_25 (LT 26 64))) orl))))
		(theorem F xs_q1_4_26_0 ()
			#"xs_jP xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 6) (NAT 7) xs_slen_fe_sZf (ADD1 6 0) xs_finZ (ISS (ir_n1))
							(ISS (ir_tCode (fe_S0)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 0) xs_sn_fe_sZf_6
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e1_4_26 (LT 1 27)
								(xs_tyT (NAT 24) (LT 24 26) xs_r1_4_24 xs_e1_4_24 xs_e1_4_26 (ADD1 25 1))))))))
		(theorem F xs_q1_4_26_1 ()
			#"xs_jP xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 5) (NAT 7) xs_slen_fe_sZf (ADD1 5 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n2)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 1) xs_sn_fe_sZf_5
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e1_4_26 (LT 2 27)
								(xs_tyT (NAT 23) (LT 23 26) xs_r1_4_23 xs_e1_4_23 xs_e1_4_26 (ADD1 24 2))))))))
		(theorem F xs_q1_4_26_2 ()
			#"xs_jP xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 4) (NAT 7) xs_slen_fe_sZf (ADD1 4 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n4))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 2) xs_sn_fe_sZf_4
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e1_4_26 (LT 4 27)
								(xs_tyT (NAT 21) (LT 21 26) xs_r1_4_21 xs_e1_4_21 xs_e1_4_26 (ADD1 22 4))))))))
		(theorem F xs_q1_4_26_3 ()
			#"xs_jP xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 3) (NAT 7) xs_slen_fe_sZf (ADD1 3 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n12))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 3) xs_sn_fe_sZf_3
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e1_4_26 (LT 12 27)
								(xs_tyT (NAT 9) (LT 9 26) xs_r1_4_9 xs_e1_4_9 xs_e1_4_26 (ADD1 14 12))))))))
		(theorem F xs_q1_4_26_4 ()
			#"xs_jP xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_jT (NAT 4) (NAT 2) (NAT 7) xs_slen_fe_sZf (ADD1 2 4)
							(xs_finStep (NAT 3) (SUC 3)
								(xs_finStep (NAT 2) (SUC 2)
									(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))
							(ISS (ir_n6)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 4) xs_sn_fe_sZf_2
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e1_4_26 (LT 6 27)
								(xs_tyT (NAT 19) (LT 19 26) xs_r1_4_19 xs_e1_4_19 xs_e1_4_26 (ADD1 20 6))))))))
		(theorem F xs_q1_4_26_5 ()
			#"xs_jP xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_jT (NAT 5) (NAT 1) (NAT 7) xs_slen_fe_sZf (ADD1 1 5)
							(xs_finStep (NAT 4) (SUC 4)
								(xs_finStep (NAT 3) (SUC 3)
									(xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))
							(ISS (ir_n7)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 5) xs_sn_fe_sZf_1
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e1_4_26 (LT 7 27)
								(xs_tyT (NAT 18) (LT 18 26) xs_r1_4_18 xs_e1_4_18 xs_e1_4_26 (ADD1 19 7))))))))
		(theorem F xs_q1_4_26_6 ()
			#"xs_jP xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_jT (NAT 6) (NAT 0) (NAT 7) xs_slen_fe_sZf (ADD1 0 6)
							(xs_finStep (NAT 5) (SUC 5)
								(xs_finStep (NAT 4) (SUC 4)
									(xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))))
							(ISS (fe_i23)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 6) xs_sn_fe_sZf_0
							(xs_argI (NAT 23) (Teqcom xs_num23) xs_e1_4_26 (LT 23 27)
								(xs_tyP (NAT 0) (LT 0 4) xs_k1 xs_e1_4_26 (Teqtr (ADD 27 0) (Teqcom (ADD 23 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig1) xs_sn_fe_S0_0))))))))
		(theorem F xs_o1_4_26 ()
			#"bk_endOk xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS
								(ir_pair (ir_n1)
									(ir_pair (ir_n2) (ir_pair (ir_n4) (ir_pair (ir_n12) (ir_pair (ir_n6) (ir_pair (ir_n7) (ir_pair (fe_i23) (cz)))))))))
							(ISS (fe_sZf)) xs_d1_4_26
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_26 (LT 0 27)
								(xs_tyT (NAT 25) (LT 25 26) xs_r1_4_25 xs_e1_4_25 xs_e1_4_26 (ADD1 26 0)))
							(mpbir (xs_listC1 xs_slen_fe_sZf)
								(LST ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23))))
							(xs_nfs xs_e1_4_26 xs_slen_fe_sZf (ADD 27 7) (NAT 34) (LT 34 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_sZf)
									(BALL t (xs_jP xs_L (Tb1 (mz)) (Tb0 (Tb0 (Tb1 (mz)))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (mz)))))) (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n4) (ir_pair (ir_n12) (ir_pair (ir_n6) (ir_pair (ir_n7) (ir_pair (fe_i23) (cz)))))))) (fe_sZf) (cv t)) xs_q1_4_26_0 xs_q1_4_26_1 xs_q1_4_26_2 xs_q1_4_26_3 xs_q1_4_26_4 xs_q1_4_26_5 xs_q1_4_26_6))))))))
		(theorem F xs_o1_5_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 mz) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC1 (CNAT (c1)) xs_s1_6_0 xs_d1_5_0 (xs_ltFs xs_e1_5_0 (LT 8 64)) (CLT (c1) 2))
						orl))))
		(theorem F xs_o1_6_0 () #"bk_endOk xs_L (Tb1 mz) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(xs_endExit (ISS (cz)) xs_d1_6_0
						(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_6_0 (LT 0 9)
							(xs_tyS (NAT 5) (LT 5 6) xs_r1_5_0 xs_e1_5_0 xs_e1_6_0 (ADD1 8 0)))
						(xs_nfs1 xs_e1_6_0 (NAT 9) (LT 9 64))))))
		(theorem F xs_g1_0 ((BT class) (sBT #"ir_isSet BT")) #"bk_grpOk xs_L (xs_D BT) (Tb1 mz) mz"
			'(xs_grpMid (xs_o1_0_0 sBT)))
		(theorem F xs_g1_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 mz) (Tb1 mz)"
			'(xs_grpMid xs_o1_1_0))
		(theorem F xs_g1_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb1 mz))"
			'(xs_grpMid xs_o1_2_0))
		(theorem F xs_g1_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 mz) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o1_3_0))
		(theorem F xs_glen1_4 ()
			#"bk_glen xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr1_4_0 (NAT 27) (LT 1 27) (NAT 26) (SUC 26) xs_iend1_4_26
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (mz))))))) (bk_isOp (bk_node xs_L (Tb1 (mz)) (Tb0 (Tb0 (Tb1 (mz)))) (cv t)))) (bk_isEff (bk_node xs_L (Tb1 (mz)) (Tb0 (Tb0 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (ax_mp xs_iop1_4_1 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_2 orr) orl)) (La1i (ax_mp xs_ieff1_4_3 orr))
								(La1i (ax_mp (ax_mp xs_iop1_4_4 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_5 orr) orl)) (La1i (ax_mp xs_ieff1_4_6 orr))
								(La1i (ax_mp (ax_mp xs_iop1_4_7 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_8 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_9 orr) orl)) (La1i (ax_mp xs_ieff1_4_10 orr))
								(La1i (ax_mp (ax_mp xs_iop1_4_11 orr) orl)) (La1i (ax_mp xs_ieff1_4_12 orr))
								(La1i (ax_mp (ax_mp xs_iop1_4_13 orr) orl)) (La1i (ax_mp xs_ieff1_4_14 orr))
								(La1i (ax_mp (ax_mp xs_iop1_4_15 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_16 orr) orl)) (La1i (ax_mp xs_ieff1_4_17 orr))
								(La1i (ax_mp (ax_mp xs_iop1_4_18 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_19 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_20 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_21 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_22 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_23 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_24 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop1_4_25 orr) orl))
								(La1i (ax_mp (ax_mp (SUC 26) orl) orl))))))))
		(theorem F xs_g1_4 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 mz) (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s1_4_1 xs_s1_5_0 (NAT 27) xs_d1_4_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e1_4_0 (LT 0 8)
								(xs_tyS (NAT 3) (LT 3 4) xs_r1_3_0 xs_e1_3_0 xs_e1_4_0 (ADD1 7 0)))
							(xs_nfs1 xs_e1_4_0 (NAT 8) (LT 8 64)) xs_glen1_4
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (mz))))))) (bk_endOk xs_L (Tb1 (mz)) (Tb0 (Tb0 (Tb1 (mz)))) (cv t))) (wa (paLT (ms (cv t)) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (mz))))))) (bk_midOk xs_L (xs_D BT) (Tb1 (mz)) (Tb0 (Tb0 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 1)) (LT 2 27)) (xs_o1_4_1 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 2)) (LT 3 27)) xs_o1_4_2) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 3)) (LT 4 27)) xs_o1_4_3) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 4)) (LT 5 27)) (xs_o1_4_4 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 5)) (LT 6 27)) xs_o1_4_5) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 6)) (LT 7 27)) xs_o1_4_6) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 7)) (LT 8 27)) (xs_o1_4_7 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 8)) (LT 9 27)) xs_o1_4_8) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 9)) (LT 10 27)) xs_o1_4_9) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 10)) (LT 11 27)) xs_o1_4_10) orr))
								(La1i
									(ax_mp (iani (mpbir (word_ltCongL (SUC 11)) (LT 12 27)) (xs_o1_4_11 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 12)) (LT 13 27)) xs_o1_4_12) orr))
								(La1i
									(ax_mp (iani (mpbir (word_ltCongL (SUC 13)) (LT 14 27)) (xs_o1_4_13 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 14)) (LT 15 27)) xs_o1_4_14) orr))
								(La1i
									(ax_mp (iani (mpbir (word_ltCongL (SUC 15)) (LT 16 27)) (xs_o1_4_15 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 16)) (LT 17 27)) xs_o1_4_16) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 17)) (LT 18 27)) xs_o1_4_17) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 18)) (LT 19 27)) xs_o1_4_18) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 19)) (LT 20 27)) xs_o1_4_19) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 20)) (LT 21 27)) xs_o1_4_20) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 21)) (LT 22 27)) xs_o1_4_21) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 22)) (LT 23 27)) xs_o1_4_22) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 23)) (LT 24 27)) xs_o1_4_23) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 24)) (LT 25 27)) xs_o1_4_24) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 25)) (LT 26 27)) xs_o1_4_25) orr))
								(La1i (ax_mp (iani (SUC 26) xs_o1_4_26) orl))))))))
		(theorem F xs_g1_5 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 mz) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o1_5_0))
		(theorem F xs_gl1_0 () #"bk_gl xs_L (Tb1 mz) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d1_0_0)) (xi_nBrO (ISS (ir_fTable (fe_hBT) (ir_tWord (ir_w1)))) (ISS (cz)) xs_s1_1_0))
									mEqId) orl))))))
		(theorem F xs_gl1_1 () #"bk_gl xs_L (Tb1 mz) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d1_1_0)) (xi_nBrO (ISS (ir_fConst64 (ms (ms (ms (mz)))))) (ISS (cz)) xs_s1_2_0))
									mEqId) orl))))))
		(theorem F xs_gl1_2 () #"bk_gl xs_L (Tb1 mz) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d1_2_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s1_3_0))
									mEqId) orl))))))
		(theorem F xs_gl1_3 () #"bk_gl xs_L (Tb1 mz) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d1_3_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w1)))) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s1_4_0))
									mEqId) orl))))))
		(theorem F xs_gl1_4 () #"bk_gl xs_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(xi_glUniq xs_glen1_4))
		(theorem F xs_gl1_5 () #"bk_gl xs_L (Tb1 mz) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d1_5_0)) (xi_nBrO (ISS (ir_fConst1 (c1))) (ISS (cz)) xs_s1_6_0))
									mEqId) orl))))))
		(theorem F xs_gl1_6 () #"bk_gl xs_L (Tb1 mz) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp (iani (mt (bi1i (xi_k_bk_isBr_0 xs_d1_6_0)) (xi_nBrX (ISS (cz)))) mEqId) orl))))))
		(theorem F xs_ch1 () #"bk_chain xs_L (Tb1 mz) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 6)
							(iani xs_iend1_6_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb1 (mz)) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb1 (mz)) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb1 (mz)) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop1_0_0 orl) orl) (ax_mp (ax_mp xs_iop1_1_0 orl) orl)
									(ax_mp (ax_mp xs_iop1_2_0 orl) orl) (ax_mp (ax_mp xs_iop1_3_0 orl) orl)
									(ax_mp xs_ibr1_4_0 orr) (ax_mp (ax_mp xs_iop1_5_0 orl) orl))))))))
		(theorem F xs_nsp1 () #"bk_n xs_L (Tb1 mz) = (Tb0 (Tb1 (Tb1 mz)))"
			'(xi_nUniq xs_ch1))
		(theorem F xs_G1 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb1 (Tb1 mz))) m -> bk_grpOk xs_L (xs_D BT) (Tb1 mz) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb1 (mz)) (cv m)) (xs_g1_0 sBT) xs_g1_1 xs_g1_2 xs_g1_3
						(xs_g1_4 sBT) xs_g1_5))))
		(theorem F xs_B1 ((BT class) (sBT #"ir_isSet BT")) #"bk_blockOk xs_L (xs_D BT) (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 1) (GS 1) xs_s1_0_0 xs_at1 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch1 xs_o1_6_0
							(xs_G1 sBT))))))
		# Block 2: `mz`
		(def F xs_n2_2_2 () class #"ir_exit cz")
		(theorem F xs_s2_2_2 () #"ir_isSet xs_n2_2_2"
			(mm1-proof (xf-pf '(ir_pairIsSet ir_n4IsSet (ISS (cz))))))
		(def F xs_n2_2_1 () class #"ir_op (ir_fConst1 cz) cz xs_n2_2_2")
		(theorem F xs_s2_2_1 () #"ir_isSet xs_n2_2_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst1 (cz))) (ir_pairIsSet (ISS (cz)) xs_s2_2_2))))))
		(def F xs_n2_9_2 () class
			#"ir_jmp cz (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 cz))))")
		(theorem F xs_s2_9_2 () #"ir_isSet xs_n2_9_2"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (cz)))))))))))
		(def F xs_n2_9_1 () class #"ir_op (ir_fAddr fe_aRet fe_S0) cz xs_n2_9_2")
		(theorem F xs_s2_9_1 () #"ir_isSet xs_n2_9_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s2_9_2))))))
		(def F xs_n2_12_0 () class
			#"ir_jmp cz (ir_pair ir_n13 (ir_pair ir_n6 (ir_pair ir_n11 (ir_pair ir_n10 cz))))")
		(theorem F xs_s2_12_0 () #"ir_isSet xs_n2_12_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (ir_n13) (ir_pair (ir_n6) (ir_pair (ir_n11) (ir_pair (ir_n10) (cz)))))))))))
		(def F xs_n2_11_0 () class
			#"ir_op (ir_fGet (ir_tCode fe_S0)) (ir_pair cz (ir_pair ir_n5 cz)) xs_n2_12_0")
		(theorem F xs_s2_11_0 () #"ir_isSet xs_n2_11_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n5) (cz)))) xs_s2_12_0))))))
		(def F xs_n2_10_0 () class #"ir_op (ir_fTable fe_hC2 (ir_tCode fe_S0)) cz xs_n2_11_0")
		(theorem F xs_s2_10_0 () #"ir_isSet xs_n2_10_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (cz)) xs_s2_11_0))))))
		(def F xs_n2_9_0 () class #"ir_br cz xs_n2_9_1 xs_n2_10_0")
		(theorem F xs_s2_9_0 () #"ir_isSet xs_n2_9_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s2_9_1 xs_s2_10_0))))))
		(def F xs_n2_8_0 () class #"ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) xs_n2_9_0")
		(theorem F xs_s2_8_0 () #"ir_isSet xs_n2_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fEq64))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s2_9_0))))))
		(def F xs_n2_7_0 () class #"ir_op (ir_fConst64 c2) cz xs_n2_8_0")
		(theorem F xs_s2_7_0 () #"ir_isSet xs_n2_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c2))) (ir_pairIsSet (ISS (cz)) xs_s2_8_0))))))
		(def F xs_n2_6_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n1 cz)) xs_n2_7_0")
		(theorem F xs_s2_6_0 () #"ir_isSet xs_n2_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s2_7_0))))))
		(def F xs_n2_5_0 () class #"ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz xs_n2_6_0")
		(theorem F xs_s2_5_0 () #"ir_isSet xs_n2_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s2_6_0))))))
		(def F xs_n2_4_0 () class #"ir_op ir_fSub64 (ir_pair ir_n5 (ir_pair cz cz)) xs_n2_5_0")
		(theorem F xs_s2_4_0 () #"ir_isSet xs_n2_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s2_5_0))))))
		(def F xs_n2_3_0 () class #"ir_op (ir_fConst64 c1) cz xs_n2_4_0")
		(theorem F xs_s2_3_0 () #"ir_isSet xs_n2_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s2_4_0))))))
		(def F xs_n2_2_0 () class #"ir_br cz xs_n2_2_1 xs_n2_3_0")
		(theorem F xs_s2_2_0 () #"ir_isSet xs_n2_2_0"
			(mm1-proof
				(xf-pf '(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s2_2_1 xs_s2_3_0))))))
		(def F xs_n2_1_0 () class #"ir_op ir_fEq64 (ir_pair ir_n3 (ir_pair cz cz)) xs_n2_2_0")
		(theorem F xs_s2_1_0 () #"ir_isSet xs_n2_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fEq64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s2_2_0))))))
		(def F xs_n2_0_0 () class #"ir_op (ir_fConst64 cz) cz xs_n2_1_0")
		(theorem F xs_s2_0_0 () #"ir_isSet xs_n2_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (cz))) (ir_pairIsSet (ISS (cz)) xs_s2_1_0))))))
		(theorem F xs_sig2 () #"bk_sig xs_L (Tb0 (Tb1 mz)) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 2) (GS 2) (BS 2) xs_at2))))
		(theorem F xs_k2 () #"bk_k xs_L (Tb0 (Tb1 mz)) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig2 xs_sl_fe_S0))
		(theorem F xs_d2_0_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) mz mz = xs_n2_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 2) (GS 2) xs_s2_0_0 xs_at2) xs_s2_0_0))))
		(theorem F xs_iop2_0_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_0_0)
						(xi_isOpI (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s2_1_0)))))
		(theorem F xs_d2_1_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 mz) mz = xs_n2_1_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s2_1_0 xs_d2_0_0))))
		(theorem F xs_iop2_1_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_1_0)
						(xi_isOpI (ISS (ir_fEq64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s2_2_0)))))
		(theorem F xs_d2_2_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) mz = xs_n2_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fEq64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz))))
						xs_s2_2_0 xs_d2_1_0))))
		(theorem F xs_ibr2_2_0 () #"bk_isBr (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d2_2_0) (xi_isBrI (ISS (cz)) xs_s2_2_1 xs_s2_3_0)))))
		(theorem F xs_nop2_2_0 () #"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d2_2_0)) (xi_nOpB (ISS (cz)) xs_s2_2_1 xs_s2_3_0)))))
		(theorem F xs_d2_2_1 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb1 mz) = xs_n2_2_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s2_3_0 xs_s2_2_1 xs_d2_2_0))))
		(theorem F xs_iop2_2_1 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_2_1) (xi_isOpI (ISS (ir_fConst1 (cz))) (ISS (cz)) xs_s2_2_2)))))
		(theorem F xs_d2_2_2 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) = xs_n2_2_2"
			(mm1-proof
				(xf-pf '(xi_nodeTO (NAT 1) (SUC 1) (ISS (ir_fConst1 (cz))) (ISS (cz)) xs_s2_2_2 xs_d2_2_1))))
		(theorem F xs_iend2_2_2 () #"bk_isEnd (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isEnd_0 xs_d2_2_2) (xi_isExitI (ISS (cz)))))))
		(theorem F xs_d2_3_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) mz = xs_n2_3_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 2) (SUC 2) (ISS (cz)) xs_s2_2_1 xs_s2_3_0 xs_d2_2_0))))
		(theorem F xs_iop2_3_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_3_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s2_4_0)))))
		(theorem F xs_d2_4_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n2_4_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s2_4_0 xs_d2_3_0))))
		(theorem F xs_iop2_4_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_4_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s2_5_0)))))
		(theorem F xs_d2_5_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n2_5_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fSub64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz))))
						xs_s2_5_0 xs_d2_4_0))))
		(theorem F xs_iop2_5_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_5_0)
						(xi_isOpI (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s2_6_0)))))
		(theorem F xs_d2_6_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n2_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s2_6_0 xs_d2_5_0))))
		(theorem F xs_iop2_6_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_6_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s2_7_0)))))
		(theorem F xs_d2_7_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n2_7_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 6) (SUC 6) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s2_7_0 xs_d2_6_0))))
		(theorem F xs_iop2_7_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_7_0)
						(xi_isOpI (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s2_8_0)))))
		(theorem F xs_d2_8_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n2_8_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 7) (SUC 7) (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s2_8_0 xs_d2_7_0))))
		(theorem F xs_iop2_8_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_8_0)
						(xi_isOpI (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s2_9_0)))))
		(theorem F xs_d2_9_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n2_9_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 8) (SUC 8) (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz))))
						xs_s2_9_0 xs_d2_8_0))))
		(theorem F xs_ibr2_9_0 () #"bk_isBr (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d2_9_0) (xi_isBrI (ISS (cz)) xs_s2_9_1 xs_s2_10_0)))))
		(theorem F xs_nop2_9_0 () #"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d2_9_0)) (xi_nOpB (ISS (cz)) xs_s2_9_1 xs_s2_10_0)))))
		(theorem F xs_d2_9_1 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = xs_n2_9_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s2_10_0 xs_s2_9_1 xs_d2_9_0))))
		(theorem F xs_iop2_9_1 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_9_1)
						(xi_isOpI (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ISS (cz)) xs_s2_9_2)))))
		(theorem F xs_d2_9_2 ()
			#"bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) = xs_n2_9_2"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 1) (SUC 1) (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ISS (cz)) xs_s2_9_2
						xs_d2_9_1))))
		(theorem F xs_iend2_9_2 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d2_9_2)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (cz)))))))))))
		(theorem F xs_d2_10_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n2_10_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 9) (SUC 9) (ISS (cz)) xs_s2_9_1 xs_s2_10_0 xs_d2_9_0))))
		(theorem F xs_iop2_10_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_10_0)
						(xi_isOpI (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s2_11_0)))))
		(theorem F xs_d2_11_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n2_11_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 10) (SUC 10) (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz))
						xs_s2_11_0 xs_d2_10_0))))
		(theorem F xs_iop2_11_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d2_11_0)
						(xi_isOpI (ISS (ir_fGet (ir_tCode (fe_S0))))
							(ISS (ir_pair (cz) (ir_pair (ir_n5) (cz)))) xs_s2_12_0)))))
		(theorem F xs_d2_12_0 () #"bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = xs_n2_12_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 11) (SUC 11) (ISS (ir_fGet (ir_tCode (fe_S0))))
						(ISS (ir_pair (cz) (ir_pair (ir_n5) (cz)))) xs_s2_12_0 xs_d2_11_0))))
		(theorem F xs_iend2_12_0 () #"bk_isEnd (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d2_12_0)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (ir_n13) (ir_pair (ir_n6) (ir_pair (ir_n11) (ir_pair (ir_n10) (cz)))))))))))
		(theorem F xs_e2_0_0 () #"bk_en xs_L (Tb0 (Tb1 mz)) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k2))))
		(theorem F xs_r2_0_0 () #"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) mz mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (cz)) (ISS (cz)) xs_s2_1_0 xs_d2_0_0))))
		(theorem F xs_e2_1_0 () #"bk_en xs_L (Tb0 (Tb1 mz)) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop2_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_0_0) (SUC 4)))))))
		(theorem F xs_r2_1_0 () #"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 mz) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resEq (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s2_2_0 xs_d2_1_0))))
		(theorem F xs_e2_2_0 () #"bk_en xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop2_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_1_0) (SUC 5)))))))
		(theorem F xs_e2_2_1 () #"bk_en xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb1 mz) = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop2_2_0 (ax_mp (NAT 0) (ax_mp (NAT 2) bkS_enKeepT))) xs_e2_2_0)))))
		(theorem F xs_r2_2_1 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb1 mz)) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resC1 (ISS (cz)) (ISS (cz)) xs_s2_2_2 xs_d2_2_1))))
		(theorem F xs_e2_2_2 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop2_2_1 (ax_mp (NAT 1) (ax_mp (NAT 2) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e2_2_1) (SUC 6)))))))
		(theorem F xs_e2_3_0 () #"bk_en xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_nop2_2_0 (ax_mp (NAT 2) bkS_enKeepS)) xs_e2_2_0)))))
		(theorem F xs_r2_3_0 () #"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s2_4_0 xs_d2_3_0))))
		(theorem F xs_e2_4_0 () #"bk_en xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop2_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_3_0) (SUC 6)))))))
		(theorem F xs_r2_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resSub (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s2_5_0 xs_d2_4_0))))
		(theorem F xs_e2_5_0 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop2_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_4_0) (SUC 7)))))))
		(theorem F xs_r2_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s2_6_0 xs_d2_5_0))))
		(theorem F xs_e2_6_0 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop2_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_5_0) (SUC 8)))))))
		(theorem F xs_r2_6_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz))))
						xs_s2_7_0 xs_d2_6_0))))
		(theorem F xs_e2_7_0 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_iop2_6_0 (ax_mp (NAT 6) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_6_0) (SUC 9)))))))
		(theorem F xs_r2_7_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c2)) (ISS (cz)) xs_s2_8_0 xs_d2_7_0))))
		(theorem F xs_e2_8_0 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop2_7_0 (ax_mp (NAT 7) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_7_0) (SUC 10)))))))
		(theorem F xs_r2_8_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resEq (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s2_9_0 xs_d2_8_0))))
		(theorem F xs_e2_9_0 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 8)))
						(Teqtr (ax_mp xs_iop2_8_0 (ax_mp (NAT 8) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_8_0) (SUC 11)))))))
		(theorem F xs_e2_9_1 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop2_9_0 (ax_mp (NAT 0) (ax_mp (NAT 9) bkS_enKeepT))) xs_e2_9_0)))))
		(theorem F xs_r2_9_1 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aRet)) (ISS (fe_S0)) (ISS (cz)) xs_s2_9_2 xs_d2_9_1))))
		(theorem F xs_e2_9_2 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop2_9_1 (ax_mp (NAT 1) (ax_mp (NAT 9) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e2_9_1) (SUC 12)))))))
		(theorem F xs_e2_10_0 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 9)))
						(Teqtr (ax_mp xs_nop2_9_0 (ax_mp (NAT 9) bkS_enKeepS)) xs_e2_9_0)))))
		(theorem F xs_r2_10_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz) (ir_tTable ir_w64 (ir_tCode fe_S0))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hC2)) (ISS (ir_tCode (fe_S0))) (ISS (cz)) xs_s2_11_0 xs_d2_10_0))))
		(theorem F xs_e2_11_0 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 10)))
						(Teqtr (ax_mp xs_iop2_10_0 (ax_mp (NAT 10) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_10_0) (SUC 12)))))))
		(theorem F xs_r2_11_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz) (ir_tCode fe_S0)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tCode (fe_S0))) (ISS (ir_pair (cz) (ir_pair (ir_n5) (cz))))
						xs_s2_12_0 xs_d2_11_0))))
		(theorem F xs_e2_12_0 ()
			#"bk_en xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 11)))
						(Teqtr (ax_mp xs_iop2_11_0 (ax_mp (NAT 11) bkS_enOpS))
							(Teqtr (Tsuceq xs_e2_11_0) (SUC 13)))))))
		(theorem F xs_o2_0_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (cz)) xs_s2_1_0 xs_d2_0_0 (xs_ltFs xs_e2_0_0 (LT 4 64))
							(CLT (cz) 18446744073709551616)) orl))))
		(theorem F xs_o2_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fEq64)) (ISS (ir_n3)) (ISS (cz)) xs_s2_2_0
							(ax_mp (ax_mp mEqId orl) orl) xs_d2_1_0 (xs_ltFs xs_e2_1_0 (LT 5 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e2_1_0 (LT 3 5)
								(xs_tyP (NAT 2) (LT 2 4) xs_k2 xs_e2_1_0 (Teqtr (ADD 5 2) (Teqcom (ADD 3 4))) (mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_1_0 (LT 0 5)
								(xs_tyS (NAT 0) (LT 0 1) xs_r2_0_0 xs_e2_0_0 xs_e2_1_0 (ADD1 4 0)))) orl))))
		(theorem F xs_o2_2_1 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb1 mz)"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC1 (CNAT (cz)) xs_s2_2_2 xs_d2_2_1 (xs_ltFs xs_e2_2_1 (LT 6 64)) (CLT (cz) 2))
						orl))))
		(theorem F xs_o2_2_2 () #"bk_endOk xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(xs_endExit (ISS (cz)) xs_d2_2_2
						(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_2_2 (LT 0 7)
							(xs_tyT (NAT 1) (LT 1 2) xs_r2_2_1 xs_e2_2_1 xs_e2_2_2 (ADD1 6 0)))
						(xs_nfs1 xs_e2_2_2 (NAT 7) (LT 7 64))))))
		(theorem F xs_o2_3_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s2_4_0 xs_d2_3_0 (xs_ltFs xs_e2_3_0 (LT 6 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o2_4_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n5)) (ISS (cz)) xs_s2_5_0 (ax_mp mEqId orr)
							xs_d2_4_0 (xs_ltFs xs_e2_4_0 (LT 7 64))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e2_4_0 (LT 5 7)
								(xs_tyP (NAT 2) (LT 2 4) xs_k2 xs_e2_4_0 (Teqtr (ADD 7 2) (Teqcom (ADD 5 4))) (mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_4_0 (LT 0 7)
								(xs_tyS (NAT 3) (LT 3 4) xs_r2_3_0 xs_e2_3_0 xs_e2_4_0 (ADD1 6 0)))) orl))))
		(theorem F xs_o2_5_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) xs_s2_6_0 (NAT 1)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 1 9)) (xs_th1 sBT) (xs_te1 sBT) xs_d2_5_0
							(xs_ltFs xs_e2_5_0 (LT 8 64))) orl))))
		(theorem F xs_o2_6_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n1)) xs_s2_7_0 xs_d2_6_0
							(xs_ltFs xs_e2_6_0 (LT 9 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_6_0 (LT 0 9)
								(xs_tyS (NAT 5) (LT 5 6) xs_r2_5_0 xs_e2_5_0 xs_e2_6_0 (ADD1 8 0)))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e2_6_0 (LT 1 9)
								(xs_tyS (NAT 4) (LT 4 6) xs_r2_4_0 xs_e2_4_0 xs_e2_6_0 (ADD1 7 1)))) orl))))
		(theorem F xs_o2_7_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c2)) xs_s2_8_0 xs_d2_7_0 (xs_ltFs xs_e2_7_0 (LT 10 64))
							(CLT (c2) 18446744073709551616)) orl))))
		(theorem F xs_o2_8_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fEq64)) (ISS (ir_n1)) (ISS (cz)) xs_s2_9_0
							(ax_mp (ax_mp mEqId orl) orl) xs_d2_8_0 (xs_ltFs xs_e2_8_0 (LT 11 64))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e2_8_0 (LT 1 11)
								(xs_tyS (NAT 6) (LT 6 8) xs_r2_6_0 xs_e2_6_0 xs_e2_8_0 (ADD1 9 1)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_8_0 (LT 0 11)
								(xs_tyS (NAT 7) (LT 7 8) xs_r2_7_0 xs_e2_7_0 xs_e2_8_0 (ADD1 10 0)))) orl))))
		(theorem F xs_o2_9_1 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aRet)) (ISS (fe_S0)) xs_s2_9_2 (BS 14) (NAT 13)
							(mpbir (ordLtCongR xs_nb) (LT 13 14)) xs_at13 xs_d2_9_1
							(xs_ltFs xs_e2_9_1 (LT 12 64))) orl))))
		(theorem F xs_q2_9_2_0 ()
			#"xs_jP xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n12))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n12) (ir_n11) (ir_n10) (ir_n9)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e2_9_2 (LT 12 13)
								(xs_tyP (NAT 3) (LT 3 4) xs_k2 xs_e2_9_2 (Teqtr (ADD 13 3) (Teqcom (ADD 12 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_3))))))))
		(theorem F xs_q2_9_2_1 ()
			#"xs_jP xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n11)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n12) (ir_n11) (ir_n10) (ir_n9)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 11) (Teqcom xs_num11) xs_e2_9_2 (LT 11 13)
								(xs_tyP (NAT 2) (LT 2 4) xs_k2 xs_e2_9_2 (Teqtr (ADD 13 2) (Teqcom (ADD 11 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_2))))))))
		(theorem F xs_q2_9_2_2 ()
			#"xs_jP xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n12) (ir_n11) (ir_n10) (ir_n9)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e2_9_2 (LT 10 13)
								(xs_tyP (NAT 1) (LT 1 4) xs_k2 xs_e2_9_2 (Teqtr (ADD 13 1) (Teqcom (ADD 10 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_1))))))))
		(theorem F xs_q2_9_2_3 ()
			#"xs_jP xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n9))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n12) (ir_n11) (ir_n10) (ir_n9)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e2_9_2 (LT 9 13)
								(xs_tyP (NAT 0) (LT 0 4) xs_k2 xs_e2_9_2 (Teqtr (ADD 13 0) (Teqcom (ADD 9 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_0))))))))
		(theorem F xs_o2_9_2 () #"bk_endOk xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (cz))))))
							(ISS (fe_S0)) xs_d2_9_2
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_9_2 (LT 0 13)
								(xs_tyT (NAT 1) (LT 1 2) xs_r2_9_1 xs_e2_9_1 xs_e2_9_2 (ADD1 12 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n12) (ir_n11) (ir_n10) (ir_n9))))
							(xs_nfs xs_e2_9_2 xs_slen_fe_S0 (ADD 13 4) (NAT 17) (LT 17 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb0 (Tb1 (mz))) (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (cz))))) (fe_S0) (cv t)) xs_q2_9_2_0 xs_q2_9_2_1 xs_q2_9_2_2 xs_q2_9_2_3))))))))
		(theorem F xs_o2_10_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hC2)) (ISS (ir_tCode (fe_S0))) xs_s2_11_0 (NAT 7)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 7 9)) (xs_th7 sBT) (xs_te7 sBT) xs_d2_10_0
							(xs_ltFs xs_e2_10_0 (LT 12 64))) orl))))
		(theorem F xs_o2_11_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tCode (fe_S0))) (ISS (cz)) (ISS (ir_n5)) xs_s2_12_0 xs_d2_11_0
							(xs_ltFs xs_e2_11_0 (LT 13 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_11_0 (LT 0 13)
								(xs_tyS (NAT 10) (LT 10 11) xs_r2_10_0 xs_e2_10_0 xs_e2_11_0 (ADD1 12 0)))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e2_11_0 (LT 5 13)
								(xs_tyS (NAT 4) (LT 4 11) xs_r2_4_0 xs_e2_4_0 xs_e2_11_0 (ADD1 7 5)))) orl))))
		(theorem F xs_q2_12_0_0 ()
			#"xs_jP xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n6 (ir_pair ir_n11 (ir_pair ir_n10 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n13))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n13) (ir_n6) (ir_n11) (ir_n10)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e2_12_0 (LT 13 14)
								(xs_tyP (NAT 3) (LT 3 4) xs_k2 xs_e2_12_0 (Teqtr (ADD 14 3) (Teqcom (ADD 13 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_3))))))))
		(theorem F xs_q2_12_0_1 ()
			#"xs_jP xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n6 (ir_pair ir_n11 (ir_pair ir_n10 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n6)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n13) (ir_n6) (ir_n11) (ir_n10)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e2_12_0 (LT 6 14)
								(xs_tyS (NAT 4) (LT 4 12) xs_r2_4_0 xs_e2_4_0 xs_e2_12_0 (ADD1 7 6))))))))
		(theorem F xs_q2_12_0_2 ()
			#"xs_jP xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n6 (ir_pair ir_n11 (ir_pair ir_n10 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n11))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n13) (ir_n6) (ir_n11) (ir_n10)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 11) (Teqcom xs_num11) xs_e2_12_0 (LT 11 14)
								(xs_tyP (NAT 1) (LT 1 4) xs_k2 xs_e2_12_0 (Teqtr (ADD 14 1) (Teqcom (ADD 11 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_1))))))))
		(theorem F xs_q2_12_0_3 ()
			#"xs_jP xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n6 (ir_pair ir_n11 (ir_pair ir_n10 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n13) (ir_n6) (ir_n11) (ir_n10)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e2_12_0 (LT 10 14)
								(xs_tyP (NAT 0) (LT 0 4) xs_k2 xs_e2_12_0 (Teqtr (ADD 14 0) (Teqcom (ADD 10 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig2) xs_sn_fe_S0_0))))))))
		(theorem F xs_o2_12_0 () #"bk_endOk xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n13) (ir_pair (ir_n6) (ir_pair (ir_n11) (ir_pair (ir_n10) (cz))))))
							(ISS (fe_S0)) xs_d2_12_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_12_0 (LT 0 14)
								(xs_tyS (NAT 11) (LT 11 12) xs_r2_11_0 xs_e2_11_0 xs_e2_12_0 (ADD1 13 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n13) (ir_n6) (ir_n11) (ir_n10))))
							(xs_nfs xs_e2_12_0 xs_slen_fe_S0 (ADD 14 4) (NAT 18) (LT 18 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb0 (Tb1 (mz))) (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (mz) (ir_pair (ir_n13) (ir_pair (ir_n6) (ir_pair (ir_n11) (ir_pair (ir_n10) (cz))))) (fe_S0) (cv t)) xs_q2_12_0_0 xs_q2_12_0_1 xs_q2_12_0_2 xs_q2_12_0_3))))))))
		(theorem F xs_g2_0 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) mz"
			'(xs_grpMid xs_o2_0_0))
		(theorem F xs_g2_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 mz)"
			'(xs_grpMid xs_o2_1_0))
		(theorem F xs_glen2_2 () #"bk_glen xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr2_2_0 (NAT 3) (LT 1 3) (NAT 2) (SUC 2) xs_iend2_2_2
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_isOp (bk_node xs_L (Tb0 (Tb1 (mz))) (Tb0 (Tb1 (mz))) (cv t)))) (bk_isEff (bk_node xs_L (Tb0 (Tb1 (mz))) (Tb0 (Tb1 (mz))) (cv t)))))
								(La1i (ax_mp (ax_mp xs_iop2_2_1 orr) orl)) (La1i (ax_mp (ax_mp (SUC 2) orl) orl))))))))
		(theorem F xs_g2_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s2_2_1 xs_s2_3_0 (NAT 3) xs_d2_2_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_2_0 (LT 0 6)
								(xs_tyS (NAT 1) (LT 1 2) xs_r2_1_0 xs_e2_1_0 xs_e2_2_0 (ADD1 5 0)))
							(xs_nfs1 xs_e2_2_0 (NAT 6) (LT 6 64)) xs_glen2_2
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_endOk xs_L (Tb0 (Tb1 (mz))) (Tb0 (Tb1 (mz))) (cv t))) (wa (paLT (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (mz))) (Tb0 (Tb1 (mz))) (cv t)))))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 1)) (LT 2 3)) xs_o2_2_1) orr))
								(La1i (ax_mp (iani (SUC 2) xs_o2_2_2) orl))))))))
		(theorem F xs_g2_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o2_3_0))
		(theorem F xs_g2_4 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o2_4_0))
		(theorem F xs_g2_5 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid (xs_o2_5_0 sBT)))
		(theorem F xs_g2_6 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o2_6_0))
		(theorem F xs_g2_7 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o2_7_0))
		(theorem F xs_g2_8 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o2_8_0))
		(theorem F xs_glen2_9 () #"bk_glen xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr2_9_0 (NAT 3) (LT 1 3) (NAT 2) (SUC 2) xs_iend2_9_2
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_isOp (bk_node xs_L (Tb0 (Tb1 (mz))) (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv t)))) (bk_isEff (bk_node xs_L (Tb0 (Tb1 (mz))) (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv t)))))
								(La1i (ax_mp (ax_mp xs_iop2_9_1 orr) orl)) (La1i (ax_mp (ax_mp (SUC 2) orl) orl))))))))
		(theorem F xs_g2_9 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s2_9_1 xs_s2_10_0 (NAT 3) xs_d2_9_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e2_9_0 (LT 0 12)
								(xs_tyS (NAT 8) (LT 8 9) xs_r2_8_0 xs_e2_8_0 xs_e2_9_0 (ADD1 11 0)))
							(xs_nfs1 xs_e2_9_0 (NAT 12) (LT 12 64)) xs_glen2_9
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_endOk xs_L (Tb0 (Tb1 (mz))) (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv t))) (wa (paLT (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (mz))) (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv t)))))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 1)) (LT 2 3)) xs_o2_9_1) orr))
								(La1i (ax_mp (iani (SUC 2) xs_o2_9_2) orl))))))))
		(theorem F xs_g2_10 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid (xs_o2_10_0 sBT)))
		(theorem F xs_g2_11 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o2_11_0))
		(theorem F xs_gl2_0 () #"bk_gl xs_L (Tb0 (Tb1 mz)) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_0_0)) (xi_nBrO (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s2_1_0))
									mEqId) orl))))))
		(theorem F xs_gl2_1 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_1_0)) (xi_nBrO (ISS (ir_fEq64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s2_2_0))
									mEqId) orl))))))
		(theorem F xs_gl2_2 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) = (Tb1 (Tb1 mz))"
			'(xi_glUniq xs_glen2_2))
		(theorem F xs_gl2_3 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_3_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s2_4_0))
									mEqId) orl))))))
		(theorem F xs_gl2_4 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_4_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s2_5_0))
									mEqId) orl))))))
		(theorem F xs_gl2_5 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_5_0)) (xi_nBrO (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s2_6_0))
									mEqId) orl))))))
		(theorem F xs_gl2_6 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_6_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s2_7_0))
									mEqId) orl))))))
		(theorem F xs_gl2_7 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_7_0)) (xi_nBrO (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s2_8_0))
									mEqId) orl))))))
		(theorem F xs_gl2_8 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_8_0)) (xi_nBrO (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s2_9_0))
									mEqId) orl))))))
		(theorem F xs_gl2_9 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 (Tb1 mz))"
			'(xi_glUniq xs_glen2_9))
		(theorem F xs_gl2_10 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_10_0)) (xi_nBrO (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s2_11_0))
									mEqId) orl))))))
		(theorem F xs_gl2_11 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_11_0)) (xi_nBrO (ISS (ir_fGet (ir_tCode (fe_S0)))) (ISS (ir_pair (cz) (ir_pair (ir_n5) (cz)))) xs_s2_12_0))
									mEqId) orl))))))
		(theorem F xs_gl2_12 () #"bk_gl xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d2_12_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n13) (ir_pair (ir_n6) (ir_pair (ir_n11) (ir_pair (ir_n10) (cz))))))))
									mEqId) orl))))))
		(theorem F xs_ch2 () #"bk_chain xs_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 12)
							(iani xs_iend2_12_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb0 (Tb1 (mz))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb0 (Tb1 (mz))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb0 (Tb1 (mz))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop2_0_0 orl) orl) (ax_mp (ax_mp xs_iop2_1_0 orl) orl)
									(ax_mp xs_ibr2_2_0 orr) (ax_mp (ax_mp xs_iop2_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop2_4_0 orl) orl) (ax_mp (ax_mp xs_iop2_5_0 orl) orl)
									(ax_mp (ax_mp xs_iop2_6_0 orl) orl) (ax_mp (ax_mp xs_iop2_7_0 orl) orl)
									(ax_mp (ax_mp xs_iop2_8_0 orl) orl) (ax_mp xs_ibr2_9_0 orr)
									(ax_mp (ax_mp xs_iop2_10_0 orl) orl) (ax_mp (ax_mp xs_iop2_11_0 orl) orl))))))))
		(theorem F xs_nsp2 () #"bk_n xs_L (Tb0 (Tb1 mz)) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(xi_nUniq xs_ch2))
		(theorem F xs_G2 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb0 (Tb1 (Tb1 mz)))) m -> bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 mz)) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (mz))) (cv m)) xs_g2_0 xs_g2_1 xs_g2_2 xs_g2_3
						xs_g2_4 (xs_g2_5 sBT) xs_g2_6 xs_g2_7 xs_g2_8 xs_g2_9 (xs_g2_10 sBT) xs_g2_11))))
		(theorem F xs_B2 ((BT class) (sBT #"ir_isSet BT")) #"bk_blockOk xs_L (xs_D BT) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 2) (GS 2) xs_s2_0_0 xs_at2 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch2 xs_o2_12_0
							(xs_G2 sBT))))))
		# Block 3: `ws_xRet`
		(def F xs_n3_6_2 () class
			#"ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz))))")
		(theorem F xs_s3_6_2 () #"ir_isSet xs_n3_6_2"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz)))))))))))
		(def F xs_n3_6_1 () class #"ir_op (ir_fAddr fe_aRet fe_S0) cz xs_n3_6_2")
		(theorem F xs_s3_6_1 () #"ir_isSet xs_n3_6_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s3_6_2))))))
		(def F xs_n3_8_0 () class
			#"ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n5 (ir_pair ir_n8 (ir_pair ir_n7 cz))))")
		(theorem F xs_s3_8_0 () #"ir_isSet xs_n3_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n5) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz)))))))))))
		(def F xs_n3_7_0 () class #"ir_op (ir_fAddr fe_cRet fe_S0) cz xs_n3_8_0")
		(theorem F xs_s3_7_0 () #"ir_isSet xs_n3_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_cRet) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s3_8_0))))))
		(def F xs_n3_6_0 () class #"ir_br cz xs_n3_6_1 xs_n3_7_0")
		(theorem F xs_s3_6_0 () #"ir_isSet xs_n3_6_0"
			(mm1-proof
				(xf-pf '(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s3_6_1 xs_s3_7_0))))))
		(def F xs_n3_5_0 () class #"ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) xs_n3_6_0")
		(theorem F xs_s3_5_0 () #"ir_isSet xs_n3_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fEq64))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s3_6_0))))))
		(def F xs_n3_4_0 () class #"ir_op (ir_fConst64 c2) cz xs_n3_5_0")
		(theorem F xs_s3_4_0 () #"ir_isSet xs_n3_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c2))) (ir_pairIsSet (ISS (cz)) xs_s3_5_0))))))
		(def F xs_n3_3_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n1 cz)) xs_n3_4_0")
		(theorem F xs_s3_3_0 () #"ir_isSet xs_n3_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s3_4_0))))))
		(def F xs_n3_2_0 () class #"ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz xs_n3_3_0")
		(theorem F xs_s3_2_0 () #"ir_isSet xs_n3_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s3_3_0))))))
		(def F xs_n3_1_0 () class #"ir_op ir_fSub64 (ir_pair ir_n3 (ir_pair cz cz)) xs_n3_2_0")
		(theorem F xs_s3_1_0 () #"ir_isSet xs_n3_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s3_2_0))))))
		(def F xs_n3_0_0 () class #"ir_op (ir_fConst64 c1) cz xs_n3_1_0")
		(theorem F xs_s3_0_0 () #"ir_isSet xs_n3_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s3_1_0))))))
		(theorem F xs_sig3 () #"bk_sig xs_L (Tb1 (Tb1 mz)) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 3) (GS 3) (BS 3) xs_at3))))
		(theorem F xs_k3 () #"bk_k xs_L (Tb1 (Tb1 mz)) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig3 xs_sl_fe_S0))
		(theorem F xs_d3_0_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) mz mz = xs_n3_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 3) (GS 3) xs_s3_0_0 xs_at3) xs_s3_0_0))))
		(theorem F xs_iop3_0_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d3_0_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s3_1_0)))))
		(theorem F xs_d3_1_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 mz) mz = xs_n3_1_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s3_1_0 xs_d3_0_0))))
		(theorem F xs_iop3_1_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d3_1_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s3_2_0)))))
		(theorem F xs_d3_2_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) mz = xs_n3_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz))))
						xs_s3_2_0 xs_d3_1_0))))
		(theorem F xs_iop3_2_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d3_2_0)
						(xi_isOpI (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s3_3_0)))))
		(theorem F xs_d3_3_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 mz)) mz = xs_n3_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 2) (SUC 2) (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s3_3_0 xs_d3_2_0))))
		(theorem F xs_iop3_3_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d3_3_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s3_4_0)))))
		(theorem F xs_d3_4_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n3_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s3_4_0 xs_d3_3_0))))
		(theorem F xs_iop3_4_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d3_4_0)
						(xi_isOpI (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s3_5_0)))))
		(theorem F xs_d3_5_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n3_5_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s3_5_0 xs_d3_4_0))))
		(theorem F xs_iop3_5_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d3_5_0)
						(xi_isOpI (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s3_6_0)))))
		(theorem F xs_d3_6_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n3_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz))))
						xs_s3_6_0 xs_d3_5_0))))
		(theorem F xs_ibr3_6_0 () #"bk_isBr (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d3_6_0) (xi_isBrI (ISS (cz)) xs_s3_6_1 xs_s3_7_0)))))
		(theorem F xs_nop3_6_0 () #"~ bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d3_6_0)) (xi_nOpB (ISS (cz)) xs_s3_6_1 xs_s3_7_0)))))
		(theorem F xs_d3_6_1 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = xs_n3_6_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s3_7_0 xs_s3_6_1 xs_d3_6_0))))
		(theorem F xs_iop3_6_1 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d3_6_1)
						(xi_isOpI (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ISS (cz)) xs_s3_6_2)))))
		(theorem F xs_d3_6_2 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) = xs_n3_6_2"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 1) (SUC 1) (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ISS (cz)) xs_s3_6_2
						xs_d3_6_1))))
		(theorem F xs_iend3_6_2 ()
			#"bk_isEnd (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d3_6_2)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz)))))))))))
		(theorem F xs_d3_7_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n3_7_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 6) (SUC 6) (ISS (cz)) xs_s3_6_1 xs_s3_7_0 xs_d3_6_0))))
		(theorem F xs_iop3_7_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d3_7_0)
						(xi_isOpI (ISS (ir_fAddr (fe_cRet) (fe_S0))) (ISS (cz)) xs_s3_8_0)))))
		(theorem F xs_d3_8_0 () #"bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n3_8_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 7) (SUC 7) (ISS (ir_fAddr (fe_cRet) (fe_S0))) (ISS (cz)) xs_s3_8_0
						xs_d3_7_0))))
		(theorem F xs_iend3_8_0 () #"bk_isEnd (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d3_8_0)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n5) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz)))))))))))
		(theorem F xs_e3_0_0 () #"bk_en xs_L (Tb1 (Tb1 mz)) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k3))))
		(theorem F xs_r3_0_0 () #"bk_resTy (bk_node xs_L (Tb1 (Tb1 mz)) mz mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s3_1_0 xs_d3_0_0))))
		(theorem F xs_e3_1_0 () #"bk_en xs_L (Tb1 (Tb1 mz)) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop3_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e3_0_0) (SUC 4)))))))
		(theorem F xs_r3_1_0 () #"bk_resTy (bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resSub (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s3_2_0 xs_d3_1_0))))
		(theorem F xs_e3_2_0 () #"bk_en xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop3_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e3_1_0) (SUC 5)))))))
		(theorem F xs_r3_2_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s3_3_0 xs_d3_2_0))))
		(theorem F xs_e3_3_0 () #"bk_en xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 mz)) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop3_2_0 (ax_mp (NAT 2) bkS_enOpS))
							(Teqtr (Tsuceq xs_e3_2_0) (SUC 6)))))))
		(theorem F xs_r3_3_0 () #"bk_resTy (bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz))))
						xs_s3_4_0 xs_d3_3_0))))
		(theorem F xs_e3_4_0 ()
			#"bk_en xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop3_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e3_3_0) (SUC 7)))))))
		(theorem F xs_r3_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c2)) (ISS (cz)) xs_s3_5_0 xs_d3_4_0))))
		(theorem F xs_e3_5_0 ()
			#"bk_en xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop3_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e3_4_0) (SUC 8)))))))
		(theorem F xs_r3_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resEq (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s3_6_0 xs_d3_5_0))))
		(theorem F xs_e3_6_0 ()
			#"bk_en xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop3_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e3_5_0) (SUC 9)))))))
		(theorem F xs_e3_6_1 ()
			#"bk_en xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop3_6_0 (ax_mp (NAT 0) (ax_mp (NAT 6) bkS_enKeepT))) xs_e3_6_0)))))
		(theorem F xs_r3_6_1 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aRet)) (ISS (fe_S0)) (ISS (cz)) xs_s3_6_2 xs_d3_6_1))))
		(theorem F xs_e3_6_2 ()
			#"bk_en xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop3_6_1 (ax_mp (NAT 1) (ax_mp (NAT 6) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e3_6_1) (SUC 10)))))))
		(theorem F xs_e3_7_0 ()
			#"bk_en xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_nop3_6_0 (ax_mp (NAT 6) bkS_enKeepS)) xs_e3_6_0)))))
		(theorem F xs_r3_7_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_cRet)) (ISS (fe_S0)) (ISS (cz)) xs_s3_8_0 xs_d3_7_0))))
		(theorem F xs_e3_8_0 ()
			#"bk_en xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop3_7_0 (ax_mp (NAT 7) bkS_enOpS))
							(Teqtr (Tsuceq xs_e3_7_0) (SUC 10)))))))
		(theorem F xs_o3_0_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s3_1_0 xs_d3_0_0 (xs_ltFs xs_e3_0_0 (LT 4 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o3_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n3)) (ISS (cz)) xs_s3_2_0 (ax_mp mEqId orr)
							xs_d3_1_0 (xs_ltFs xs_e3_1_0 (LT 5 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e3_1_0 (LT 3 5)
								(xs_tyP (NAT 2) (LT 2 4) xs_k3 xs_e3_1_0 (Teqtr (ADD 5 2) (Teqcom (ADD 3 4))) (mpbir (xi_k_bk_nth_0 xs_sig3) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e3_1_0 (LT 0 5)
								(xs_tyS (NAT 0) (LT 0 1) xs_r3_0_0 xs_e3_0_0 xs_e3_1_0 (ADD1 4 0)))) orl))))
		(theorem F xs_o3_2_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) xs_s3_3_0 (NAT 1)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 1 9)) (xs_th1 sBT) (xs_te1 sBT) xs_d3_2_0
							(xs_ltFs xs_e3_2_0 (LT 6 64))) orl))))
		(theorem F xs_o3_3_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n1)) xs_s3_4_0 xs_d3_3_0
							(xs_ltFs xs_e3_3_0 (LT 7 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e3_3_0 (LT 0 7)
								(xs_tyS (NAT 2) (LT 2 3) xs_r3_2_0 xs_e3_2_0 xs_e3_3_0 (ADD1 6 0)))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e3_3_0 (LT 1 7)
								(xs_tyS (NAT 1) (LT 1 3) xs_r3_1_0 xs_e3_1_0 xs_e3_3_0 (ADD1 5 1)))) orl))))
		(theorem F xs_o3_4_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c2)) xs_s3_5_0 xs_d3_4_0 (xs_ltFs xs_e3_4_0 (LT 8 64))
							(CLT (c2) 18446744073709551616)) orl))))
		(theorem F xs_o3_5_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fEq64)) (ISS (ir_n1)) (ISS (cz)) xs_s3_6_0
							(ax_mp (ax_mp mEqId orl) orl) xs_d3_5_0 (xs_ltFs xs_e3_5_0 (LT 9 64))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e3_5_0 (LT 1 9)
								(xs_tyS (NAT 3) (LT 3 5) xs_r3_3_0 xs_e3_3_0 xs_e3_5_0 (ADD1 7 1)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e3_5_0 (LT 0 9)
								(xs_tyS (NAT 4) (LT 4 5) xs_r3_4_0 xs_e3_4_0 xs_e3_5_0 (ADD1 8 0)))) orl))))
		(theorem F xs_o3_6_1 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aRet)) (ISS (fe_S0)) xs_s3_6_2 (BS 14) (NAT 13)
							(mpbir (ordLtCongR xs_nb) (LT 13 14)) xs_at13 xs_d3_6_1
							(xs_ltFs xs_e3_6_1 (LT 10 64))) orl))))
		(theorem F xs_q3_6_2_0 ()
			#"xs_jP xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n7)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e3_6_2 (LT 10 11)
								(xs_tyP (NAT 3) (LT 3 4) xs_k3 xs_e3_6_2 (Teqtr (ADD 11 3) (Teqcom (ADD 10 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig3) xs_sn_fe_S0_3))))))))
		(theorem F xs_q3_6_2_1 ()
			#"xs_jP xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n9)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n7)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e3_6_2 (LT 9 11)
								(xs_tyP (NAT 2) (LT 2 4) xs_k3 xs_e3_6_2 (Teqtr (ADD 11 2) (Teqcom (ADD 9 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig3) xs_sn_fe_S0_2))))))))
		(theorem F xs_q3_6_2_2 ()
			#"xs_jP xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n7)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e3_6_2 (LT 8 11)
								(xs_tyP (NAT 1) (LT 1 4) xs_k3 xs_e3_6_2 (Teqtr (ADD 11 1) (Teqcom (ADD 8 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig3) xs_sn_fe_S0_1))))))))
		(theorem F xs_q3_6_2_3 ()
			#"xs_jP xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n7))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n7)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e3_6_2 (LT 7 11)
								(xs_tyP (NAT 0) (LT 0 4) xs_k3 xs_e3_6_2 (Teqtr (ADD 11 0) (Teqcom (ADD 7 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig3) xs_sn_fe_S0_0))))))))
		(theorem F xs_o3_6_2 () #"bk_endOk xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz))))))
							(ISS (fe_S0)) xs_d3_6_2
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e3_6_2 (LT 0 11)
								(xs_tyT (NAT 1) (LT 1 2) xs_r3_6_1 xs_e3_6_1 xs_e3_6_2 (ADD1 10 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n10) (ir_n9) (ir_n8) (ir_n7))))
							(xs_nfs xs_e3_6_2 xs_slen_fe_S0 (ADD 11 4) (NAT 15) (LT 15 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb1 (Tb1 (mz))) (Tb0 (Tb1 (Tb1 (mz)))) (Tb0 (Tb1 (mz))) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz))))) (fe_S0) (cv t)) xs_q3_6_2_0 xs_q3_6_2_1 xs_q3_6_2_2 xs_q3_6_2_3))))))))
		(theorem F xs_o3_7_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_cRet)) (ISS (fe_S0)) xs_s3_8_0 (BS 3) (NAT 3)
							(mpbir (ordLtCongR xs_nb) (LT 3 14)) xs_at3 xs_d3_7_0
							(xs_ltFs xs_e3_7_0 (LT 10 64))) orl))))
		(theorem F xs_q3_8_0_0 ()
			#"xs_jP xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n5 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n5) (ir_n8) (ir_n7)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e3_8_0 (LT 10 11)
								(xs_tyP (NAT 3) (LT 3 4) xs_k3 xs_e3_8_0 (Teqtr (ADD 11 3) (Teqcom (ADD 10 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig3) xs_sn_fe_S0_3))))))))
		(theorem F xs_q3_8_0_1 ()
			#"xs_jP xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n5 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n5)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n10) (ir_n5) (ir_n8) (ir_n7)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e3_8_0 (LT 5 11)
								(xs_tyS (NAT 1) (LT 1 8) xs_r3_1_0 xs_e3_1_0 xs_e3_8_0 (ADD1 5 5))))))))
		(theorem F xs_q3_8_0_2 ()
			#"xs_jP xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n5 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n5) (ir_n8) (ir_n7)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e3_8_0 (LT 8 11)
								(xs_tyP (NAT 1) (LT 1 4) xs_k3 xs_e3_8_0 (Teqtr (ADD 11 1) (Teqcom (ADD 8 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig3) xs_sn_fe_S0_1))))))))
		(theorem F xs_q3_8_0_3 ()
			#"xs_jP xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n5 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n7))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n5) (ir_n8) (ir_n7)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e3_8_0 (LT 7 11)
								(xs_tyP (NAT 0) (LT 0 4) xs_k3 xs_e3_8_0 (Teqtr (ADD 11 0) (Teqcom (ADD 7 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig3) xs_sn_fe_S0_0))))))))
		(theorem F xs_o3_8_0 () #"bk_endOk xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n5) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz))))))
							(ISS (fe_S0)) xs_d3_8_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e3_8_0 (LT 0 11)
								(xs_tyS (NAT 7) (LT 7 8) xs_r3_7_0 xs_e3_7_0 xs_e3_8_0 (ADD1 10 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n10) (ir_n5) (ir_n8) (ir_n7))))
							(xs_nfs xs_e3_8_0 xs_slen_fe_S0 (ADD 11 4) (NAT 15) (LT 15 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb1 (Tb1 (mz))) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (mz) (ir_pair (ir_n10) (ir_pair (ir_n5) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz))))) (fe_S0) (cv t)) xs_q3_8_0_0 xs_q3_8_0_1 xs_q3_8_0_2 xs_q3_8_0_3))))))))
		(theorem F xs_g3_0 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) mz"
			'(xs_grpMid xs_o3_0_0))
		(theorem F xs_g3_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb1 mz)"
			'(xs_grpMid xs_o3_1_0))
		(theorem F xs_g3_2 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz))"
			'(xs_grpMid (xs_o3_2_0 sBT)))
		(theorem F xs_g3_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o3_3_0))
		(theorem F xs_g3_4 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o3_4_0))
		(theorem F xs_g3_5 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o3_5_0))
		(theorem F xs_glen3_6 () #"bk_glen xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr3_6_0 (NAT 3) (LT 1 3) (NAT 2) (SUC 2) xs_iend3_6_2
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_isOp (bk_node xs_L (Tb1 (Tb1 (mz))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))) (bk_isEff (bk_node xs_L (Tb1 (Tb1 (mz))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (ax_mp xs_iop3_6_1 orr) orl)) (La1i (ax_mp (ax_mp (SUC 2) orl) orl))))))))
		(theorem F xs_g3_6 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s3_6_1 xs_s3_7_0 (NAT 3) xs_d3_6_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e3_6_0 (LT 0 10)
								(xs_tyS (NAT 5) (LT 5 6) xs_r3_5_0 xs_e3_5_0 xs_e3_6_0 (ADD1 9 0)))
							(xs_nfs1 xs_e3_6_0 (NAT 10) (LT 10 64)) xs_glen3_6
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_endOk xs_L (Tb1 (Tb1 (mz))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t))) (wa (paLT (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (mz))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 1)) (LT 2 3)) xs_o3_6_1) orr))
								(La1i (ax_mp (iani (SUC 2) xs_o3_6_2) orl))))))))
		(theorem F xs_g3_7 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o3_7_0))
		(theorem F xs_gl3_0 () #"bk_gl xs_L (Tb1 (Tb1 mz)) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d3_0_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s3_1_0))
									mEqId) orl))))))
		(theorem F xs_gl3_1 () #"bk_gl xs_L (Tb1 (Tb1 mz)) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d3_1_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s3_2_0))
									mEqId) orl))))))
		(theorem F xs_gl3_2 () #"bk_gl xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d3_2_0)) (xi_nBrO (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s3_3_0))
									mEqId) orl))))))
		(theorem F xs_gl3_3 () #"bk_gl xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d3_3_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s3_4_0))
									mEqId) orl))))))
		(theorem F xs_gl3_4 () #"bk_gl xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d3_4_0)) (xi_nBrO (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s3_5_0))
									mEqId) orl))))))
		(theorem F xs_gl3_5 () #"bk_gl xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d3_5_0)) (xi_nBrO (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s3_6_0))
									mEqId) orl))))))
		(theorem F xs_gl3_6 () #"bk_gl xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 (Tb1 mz))"
			'(xi_glUniq xs_glen3_6))
		(theorem F xs_gl3_7 () #"bk_gl xs_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d3_7_0)) (xi_nBrO (ISS (ir_fAddr (fe_cRet) (fe_S0))) (ISS (cz)) xs_s3_8_0))
									mEqId) orl))))))
		(theorem F xs_gl3_8 () #"bk_gl xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d3_8_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n10) (ir_pair (ir_n5) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz))))))))
									mEqId) orl))))))
		(theorem F xs_ch3 () #"bk_chain xs_L (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 8)
							(iani xs_iend3_8_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb1 (Tb1 (mz))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb1 (Tb1 (mz))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb1 (Tb1 (mz))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop3_0_0 orl) orl) (ax_mp (ax_mp xs_iop3_1_0 orl) orl)
									(ax_mp (ax_mp xs_iop3_2_0 orl) orl) (ax_mp (ax_mp xs_iop3_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop3_4_0 orl) orl) (ax_mp (ax_mp xs_iop3_5_0 orl) orl)
									(ax_mp xs_ibr3_6_0 orr) (ax_mp (ax_mp xs_iop3_7_0 orl) orl))))))))
		(theorem F xs_nsp3 () #"bk_n xs_L (Tb1 (Tb1 mz)) = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xi_nUniq xs_ch3))
		(theorem F xs_G3 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb0 (Tb0 (Tb1 mz)))) m -> bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 mz)) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (mz))) (cv m)) xs_g3_0 xs_g3_1 (xs_g3_2 sBT)
						xs_g3_3 xs_g3_4 xs_g3_5 xs_g3_6 xs_g3_7))))
		(theorem F xs_B3 ((BT class) (sBT #"ir_isSet BT")) #"bk_blockOk xs_L (xs_D BT) (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 3) (GS 3) xs_s3_0_0 xs_at3 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch3 xs_o3_8_0
							(xs_G3 sBT))))))
		# Block 4: `ws_xBody`
		(def F xs_n4_16_0 () class
			#"ir_jmp ir_n4 (ir_pair fe_i14 (ir_pair cz (ir_pair ir_n12 (ir_pair ir_n11 cz))))")
		(theorem F xs_s4_16_0 () #"ir_isSet xs_n4_16_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (ir_n4))
							(ISS (ir_pair (fe_i14) (ir_pair (cz) (ir_pair (ir_n12) (ir_pair (ir_n11) (cz)))))))))))
		(def F xs_n4_15_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n12 (ir_pair cz cz)) xs_n4_16_0")
		(theorem F xs_s4_15_0 () #"ir_isSet xs_n4_15_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n12) (ir_pair (cz) (cz)))) xs_s4_16_0))))))
		(def F xs_n4_14_0 () class #"ir_op (ir_fConst64 c1) cz xs_n4_15_0")
		(theorem F xs_s4_14_0 () #"ir_isSet xs_n4_14_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s4_15_0))))))
		(def F xs_n4_13_0 () class
			#"ir_eff (ir_eSet (ir_tCode fe_S0)) (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair cz cz))) xs_n4_14_0")
		(theorem F xs_s4_13_0 () #"ir_isSet xs_n4_13_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (cz) (cz)))))
								xs_s4_14_0))))))
		(def F xs_n4_12_0 () class #"ir_op (ir_fAddr ws_xTail fe_S0) cz xs_n4_13_0")
		(theorem F xs_s4_12_0 () #"ir_isSet xs_n4_12_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xTail) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s4_13_0))))))
		(def F xs_n4_11_0 () class #"ir_op (ir_fTable fe_hC2 (ir_tCode fe_S0)) cz xs_n4_12_0")
		(theorem F xs_s4_11_0 () #"ir_isSet xs_n4_11_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (cz)) xs_s4_12_0))))))
		(def F xs_n4_10_0 () class
			#"ir_eff (ir_eSet (ir_tCode fe_S0)) (ir_pair ir_n1 (ir_pair ir_n9 (ir_pair cz cz))) xs_n4_11_0")
		(theorem F xs_s4_10_0 () #"ir_isSet xs_n4_10_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n9) (ir_pair (cz) (cz)))))
								xs_s4_11_0))))))
		(def F xs_n4_9_0 () class #"ir_op (ir_fAddr ws_xArm fe_S0) cz xs_n4_10_0")
		(theorem F xs_s4_9_0 () #"ir_isSet xs_n4_9_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xArm) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s4_10_0))))))
		(def F xs_n4_8_0 () class #"ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz xs_n4_9_0")
		(theorem F xs_s4_8_0 () #"ir_isSet xs_n4_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (cz)) xs_s4_9_0))))))
		(def F xs_n4_7_0 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n7 (ir_pair ir_n5 cz))) xs_n4_8_0")
		(theorem F xs_s4_7_0 () #"ir_isSet xs_n4_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n7) (ir_pair (ir_n5) (cz)))))
								xs_s4_8_0))))))
		(def F xs_n4_6_0 () class #"ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz xs_n4_7_0")
		(theorem F xs_s4_6_0 () #"ir_isSet xs_n4_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s4_7_0))))))
		(def F xs_n4_5_0 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n6 (ir_pair cz cz))) xs_n4_6_0")
		(theorem F xs_s4_5_0 () #"ir_isSet xs_n4_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n6) (ir_pair (cz) (cz)))))
								xs_s4_6_0))))))
		(def F xs_n4_4_0 () class #"ir_op (ir_fConst64 mz) cz xs_n4_5_0")
		(theorem F xs_s4_4_0 () #"ir_isSet xs_n4_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (mz))) (ir_pairIsSet (ISS (cz)) xs_s4_5_0))))))
		(def F xs_n4_3_0 () class #"ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz xs_n4_4_0")
		(theorem F xs_s4_3_0 () #"ir_isSet xs_n4_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s4_4_0))))))
		(def F xs_n4_2_0 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n4 (ir_pair cz cz))) xs_n4_3_0")
		(theorem F xs_s4_2_0 () #"ir_isSet xs_n4_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n4) (ir_pair (cz) (cz)))))
								xs_s4_3_0))))))
		(def F xs_n4_1_0 () class #"ir_op (ir_fConst64 cz) cz xs_n4_2_0")
		(theorem F xs_s4_1_0 () #"ir_isSet xs_n4_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (cz))) (ir_pairIsSet (ISS (cz)) xs_s4_2_0))))))
		(def F xs_n4_0_0 () class #"ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz xs_n4_1_0")
		(theorem F xs_s4_0_0 () #"ir_isSet xs_n4_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s4_1_0))))))
		(theorem F xs_sig4 () #"bk_sig xs_L (Tb0 (Tb0 (Tb1 mz))) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 4) (GS 4) (BS 4) xs_at4))))
		(theorem F xs_k4 () #"bk_k xs_L (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig4 xs_sl_fe_S0))
		(theorem F xs_d4_0_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) mz mz = xs_n4_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 4) (GS 4) xs_s4_0_0 xs_at4) xs_s4_0_0))))
		(theorem F xs_iop4_0_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_0_0)
						(xi_isOpI (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s4_1_0)))))
		(theorem F xs_d4_1_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) mz = xs_n4_1_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s4_1_0 xs_d4_0_0))))
		(theorem F xs_iop4_1_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_1_0)
						(xi_isOpI (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s4_2_0)))))
		(theorem F xs_d4_2_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz = xs_n4_2_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s4_2_0 xs_d4_1_0))))
		(theorem F xs_ieff4_2_0 () #"bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d4_2_0)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n4) (ir_pair (cz) (cz))))) xs_s4_3_0)))))
		(theorem F xs_nop4_2_0 () #"~ bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d4_2_0))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n4) (ir_pair (cz) (cz))))) xs_s4_3_0)))))
		(theorem F xs_d4_3_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz = xs_n4_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 2) (SUC 2) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n4) (ir_pair (cz) (cz))))) xs_s4_3_0 xs_d4_2_0))))
		(theorem F xs_iop4_3_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_3_0)
						(xi_isOpI (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s4_4_0)))))
		(theorem F xs_d4_4_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n4_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s4_4_0 xs_d4_3_0))))
		(theorem F xs_iop4_4_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_4_0)
						(xi_isOpI (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s4_5_0)))))
		(theorem F xs_d4_5_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n4_5_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s4_5_0 xs_d4_4_0))))
		(theorem F xs_ieff4_5_0 () #"bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d4_5_0)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n6) (ir_pair (cz) (cz))))) xs_s4_6_0)))))
		(theorem F xs_nop4_5_0 () #"~ bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d4_5_0))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n6) (ir_pair (cz) (cz))))) xs_s4_6_0)))))
		(theorem F xs_d4_6_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n4_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 5) (SUC 5) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n6) (ir_pair (cz) (cz))))) xs_s4_6_0 xs_d4_5_0))))
		(theorem F xs_iop4_6_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_6_0)
						(xi_isOpI (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s4_7_0)))))
		(theorem F xs_d4_7_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n4_7_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 6) (SUC 6) (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s4_7_0 xs_d4_6_0))))
		(theorem F xs_ieff4_7_0 () #"bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d4_7_0)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n7) (ir_pair (ir_n5) (cz))))) xs_s4_8_0)))))
		(theorem F xs_nop4_7_0 () #"~ bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d4_7_0))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n7) (ir_pair (ir_n5) (cz))))) xs_s4_8_0)))))
		(theorem F xs_d4_8_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n4_8_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 7) (SUC 7) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n7) (ir_pair (ir_n5) (cz))))) xs_s4_8_0 xs_d4_7_0))))
		(theorem F xs_iop4_8_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_8_0)
						(xi_isOpI (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s4_9_0)))))
		(theorem F xs_d4_9_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n4_9_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 8) (SUC 8) (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz))
						xs_s4_9_0 xs_d4_8_0))))
		(theorem F xs_iop4_9_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_9_0)
						(xi_isOpI (ISS (ir_fAddr (ws_xArm) (fe_S0))) (ISS (cz)) xs_s4_10_0)))))
		(theorem F xs_d4_10_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n4_10_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 9) (SUC 9) (ISS (ir_fAddr (ws_xArm) (fe_S0))) (ISS (cz)) xs_s4_10_0
						xs_d4_9_0))))
		(theorem F xs_ieff4_10_0 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d4_10_0)
						(xi_isEffI (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n9) (ir_pair (cz) (cz))))) xs_s4_11_0)))))
		(theorem F xs_nop4_10_0 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d4_10_0))
						(xi_nOpE (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n9) (ir_pair (cz) (cz))))) xs_s4_11_0)))))
		(theorem F xs_d4_11_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n4_11_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 10) (SUC 10) (ISS (ir_eSet (ir_tCode (fe_S0))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n9) (ir_pair (cz) (cz))))) xs_s4_11_0 xs_d4_10_0))))
		(theorem F xs_iop4_11_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_11_0)
						(xi_isOpI (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s4_12_0)))))
		(theorem F xs_d4_12_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = xs_n4_12_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 11) (SUC 11) (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz))
						xs_s4_12_0 xs_d4_11_0))))
		(theorem F xs_iop4_12_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_12_0)
						(xi_isOpI (ISS (ir_fAddr (ws_xTail) (fe_S0))) (ISS (cz)) xs_s4_13_0)))))
		(theorem F xs_d4_13_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz = xs_n4_13_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 12) (SUC 12) (ISS (ir_fAddr (ws_xTail) (fe_S0))) (ISS (cz)) xs_s4_13_0
						xs_d4_12_0))))
		(theorem F xs_ieff4_13_0 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d4_13_0)
						(xi_isEffI (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (cz) (cz))))) xs_s4_14_0)))))
		(theorem F xs_nop4_13_0 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d4_13_0))
						(xi_nOpE (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (cz) (cz))))) xs_s4_14_0)))))
		(theorem F xs_d4_14_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz = xs_n4_14_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 13) (SUC 13) (ISS (ir_eSet (ir_tCode (fe_S0))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (cz) (cz))))) xs_s4_14_0 xs_d4_13_0))))
		(theorem F xs_iop4_14_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_14_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s4_15_0)))))
		(theorem F xs_d4_15_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz = xs_n4_15_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 14) (SUC 14) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s4_15_0 xs_d4_14_0))))
		(theorem F xs_iop4_15_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d4_15_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n12) (ir_pair (cz) (cz)))) xs_s4_16_0)))))
		(theorem F xs_d4_16_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz = xs_n4_16_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 15) (SUC 15) (ISS (ir_fAdd64))
						(ISS (ir_pair (ir_n12) (ir_pair (cz) (cz)))) xs_s4_16_0 xs_d4_15_0))))
		(theorem F xs_iend4_16_0 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d4_16_0)
						(xi_isJmpI (ISS (ir_n4))
							(ISS (ir_pair (fe_i14) (ir_pair (cz) (ir_pair (ir_n12) (ir_pair (ir_n11) (cz)))))))))))
		(theorem F xs_e4_0_0 () #"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k4))))
		(theorem F xs_r4_0_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) mz mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s4_1_0 xs_d4_0_0))))
		(theorem F xs_e4_1_0 () #"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop4_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_0_0) (SUC 4)))))))
		(theorem F xs_r4_1_0 () #"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (cz)) (ISS (cz)) xs_s4_2_0 xs_d4_1_0))))
		(theorem F xs_e4_2_0 () #"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop4_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_1_0) (SUC 5)))))))
		(theorem F xs_e4_3_0 () #"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_nop4_2_0 (ax_mp (NAT 2) bkS_enKeepS)) xs_e4_2_0)))))
		(theorem F xs_r4_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s4_4_0 xs_d4_3_0))))
		(theorem F xs_e4_4_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop4_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_3_0) (SUC 6)))))))
		(theorem F xs_r4_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (mz)) (ISS (cz)) xs_s4_5_0 xs_d4_4_0))))
		(theorem F xs_e4_5_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop4_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_4_0) (SUC 7)))))))
		(theorem F xs_e4_6_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_nop4_5_0 (ax_mp (NAT 5) bkS_enKeepS)) xs_e4_5_0)))))
		(theorem F xs_r4_6_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s4_7_0 xs_d4_6_0))))
		(theorem F xs_e4_7_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_iop4_6_0 (ax_mp (NAT 6) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_6_0) (SUC 8)))))))
		(theorem F xs_e4_8_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_nop4_7_0 (ax_mp (NAT 7) bkS_enKeepS)) xs_e4_7_0)))))
		(theorem F xs_r4_8_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tTable ir_w64 (ir_tCode fe_S0))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) (ISS (cz)) xs_s4_9_0 xs_d4_8_0))))
		(theorem F xs_e4_9_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 8)))
						(Teqtr (ax_mp xs_iop4_8_0 (ax_mp (NAT 8) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_8_0) (SUC 9)))))))
		(theorem F xs_r4_9_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xArm)) (ISS (fe_S0)) (ISS (cz)) xs_s4_10_0 xs_d4_9_0))))
		(theorem F xs_e4_10_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 9)))
						(Teqtr (ax_mp xs_iop4_9_0 (ax_mp (NAT 9) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_9_0) (SUC 10)))))))
		(theorem F xs_e4_11_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 10)))
						(Teqtr (ax_mp xs_nop4_10_0 (ax_mp (NAT 10) bkS_enKeepS)) xs_e4_10_0)))))
		(theorem F xs_r4_11_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz) (ir_tTable ir_w64 (ir_tCode fe_S0))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hC2)) (ISS (ir_tCode (fe_S0))) (ISS (cz)) xs_s4_12_0 xs_d4_11_0))))
		(theorem F xs_e4_12_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 11)))
						(Teqtr (ax_mp xs_iop4_11_0 (ax_mp (NAT 11) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_11_0) (SUC 11)))))))
		(theorem F xs_r4_12_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xTail)) (ISS (fe_S0)) (ISS (cz)) xs_s4_13_0 xs_d4_12_0))))
		(theorem F xs_e4_13_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 12)))
						(Teqtr (ax_mp xs_iop4_12_0 (ax_mp (NAT 12) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_12_0) (SUC 12)))))))
		(theorem F xs_e4_14_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 13)))
						(Teqtr (ax_mp xs_nop4_13_0 (ax_mp (NAT 13) bkS_enKeepS)) xs_e4_13_0)))))
		(theorem F xs_r4_14_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s4_15_0 xs_d4_14_0))))
		(theorem F xs_e4_15_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 14)))
						(Teqtr (ax_mp xs_iop4_14_0 (ax_mp (NAT 14) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_14_0) (SUC 13)))))))
		(theorem F xs_r4_15_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n12) (ir_pair (cz) (cz)))) xs_s4_16_0 xs_d4_15_0))))
		(theorem F xs_e4_16_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 15)))
						(Teqtr (ax_mp xs_iop4_15_0 (ax_mp (NAT 15) bkS_enOpS))
							(Teqtr (Tsuceq xs_e4_15_0) (SUC 14)))))))
		(theorem F xs_o4_0_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) xs_s4_1_0 (NAT 1)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 1 9)) (xs_th1 sBT) (xs_te1 sBT) xs_d4_0_0
							(xs_ltFs xs_e4_0_0 (LT 4 64))) orl))))
		(theorem F xs_o4_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (cz)) xs_s4_2_0 xs_d4_1_0 (xs_ltFs xs_e4_1_0 (LT 5 64))
							(CLT (cz) 18446744073709551616)) orl))))
		(theorem F xs_o4_2_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n4)) (ISS (cz)) xs_s4_3_0
							xs_d4_2_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e4_2_0 (LT 1 6)
								(xs_tyS (NAT 0) (LT 0 2) xs_r4_0_0 xs_e4_0_0 xs_e4_2_0 (ADD1 4 1)))
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e4_2_0 (LT 4 6)
								(xs_tyP (NAT 2) (LT 2 4) xs_k4 xs_e4_2_0 (Teqtr (ADD 6 2) (Teqcom (ADD 4 4))) (mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e4_2_0 (LT 0 6)
								(xs_tyS (NAT 1) (LT 1 2) xs_r4_1_0 xs_e4_1_0 xs_e4_2_0 (ADD1 5 0)))) orr))))
		(theorem F xs_o4_3_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) xs_s4_4_0 (NAT 2)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 2 9)) (xs_th2 sBT) (xs_te2 sBT) xs_d4_3_0
							(xs_ltFs xs_e4_3_0 (LT 6 64))) orl))))
		(theorem F xs_o4_4_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (mz)) xs_s4_5_0 xs_d4_4_0 (xs_ltFs xs_e4_4_0 (LT 7 64))
							(CLT (mz) 18446744073709551616)) orl))))
		(theorem F xs_o4_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n6)) (ISS (cz)) xs_s4_6_0
							xs_d4_5_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e4_5_0 (LT 1 8)
								(xs_tyS (NAT 3) (LT 3 5) xs_r4_3_0 xs_e4_3_0 xs_e4_5_0 (ADD1 6 1)))
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e4_5_0 (LT 6 8)
								(xs_tyP (NAT 2) (LT 2 4) xs_k4 xs_e4_5_0 (Teqtr (ADD 8 2) (Teqcom (ADD 6 4))) (mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e4_5_0 (LT 0 8)
								(xs_tyS (NAT 4) (LT 4 5) xs_r4_4_0 xs_e4_4_0 xs_e4_5_0 (ADD1 7 0)))) orr))))
		(theorem F xs_o4_6_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) xs_s4_7_0 (NAT 3)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 3 9)) (xs_th3 sBT) (xs_te3 sBT) xs_d4_6_0
							(xs_ltFs xs_e4_6_0 (LT 8 64))) orl))))
		(theorem F xs_o4_7_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n7)) (ISS (ir_n5)) xs_s4_8_0
							xs_d4_7_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e4_7_0 (LT 0 9)
								(xs_tyS (NAT 6) (LT 6 7) xs_r4_6_0 xs_e4_6_0 xs_e4_7_0 (ADD1 8 0)))
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e4_7_0 (LT 7 9)
								(xs_tyP (NAT 2) (LT 2 4) xs_k4 xs_e4_7_0 (Teqtr (ADD 9 2) (Teqcom (ADD 7 4))) (mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_2)))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e4_7_0 (LT 5 9)
								(xs_tyP (NAT 0) (LT 0 4) xs_k4 xs_e4_7_0 (Teqtr (ADD 9 0) (Teqcom (ADD 5 4))) (mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_0))))
						orr))))
		(theorem F xs_o4_8_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) xs_s4_9_0 (NAT 6)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 6 9)) (xs_th6 sBT) (xs_te6 sBT) xs_d4_8_0
							(xs_ltFs xs_e4_8_0 (LT 9 64))) orl))))
		(theorem F xs_o4_9_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xArm)) (ISS (fe_S0)) xs_s4_10_0 (BS 7) (NAT 7)
							(mpbir (ordLtCongR xs_nb) (LT 7 14)) xs_at7 xs_d4_9_0
							(xs_ltFs xs_e4_9_0 (LT 10 64))) orl))))
		(theorem F xs_o4_10_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tCode (fe_S0))) (ISS (ir_n1)) (ISS (ir_n9)) (ISS (cz)) xs_s4_11_0
							xs_d4_10_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e4_10_0 (LT 1 11)
								(xs_tyS (NAT 8) (LT 8 10) xs_r4_8_0 xs_e4_8_0 xs_e4_10_0 (ADD1 9 1)))
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e4_10_0 (LT 9 11)
								(xs_tyP (NAT 2) (LT 2 4) xs_k4 xs_e4_10_0 (Teqtr (ADD 11 2) (Teqcom (ADD 9 4))) (mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e4_10_0 (LT 0 11)
								(xs_tyS (NAT 9) (LT 9 10) xs_r4_9_0 xs_e4_9_0 xs_e4_10_0 (ADD1 10 0)))) orr))))
		(theorem F xs_o4_11_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hC2)) (ISS (ir_tCode (fe_S0))) xs_s4_12_0 (NAT 7)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 7 9)) (xs_th7 sBT) (xs_te7 sBT) xs_d4_11_0
							(xs_ltFs xs_e4_11_0 (LT 11 64))) orl))))
		(theorem F xs_o4_12_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xTail)) (ISS (fe_S0)) xs_s4_13_0 (BS 5) (NAT 5)
							(mpbir (ordLtCongR xs_nb) (LT 5 14)) xs_at5 xs_d4_12_0
							(xs_ltFs xs_e4_12_0 (LT 12 64))) orl))))
		(theorem F xs_o4_13_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tCode (fe_S0))) (ISS (ir_n1)) (ISS (ir_n11)) (ISS (cz)) xs_s4_14_0
							xs_d4_13_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e4_13_0 (LT 1 13)
								(xs_tyS (NAT 11) (LT 11 13) xs_r4_11_0 xs_e4_11_0 xs_e4_13_0 (ADD1 11 1)))
							(xs_argI (NAT 11) (Teqcom xs_num11) xs_e4_13_0 (LT 11 13)
								(xs_tyP (NAT 2) (LT 2 4) xs_k4 xs_e4_13_0 (Teqtr (ADD 13 2) (Teqcom (ADD 11 4))) (mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e4_13_0 (LT 0 13)
								(xs_tyS (NAT 12) (LT 12 13) xs_r4_12_0 xs_e4_12_0 xs_e4_13_0 (ADD1 12 0))))
						orr))))
		(theorem F xs_o4_14_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s4_15_0 xs_d4_14_0 (xs_ltFs xs_e4_14_0 (LT 13 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o4_15_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n12)) (ISS (cz)) xs_s4_16_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d4_15_0 (xs_ltFs xs_e4_15_0 (LT 14 64))
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e4_15_0 (LT 12 14)
								(xs_tyP (NAT 2) (LT 2 4) xs_k4 xs_e4_15_0 (Teqtr (ADD 14 2) (Teqcom (ADD 12 4))) (mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e4_15_0 (LT 0 14)
								(xs_tyS (NAT 14) (LT 14 15) xs_r4_14_0 xs_e4_14_0 xs_e4_15_0 (ADD1 13 0))))
						orl))))
		(theorem F xs_q4_16_0_0 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair fe_i14 (ir_pair cz (ir_pair ir_n12 (ir_pair ir_n11 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (fe_i14))
							(ISS (ir_tWord (ir_w64))) (NTH ((fe_i14) (cz) (ir_n12) (ir_n11)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 14) (Teqcom xs_num14) xs_e4_16_0 (LT 14 15)
								(xs_tyP (NAT 3) (LT 3 4) xs_k4 xs_e4_16_0 (Teqtr (ADD 15 3) (Teqcom (ADD 14 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_3))))))))
		(theorem F xs_q4_16_0_1 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair fe_i14 (ir_pair cz (ir_pair ir_n12 (ir_pair ir_n11 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (cz)) (ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i14) (cz) (ir_n12) (ir_n11)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e4_16_0 (LT 0 15)
								(xs_tyS (NAT 15) (LT 15 16) xs_r4_15_0 xs_e4_15_0 xs_e4_16_0 (ADD1 14 0))))))))
		(theorem F xs_q4_16_0_2 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair fe_i14 (ir_pair cz (ir_pair ir_n12 (ir_pair ir_n11 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n12))
							(ISS (ir_tWord (ir_w64))) (NTH ((fe_i14) (cz) (ir_n12) (ir_n11)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e4_16_0 (LT 12 15)
								(xs_tyP (NAT 1) (LT 1 4) xs_k4 xs_e4_16_0 (Teqtr (ADD 15 1) (Teqcom (ADD 12 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_1))))))))
		(theorem F xs_q4_16_0_3 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair fe_i14 (ir_pair cz (ir_pair ir_n12 (ir_pair ir_n11 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n11))
							(ISS (ir_tWord (ir_w64))) (NTH ((fe_i14) (cz) (ir_n12) (ir_n11)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 11) (Teqcom xs_num11) xs_e4_16_0 (LT 11 15)
								(xs_tyP (NAT 0) (LT 0 4) xs_k4 xs_e4_16_0 (Teqtr (ADD 15 0) (Teqcom (ADD 11 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig4) xs_sn_fe_S0_0))))))))
		(theorem F xs_o4_16_0 () #"bk_endOk xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (ir_n4))
							(ISS (ir_pair (fe_i14) (ir_pair (cz) (ir_pair (ir_n12) (ir_pair (ir_n11) (cz))))))
							(ISS (fe_S0)) xs_d4_16_0
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e4_16_0 (LT 4 15)
								(xs_tyS (NAT 9) (LT 9 16) xs_r4_9_0 xs_e4_9_0 xs_e4_16_0 (ADD1 10 4)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((fe_i14) (cz) (ir_n12) (ir_n11))))
							(xs_nfs xs_e4_16_0 xs_slen_fe_S0 (ADD 15 4) (NAT 19) (LT 19 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb0 (Tb0 (Tb1 (mz)))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (mz)))))) (mz) (ir_pair (fe_i14) (ir_pair (cz) (ir_pair (ir_n12) (ir_pair (ir_n11) (cz))))) (fe_S0) (cv t)) xs_q4_16_0_0 xs_q4_16_0_1 xs_q4_16_0_2 xs_q4_16_0_3))))))))
		(theorem F xs_g4_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) mz"
			'(xs_grpMid (xs_o4_0_0 sBT)))
		(theorem F xs_g4_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz)"
			'(xs_grpMid xs_o4_1_0))
		(theorem F xs_g4_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz))"
			'(xs_grpMid xs_o4_2_0))
		(theorem F xs_g4_3 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz))"
			'(xs_grpMid (xs_o4_3_0 sBT)))
		(theorem F xs_g4_4 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o4_4_0))
		(theorem F xs_g4_5 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o4_5_0))
		(theorem F xs_g4_6 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz)))"
			'(xs_grpMid (xs_o4_6_0 sBT)))
		(theorem F xs_g4_7 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o4_7_0))
		(theorem F xs_g4_8 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid (xs_o4_8_0 sBT)))
		(theorem F xs_g4_9 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o4_9_0))
		(theorem F xs_g4_10 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o4_10_0))
		(theorem F xs_g4_11 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid (xs_o4_11_0 sBT)))
		(theorem F xs_g4_12 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o4_12_0))
		(theorem F xs_g4_13 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o4_13_0))
		(theorem F xs_g4_14 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o4_14_0))
		(theorem F xs_g4_15 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o4_15_0))
		(theorem F xs_gl4_0 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_0_0)) (xi_nBrO (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s4_1_0))
									mEqId) orl))))))
		(theorem F xs_gl4_1 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_1_0)) (xi_nBrO (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s4_2_0))
									mEqId) orl))))))
		(theorem F xs_gl4_2 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_2_0)) (xi_nBrE (ISS (ir_eSet (ir_tWord (ir_w64)))) (ISS (ir_pair (ir_n1) (ir_pair (ir_n4) (ir_pair (cz) (cz))))) xs_s4_3_0))
									mEqId) orl))))))
		(theorem F xs_gl4_3 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_3_0)) (xi_nBrO (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s4_4_0))
									mEqId) orl))))))
		(theorem F xs_gl4_4 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_4_0)) (xi_nBrO (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s4_5_0))
									mEqId) orl))))))
		(theorem F xs_gl4_5 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_5_0)) (xi_nBrE (ISS (ir_eSet (ir_tWord (ir_w64)))) (ISS (ir_pair (ir_n1) (ir_pair (ir_n6) (ir_pair (cz) (cz))))) xs_s4_6_0))
									mEqId) orl))))))
		(theorem F xs_gl4_6 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_6_0)) (xi_nBrO (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s4_7_0))
									mEqId) orl))))))
		(theorem F xs_gl4_7 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_7_0)) (xi_nBrE (ISS (ir_eSet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n7) (ir_pair (ir_n5) (cz))))) xs_s4_8_0))
									mEqId) orl))))))
		(theorem F xs_gl4_8 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_8_0)) (xi_nBrO (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s4_9_0))
									mEqId) orl))))))
		(theorem F xs_gl4_9 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_9_0)) (xi_nBrO (ISS (ir_fAddr (ws_xArm) (fe_S0))) (ISS (cz)) xs_s4_10_0))
									mEqId) orl))))))
		(theorem F xs_gl4_10 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_10_0)) (xi_nBrE (ISS (ir_eSet (ir_tCode (fe_S0)))) (ISS (ir_pair (ir_n1) (ir_pair (ir_n9) (ir_pair (cz) (cz))))) xs_s4_11_0))
									mEqId) orl))))))
		(theorem F xs_gl4_11 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_11_0)) (xi_nBrO (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s4_12_0))
									mEqId) orl))))))
		(theorem F xs_gl4_12 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_12_0)) (xi_nBrO (ISS (ir_fAddr (ws_xTail) (fe_S0))) (ISS (cz)) xs_s4_13_0))
									mEqId) orl))))))
		(theorem F xs_gl4_13 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_13_0)) (xi_nBrE (ISS (ir_eSet (ir_tCode (fe_S0)))) (ISS (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (cz) (cz))))) xs_s4_14_0))
									mEqId) orl))))))
		(theorem F xs_gl4_14 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_14_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s4_15_0))
									mEqId) orl))))))
		(theorem F xs_gl4_15 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_15_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n12) (ir_pair (cz) (cz)))) xs_s4_16_0))
									mEqId) orl))))))
		(theorem F xs_gl4_16 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d4_16_0)) (xi_nBrJ (ISS (ir_n4)) (ISS (ir_pair (fe_i14) (ir_pair (cz) (ir_pair (ir_n12) (ir_pair (ir_n11) (cz))))))))
									mEqId) orl))))))
		(theorem F xs_ch4 () #"bk_chain xs_L (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 16)
							(iani xs_iend4_16_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (mz)))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 (mz)))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb0 (Tb0 (Tb1 (mz)))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop4_0_0 orl) orl) (ax_mp (ax_mp xs_iop4_1_0 orl) orl)
									(ax_mp (ax_mp xs_ieff4_2_0 orr) orl) (ax_mp (ax_mp xs_iop4_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop4_4_0 orl) orl) (ax_mp (ax_mp xs_ieff4_5_0 orr) orl)
									(ax_mp (ax_mp xs_iop4_6_0 orl) orl) (ax_mp (ax_mp xs_ieff4_7_0 orr) orl)
									(ax_mp (ax_mp xs_iop4_8_0 orl) orl) (ax_mp (ax_mp xs_iop4_9_0 orl) orl)
									(ax_mp (ax_mp xs_ieff4_10_0 orr) orl) (ax_mp (ax_mp xs_iop4_11_0 orl) orl)
									(ax_mp (ax_mp xs_iop4_12_0 orl) orl) (ax_mp (ax_mp xs_ieff4_13_0 orr) orl)
									(ax_mp (ax_mp xs_iop4_14_0 orl) orl) (ax_mp (ax_mp xs_iop4_15_0 orl) orl))))))))
		(theorem F xs_nsp4 () #"bk_n xs_L (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(xi_nUniq xs_ch4))
		(theorem F xs_G4 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) m -> bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (mz)))) (cv m)) (xs_g4_0 sBT) xs_g4_1
						xs_g4_2 (xs_g4_3 sBT) xs_g4_4 xs_g4_5 (xs_g4_6 sBT) xs_g4_7 (xs_g4_8 sBT) xs_g4_9
						xs_g4_10 (xs_g4_11 sBT) xs_g4_12 xs_g4_13 xs_g4_14 xs_g4_15))))
		(theorem F xs_B4 ((BT class) (sBT #"ir_isSet BT")) #"bk_blockOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 4) (GS 4) xs_s4_0_0 xs_at4 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch4 xs_o4_16_0
							(xs_G4 sBT))))))
		# Block 5: `ws_xTail`
		(def F xs_n5_6_0 () class
			#"ir_jmp cz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz))))")
		(theorem F xs_s5_6_0 () #"ir_isSet xs_n5_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))))))))))
		(def F xs_n5_5_0 () class #"ir_op (ir_fAddr ws_xCall fe_S0) cz xs_n5_6_0")
		(theorem F xs_s5_5_0 () #"ir_isSet xs_n5_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xCall) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s5_6_0))))))
		(def F xs_n5_4_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n3 (ir_pair cz cz)) xs_n5_5_0")
		(theorem F xs_s5_4_0 () #"ir_isSet xs_n5_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s5_5_0))))))
		(def F xs_n5_3_0 () class #"ir_op (ir_fConst64 c1) cz xs_n5_4_0")
		(theorem F xs_s5_3_0 () #"ir_isSet xs_n5_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s5_4_0))))))
		(def F xs_n5_2_0 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair cz cz))) xs_n5_3_0")
		(theorem F xs_s5_2_0 () #"ir_isSet xs_n5_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz)))))
								xs_s5_3_0))))))
		(def F xs_n5_1_0 () class #"ir_op (ir_fConst64 mz) cz xs_n5_2_0")
		(theorem F xs_s5_1_0 () #"ir_isSet xs_n5_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (mz))) (ir_pairIsSet (ISS (cz)) xs_s5_2_0))))))
		(def F xs_n5_0_0 () class #"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz xs_n5_1_0")
		(theorem F xs_s5_0_0 () #"ir_isSet xs_n5_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s5_1_0))))))
		(theorem F xs_sig5 () #"bk_sig xs_L (Tb1 (Tb0 (Tb1 mz))) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 5) (GS 5) (BS 5) xs_at5))))
		(theorem F xs_k5 () #"bk_k xs_L (Tb1 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig5 xs_sl_fe_S0))
		(theorem F xs_d5_0_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) mz mz = xs_n5_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 5) (GS 5) xs_s5_0_0 xs_at5) xs_s5_0_0))))
		(theorem F xs_iop5_0_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d5_0_0)
						(xi_isOpI (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s5_1_0)))))
		(theorem F xs_d5_1_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz) mz = xs_n5_1_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s5_1_0 xs_d5_0_0))))
		(theorem F xs_iop5_1_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d5_1_0)
						(xi_isOpI (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s5_2_0)))))
		(theorem F xs_d5_2_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz = xs_n5_2_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s5_2_0 xs_d5_1_0))))
		(theorem F xs_ieff5_2_0 () #"bk_isEff (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d5_2_0)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz))))) xs_s5_3_0)))))
		(theorem F xs_nop5_2_0 () #"~ bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d5_2_0))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz))))) xs_s5_3_0)))))
		(theorem F xs_d5_3_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz = xs_n5_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 2) (SUC 2) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz))))) xs_s5_3_0 xs_d5_2_0))))
		(theorem F xs_iop5_3_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d5_3_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s5_4_0)))))
		(theorem F xs_d5_4_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n5_4_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s5_4_0 xs_d5_3_0))))
		(theorem F xs_iop5_4_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d5_4_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s5_5_0)))))
		(theorem F xs_d5_5_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n5_5_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz))))
						xs_s5_5_0 xs_d5_4_0))))
		(theorem F xs_iop5_5_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d5_5_0)
						(xi_isOpI (ISS (ir_fAddr (ws_xCall) (fe_S0))) (ISS (cz)) xs_s5_6_0)))))
		(theorem F xs_d5_6_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n5_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fAddr (ws_xCall) (fe_S0))) (ISS (cz)) xs_s5_6_0
						xs_d5_5_0))))
		(theorem F xs_iend5_6_0 () #"bk_isEnd (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d5_6_0)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))))))))))
		(theorem F xs_e5_0_0 () #"bk_en xs_L (Tb1 (Tb0 (Tb1 mz))) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k5))))
		(theorem F xs_r5_0_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) mz mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s5_1_0 xs_d5_0_0))))
		(theorem F xs_e5_1_0 () #"bk_en xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop5_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e5_0_0) (SUC 4)))))))
		(theorem F xs_r5_1_0 () #"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (mz)) (ISS (cz)) xs_s5_2_0 xs_d5_1_0))))
		(theorem F xs_e5_2_0 () #"bk_en xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop5_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e5_1_0) (SUC 5)))))))
		(theorem F xs_e5_3_0 () #"bk_en xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_nop5_2_0 (ax_mp (NAT 2) bkS_enKeepS)) xs_e5_2_0)))))
		(theorem F xs_r5_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s5_4_0 xs_d5_3_0))))
		(theorem F xs_e5_4_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop5_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e5_3_0) (SUC 6)))))))
		(theorem F xs_r5_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s5_5_0 xs_d5_4_0))))
		(theorem F xs_e5_5_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop5_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e5_4_0) (SUC 7)))))))
		(theorem F xs_r5_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xCall)) (ISS (fe_S0)) (ISS (cz)) xs_s5_6_0 xs_d5_5_0))))
		(theorem F xs_e5_6_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop5_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e5_5_0) (SUC 8)))))))
		(theorem F xs_o5_0_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) xs_s5_1_0 (NAT 0)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 0 9)) (xs_th0 sBT) (xs_te0 sBT) xs_d5_0_0
							(xs_ltFs xs_e5_0_0 (LT 4 64))) orl))))
		(theorem F xs_o5_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (mz)) xs_s5_2_0 xs_d5_1_0 (xs_ltFs xs_e5_1_0 (LT 5 64))
							(CLT (mz) 18446744073709551616)) orl))))
		(theorem F xs_o5_2_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n2)) (ISS (cz)) xs_s5_3_0
							xs_d5_2_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e5_2_0 (LT 1 6)
								(xs_tyS (NAT 0) (LT 0 2) xs_r5_0_0 xs_e5_0_0 xs_e5_2_0 (ADD1 4 1)))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e5_2_0 (LT 2 6)
								(xs_tyP (NAT 0) (LT 0 4) xs_k5 xs_e5_2_0 (Teqtr (ADD 6 0) (Teqcom (ADD 2 4))) (mpbir (xi_k_bk_nth_0 xs_sig5) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e5_2_0 (LT 0 6)
								(xs_tyS (NAT 1) (LT 1 2) xs_r5_1_0 xs_e5_1_0 xs_e5_2_0 (ADD1 5 0)))) orr))))
		(theorem F xs_o5_3_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s5_4_0 xs_d5_3_0 (xs_ltFs xs_e5_3_0 (LT 6 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o5_4_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n3)) (ISS (cz)) xs_s5_5_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d5_4_0 (xs_ltFs xs_e5_4_0 (LT 7 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e5_4_0 (LT 3 7)
								(xs_tyP (NAT 0) (LT 0 4) xs_k5 xs_e5_4_0 (Teqtr (ADD 7 0) (Teqcom (ADD 3 4))) (mpbir (xi_k_bk_nth_0 xs_sig5) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e5_4_0 (LT 0 7)
								(xs_tyS (NAT 3) (LT 3 4) xs_r5_3_0 xs_e5_3_0 xs_e5_4_0 (ADD1 6 0)))) orl))))
		(theorem F xs_o5_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xCall)) (ISS (fe_S0)) xs_s5_6_0 (BS 6) (NAT 6)
							(mpbir (ordLtCongR xs_nb) (LT 6 14)) xs_at6 xs_d5_5_0
							(xs_ltFs xs_e5_5_0 (LT 8 64))) orl))))
		(theorem F xs_q5_6_0_0 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n1)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e5_6_0 (LT 8 9)
								(xs_tyP (NAT 3) (LT 3 4) xs_k5 xs_e5_6_0 (Teqtr (ADD 9 3) (Teqcom (ADD 8 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig5) xs_sn_fe_S0_3))))))))
		(theorem F xs_q5_6_0_1 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n7)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n1)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e5_6_0 (LT 7 9)
								(xs_tyP (NAT 2) (LT 2 4) xs_k5 xs_e5_6_0 (Teqtr (ADD 9 2) (Teqcom (ADD 7 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig5) xs_sn_fe_S0_2))))))))
		(theorem F xs_q5_6_0_2 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n6))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n1)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e5_6_0 (LT 6 9)
								(xs_tyP (NAT 1) (LT 1 4) xs_k5 xs_e5_6_0 (Teqtr (ADD 9 1) (Teqcom (ADD 6 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig5) xs_sn_fe_S0_1))))))))
		(theorem F xs_q5_6_0_3 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n1))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n1)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e5_6_0 (LT 1 9)
								(xs_tyS (NAT 4) (LT 4 6) xs_r5_4_0 xs_e5_4_0 xs_e5_6_0 (ADD1 7 1))))))))
		(theorem F xs_o5_6_0 () #"bk_endOk xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz))))))
							(ISS (fe_S0)) xs_d5_6_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e5_6_0 (LT 0 9)
								(xs_tyS (NAT 5) (LT 5 6) xs_r5_5_0 xs_e5_5_0 xs_e5_6_0 (ADD1 8 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n8) (ir_n7) (ir_n6) (ir_n1))))
							(xs_nfs xs_e5_6_0 xs_slen_fe_S0 (ADD 9 4) (NAT 13) (LT 13 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb1 (Tb0 (Tb1 (mz)))) (Tb0 (Tb1 (Tb1 (mz)))) (mz) (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz))))) (fe_S0) (cv t)) xs_q5_6_0_0 xs_q5_6_0_1 xs_q5_6_0_2 xs_q5_6_0_3))))))))
		(theorem F xs_g5_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) mz"
			'(xs_grpMid (xs_o5_0_0 sBT)))
		(theorem F xs_g5_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz)"
			'(xs_grpMid xs_o5_1_0))
		(theorem F xs_g5_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz))"
			'(xs_grpMid xs_o5_2_0))
		(theorem F xs_g5_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o5_3_0))
		(theorem F xs_g5_4 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o5_4_0))
		(theorem F xs_g5_5 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o5_5_0))
		(theorem F xs_gl5_0 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 mz))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d5_0_0)) (xi_nBrO (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s5_1_0))
									mEqId) orl))))))
		(theorem F xs_gl5_1 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d5_1_0)) (xi_nBrO (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s5_2_0))
									mEqId) orl))))))
		(theorem F xs_gl5_2 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d5_2_0)) (xi_nBrE (ISS (ir_eSet (ir_tWord (ir_w64)))) (ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz))))) xs_s5_3_0))
									mEqId) orl))))))
		(theorem F xs_gl5_3 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d5_3_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s5_4_0))
									mEqId) orl))))))
		(theorem F xs_gl5_4 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d5_4_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s5_5_0))
									mEqId) orl))))))
		(theorem F xs_gl5_5 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d5_5_0)) (xi_nBrO (ISS (ir_fAddr (ws_xCall) (fe_S0))) (ISS (cz)) xs_s5_6_0))
									mEqId) orl))))))
		(theorem F xs_gl5_6 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d5_6_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz))))))))
									mEqId) orl))))))
		(theorem F xs_ch5 () #"bk_chain xs_L (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 6)
							(iani xs_iend5_6_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (mz)))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb1 (Tb0 (Tb1 (mz)))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb1 (Tb0 (Tb1 (mz)))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop5_0_0 orl) orl) (ax_mp (ax_mp xs_iop5_1_0 orl) orl)
									(ax_mp (ax_mp xs_ieff5_2_0 orr) orl) (ax_mp (ax_mp xs_iop5_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop5_4_0 orl) orl) (ax_mp (ax_mp xs_iop5_5_0 orl) orl))))))))
		(theorem F xs_nsp5 () #"bk_n xs_L (Tb1 (Tb0 (Tb1 mz))) = (Tb0 (Tb1 (Tb1 mz)))"
			'(xi_nUniq xs_ch5))
		(theorem F xs_G5 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb1 (Tb1 mz))) m -> bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (mz)))) (cv m)) (xs_g5_0 sBT) xs_g5_1
						xs_g5_2 xs_g5_3 xs_g5_4 xs_g5_5))))
		(theorem F xs_B5 ((BT class) (sBT #"ir_isSet BT")) #"bk_blockOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 5) (GS 5) xs_s5_0_0 xs_at5 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch5 xs_o5_6_0
							(xs_G5 sBT))))))
		# Block 6: `ws_xCall`
		(def F xs_n6_4_26 () class
			#"ir_jmp cz (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz)))))))")
		(theorem F xs_s6_4_26 () #"ir_isSet xs_n6_4_26"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n4) (ir_pair (ir_n12) (ir_pair (ir_n6) (ir_pair (ir_n7) (ir_pair (fe_i23) (cz))))))))))))))
		(def F xs_n6_4_25 () class #"ir_op (ir_fAddr fe_aZf fe_sZf) cz xs_n6_4_26")
		(theorem F xs_s6_4_25 () #"ir_isSet xs_n6_4_25"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ir_pairIsSet (ISS (cz)) xs_s6_4_26))))))
		(def F xs_n6_4_24 () class #"ir_op (ir_fAddr ws_xBody fe_S0) cz xs_n6_4_25")
		(theorem F xs_s6_4_24 () #"ir_isSet xs_n6_4_24"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xBody) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s6_4_25))))))
		(def F xs_n6_4_23 () class #"ir_op ir_fAdd64 (ir_pair fe_i23 (ir_pair cz cz)) xs_n6_4_24")
		(theorem F xs_s6_4_23 () #"ir_isSet xs_n6_4_23"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (fe_i23) (ir_pair (cz) (cz)))) xs_s6_4_24))))))
		(def F xs_n6_4_22 () class #"ir_op (ir_fConst64 ws_n4) cz xs_n6_4_23")
		(theorem F xs_s6_4_22 () #"ir_isSet xs_n6_4_22"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (ws_n4))) (ir_pairIsSet (ISS (cz)) xs_s6_4_23))))))
		(def F xs_n6_4_21 () class #"ir_op ir_fAdd64 (ir_pair fe_i20 (ir_pair cz cz)) xs_n6_4_22")
		(theorem F xs_s6_4_21 () #"ir_isSet xs_n6_4_21"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (fe_i20) (ir_pair (cz) (cz)))) xs_s6_4_22))))))
		(def F xs_n6_4_20 () class #"ir_op (ir_fConst64 c1) cz xs_n6_4_21")
		(theorem F xs_s6_4_20 () #"ir_isSet xs_n6_4_20"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s6_4_21))))))
		(def F xs_n6_4_19 () class #"ir_op ir_fAdd64 (ir_pair fe_i16 (ir_pair cz cz)) xs_n6_4_20")
		(theorem F xs_s6_4_19 () #"ir_isSet xs_n6_4_19"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (fe_i16) (ir_pair (cz) (cz)))) xs_s6_4_20))))))
		(def F xs_n6_4_18 () class #"ir_op (ir_fConst64 mz) cz xs_n6_4_19")
		(theorem F xs_s6_4_18 () #"ir_isSet xs_n6_4_18"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (mz))) (ir_pairIsSet (ISS (cz)) xs_s6_4_19))))))
		(def F xs_n6_4_17 () class
			#"ir_eff (ir_eSet (ir_tCode fe_S0)) (ir_pair ir_n1 (ir_pair fe_i17 (ir_pair cz cz))) xs_n6_4_18")
		(theorem F xs_s6_4_17 () #"ir_isSet xs_n6_4_17"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (fe_i17) (ir_pair (cz) (cz)))))
								xs_s6_4_18))))))
		(def F xs_n6_4_16 () class #"ir_op (ir_fAddr ws_xRet fe_S0) cz xs_n6_4_17")
		(theorem F xs_s6_4_16 () #"ir_isSet xs_n6_4_16"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xRet) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s6_4_17))))))
		(def F xs_n6_4_15 () class #"ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz xs_n6_4_16")
		(theorem F xs_s6_4_15 () #"ir_isSet xs_n6_4_15"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (cz)) xs_s6_4_16))))))
		(def F xs_n6_4_14 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair fe_i15 (ir_pair fe_i16 cz))) xs_n6_4_15")
		(theorem F xs_s6_4_14 () #"ir_isSet xs_n6_4_14"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (fe_i15) (ir_pair (fe_i16) (cz)))))
								xs_s6_4_15))))))
		(def F xs_n6_4_13 () class #"ir_op (ir_fTable fe_hU (ir_tWord ir_w64)) cz xs_n6_4_14")
		(theorem F xs_s6_4_13 () #"ir_isSet xs_n6_4_13"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s6_4_14))))))
		(def F xs_n6_4_12 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair fe_i14 (ir_pair ir_n13 cz))) xs_n6_4_13")
		(theorem F xs_s6_4_12 () #"ir_isSet xs_n6_4_12"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (fe_i14) (ir_pair (ir_n13) (cz)))))
								xs_s6_4_13))))))
		(def F xs_n6_4_11 () class #"ir_op (ir_fTable fe_hF (ir_tWord ir_w64)) cz xs_n6_4_12")
		(theorem F xs_s6_4_11 () #"ir_isSet xs_n6_4_11"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s6_4_12))))))
		(def F xs_n6_4_10 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair ir_n13 (ir_pair cz cz))) xs_n6_4_11")
		(theorem F xs_s6_4_10 () #"ir_isSet xs_n6_4_10"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (ir_n13) (ir_pair (cz) (cz)))))
								xs_s6_4_11))))))
		(def F xs_n6_4_9 () class #"ir_op ir_fSub64 (ir_pair ir_n10 (ir_pair cz cz)) xs_n6_4_10")
		(theorem F xs_s6_4_9 () #"ir_isSet xs_n6_4_9"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n10) (ir_pair (cz) (cz)))) xs_s6_4_10))))))
		(def F xs_n6_4_8 () class #"ir_op (ir_fConst64 (ms mz)) cz xs_n6_4_9")
		(theorem F xs_s6_4_8 () #"ir_isSet xs_n6_4_8"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (ms (mz)))) (ir_pairIsSet (ISS (cz)) xs_s6_4_9))))))
		(def F xs_n6_4_7 () class #"ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz xs_n6_4_8")
		(theorem F xs_s6_4_7 () #"ir_isSet xs_n6_4_7"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s6_4_8))))))
		(def F xs_n6_4_6 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n10 (ir_pair cz cz))) xs_n6_4_7")
		(theorem F xs_s6_4_6 () #"ir_isSet xs_n6_4_6"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n10) (ir_pair (cz) (cz)))))
								xs_s6_4_7))))))
		(def F xs_n6_4_5 () class #"ir_op (ir_fConst64 (ms mz)) cz xs_n6_4_6")
		(theorem F xs_s6_4_5 () #"ir_isSet xs_n6_4_5"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (ms (mz)))) (ir_pairIsSet (ISS (cz)) xs_s6_4_6))))))
		(def F xs_n6_4_4 () class #"ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz xs_n6_4_5")
		(theorem F xs_s6_4_4 () #"ir_isSet xs_n6_4_4"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s6_4_5))))))
		(def F xs_n6_4_3 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n8 (ir_pair cz cz))) xs_n6_4_4")
		(theorem F xs_s6_4_3 () #"ir_isSet xs_n6_4_3"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n8) (ir_pair (cz) (cz)))))
								xs_s6_4_4))))))
		(def F xs_n6_4_2 () class #"ir_op (ir_fConst64 c2) cz xs_n6_4_3")
		(theorem F xs_s6_4_2 () #"ir_isSet xs_n6_4_2"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c2))) (ir_pairIsSet (ISS (cz)) xs_s6_4_3))))))
		(def F xs_n6_4_1 () class #"ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz xs_n6_4_2")
		(theorem F xs_s6_4_1 () #"ir_isSet xs_n6_4_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s6_4_2))))))
		(def F xs_n6_6_0 () class #"ir_exit cz")
		(theorem F xs_s6_6_0 () #"ir_isSet xs_n6_6_0"
			(mm1-proof (xf-pf '(ir_pairIsSet ir_n4IsSet (ISS (cz))))))
		(def F xs_n6_5_0 () class #"ir_op (ir_fConst1 c1) cz xs_n6_6_0")
		(theorem F xs_s6_5_0 () #"ir_isSet xs_n6_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst1 (c1))) (ir_pairIsSet (ISS (cz)) xs_s6_6_0))))))
		(def F xs_n6_4_0 () class #"ir_br cz xs_n6_4_1 xs_n6_5_0")
		(theorem F xs_s6_4_0 () #"ir_isSet xs_n6_4_0"
			(mm1-proof
				(xf-pf '(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s6_4_1 xs_s6_5_0))))))
		(def F xs_n6_3_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w1)) (ir_pair ir_n2 (ir_pair cz cz)) xs_n6_4_0")
		(theorem F xs_s6_3_0 () #"ir_isSet xs_n6_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w1))))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s6_4_0))))))
		(def F xs_n6_2_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n5 (ir_pair cz cz)) xs_n6_3_0")
		(theorem F xs_s6_2_0 () #"ir_isSet xs_n6_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s6_3_0))))))
		(def F xs_n6_1_0 () class #"ir_op (ir_fConst64 (ms (ms (ms mz)))) cz xs_n6_2_0")
		(theorem F xs_s6_1_0 () #"ir_isSet xs_n6_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (ms (ms (ms (mz))))))
							(ir_pairIsSet (ISS (cz)) xs_s6_2_0))))))
		(def F xs_n6_0_0 () class #"ir_op (ir_fTable fe_hBT (ir_tWord ir_w1)) cz xs_n6_1_0")
		(theorem F xs_s6_0_0 () #"ir_isSet xs_n6_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hBT) (ir_tWord (ir_w1))))
							(ir_pairIsSet (ISS (cz)) xs_s6_1_0))))))
		(theorem F xs_sig6 () #"bk_sig xs_L (Tb0 (Tb1 (Tb1 mz))) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 6) (GS 6) (BS 6) xs_at6))))
		(theorem F xs_k6 () #"bk_k xs_L (Tb0 (Tb1 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig6 xs_sl_fe_S0))
		(theorem F xs_d6_0_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) mz mz = xs_n6_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 6) (GS 6) xs_s6_0_0 xs_at6) xs_s6_0_0))))
		(theorem F xs_iop6_0_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_0_0)
						(xi_isOpI (ISS (ir_fTable (fe_hBT) (ir_tWord (ir_w1)))) (ISS (cz)) xs_s6_1_0)))))
		(theorem F xs_d6_1_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) mz = xs_n6_1_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fTable (fe_hBT) (ir_tWord (ir_w1)))) (ISS (cz))
						xs_s6_1_0 xs_d6_0_0))))
		(theorem F xs_iop6_1_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_1_0)
						(xi_isOpI (ISS (ir_fConst64 (ms (ms (ms (mz)))))) (ISS (cz)) xs_s6_2_0)))))
		(theorem F xs_d6_2_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz = xs_n6_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fConst64 (ms (ms (ms (mz)))))) (ISS (cz)) xs_s6_2_0
						xs_d6_1_0))))
		(theorem F xs_iop6_2_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_2_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s6_3_0)))))
		(theorem F xs_d6_3_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz = xs_n6_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 2) (SUC 2) (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz))))
						xs_s6_3_0 xs_d6_2_0))))
		(theorem F xs_iop6_3_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_3_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w1))))
							(ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s6_4_0)))))
		(theorem F xs_d6_4_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n6_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fGet (ir_tWord (ir_w1))))
						(ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s6_4_0 xs_d6_3_0))))
		(theorem F xs_ibr6_4_0 () #"bk_isBr (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d6_4_0) (xi_isBrI (ISS (cz)) xs_s6_4_1 xs_s6_5_0)))))
		(theorem F xs_nop6_4_0 () #"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d6_4_0)) (xi_nOpB (ISS (cz)) xs_s6_4_1 xs_s6_5_0)))))
		(theorem F xs_d6_4_1 () #"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) = xs_n6_4_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s6_5_0 xs_s6_4_1 xs_d6_4_0))))
		(theorem F xs_iop6_4_1 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_1)
						(xi_isOpI (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s6_4_2)))))
		(theorem F xs_d6_4_2 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) = xs_n6_4_2"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 1) (SUC 1) (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s6_4_2 xs_d6_4_1))))
		(theorem F xs_iop6_4_2 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_2)
						(xi_isOpI (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s6_4_3)))))
		(theorem F xs_d6_4_3 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) = xs_n6_4_3"
			(mm1-proof
				(xf-pf '(xi_nodeTO (NAT 2) (SUC 2) (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s6_4_3 xs_d6_4_2))))
		(theorem F xs_ieff6_4_3 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d6_4_3)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n8) (ir_pair (cz) (cz))))) xs_s6_4_4)))))
		(theorem F xs_nop6_4_3 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d6_4_3))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n8) (ir_pair (cz) (cz))))) xs_s6_4_4)))))
		(theorem F xs_d6_4_4 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) = xs_n6_4_4"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 3) (SUC 3) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n8) (ir_pair (cz) (cz))))) xs_s6_4_4 xs_d6_4_3))))
		(theorem F xs_iop6_4_4 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_4)
						(xi_isOpI (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s6_4_5)))))
		(theorem F xs_d6_4_5 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = xs_n6_4_5"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 4) (SUC 4) (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s6_4_5 xs_d6_4_4))))
		(theorem F xs_iop6_4_5 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_5)
						(xi_isOpI (ISS (ir_fConst64 (ms (mz)))) (ISS (cz)) xs_s6_4_6)))))
		(theorem F xs_d6_4_6 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = xs_n6_4_6"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 5) (SUC 5) (ISS (ir_fConst64 (ms (mz)))) (ISS (cz)) xs_s6_4_6 xs_d6_4_5))))
		(theorem F xs_ieff6_4_6 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d6_4_6)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n10) (ir_pair (cz) (cz))))) xs_s6_4_7)))))
		(theorem F xs_nop6_4_6 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d6_4_6))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n10) (ir_pair (cz) (cz))))) xs_s6_4_7)))))
		(theorem F xs_d6_4_7 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) = xs_n6_4_7"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 6) (SUC 6) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n10) (ir_pair (cz) (cz))))) xs_s6_4_7 xs_d6_4_6))))
		(theorem F xs_iop6_4_7 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_7)
						(xi_isOpI (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s6_4_8)))))
		(theorem F xs_d6_4_8 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = xs_n6_4_8"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 7) (SUC 7) (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s6_4_8 xs_d6_4_7))))
		(theorem F xs_iop6_4_8 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_8)
						(xi_isOpI (ISS (ir_fConst64 (ms (mz)))) (ISS (cz)) xs_s6_4_9)))))
		(theorem F xs_d6_4_9 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = xs_n6_4_9"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 8) (SUC 8) (ISS (ir_fConst64 (ms (mz)))) (ISS (cz)) xs_s6_4_9 xs_d6_4_8))))
		(theorem F xs_iop6_4_9 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_9)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n10) (ir_pair (cz) (cz)))) xs_s6_4_10)))))
		(theorem F xs_d6_4_10 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = xs_n6_4_10"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 9) (SUC 9) (ISS (ir_fSub64)) (ISS (ir_pair (ir_n10) (ir_pair (cz) (cz))))
						xs_s6_4_10 xs_d6_4_9))))
		(theorem F xs_ieff6_4_10 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d6_4_10)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n2) (ir_pair (ir_n13) (ir_pair (cz) (cz))))) xs_s6_4_11)))))
		(theorem F xs_nop6_4_10 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d6_4_10))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n2) (ir_pair (ir_n13) (ir_pair (cz) (cz))))) xs_s6_4_11)))))
		(theorem F xs_d6_4_11 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = xs_n6_4_11"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 10) (SUC 10) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n2) (ir_pair (ir_n13) (ir_pair (cz) (cz))))) xs_s6_4_11 xs_d6_4_10))))
		(theorem F xs_iop6_4_11 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_11)
						(xi_isOpI (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s6_4_12)))))
		(theorem F xs_d6_4_12 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = xs_n6_4_12"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 11) (SUC 11) (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s6_4_12 xs_d6_4_11))))
		(theorem F xs_ieff6_4_12 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d6_4_12)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (fe_i14) (ir_pair (ir_n13) (cz))))) xs_s6_4_13)))))
		(theorem F xs_nop6_4_12 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d6_4_12))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (fe_i14) (ir_pair (ir_n13) (cz))))) xs_s6_4_13)))))
		(theorem F xs_d6_4_13 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = xs_n6_4_13"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 12) (SUC 12) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (fe_i14) (ir_pair (ir_n13) (cz))))) xs_s6_4_13 xs_d6_4_12))))
		(theorem F xs_iop6_4_13 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_13)
						(xi_isOpI (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s6_4_14)))))
		(theorem F xs_d6_4_14 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = xs_n6_4_14"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 13) (SUC 13) (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s6_4_14 xs_d6_4_13))))
		(theorem F xs_ieff6_4_14 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d6_4_14)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (fe_i15) (ir_pair (fe_i16) (cz))))) xs_s6_4_15)))))
		(theorem F xs_nop6_4_14 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d6_4_14))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (fe_i15) (ir_pair (fe_i16) (cz))))) xs_s6_4_15)))))
		(theorem F xs_d6_4_15 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = xs_n6_4_15"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 14) (SUC 14) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (fe_i15) (ir_pair (fe_i16) (cz))))) xs_s6_4_15 xs_d6_4_14))))
		(theorem F xs_iop6_4_15 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_15)
						(xi_isOpI (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s6_4_16)))))
		(theorem F xs_d6_4_16 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = xs_n6_4_16"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 15) (SUC 15) (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz))
						xs_s6_4_16 xs_d6_4_15))))
		(theorem F xs_iop6_4_16 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_16)
						(xi_isOpI (ISS (ir_fAddr (ws_xRet) (fe_S0))) (ISS (cz)) xs_s6_4_17)))))
		(theorem F xs_d6_4_17 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = xs_n6_4_17"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 16) (SUC 16) (ISS (ir_fAddr (ws_xRet) (fe_S0))) (ISS (cz)) xs_s6_4_17
						xs_d6_4_16))))
		(theorem F xs_ieff6_4_17 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d6_4_17)
						(xi_isEffI (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ISS (ir_pair (ir_n1) (ir_pair (fe_i17) (ir_pair (cz) (cz))))) xs_s6_4_18)))))
		(theorem F xs_nop6_4_17 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d6_4_17))
						(xi_nOpE (ISS (ir_eSet (ir_tCode (fe_S0))))
							(ISS (ir_pair (ir_n1) (ir_pair (fe_i17) (ir_pair (cz) (cz))))) xs_s6_4_18)))))
		(theorem F xs_d6_4_18 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = xs_n6_4_18"
			(mm1-proof
				(xf-pf
					'(xi_nodeTE (NAT 17) (SUC 17) (ISS (ir_eSet (ir_tCode (fe_S0))))
						(ISS (ir_pair (ir_n1) (ir_pair (fe_i17) (ir_pair (cz) (cz))))) xs_s6_4_18 xs_d6_4_17))))
		(theorem F xs_iop6_4_18 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_18)
						(xi_isOpI (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s6_4_19)))))
		(theorem F xs_d6_4_19 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = xs_n6_4_19"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 18) (SUC 18) (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s6_4_19 xs_d6_4_18))))
		(theorem F xs_iop6_4_19 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_19)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (fe_i16) (ir_pair (cz) (cz)))) xs_s6_4_20)))))
		(theorem F xs_d6_4_20 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = xs_n6_4_20"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 19) (SUC 19) (ISS (ir_fAdd64))
						(ISS (ir_pair (fe_i16) (ir_pair (cz) (cz)))) xs_s6_4_20 xs_d6_4_19))))
		(theorem F xs_iop6_4_20 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_20)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s6_4_21)))))
		(theorem F xs_d6_4_21 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = xs_n6_4_21"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 20) (SUC 20) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s6_4_21 xs_d6_4_20))))
		(theorem F xs_iop6_4_21 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_21)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (fe_i20) (ir_pair (cz) (cz)))) xs_s6_4_22)))))
		(theorem F xs_d6_4_22 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = xs_n6_4_22"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 21) (SUC 21) (ISS (ir_fAdd64))
						(ISS (ir_pair (fe_i20) (ir_pair (cz) (cz)))) xs_s6_4_22 xs_d6_4_21))))
		(theorem F xs_iop6_4_22 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_22)
						(xi_isOpI (ISS (ir_fConst64 (ws_n4))) (ISS (cz)) xs_s6_4_23)))))
		(theorem F xs_d6_4_23 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = xs_n6_4_23"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 22) (SUC 22) (ISS (ir_fConst64 (ws_n4))) (ISS (cz)) xs_s6_4_23 xs_d6_4_22))))
		(theorem F xs_iop6_4_23 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_23)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (fe_i23) (ir_pair (cz) (cz)))) xs_s6_4_24)))))
		(theorem F xs_d6_4_24 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = xs_n6_4_24"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 23) (SUC 23) (ISS (ir_fAdd64))
						(ISS (ir_pair (fe_i23) (ir_pair (cz) (cz)))) xs_s6_4_24 xs_d6_4_23))))
		(theorem F xs_iop6_4_24 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_24)
						(xi_isOpI (ISS (ir_fAddr (ws_xBody) (fe_S0))) (ISS (cz)) xs_s6_4_25)))))
		(theorem F xs_d6_4_25 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = xs_n6_4_25"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 24) (SUC 24) (ISS (ir_fAddr (ws_xBody) (fe_S0))) (ISS (cz)) xs_s6_4_25
						xs_d6_4_24))))
		(theorem F xs_iop6_4_25 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_4_25)
						(xi_isOpI (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ISS (cz)) xs_s6_4_26)))))
		(theorem F xs_d6_4_26 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) = xs_n6_4_26"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 25) (SUC 25) (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ISS (cz)) xs_s6_4_26
						xs_d6_4_25))))
		(theorem F xs_iend6_4_26 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d6_4_26)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n4) (ir_pair (ir_n12) (ir_pair (ir_n6) (ir_pair (ir_n7) (ir_pair (fe_i23) (cz))))))))))))))
		(theorem F xs_d6_5_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n6_5_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 4) (SUC 4) (ISS (cz)) xs_s6_4_1 xs_s6_5_0 xs_d6_4_0))))
		(theorem F xs_iop6_5_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d6_5_0) (xi_isOpI (ISS (ir_fConst1 (c1))) (ISS (cz)) xs_s6_6_0)))))
		(theorem F xs_d6_6_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n6_6_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fConst1 (c1))) (ISS (cz)) xs_s6_6_0 xs_d6_5_0))))
		(theorem F xs_iend6_6_0 () #"bk_isEnd (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isEnd_0 xs_d6_6_0) (xi_isExitI (ISS (cz)))))))
		(theorem F xs_e6_0_0 () #"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k6))))
		(theorem F xs_r6_0_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) mz mz) (ir_tTable ir_w64 (ir_tWord ir_w1))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hBT)) (ISS (ir_tWord (ir_w1))) (ISS (cz)) xs_s6_1_0 xs_d6_0_0))))
		(theorem F xs_e6_1_0 () #"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop6_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e6_0_0) (SUC 4)))))))
		(theorem F xs_r6_1_0 () #"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (ms (ms (ms (mz))))) (ISS (cz)) xs_s6_2_0 xs_d6_1_0))))
		(theorem F xs_e6_2_0 () #"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop6_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e6_1_0) (SUC 5)))))))
		(theorem F xs_r6_2_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s6_3_0 xs_d6_2_0))))
		(theorem F xs_e6_3_0 () #"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop6_2_0 (ax_mp (NAT 2) bkS_enOpS))
							(Teqtr (Tsuceq xs_e6_2_0) (SUC 6)))))))
		(theorem F xs_r6_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w1)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w1))) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s6_4_0
						xs_d6_3_0))))
		(theorem F xs_e6_4_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop6_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e6_3_0) (SUC 7)))))))
		(theorem F xs_e6_4_1 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz) = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop6_4_0 (ax_mp (NAT 0) (ax_mp (NAT 4) bkS_enKeepT))) xs_e6_4_0)))))
		(theorem F xs_r6_4_1 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz)) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s6_4_2 xs_d6_4_1))))
		(theorem F xs_e6_4_2 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop6_4_1 (ax_mp (NAT 1) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_1) (SUC 8)))))))
		(theorem F xs_r6_4_2 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c2)) (ISS (cz)) xs_s6_4_3 xs_d6_4_2))))
		(theorem F xs_e6_4_3 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop6_4_2 (ax_mp (NAT 2) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_2) (SUC 9)))))))
		(theorem F xs_e6_4_4 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_nop6_4_3 (ax_mp (NAT 3) (ax_mp (NAT 4) bkS_enKeepT))) xs_e6_4_3)))))
		(theorem F xs_r6_4_4 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz)))) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s6_4_5 xs_d6_4_4))))
		(theorem F xs_e6_4_5 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop6_4_4 (ax_mp (NAT 4) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_4) (SUC 10)))))))
		(theorem F xs_r6_4_5 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (ms (mz))) (ISS (cz)) xs_s6_4_6 xs_d6_4_5))))
		(theorem F xs_e6_4_6 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop6_4_5 (ax_mp (NAT 5) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_5) (SUC 11)))))))
		(theorem F xs_e6_4_7 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_nop6_4_6 (ax_mp (NAT 6) (ax_mp (NAT 4) bkS_enKeepT))) xs_e6_4_6)))))
		(theorem F xs_r6_4_7 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz)))) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s6_4_8 xs_d6_4_7))))
		(theorem F xs_e6_4_8 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop6_4_7 (ax_mp (NAT 7) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_7) (SUC 12)))))))
		(theorem F xs_r6_4_8 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (ms (mz))) (ISS (cz)) xs_s6_4_9 xs_d6_4_8))))
		(theorem F xs_e6_4_9 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 8)))
						(Teqtr (ax_mp xs_iop6_4_8 (ax_mp (NAT 8) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_8) (SUC 13)))))))
		(theorem F xs_r6_4_9 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resSub (ISS (ir_pair (ir_n10) (ir_pair (cz) (cz)))) xs_s6_4_10 xs_d6_4_9))))
		(theorem F xs_e6_4_10 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 9)))
						(Teqtr (ax_mp xs_iop6_4_9 (ax_mp (NAT 9) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_9) (SUC 14)))))))
		(theorem F xs_e6_4_11 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 10)))
						(Teqtr (ax_mp xs_nop6_4_10 (ax_mp (NAT 10) (ax_mp (NAT 4) bkS_enKeepT))) xs_e6_4_10)))))
		(theorem F xs_r6_4_11 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hF)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s6_4_12 xs_d6_4_11))))
		(theorem F xs_e6_4_12 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 11)))
						(Teqtr (ax_mp xs_iop6_4_11 (ax_mp (NAT 11) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_11) (SUC 15)))))))
		(theorem F xs_e6_4_13 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 12)))
						(Teqtr (ax_mp xs_nop6_4_12 (ax_mp (NAT 12) (ax_mp (NAT 4) bkS_enKeepT))) xs_e6_4_12)))))
		(theorem F xs_r6_4_13 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hU)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s6_4_14 xs_d6_4_13))))
		(theorem F xs_e6_4_14 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 13)))
						(Teqtr (ax_mp xs_iop6_4_13 (ax_mp (NAT 13) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_13) (SUC 16)))))))
		(theorem F xs_e6_4_15 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 14)))
						(Teqtr (ax_mp xs_nop6_4_14 (ax_mp (NAT 14) (ax_mp (NAT 4) bkS_enKeepT))) xs_e6_4_14)))))
		(theorem F xs_r6_4_15 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz))))) (ir_tTable ir_w64 (ir_tCode fe_S0))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) (ISS (cz)) xs_s6_4_16 xs_d6_4_15))))
		(theorem F xs_e6_4_16 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 15)))
						(Teqtr (ax_mp xs_iop6_4_15 (ax_mp (NAT 15) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_15) (SUC 17)))))))
		(theorem F xs_r6_4_16 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xRet)) (ISS (fe_S0)) (ISS (cz)) xs_s6_4_17 xs_d6_4_16))))
		(theorem F xs_e6_4_17 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 16)))
						(Teqtr (ax_mp xs_iop6_4_16 (ax_mp (NAT 16) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_16) (SUC 18)))))))
		(theorem F xs_e6_4_18 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 17)))
						(Teqtr (ax_mp xs_nop6_4_17 (ax_mp (NAT 17) (ax_mp (NAT 4) bkS_enKeepT))) xs_e6_4_17)))))
		(theorem F xs_r6_4_18 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (mz)) (ISS (cz)) xs_s6_4_19 xs_d6_4_18))))
		(theorem F xs_e6_4_19 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 18)))
						(Teqtr (ax_mp xs_iop6_4_18 (ax_mp (NAT 18) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_18) (SUC 19)))))))
		(theorem F xs_r6_4_19 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (fe_i16) (ir_pair (cz) (cz)))) xs_s6_4_20 xs_d6_4_19))))
		(theorem F xs_e6_4_20 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 19)))
						(Teqtr (ax_mp xs_iop6_4_19 (ax_mp (NAT 19) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_19) (SUC 20)))))))
		(theorem F xs_r6_4_20 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s6_4_21 xs_d6_4_20))))
		(theorem F xs_e6_4_21 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 20)))
						(Teqtr (ax_mp xs_iop6_4_20 (ax_mp (NAT 20) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_20) (SUC 21)))))))
		(theorem F xs_r6_4_21 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (fe_i20) (ir_pair (cz) (cz)))) xs_s6_4_22 xs_d6_4_21))))
		(theorem F xs_e6_4_22 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 21)))
						(Teqtr (ax_mp xs_iop6_4_21 (ax_mp (NAT 21) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_21) (SUC 22)))))))
		(theorem F xs_r6_4_22 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (ws_n4)) (ISS (cz)) xs_s6_4_23 xs_d6_4_22))))
		(theorem F xs_e6_4_23 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 22)))
						(Teqtr (ax_mp xs_iop6_4_22 (ax_mp (NAT 22) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_22) (SUC 23)))))))
		(theorem F xs_r6_4_23 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (fe_i23) (ir_pair (cz) (cz)))) xs_s6_4_24 xs_d6_4_23))))
		(theorem F xs_e6_4_24 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 23)))
						(Teqtr (ax_mp xs_iop6_4_23 (ax_mp (NAT 23) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_23) (SUC 24)))))))
		(theorem F xs_r6_4_24 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xBody)) (ISS (fe_S0)) (ISS (cz)) xs_s6_4_25 xs_d6_4_24))))
		(theorem F xs_e6_4_25 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 24)))
						(Teqtr (ax_mp xs_iop6_4_24 (ax_mp (NAT 24) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_24) (SUC 25)))))))
		(theorem F xs_r6_4_25 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) (ir_tCode fe_sZf)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aZf)) (ISS (fe_sZf)) (ISS (cz)) xs_s6_4_26 xs_d6_4_25))))
		(theorem F xs_e6_4_26 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 25)))
						(Teqtr (ax_mp xs_iop6_4_25 (ax_mp (NAT 25) (ax_mp (NAT 4) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e6_4_25) (SUC 26)))))))
		(theorem F xs_e6_5_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_nop6_4_0 (ax_mp (NAT 4) bkS_enKeepS)) xs_e6_4_0)))))
		(theorem F xs_r6_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resC1 (ISS (c1)) (ISS (cz)) xs_s6_6_0 xs_d6_5_0))))
		(theorem F xs_e6_6_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop6_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e6_5_0) (SUC 8)))))))
		(theorem F xs_o6_0_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hBT)) (ISS (ir_tWord (ir_w1))) xs_s6_1_0 (NAT 8)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 8 9)) (xs_th8 sBT) (xs_te8 sBT) xs_d6_0_0
							(xs_ltFs xs_e6_0_0 (LT 4 64))) orl))))
		(theorem F xs_o6_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (ms (ms (ms (mz))))) xs_s6_2_0 xs_d6_1_0 (xs_ltFs xs_e6_1_0 (LT 5 64))
							(CLT (ms (ms (ms (mz)))) 18446744073709551616)) orl))))
		(theorem F xs_o6_2_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n5)) (ISS (cz)) xs_s6_3_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d6_2_0 (xs_ltFs xs_e6_2_0 (LT 6 64))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e6_2_0 (LT 5 6)
								(xs_tyP (NAT 3) (LT 3 4) xs_k6 xs_e6_2_0 (Teqtr (ADD 6 3) (Teqcom (ADD 5 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_3)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_2_0 (LT 0 6)
								(xs_tyS (NAT 1) (LT 1 2) xs_r6_1_0 xs_e6_1_0 xs_e6_2_0 (ADD1 5 0)))) orl))))
		(theorem F xs_o6_3_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w1))) (ISS (ir_n2)) (ISS (cz)) xs_s6_4_0 xs_d6_3_0
							(xs_ltFs xs_e6_3_0 (LT 7 64))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e6_3_0 (LT 2 7)
								(xs_tyS (NAT 0) (LT 0 3) xs_r6_0_0 xs_e6_0_0 xs_e6_3_0 (ADD1 4 2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_3_0 (LT 0 7)
								(xs_tyS (NAT 2) (LT 2 3) xs_r6_2_0 xs_e6_2_0 xs_e6_3_0 (ADD1 6 0)))) orl))))
		(theorem F xs_o6_4_1 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) xs_s6_4_2 (NAT 1)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 1 9)) (xs_th1 sBT) (xs_te1 sBT) xs_d6_4_1
							(xs_ltFs xs_e6_4_1 (LT 8 64))) orl))))
		(theorem F xs_o6_4_2 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c2)) xs_s6_4_3 xs_d6_4_2 (xs_ltFs xs_e6_4_2 (LT 9 64))
							(CLT (c2) 18446744073709551616)) orl))))
		(theorem F xs_o6_4_3 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n8)) (ISS (cz)) xs_s6_4_4
							xs_d6_4_3
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e6_4_3 (LT 1 10)
								(xs_tyT (NAT 1) (LT 1 3) xs_r6_4_1 xs_e6_4_1 xs_e6_4_3 (ADD1 8 1)))
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e6_4_3 (LT 8 10)
								(xs_tyP (NAT 2) (LT 2 4) xs_k6 xs_e6_4_3 (Teqtr (ADD 10 2) (Teqcom (ADD 8 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_3 (LT 0 10)
								(xs_tyT (NAT 2) (LT 2 3) xs_r6_4_2 xs_e6_4_2 xs_e6_4_3 (ADD1 9 0)))) orr))))
		(theorem F xs_o6_4_4 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) xs_s6_4_5 (NAT 2)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 2 9)) (xs_th2 sBT) (xs_te2 sBT) xs_d6_4_4
							(xs_ltFs xs_e6_4_4 (LT 10 64))) orl))))
		(theorem F xs_o6_4_5 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (ms (mz))) xs_s6_4_6 xs_d6_4_5 (xs_ltFs xs_e6_4_5 (LT 11 64))
							(CLT (ms (mz)) 18446744073709551616)) orl))))
		(theorem F xs_o6_4_6 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n10)) (ISS (cz)) xs_s6_4_7
							xs_d6_4_6
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e6_4_6 (LT 1 12)
								(xs_tyT (NAT 4) (LT 4 6) xs_r6_4_4 xs_e6_4_4 xs_e6_4_6 (ADD1 10 1)))
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e6_4_6 (LT 10 12)
								(xs_tyP (NAT 2) (LT 2 4) xs_k6 xs_e6_4_6 (Teqtr (ADD 12 2) (Teqcom (ADD 10 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_6 (LT 0 12)
								(xs_tyT (NAT 5) (LT 5 6) xs_r6_4_5 xs_e6_4_5 xs_e6_4_6 (ADD1 11 0)))) orr))))
		(theorem F xs_o6_4_7 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) xs_s6_4_8 (NAT 3)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 3 9)) (xs_th3 sBT) (xs_te3 sBT) xs_d6_4_7
							(xs_ltFs xs_e6_4_7 (LT 12 64))) orl))))
		(theorem F xs_o6_4_8 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (ms (mz))) xs_s6_4_9 xs_d6_4_8 (xs_ltFs xs_e6_4_8 (LT 13 64))
							(CLT (ms (mz)) 18446744073709551616)) orl))))
		(theorem F xs_o6_4_9 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n10)) (ISS (cz)) xs_s6_4_10 (ax_mp mEqId orr)
							xs_d6_4_9 (xs_ltFs xs_e6_4_9 (LT 14 64))
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e6_4_9 (LT 10 14)
								(xs_tyP (NAT 0) (LT 0 4) xs_k6 xs_e6_4_9 (Teqtr (ADD 14 0) (Teqcom (ADD 10 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_9 (LT 0 14)
								(xs_tyT (NAT 8) (LT 8 9) xs_r6_4_8 xs_e6_4_8 xs_e6_4_9 (ADD1 13 0)))) orl))))
		(theorem F xs_o6_4_10 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n2)) (ISS (ir_n13)) (ISS (cz))
							xs_s6_4_11 xs_d6_4_10
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e6_4_10 (LT 2 15)
								(xs_tyT (NAT 7) (LT 7 10) xs_r6_4_7 xs_e6_4_7 xs_e6_4_10 (ADD1 12 2)))
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e6_4_10 (LT 13 15)
								(xs_tyP (NAT 2) (LT 2 4) xs_k6 xs_e6_4_10 (Teqtr (ADD 15 2) (Teqcom (ADD 13 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_10 (LT 0 15)
								(xs_tyT (NAT 9) (LT 9 10) xs_r6_4_9 xs_e6_4_9 xs_e6_4_10 (ADD1 14 0)))) orr))))
		(theorem F xs_o6_4_11 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hF)) (ISS (ir_tWord (ir_w64))) xs_s6_4_12 (NAT 4)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 4 9)) (xs_th4 sBT) (xs_te4 sBT) xs_d6_4_11
							(xs_ltFs xs_e6_4_11 (LT 15 64))) orl))))
		(theorem F xs_o6_4_12 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (fe_i14)) (ISS (ir_n13))
							xs_s6_4_13 xs_d6_4_12
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_12 (LT 0 16)
								(xs_tyT (NAT 11) (LT 11 12) xs_r6_4_11 xs_e6_4_11 xs_e6_4_12 (ADD1 15 0)))
							(xs_argI (NAT 14) (Teqcom xs_num14) xs_e6_4_12 (LT 14 16)
								(xs_tyP (NAT 2) (LT 2 4) xs_k6 xs_e6_4_12 (Teqtr (ADD 16 2) (Teqcom (ADD 14 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_2)))
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e6_4_12 (LT 13 16)
								(xs_tyP (NAT 1) (LT 1 4) xs_k6 xs_e6_4_12 (Teqtr (ADD 16 1) (Teqcom (ADD 13 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_1))))
						orr))))
		(theorem F xs_o6_4_13 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hU)) (ISS (ir_tWord (ir_w64))) xs_s6_4_14 (NAT 5)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 5 9)) (xs_th5 sBT) (xs_te5 sBT) xs_d6_4_13
							(xs_ltFs xs_e6_4_13 (LT 16 64))) orl))))
		(theorem F xs_o6_4_14 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (fe_i15)) (ISS (fe_i16))
							xs_s6_4_15 xs_d6_4_14
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_14 (LT 0 17)
								(xs_tyT (NAT 13) (LT 13 14) xs_r6_4_13 xs_e6_4_13 xs_e6_4_14 (ADD1 16 0)))
							(xs_argI (NAT 15) (Teqcom xs_num15) xs_e6_4_14 (LT 15 17)
								(xs_tyP (NAT 2) (LT 2 4) xs_k6 xs_e6_4_14 (Teqtr (ADD 17 2) (Teqcom (ADD 15 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_2)))
							(xs_argI (NAT 16) (Teqcom xs_num16) xs_e6_4_14 (LT 16 17)
								(xs_tyP (NAT 3) (LT 3 4) xs_k6 xs_e6_4_14 (Teqtr (ADD 17 3) (Teqcom (ADD 16 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_3))))
						orr))))
		(theorem F xs_o6_4_15 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) xs_s6_4_16 (NAT 6)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 6 9)) (xs_th6 sBT) (xs_te6 sBT) xs_d6_4_15
							(xs_ltFs xs_e6_4_15 (LT 17 64))) orl))))
		(theorem F xs_o6_4_16 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xRet)) (ISS (fe_S0)) xs_s6_4_17 (BS 3) (NAT 3)
							(mpbir (ordLtCongR xs_nb) (LT 3 14)) xs_at3 xs_d6_4_16
							(xs_ltFs xs_e6_4_16 (LT 18 64))) orl))))
		(theorem F xs_o6_4_17 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tCode (fe_S0))) (ISS (ir_n1)) (ISS (fe_i17)) (ISS (cz)) xs_s6_4_18
							xs_d6_4_17
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e6_4_17 (LT 1 19)
								(xs_tyT (NAT 15) (LT 15 17) xs_r6_4_15 xs_e6_4_15 xs_e6_4_17 (ADD1 17 1)))
							(xs_argI (NAT 17) (Teqcom xs_num17) xs_e6_4_17 (LT 17 19)
								(xs_tyP (NAT 2) (LT 2 4) xs_k6 xs_e6_4_17 (Teqtr (ADD 19 2) (Teqcom (ADD 17 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_17 (LT 0 19)
								(xs_tyT (NAT 16) (LT 16 17) xs_r6_4_16 xs_e6_4_16 xs_e6_4_17 (ADD1 18 0))))
						orr))))
		(theorem F xs_o6_4_18 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (mz)) xs_s6_4_19 xs_d6_4_18 (xs_ltFs xs_e6_4_18 (LT 19 64))
							(CLT (mz) 18446744073709551616)) orl))))
		(theorem F xs_o6_4_19 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (fe_i16)) (ISS (cz)) xs_s6_4_20
							(ax_mp (ax_mp mEqId orr) orl) xs_d6_4_19 (xs_ltFs xs_e6_4_19 (LT 20 64))
							(xs_argI (NAT 16) (Teqcom xs_num16) xs_e6_4_19 (LT 16 20)
								(xs_tyP (NAT 0) (LT 0 4) xs_k6 xs_e6_4_19 (Teqtr (ADD 20 0) (Teqcom (ADD 16 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_19 (LT 0 20)
								(xs_tyT (NAT 18) (LT 18 19) xs_r6_4_18 xs_e6_4_18 xs_e6_4_19 (ADD1 19 0))))
						orl))))
		(theorem F xs_o6_4_20 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s6_4_21 xs_d6_4_20 (xs_ltFs xs_e6_4_20 (LT 21 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o6_4_21 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (fe_i20)) (ISS (cz)) xs_s6_4_22
							(ax_mp (ax_mp mEqId orr) orl) xs_d6_4_21 (xs_ltFs xs_e6_4_21 (LT 22 64))
							(xs_argI (NAT 20) (Teqcom xs_num20) xs_e6_4_21 (LT 20 22)
								(xs_tyP (NAT 2) (LT 2 4) xs_k6 xs_e6_4_21 (Teqtr (ADD 22 2) (Teqcom (ADD 20 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_21 (LT 0 22)
								(xs_tyT (NAT 20) (LT 20 21) xs_r6_4_20 xs_e6_4_20 xs_e6_4_21 (ADD1 21 0))))
						orl))))
		(theorem F xs_o6_4_22 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (ws_n4)) xs_s6_4_23 xs_d6_4_22 (xs_ltFs xs_e6_4_22 (LT 23 64))
							(CLT (ws_n4) 18446744073709551616)) orl))))
		(theorem F xs_o6_4_23 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (fe_i23)) (ISS (cz)) xs_s6_4_24
							(ax_mp (ax_mp mEqId orr) orl) xs_d6_4_23 (xs_ltFs xs_e6_4_23 (LT 24 64))
							(xs_argI (NAT 23) (Teqcom xs_num23) xs_e6_4_23 (LT 23 24)
								(xs_tyP (NAT 3) (LT 3 4) xs_k6 xs_e6_4_23 (Teqtr (ADD 24 3) (Teqcom (ADD 23 4))) (mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_3)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_23 (LT 0 24)
								(xs_tyT (NAT 22) (LT 22 23) xs_r6_4_22 xs_e6_4_22 xs_e6_4_23 (ADD1 23 0))))
						orl))))
		(theorem F xs_o6_4_24 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xBody)) (ISS (fe_S0)) xs_s6_4_25 (BS 4) (NAT 4)
							(mpbir (ordLtCongR xs_nb) (LT 4 14)) xs_at4 xs_d6_4_24
							(xs_ltFs xs_e6_4_24 (LT 25 64))) orl))))
		(theorem F xs_o6_4_25 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aZf)) (ISS (fe_sZf)) xs_s6_4_26 (BS 12) (NAT 11)
							(mpbir (ordLtCongR xs_nb) (LT 11 14)) xs_at11 xs_d6_4_25
							(xs_ltFs xs_e6_4_25 (LT 26 64))) orl))))
		(theorem F xs_q6_4_26_0 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 6) (NAT 7) xs_slen_fe_sZf (ADD1 6 0) xs_finZ (ISS (ir_n1))
							(ISS (ir_tCode (fe_S0)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 0) xs_sn_fe_sZf_6
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e6_4_26 (LT 1 27)
								(xs_tyT (NAT 24) (LT 24 26) xs_r6_4_24 xs_e6_4_24 xs_e6_4_26 (ADD1 25 1))))))))
		(theorem F xs_q6_4_26_1 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 5) (NAT 7) xs_slen_fe_sZf (ADD1 5 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n2)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 1) xs_sn_fe_sZf_5
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e6_4_26 (LT 2 27)
								(xs_tyT (NAT 23) (LT 23 26) xs_r6_4_23 xs_e6_4_23 xs_e6_4_26 (ADD1 24 2))))))))
		(theorem F xs_q6_4_26_2 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 4) (NAT 7) xs_slen_fe_sZf (ADD1 4 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n4))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 2) xs_sn_fe_sZf_4
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e6_4_26 (LT 4 27)
								(xs_tyT (NAT 21) (LT 21 26) xs_r6_4_21 xs_e6_4_21 xs_e6_4_26 (ADD1 22 4))))))))
		(theorem F xs_q6_4_26_3 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 3) (NAT 7) xs_slen_fe_sZf (ADD1 3 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n12))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 3) xs_sn_fe_sZf_3
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e6_4_26 (LT 12 27)
								(xs_tyT (NAT 9) (LT 9 26) xs_r6_4_9 xs_e6_4_9 xs_e6_4_26 (ADD1 14 12))))))))
		(theorem F xs_q6_4_26_4 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_jT (NAT 4) (NAT 2) (NAT 7) xs_slen_fe_sZf (ADD1 2 4)
							(xs_finStep (NAT 3) (SUC 3)
								(xs_finStep (NAT 2) (SUC 2)
									(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))
							(ISS (ir_n6)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 4) xs_sn_fe_sZf_2
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e6_4_26 (LT 6 27)
								(xs_tyT (NAT 19) (LT 19 26) xs_r6_4_19 xs_e6_4_19 xs_e6_4_26 (ADD1 20 6))))))))
		(theorem F xs_q6_4_26_5 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_jT (NAT 5) (NAT 1) (NAT 7) xs_slen_fe_sZf (ADD1 1 5)
							(xs_finStep (NAT 4) (SUC 4)
								(xs_finStep (NAT 3) (SUC 3)
									(xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))
							(ISS (ir_n7)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 5) xs_sn_fe_sZf_1
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e6_4_26 (LT 7 27)
								(xs_tyT (NAT 18) (LT 18 26) xs_r6_4_18 xs_e6_4_18 xs_e6_4_26 (ADD1 19 7))))))))
		(theorem F xs_q6_4_26_6 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n4 (ir_pair ir_n12 (ir_pair ir_n6 (ir_pair ir_n7 (ir_pair fe_i23 cz))))))) fe_sZf (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_jT (NAT 6) (NAT 0) (NAT 7) xs_slen_fe_sZf (ADD1 0 6)
							(xs_finStep (NAT 5) (SUC 5)
								(xs_finStep (NAT 4) (SUC 4)
									(xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))))
							(ISS (fe_i23)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23)) 6) xs_sn_fe_sZf_0
							(xs_argI (NAT 23) (Teqcom xs_num23) xs_e6_4_26 (LT 23 27)
								(xs_tyP (NAT 0) (LT 0 4) xs_k6 xs_e6_4_26 (Teqtr (ADD 27 0) (Teqcom (ADD 23 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig6) xs_sn_fe_S0_0))))))))
		(theorem F xs_o6_4_26 ()
			#"bk_endOk xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS
								(ir_pair (ir_n1)
									(ir_pair (ir_n2) (ir_pair (ir_n4) (ir_pair (ir_n12) (ir_pair (ir_n6) (ir_pair (ir_n7) (ir_pair (fe_i23) (cz)))))))))
							(ISS (fe_sZf)) xs_d6_4_26
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_26 (LT 0 27)
								(xs_tyT (NAT 25) (LT 25 26) xs_r6_4_25 xs_e6_4_25 xs_e6_4_26 (ADD1 26 0)))
							(mpbir (xs_listC1 xs_slen_fe_sZf)
								(LST ((ir_n1) (ir_n2) (ir_n4) (ir_n12) (ir_n6) (ir_n7) (fe_i23))))
							(xs_nfs xs_e6_4_26 xs_slen_fe_sZf (ADD 27 7) (NAT 34) (LT 34 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_sZf)
									(BALL t (xs_jP xs_L (Tb0 (Tb1 (Tb1 (mz)))) (Tb0 (Tb0 (Tb1 (mz)))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (mz)))))) (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n4) (ir_pair (ir_n12) (ir_pair (ir_n6) (ir_pair (ir_n7) (ir_pair (fe_i23) (cz)))))))) (fe_sZf) (cv t)) xs_q6_4_26_0 xs_q6_4_26_1 xs_q6_4_26_2 xs_q6_4_26_3 xs_q6_4_26_4 xs_q6_4_26_5 xs_q6_4_26_6))))))))
		(theorem F xs_o6_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC1 (CNAT (c1)) xs_s6_6_0 xs_d6_5_0 (xs_ltFs xs_e6_5_0 (LT 8 64)) (CLT (c1) 2))
						orl))))
		(theorem F xs_o6_6_0 () #"bk_endOk xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(xs_endExit (ISS (cz)) xs_d6_6_0
						(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_6_0 (LT 0 9)
							(xs_tyS (NAT 5) (LT 5 6) xs_r6_5_0 xs_e6_5_0 xs_e6_6_0 (ADD1 8 0)))
						(xs_nfs1 xs_e6_6_0 (NAT 9) (LT 9 64))))))
		(theorem F xs_g6_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) mz"
			'(xs_grpMid (xs_o6_0_0 sBT)))
		(theorem F xs_g6_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)"
			'(xs_grpMid xs_o6_1_0))
		(theorem F xs_g6_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz))"
			'(xs_grpMid xs_o6_2_0))
		(theorem F xs_g6_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o6_3_0))
		(theorem F xs_glen6_4 ()
			#"bk_glen xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr6_4_0 (NAT 27) (LT 1 27) (NAT 26) (SUC 26) xs_iend6_4_26
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (mz))))))) (bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 (mz)))) (Tb0 (Tb0 (Tb1 (mz)))) (cv t)))) (bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb1 (mz)))) (Tb0 (Tb0 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (ax_mp xs_iop6_4_1 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_2 orr) orl)) (La1i (ax_mp xs_ieff6_4_3 orr))
								(La1i (ax_mp (ax_mp xs_iop6_4_4 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_5 orr) orl)) (La1i (ax_mp xs_ieff6_4_6 orr))
								(La1i (ax_mp (ax_mp xs_iop6_4_7 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_8 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_9 orr) orl)) (La1i (ax_mp xs_ieff6_4_10 orr))
								(La1i (ax_mp (ax_mp xs_iop6_4_11 orr) orl)) (La1i (ax_mp xs_ieff6_4_12 orr))
								(La1i (ax_mp (ax_mp xs_iop6_4_13 orr) orl)) (La1i (ax_mp xs_ieff6_4_14 orr))
								(La1i (ax_mp (ax_mp xs_iop6_4_15 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_16 orr) orl)) (La1i (ax_mp xs_ieff6_4_17 orr))
								(La1i (ax_mp (ax_mp xs_iop6_4_18 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_19 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_20 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_21 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_22 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_23 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_24 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop6_4_25 orr) orl))
								(La1i (ax_mp (ax_mp (SUC 26) orl) orl))))))))
		(theorem F xs_g6_4 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s6_4_1 xs_s6_5_0 (NAT 27) xs_d6_4_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e6_4_0 (LT 0 8)
								(xs_tyS (NAT 3) (LT 3 4) xs_r6_3_0 xs_e6_3_0 xs_e6_4_0 (ADD1 7 0)))
							(xs_nfs1 xs_e6_4_0 (NAT 8) (LT 8 64)) xs_glen6_4
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (mz))))))) (bk_endOk xs_L (Tb0 (Tb1 (Tb1 (mz)))) (Tb0 (Tb0 (Tb1 (mz)))) (cv t))) (wa (paLT (ms (cv t)) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (mz))))))) (bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 (mz)))) (Tb0 (Tb0 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 1)) (LT 2 27)) (xs_o6_4_1 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 2)) (LT 3 27)) xs_o6_4_2) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 3)) (LT 4 27)) xs_o6_4_3) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 4)) (LT 5 27)) (xs_o6_4_4 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 5)) (LT 6 27)) xs_o6_4_5) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 6)) (LT 7 27)) xs_o6_4_6) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 7)) (LT 8 27)) (xs_o6_4_7 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 8)) (LT 9 27)) xs_o6_4_8) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 9)) (LT 10 27)) xs_o6_4_9) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 10)) (LT 11 27)) xs_o6_4_10) orr))
								(La1i
									(ax_mp (iani (mpbir (word_ltCongL (SUC 11)) (LT 12 27)) (xs_o6_4_11 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 12)) (LT 13 27)) xs_o6_4_12) orr))
								(La1i
									(ax_mp (iani (mpbir (word_ltCongL (SUC 13)) (LT 14 27)) (xs_o6_4_13 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 14)) (LT 15 27)) xs_o6_4_14) orr))
								(La1i
									(ax_mp (iani (mpbir (word_ltCongL (SUC 15)) (LT 16 27)) (xs_o6_4_15 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 16)) (LT 17 27)) xs_o6_4_16) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 17)) (LT 18 27)) xs_o6_4_17) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 18)) (LT 19 27)) xs_o6_4_18) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 19)) (LT 20 27)) xs_o6_4_19) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 20)) (LT 21 27)) xs_o6_4_20) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 21)) (LT 22 27)) xs_o6_4_21) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 22)) (LT 23 27)) xs_o6_4_22) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 23)) (LT 24 27)) xs_o6_4_23) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 24)) (LT 25 27)) xs_o6_4_24) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 25)) (LT 26 27)) xs_o6_4_25) orr))
								(La1i (ax_mp (iani (SUC 26) xs_o6_4_26) orl))))))))
		(theorem F xs_g6_5 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o6_5_0))
		(theorem F xs_gl6_0 () #"bk_gl xs_L (Tb0 (Tb1 (Tb1 mz))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d6_0_0)) (xi_nBrO (ISS (ir_fTable (fe_hBT) (ir_tWord (ir_w1)))) (ISS (cz)) xs_s6_1_0))
									mEqId) orl))))))
		(theorem F xs_gl6_1 () #"bk_gl xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d6_1_0)) (xi_nBrO (ISS (ir_fConst64 (ms (ms (ms (mz)))))) (ISS (cz)) xs_s6_2_0))
									mEqId) orl))))))
		(theorem F xs_gl6_2 () #"bk_gl xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d6_2_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s6_3_0))
									mEqId) orl))))))
		(theorem F xs_gl6_3 () #"bk_gl xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d6_3_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w1)))) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s6_4_0))
									mEqId) orl))))))
		(theorem F xs_gl6_4 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(xi_glUniq xs_glen6_4))
		(theorem F xs_gl6_5 () #"bk_gl xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d6_5_0)) (xi_nBrO (ISS (ir_fConst1 (c1))) (ISS (cz)) xs_s6_6_0))
									mEqId) orl))))))
		(theorem F xs_gl6_6 () #"bk_gl xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp (iani (mt (bi1i (xi_k_bk_isBr_0 xs_d6_6_0)) (xi_nBrX (ISS (cz)))) mEqId) orl))))))
		(theorem F xs_ch6 () #"bk_chain xs_L (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 6)
							(iani xs_iend6_6_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb1 (mz)))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb1 (mz)))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb0 (Tb1 (Tb1 (mz)))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop6_0_0 orl) orl) (ax_mp (ax_mp xs_iop6_1_0 orl) orl)
									(ax_mp (ax_mp xs_iop6_2_0 orl) orl) (ax_mp (ax_mp xs_iop6_3_0 orl) orl)
									(ax_mp xs_ibr6_4_0 orr) (ax_mp (ax_mp xs_iop6_5_0 orl) orl))))))))
		(theorem F xs_nsp6 () #"bk_n xs_L (Tb0 (Tb1 (Tb1 mz))) = (Tb0 (Tb1 (Tb1 mz)))"
			'(xi_nUniq xs_ch6))
		(theorem F xs_G6 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb1 (Tb1 mz))) m -> bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 (mz)))) (cv m)) (xs_g6_0 sBT) xs_g6_1
						xs_g6_2 xs_g6_3 (xs_g6_4 sBT) xs_g6_5))))
		(theorem F xs_B6 ((BT class) (sBT #"ir_isSet BT")) #"bk_blockOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 6) (GS 6) xs_s6_0_0 xs_at6 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch6 xs_o6_6_0
							(xs_G6 sBT))))))
		# Block 7: `ws_xArm`
		(def F xs_n7_8_0 () class
			#"ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n1 cz))))")
		(theorem F xs_s7_8_0 () #"ir_isSet xs_n7_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n1) (cz)))))))))))
		(def F xs_n7_7_0 () class #"ir_op (ir_fAddr ws_xCond fe_S0) cz xs_n7_8_0")
		(theorem F xs_s7_7_0 () #"ir_isSet xs_n7_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xCond) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s7_8_0))))))
		(def F xs_n7_6_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n5 (ir_pair cz cz)) xs_n7_7_0")
		(theorem F xs_s7_6_0 () #"ir_isSet xs_n7_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s7_7_0))))))
		(def F xs_n7_5_0 () class #"ir_op (ir_fConst64 c1) cz xs_n7_6_0")
		(theorem F xs_s7_5_0 () #"ir_isSet xs_n7_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s7_6_0))))))
		(def F xs_n7_4_0 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n3 (ir_pair ir_n4 (ir_pair cz cz))) xs_n7_5_0")
		(theorem F xs_s7_4_0 () #"ir_isSet xs_n7_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (ir_n4) (ir_pair (cz) (cz)))))
								xs_s7_5_0))))))
		(def F xs_n7_3_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) xs_n7_4_0")
		(theorem F xs_s7_3_0 () #"ir_isSet xs_n7_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s7_4_0))))))
		(def F xs_n7_2_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n3 (ir_pair cz cz)) xs_n7_3_0")
		(theorem F xs_s7_2_0 () #"ir_isSet xs_n7_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s7_3_0))))))
		(def F xs_n7_1_0 () class #"ir_op (ir_fConst64 mz) cz xs_n7_2_0")
		(theorem F xs_s7_1_0 () #"ir_isSet xs_n7_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (mz))) (ir_pairIsSet (ISS (cz)) xs_s7_2_0))))))
		(def F xs_n7_0_0 () class #"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz xs_n7_1_0")
		(theorem F xs_s7_0_0 () #"ir_isSet xs_n7_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s7_1_0))))))
		(theorem F xs_sig7 () #"bk_sig xs_L (Tb1 (Tb1 (Tb1 mz))) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 7) (GS 7) (BS 7) xs_at7))))
		(theorem F xs_k7 () #"bk_k xs_L (Tb1 (Tb1 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig7 xs_sl_fe_S0))
		(theorem F xs_d7_0_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) mz mz = xs_n7_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 7) (GS 7) xs_s7_0_0 xs_at7) xs_s7_0_0))))
		(theorem F xs_iop7_0_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d7_0_0)
						(xi_isOpI (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s7_1_0)))))
		(theorem F xs_d7_1_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz) mz = xs_n7_1_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s7_1_0 xs_d7_0_0))))
		(theorem F xs_iop7_1_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d7_1_0)
						(xi_isOpI (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s7_2_0)))))
		(theorem F xs_d7_2_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz = xs_n7_2_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s7_2_0 xs_d7_1_0))))
		(theorem F xs_iop7_2_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d7_2_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s7_3_0)))))
		(theorem F xs_d7_3_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz = xs_n7_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 2) (SUC 2) (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz))))
						xs_s7_3_0 xs_d7_2_0))))
		(theorem F xs_iop7_3_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d7_3_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s7_4_0)))))
		(theorem F xs_d7_4_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n7_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s7_4_0 xs_d7_3_0))))
		(theorem F xs_ieff7_4_0 () #"bk_isEff (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d7_4_0)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n3) (ir_pair (ir_n4) (ir_pair (cz) (cz))))) xs_s7_5_0)))))
		(theorem F xs_nop7_4_0 () #"~ bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d7_4_0))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n3) (ir_pair (ir_n4) (ir_pair (cz) (cz))))) xs_s7_5_0)))))
		(theorem F xs_d7_5_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n7_5_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 4) (SUC 4) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n3) (ir_pair (ir_n4) (ir_pair (cz) (cz))))) xs_s7_5_0 xs_d7_4_0))))
		(theorem F xs_iop7_5_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d7_5_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s7_6_0)))))
		(theorem F xs_d7_6_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n7_6_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s7_6_0 xs_d7_5_0))))
		(theorem F xs_iop7_6_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d7_6_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s7_7_0)))))
		(theorem F xs_d7_7_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n7_7_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 6) (SUC 6) (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz))))
						xs_s7_7_0 xs_d7_6_0))))
		(theorem F xs_iop7_7_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d7_7_0)
						(xi_isOpI (ISS (ir_fAddr (ws_xCond) (fe_S0))) (ISS (cz)) xs_s7_8_0)))))
		(theorem F xs_d7_8_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n7_8_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 7) (SUC 7) (ISS (ir_fAddr (ws_xCond) (fe_S0))) (ISS (cz)) xs_s7_8_0
						xs_d7_7_0))))
		(theorem F xs_iend7_8_0 ()
			#"bk_isEnd (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d7_8_0)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n1) (cz)))))))))))
		(theorem F xs_e7_0_0 () #"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k7))))
		(theorem F xs_r7_0_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) mz mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s7_1_0 xs_d7_0_0))))
		(theorem F xs_e7_1_0 () #"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop7_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e7_0_0) (SUC 4)))))))
		(theorem F xs_r7_1_0 () #"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (mz)) (ISS (cz)) xs_s7_2_0 xs_d7_1_0))))
		(theorem F xs_e7_2_0 () #"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop7_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e7_1_0) (SUC 5)))))))
		(theorem F xs_r7_2_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s7_3_0 xs_d7_2_0))))
		(theorem F xs_e7_3_0 () #"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop7_2_0 (ax_mp (NAT 2) bkS_enOpS))
							(Teqtr (Tsuceq xs_e7_2_0) (SUC 6)))))))
		(theorem F xs_r7_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz))))
						xs_s7_4_0 xs_d7_3_0))))
		(theorem F xs_e7_4_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop7_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e7_3_0) (SUC 7)))))))
		(theorem F xs_e7_5_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_nop7_4_0 (ax_mp (NAT 4) bkS_enKeepS)) xs_e7_4_0)))))
		(theorem F xs_r7_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s7_6_0 xs_d7_5_0))))
		(theorem F xs_e7_6_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop7_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e7_5_0) (SUC 8)))))))
		(theorem F xs_r7_6_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s7_7_0 xs_d7_6_0))))
		(theorem F xs_e7_7_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_iop7_6_0 (ax_mp (NAT 6) bkS_enOpS))
							(Teqtr (Tsuceq xs_e7_6_0) (SUC 9)))))))
		(theorem F xs_r7_7_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xCond)) (ISS (fe_S0)) (ISS (cz)) xs_s7_8_0 xs_d7_7_0))))
		(theorem F xs_e7_8_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop7_7_0 (ax_mp (NAT 7) bkS_enOpS))
							(Teqtr (Tsuceq xs_e7_7_0) (SUC 10)))))))
		(theorem F xs_o7_0_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) xs_s7_1_0 (NAT 0)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 0 9)) (xs_th0 sBT) (xs_te0 sBT) xs_d7_0_0
							(xs_ltFs xs_e7_0_0 (LT 4 64))) orl))))
		(theorem F xs_o7_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (mz)) xs_s7_2_0 xs_d7_1_0 (xs_ltFs xs_e7_1_0 (LT 5 64))
							(CLT (mz) 18446744073709551616)) orl))))
		(theorem F xs_o7_2_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n3)) (ISS (cz)) xs_s7_3_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d7_2_0 (xs_ltFs xs_e7_2_0 (LT 6 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e7_2_0 (LT 3 6)
								(xs_tyP (NAT 1) (LT 1 4) xs_k7 xs_e7_2_0 (Teqtr (ADD 6 1) (Teqcom (ADD 3 4))) (mpbir (xi_k_bk_nth_0 xs_sig7) xs_sn_fe_S0_1)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e7_2_0 (LT 0 6)
								(xs_tyS (NAT 1) (LT 1 2) xs_r7_1_0 xs_e7_1_0 xs_e7_2_0 (ADD1 5 0)))) orl))))
		(theorem F xs_o7_3_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (ir_n2)) (ISS (cz)) xs_s7_4_0 xs_d7_3_0
							(xs_ltFs xs_e7_3_0 (LT 7 64))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e7_3_0 (LT 2 7)
								(xs_tyS (NAT 0) (LT 0 3) xs_r7_0_0 xs_e7_0_0 xs_e7_3_0 (ADD1 4 2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e7_3_0 (LT 0 7)
								(xs_tyS (NAT 2) (LT 2 3) xs_r7_2_0 xs_e7_2_0 xs_e7_3_0 (ADD1 6 0)))) orl))))
		(theorem F xs_o7_4_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n3)) (ISS (ir_n4)) (ISS (cz)) xs_s7_5_0
							xs_d7_4_0
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e7_4_0 (LT 3 8)
								(xs_tyS (NAT 0) (LT 0 4) xs_r7_0_0 xs_e7_0_0 xs_e7_4_0 (ADD1 4 3)))
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e7_4_0 (LT 4 8)
								(xs_tyP (NAT 0) (LT 0 4) xs_k7 xs_e7_4_0 (Teqtr (ADD 8 0) (Teqcom (ADD 4 4))) (mpbir (xi_k_bk_nth_0 xs_sig7) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e7_4_0 (LT 0 8)
								(xs_tyS (NAT 3) (LT 3 4) xs_r7_3_0 xs_e7_3_0 xs_e7_4_0 (ADD1 7 0)))) orr))))
		(theorem F xs_o7_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s7_6_0 xs_d7_5_0 (xs_ltFs xs_e7_5_0 (LT 8 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o7_6_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n5)) (ISS (cz)) xs_s7_7_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d7_6_0 (xs_ltFs xs_e7_6_0 (LT 9 64))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e7_6_0 (LT 5 9)
								(xs_tyP (NAT 0) (LT 0 4) xs_k7 xs_e7_6_0 (Teqtr (ADD 9 0) (Teqcom (ADD 5 4))) (mpbir (xi_k_bk_nth_0 xs_sig7) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e7_6_0 (LT 0 9)
								(xs_tyS (NAT 5) (LT 5 6) xs_r7_5_0 xs_e7_5_0 xs_e7_6_0 (ADD1 8 0)))) orl))))
		(theorem F xs_o7_7_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xCond)) (ISS (fe_S0)) xs_s7_8_0 (BS 8) (NAT 8)
							(mpbir (ordLtCongR xs_nb) (LT 8 14)) xs_at8 xs_d7_7_0
							(xs_ltFs xs_e7_7_0 (LT 10 64))) orl))))
		(theorem F xs_q7_8_0_0 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n1 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n1)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e7_8_0 (LT 10 11)
								(xs_tyP (NAT 3) (LT 3 4) xs_k7 xs_e7_8_0 (Teqtr (ADD 11 3) (Teqcom (ADD 10 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig7) xs_sn_fe_S0_3))))))))
		(theorem F xs_q7_8_0_1 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n1 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n9)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n1)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e7_8_0 (LT 9 11)
								(xs_tyP (NAT 2) (LT 2 4) xs_k7 xs_e7_8_0 (Teqtr (ADD 11 2) (Teqcom (ADD 9 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig7) xs_sn_fe_S0_2))))))))
		(theorem F xs_q7_8_0_2 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n1 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n1)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e7_8_0 (LT 8 11)
								(xs_tyP (NAT 1) (LT 1 4) xs_k7 xs_e7_8_0 (Teqtr (ADD 11 1) (Teqcom (ADD 8 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig7) xs_sn_fe_S0_1))))))))
		(theorem F xs_q7_8_0_3 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n1 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n1))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n1)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e7_8_0 (LT 1 11)
								(xs_tyS (NAT 6) (LT 6 8) xs_r7_6_0 xs_e7_6_0 xs_e7_8_0 (ADD1 9 1))))))))
		(theorem F xs_o7_8_0 () #"bk_endOk xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n1) (cz))))))
							(ISS (fe_S0)) xs_d7_8_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e7_8_0 (LT 0 11)
								(xs_tyS (NAT 7) (LT 7 8) xs_r7_7_0 xs_e7_7_0 xs_e7_8_0 (ADD1 10 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n10) (ir_n9) (ir_n8) (ir_n1))))
							(xs_nfs xs_e7_8_0 xs_slen_fe_S0 (ADD 11 4) (NAT 15) (LT 15 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb1 (Tb1 (Tb1 (mz)))) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (mz) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n1) (cz))))) (fe_S0) (cv t)) xs_q7_8_0_0 xs_q7_8_0_1 xs_q7_8_0_2 xs_q7_8_0_3))))))))
		(theorem F xs_g7_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) mz"
			'(xs_grpMid (xs_o7_0_0 sBT)))
		(theorem F xs_g7_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz)"
			'(xs_grpMid xs_o7_1_0))
		(theorem F xs_g7_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz))"
			'(xs_grpMid xs_o7_2_0))
		(theorem F xs_g7_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o7_3_0))
		(theorem F xs_g7_4 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o7_4_0))
		(theorem F xs_g7_5 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o7_5_0))
		(theorem F xs_g7_6 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o7_6_0))
		(theorem F xs_g7_7 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o7_7_0))
		(theorem F xs_gl7_0 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_0_0)) (xi_nBrO (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s7_1_0))
									mEqId) orl))))))
		(theorem F xs_gl7_1 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_1_0)) (xi_nBrO (ISS (ir_fConst64 (mz))) (ISS (cz)) xs_s7_2_0))
									mEqId) orl))))))
		(theorem F xs_gl7_2 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_2_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s7_3_0))
									mEqId) orl))))))
		(theorem F xs_gl7_3 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_3_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s7_4_0))
									mEqId) orl))))))
		(theorem F xs_gl7_4 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_4_0)) (xi_nBrE (ISS (ir_eSet (ir_tWord (ir_w64)))) (ISS (ir_pair (ir_n3) (ir_pair (ir_n4) (ir_pair (cz) (cz))))) xs_s7_5_0))
									mEqId) orl))))))
		(theorem F xs_gl7_5 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_5_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s7_6_0))
									mEqId) orl))))))
		(theorem F xs_gl7_6 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_6_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s7_7_0))
									mEqId) orl))))))
		(theorem F xs_gl7_7 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_7_0)) (xi_nBrO (ISS (ir_fAddr (ws_xCond) (fe_S0))) (ISS (cz)) xs_s7_8_0))
									mEqId) orl))))))
		(theorem F xs_gl7_8 () #"bk_gl xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d7_8_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n1) (cz))))))))
									mEqId) orl))))))
		(theorem F xs_ch7 () #"bk_chain xs_L (Tb1 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 8)
							(iani xs_iend7_8_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb1 (mz)))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb1 (Tb1 (Tb1 (mz)))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb1 (Tb1 (Tb1 (mz)))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop7_0_0 orl) orl) (ax_mp (ax_mp xs_iop7_1_0 orl) orl)
									(ax_mp (ax_mp xs_iop7_2_0 orl) orl) (ax_mp (ax_mp xs_iop7_3_0 orl) orl)
									(ax_mp (ax_mp xs_ieff7_4_0 orr) orl) (ax_mp (ax_mp xs_iop7_5_0 orl) orl)
									(ax_mp (ax_mp xs_iop7_6_0 orl) orl) (ax_mp (ax_mp xs_iop7_7_0 orl) orl))))))))
		(theorem F xs_nsp7 () #"bk_n xs_L (Tb1 (Tb1 (Tb1 mz))) = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xi_nUniq xs_ch7))
		(theorem F xs_G7 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb0 (Tb0 (Tb1 mz)))) m -> bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 (mz)))) (cv m)) (xs_g7_0 sBT) xs_g7_1
						xs_g7_2 xs_g7_3 xs_g7_4 xs_g7_5 xs_g7_6 xs_g7_7))))
		(theorem F xs_B7 ((BT class) (sBT #"ir_isSet BT")) #"bk_blockOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 7) (GS 7) xs_s7_0_0 xs_at7 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch7 xs_o7_8_0
							(xs_G7 sBT))))))
		# Block 8: `ws_xCond`
		(def F xs_n8_6_2 () class
			#"ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz))))")
		(theorem F xs_s8_6_2 () #"ir_isSet xs_n8_6_2"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz)))))))))))
		(def F xs_n8_6_1 () class #"ir_op (ir_fAddr ws_xSeven fe_S0) cz xs_n8_6_2")
		(theorem F xs_s8_6_1 () #"ir_isSet xs_n8_6_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xSeven) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s8_6_2))))))
		(def F xs_n8_8_0 () class
			#"ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz))))")
		(theorem F xs_s8_8_0 () #"ir_isSet xs_n8_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz)))))))))))
		(def F xs_n8_7_0 () class #"ir_op (ir_fAddr (fe_brCode mz ws_xSeven) fe_S0) cz xs_n8_8_0")
		(theorem F xs_s8_7_0 () #"ir_isSet xs_n8_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_brCode (mz) (ws_xSeven)) (fe_S0)))
							(ir_pairIsSet (ISS (cz)) xs_s8_8_0))))))
		(def F xs_n8_6_0 () class #"ir_br cz xs_n8_6_1 xs_n8_7_0")
		(theorem F xs_s8_6_0 () #"ir_isSet xs_n8_6_0"
			(mm1-proof
				(xf-pf '(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s8_6_1 xs_s8_7_0))))))
		(def F xs_n8_5_0 () class #"ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) xs_n8_6_0")
		(theorem F xs_s8_5_0 () #"ir_isSet xs_n8_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fEq64))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s8_6_0))))))
		(def F xs_n8_4_0 () class #"ir_op (ir_fConst64 cz) cz xs_n8_5_0")
		(theorem F xs_s8_4_0 () #"ir_isSet xs_n8_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (cz))) (ir_pairIsSet (ISS (cz)) xs_s8_5_0))))))
		(def F xs_n8_3_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair ir_n2 (ir_pair cz cz)) xs_n8_4_0")
		(theorem F xs_s8_3_0 () #"ir_isSet xs_n8_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s8_4_0))))))
		(def F xs_n8_2_0 () class #"ir_op ir_fSub64 (ir_pair ir_n2 (ir_pair cz cz)) xs_n8_3_0")
		(theorem F xs_s8_2_0 () #"ir_isSet xs_n8_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s8_3_0))))))
		(def F xs_n8_1_0 () class #"ir_op (ir_fConst64 c1) cz xs_n8_2_0")
		(theorem F xs_s8_1_0 () #"ir_isSet xs_n8_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s8_2_0))))))
		(def F xs_n8_0_0 () class #"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz xs_n8_1_0")
		(theorem F xs_s8_0_0 () #"ir_isSet xs_n8_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s8_1_0))))))
		(theorem F xs_sig8 () #"bk_sig xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 8) (GS 8) (BS 8) xs_at8))))
		(theorem F xs_k8 () #"bk_k xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig8 xs_sl_fe_S0))
		(theorem F xs_d8_0_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz mz = xs_n8_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 8) (GS 8) xs_s8_0_0 xs_at8) xs_s8_0_0))))
		(theorem F xs_iop8_0_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d8_0_0)
						(xi_isOpI (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s8_1_0)))))
		(theorem F xs_d8_1_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz = xs_n8_1_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s8_1_0 xs_d8_0_0))))
		(theorem F xs_iop8_1_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d8_1_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s8_2_0)))))
		(theorem F xs_d8_2_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = xs_n8_2_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s8_2_0 xs_d8_1_0))))
		(theorem F xs_iop8_2_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d8_2_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s8_3_0)))))
		(theorem F xs_d8_3_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = xs_n8_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 2) (SUC 2) (ISS (ir_fSub64)) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz))))
						xs_s8_3_0 xs_d8_2_0))))
		(theorem F xs_iop8_3_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d8_3_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s8_4_0)))))
		(theorem F xs_d8_4_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n8_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s8_4_0 xs_d8_3_0))))
		(theorem F xs_iop8_4_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d8_4_0)
						(xi_isOpI (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s8_5_0)))))
		(theorem F xs_d8_5_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n8_5_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s8_5_0 xs_d8_4_0))))
		(theorem F xs_iop8_5_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d8_5_0)
						(xi_isOpI (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s8_6_0)))))
		(theorem F xs_d8_6_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n8_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz))))
						xs_s8_6_0 xs_d8_5_0))))
		(theorem F xs_ibr8_6_0 () #"bk_isBr (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof (xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d8_6_0) (xi_isBrI (ISS (cz)) xs_s8_6_1 xs_s8_7_0)))))
		(theorem F xs_nop8_6_0 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d8_6_0)) (xi_nOpB (ISS (cz)) xs_s8_6_1 xs_s8_7_0)))))
		(theorem F xs_d8_6_1 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = xs_n8_6_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s8_7_0 xs_s8_6_1 xs_d8_6_0))))
		(theorem F xs_iop8_6_1 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d8_6_1)
						(xi_isOpI (ISS (ir_fAddr (ws_xSeven) (fe_S0))) (ISS (cz)) xs_s8_6_2)))))
		(theorem F xs_d8_6_2 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) = xs_n8_6_2"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 1) (SUC 1) (ISS (ir_fAddr (ws_xSeven) (fe_S0))) (ISS (cz)) xs_s8_6_2
						xs_d8_6_1))))
		(theorem F xs_iend8_6_2 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d8_6_2)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz)))))))))))
		(theorem F xs_d8_7_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n8_7_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 6) (SUC 6) (ISS (cz)) xs_s8_6_1 xs_s8_7_0 xs_d8_6_0))))
		(theorem F xs_iop8_7_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d8_7_0)
						(xi_isOpI (ISS (ir_fAddr (fe_brCode (mz) (ws_xSeven)) (fe_S0))) (ISS (cz)) xs_s8_8_0)))))
		(theorem F xs_d8_8_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n8_8_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 7) (SUC 7) (ISS (ir_fAddr (fe_brCode (mz) (ws_xSeven)) (fe_S0)))
						(ISS (cz)) xs_s8_8_0 xs_d8_7_0))))
		(theorem F xs_iend8_8_0 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d8_8_0)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz)))))))))))
		(theorem F xs_e8_0_0 () #"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k8))))
		(theorem F xs_r8_0_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s8_1_0 xs_d8_0_0))))
		(theorem F xs_e8_1_0 () #"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop8_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e8_0_0) (SUC 4)))))))
		(theorem F xs_r8_1_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s8_2_0 xs_d8_1_0))))
		(theorem F xs_e8_2_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop8_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e8_1_0) (SUC 5)))))))
		(theorem F xs_r8_2_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resSub (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s8_3_0 xs_d8_2_0))))
		(theorem F xs_e8_3_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop8_2_0 (ax_mp (NAT 2) bkS_enOpS))
							(Teqtr (Tsuceq xs_e8_2_0) (SUC 6)))))))
		(theorem F xs_r8_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz))))
						xs_s8_4_0 xs_d8_3_0))))
		(theorem F xs_e8_4_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop8_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e8_3_0) (SUC 7)))))))
		(theorem F xs_r8_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (cz)) (ISS (cz)) xs_s8_5_0 xs_d8_4_0))))
		(theorem F xs_e8_5_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop8_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e8_4_0) (SUC 8)))))))
		(theorem F xs_r8_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resEq (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s8_6_0 xs_d8_5_0))))
		(theorem F xs_e8_6_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop8_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e8_5_0) (SUC 9)))))))
		(theorem F xs_e8_6_1 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop8_6_0 (ax_mp (NAT 0) (ax_mp (NAT 6) bkS_enKeepT))) xs_e8_6_0)))))
		(theorem F xs_r8_6_1 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xSeven)) (ISS (fe_S0)) (ISS (cz)) xs_s8_6_2 xs_d8_6_1))))
		(theorem F xs_e8_6_2 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop8_6_1 (ax_mp (NAT 1) (ax_mp (NAT 6) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e8_6_1) (SUC 10)))))))
		(theorem F xs_e8_7_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_nop8_6_0 (ax_mp (NAT 6) bkS_enKeepS)) xs_e8_6_0)))))
		(theorem F xs_r8_7_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz) (ir_tCode fe_S0)"
			(mm1-proof
				(xf-pf
					'(xs_resAddr (ISS (fe_brCode (mz) (ws_xSeven))) (ISS (fe_S0)) (ISS (cz)) xs_s8_8_0
						xs_d8_7_0))))
		(theorem F xs_e8_8_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop8_7_0 (ax_mp (NAT 7) bkS_enOpS))
							(Teqtr (Tsuceq xs_e8_7_0) (SUC 10)))))))
		(theorem F xs_o8_0_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) xs_s8_1_0 (NAT 0)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 0 9)) (xs_th0 sBT) (xs_te0 sBT) xs_d8_0_0
							(xs_ltFs xs_e8_0_0 (LT 4 64))) orl))))
		(theorem F xs_o8_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s8_2_0 xs_d8_1_0 (xs_ltFs xs_e8_1_0 (LT 5 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o8_2_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n2)) (ISS (cz)) xs_s8_3_0 (ax_mp mEqId orr)
							xs_d8_2_0 (xs_ltFs xs_e8_2_0 (LT 6 64))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e8_2_0 (LT 2 6)
								(xs_tyP (NAT 0) (LT 0 4) xs_k8 xs_e8_2_0 (Teqtr (ADD 6 0) (Teqcom (ADD 2 4))) (mpbir (xi_k_bk_nth_0 xs_sig8) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e8_2_0 (LT 0 6)
								(xs_tyS (NAT 1) (LT 1 2) xs_r8_1_0 xs_e8_1_0 xs_e8_2_0 (ADD1 5 0)))) orl))))
		(theorem F xs_o8_3_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (ir_n2)) (ISS (cz)) xs_s8_4_0 xs_d8_3_0
							(xs_ltFs xs_e8_3_0 (LT 7 64))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e8_3_0 (LT 2 7)
								(xs_tyS (NAT 0) (LT 0 3) xs_r8_0_0 xs_e8_0_0 xs_e8_3_0 (ADD1 4 2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e8_3_0 (LT 0 7)
								(xs_tyS (NAT 2) (LT 2 3) xs_r8_2_0 xs_e8_2_0 xs_e8_3_0 (ADD1 6 0)))) orl))))
		(theorem F xs_o8_4_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (cz)) xs_s8_5_0 xs_d8_4_0 (xs_ltFs xs_e8_4_0 (LT 8 64))
							(CLT (cz) 18446744073709551616)) orl))))
		(theorem F xs_o8_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fEq64)) (ISS (ir_n1)) (ISS (cz)) xs_s8_6_0
							(ax_mp (ax_mp mEqId orl) orl) xs_d8_5_0 (xs_ltFs xs_e8_5_0 (LT 9 64))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e8_5_0 (LT 1 9)
								(xs_tyS (NAT 3) (LT 3 5) xs_r8_3_0 xs_e8_3_0 xs_e8_5_0 (ADD1 7 1)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e8_5_0 (LT 0 9)
								(xs_tyS (NAT 4) (LT 4 5) xs_r8_4_0 xs_e8_4_0 xs_e8_5_0 (ADD1 8 0)))) orl))))
		(theorem F xs_o8_6_1 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xSeven)) (ISS (fe_S0)) xs_s8_6_2 (BS 9) (NAT 9)
							(mpbir (ordLtCongR xs_nb) (LT 9 14)) xs_at9 xs_d8_6_1
							(xs_ltFs xs_e8_6_1 (LT 10 64))) orl))))
		(theorem F xs_q8_6_2_0 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n4)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e8_6_2 (LT 10 11)
								(xs_tyP (NAT 3) (LT 3 4) xs_k8 xs_e8_6_2 (Teqtr (ADD 11 3) (Teqcom (ADD 10 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig8) xs_sn_fe_S0_3))))))))
		(theorem F xs_q8_6_2_1 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n9)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n4)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e8_6_2 (LT 9 11)
								(xs_tyP (NAT 2) (LT 2 4) xs_k8 xs_e8_6_2 (Teqtr (ADD 11 2) (Teqcom (ADD 9 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig8) xs_sn_fe_S0_2))))))))
		(theorem F xs_q8_6_2_2 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n4)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e8_6_2 (LT 8 11)
								(xs_tyP (NAT 1) (LT 1 4) xs_k8 xs_e8_6_2 (Teqtr (ADD 11 1) (Teqcom (ADD 8 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig8) xs_sn_fe_S0_1))))))))
		(theorem F xs_q8_6_2_3 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n4))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n4)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e8_6_2 (LT 4 11)
								(xs_tyS (NAT 2) (LT 2 6) xs_r8_2_0 xs_e8_2_0 xs_e8_6_2 (ADD1 6 4))))))))
		(theorem F xs_o8_6_2 ()
			#"bk_endOk xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz))))))
							(ISS (fe_S0)) xs_d8_6_2
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e8_6_2 (LT 0 11)
								(xs_tyT (NAT 1) (LT 1 2) xs_r8_6_1 xs_e8_6_1 xs_e8_6_2 (ADD1 10 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n10) (ir_n9) (ir_n8) (ir_n4))))
							(xs_nfs xs_e8_6_2 xs_slen_fe_S0 (ADD 11 4) (NAT 15) (LT 15 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (Tb0 (Tb1 (mz))) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz))))) (fe_S0) (cv t)) xs_q8_6_2_0 xs_q8_6_2_1 xs_q8_6_2_2 xs_q8_6_2_3))))))))
		(theorem F xs_o8_7_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_brCode (mz) (ws_xSeven))) (ISS (fe_S0)) xs_s8_8_0 (BS 10) (NAT 10)
							(mpbir (ordLtCongR xs_nb) (LT 10 14)) xs_at10 xs_d8_7_0
							(xs_ltFs xs_e8_7_0 (LT 10 64))) orl))))
		(theorem F xs_q8_8_0_0 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n4)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e8_8_0 (LT 10 11)
								(xs_tyP (NAT 3) (LT 3 4) xs_k8 xs_e8_8_0 (Teqtr (ADD 11 3) (Teqcom (ADD 10 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig8) xs_sn_fe_S0_3))))))))
		(theorem F xs_q8_8_0_1 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n9)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n4)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e8_8_0 (LT 9 11)
								(xs_tyP (NAT 2) (LT 2 4) xs_k8 xs_e8_8_0 (Teqtr (ADD 11 2) (Teqcom (ADD 9 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig8) xs_sn_fe_S0_2))))))))
		(theorem F xs_q8_8_0_2 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n4)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e8_8_0 (LT 8 11)
								(xs_tyP (NAT 1) (LT 1 4) xs_k8 xs_e8_8_0 (Teqtr (ADD 11 1) (Teqcom (ADD 8 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig8) xs_sn_fe_S0_1))))))))
		(theorem F xs_q8_8_0_3 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n4 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n4))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n4)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e8_8_0 (LT 4 11)
								(xs_tyS (NAT 2) (LT 2 8) xs_r8_2_0 xs_e8_2_0 xs_e8_8_0 (ADD1 6 4))))))))
		(theorem F xs_o8_8_0 () #"bk_endOk xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz))))))
							(ISS (fe_S0)) xs_d8_8_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e8_8_0 (LT 0 11)
								(xs_tyS (NAT 7) (LT 7 8) xs_r8_7_0 xs_e8_7_0 xs_e8_8_0 (ADD1 10 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n10) (ir_n9) (ir_n8) (ir_n4))))
							(xs_nfs xs_e8_8_0 xs_slen_fe_S0 (ADD 11 4) (NAT 15) (LT 15 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (mz) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz))))) (fe_S0) (cv t)) xs_q8_8_0_0 xs_q8_8_0_1 xs_q8_8_0_2 xs_q8_8_0_3))))))))
		(theorem F xs_g8_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			'(xs_grpMid (xs_o8_0_0 sBT)))
		(theorem F xs_g8_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			'(xs_grpMid xs_o8_1_0))
		(theorem F xs_g8_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz))"
			'(xs_grpMid xs_o8_2_0))
		(theorem F xs_g8_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o8_3_0))
		(theorem F xs_g8_4 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o8_4_0))
		(theorem F xs_g8_5 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o8_5_0))
		(theorem F xs_glen8_6 ()
			#"bk_glen xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr8_6_0 (NAT 3) (LT 1 3) (NAT 2) (SUC 2) xs_iend8_6_2
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))) (bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (ax_mp xs_iop8_6_1 orr) orl)) (La1i (ax_mp (ax_mp (SUC 2) orl) orl))))))))
		(theorem F xs_g8_6 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s8_6_1 xs_s8_7_0 (NAT 3) xs_d8_6_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e8_6_0 (LT 0 10)
								(xs_tyS (NAT 5) (LT 5 6) xs_r8_5_0 xs_e8_5_0 xs_e8_6_0 (ADD1 9 0)))
							(xs_nfs1 xs_e8_6_0 (NAT 10) (LT 10 64)) xs_glen8_6
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_endOk xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t))) (wa (paLT (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 1)) (LT 2 3)) xs_o8_6_1) orr))
								(La1i (ax_mp (iani (SUC 2) xs_o8_6_2) orl))))))))
		(theorem F xs_g8_7 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o8_7_0))
		(theorem F xs_gl8_0 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d8_0_0)) (xi_nBrO (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s8_1_0))
									mEqId) orl))))))
		(theorem F xs_gl8_1 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d8_1_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s8_2_0))
									mEqId) orl))))))
		(theorem F xs_gl8_2 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d8_2_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s8_3_0))
									mEqId) orl))))))
		(theorem F xs_gl8_3 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d8_3_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s8_4_0))
									mEqId) orl))))))
		(theorem F xs_gl8_4 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d8_4_0)) (xi_nBrO (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s8_5_0))
									mEqId) orl))))))
		(theorem F xs_gl8_5 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d8_5_0)) (xi_nBrO (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s8_6_0))
									mEqId) orl))))))
		(theorem F xs_gl8_6 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 (Tb1 mz))"
			'(xi_glUniq xs_glen8_6))
		(theorem F xs_gl8_7 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d8_7_0)) (xi_nBrO (ISS (ir_fAddr (fe_brCode (mz) (ws_xSeven)) (fe_S0))) (ISS (cz)) xs_s8_8_0))
									mEqId) orl))))))
		(theorem F xs_gl8_8 () #"bk_gl xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d8_8_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n4) (cz))))))))
									mEqId) orl))))))
		(theorem F xs_ch8 () #"bk_chain xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 8)
							(iani xs_iend8_8_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop8_0_0 orl) orl) (ax_mp (ax_mp xs_iop8_1_0 orl) orl)
									(ax_mp (ax_mp xs_iop8_2_0 orl) orl) (ax_mp (ax_mp xs_iop8_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop8_4_0 orl) orl) (ax_mp (ax_mp xs_iop8_5_0 orl) orl)
									(ax_mp xs_ibr8_6_0 orr) (ax_mp (ax_mp xs_iop8_7_0 orl) orl))))))))
		(theorem F xs_nsp8 () #"bk_n xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xi_nUniq xs_ch8))
		(theorem F xs_G8 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb0 (Tb0 (Tb1 mz)))) m -> bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv m)) (xs_g8_0 sBT)
						xs_g8_1 xs_g8_2 xs_g8_3 xs_g8_4 xs_g8_5 xs_g8_6 xs_g8_7))))
		(theorem F xs_B8 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_blockOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 8) (GS 8) xs_s8_0_0 xs_at8 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch8 xs_o8_8_0
							(xs_G8 sBT))))))
		# Block 9: `ws_xSeven`
		(def F xs_n9_6_0 () class
			#"ir_jmp cz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz))))")
		(theorem F xs_s9_6_0 () #"ir_isSet xs_n9_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))))))))))
		(def F xs_n9_5_0 () class #"ir_op (ir_fAddr ws_xRet fe_S0) cz xs_n9_6_0")
		(theorem F xs_s9_5_0 () #"ir_isSet xs_n9_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (ws_xRet) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s9_6_0))))))
		(def F xs_n9_4_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n3 (ir_pair cz cz)) xs_n9_5_0")
		(theorem F xs_s9_4_0 () #"ir_isSet xs_n9_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s9_5_0))))))
		(def F xs_n9_3_0 () class #"ir_op (ir_fConst64 c1) cz xs_n9_4_0")
		(theorem F xs_s9_3_0 () #"ir_isSet xs_n9_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s9_4_0))))))
		(def F xs_n9_2_0 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair cz cz))) xs_n9_3_0")
		(theorem F xs_s9_2_0 () #"ir_isSet xs_n9_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz)))))
								xs_s9_3_0))))))
		(def F xs_n9_1_0 () class #"ir_op (ir_fConst64 (pMul ws_n7 u100000000)) cz xs_n9_2_0")
		(theorem F xs_s9_1_0 () #"ir_isSet xs_n9_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (pMul (ws_n7) (u100000000))))
							(ir_pairIsSet (ISS (cz)) xs_s9_2_0))))))
		(def F xs_n9_0_0 () class #"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz xs_n9_1_0")
		(theorem F xs_s9_0_0 () #"ir_isSet xs_n9_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s9_1_0))))))
		(theorem F xs_sig9 () #"bk_sig xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 9) (GS 9) (BS 9) xs_at9))))
		(theorem F xs_k9 () #"bk_k xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig9 xs_sl_fe_S0))
		(theorem F xs_d9_0_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz mz = xs_n9_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 9) (GS 9) xs_s9_0_0 xs_at9) xs_s9_0_0))))
		(theorem F xs_iop9_0_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d9_0_0)
						(xi_isOpI (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s9_1_0)))))
		(theorem F xs_d9_1_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz = xs_n9_1_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s9_1_0 xs_d9_0_0))))
		(theorem F xs_iop9_1_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d9_1_0)
						(xi_isOpI (ISS (ir_fConst64 (pMul (ws_n7) (u100000000)))) (ISS (cz)) xs_s9_2_0)))))
		(theorem F xs_d9_2_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = xs_n9_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fConst64 (pMul (ws_n7) (u100000000)))) (ISS (cz))
						xs_s9_2_0 xs_d9_1_0))))
		(theorem F xs_ieff9_2_0 () #"bk_isEff (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d9_2_0)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz))))) xs_s9_3_0)))))
		(theorem F xs_nop9_2_0 () #"~ bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d9_2_0))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz))))) xs_s9_3_0)))))
		(theorem F xs_d9_3_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = xs_n9_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 2) (SUC 2) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz))))) xs_s9_3_0 xs_d9_2_0))))
		(theorem F xs_iop9_3_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d9_3_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s9_4_0)))))
		(theorem F xs_d9_4_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n9_4_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s9_4_0 xs_d9_3_0))))
		(theorem F xs_iop9_4_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d9_4_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s9_5_0)))))
		(theorem F xs_d9_5_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n9_5_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz))))
						xs_s9_5_0 xs_d9_4_0))))
		(theorem F xs_iop9_5_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d9_5_0)
						(xi_isOpI (ISS (ir_fAddr (ws_xRet) (fe_S0))) (ISS (cz)) xs_s9_6_0)))))
		(theorem F xs_d9_6_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n9_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fAddr (ws_xRet) (fe_S0))) (ISS (cz)) xs_s9_6_0
						xs_d9_5_0))))
		(theorem F xs_iend9_6_0 ()
			#"bk_isEnd (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d9_6_0)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))))))))))
		(theorem F xs_e9_0_0 () #"bk_en xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k9))))
		(theorem F xs_r9_0_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s9_1_0 xs_d9_0_0))))
		(theorem F xs_e9_1_0 () #"bk_en xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop9_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e9_0_0) (SUC 4)))))))
		(theorem F xs_r9_1_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (pMul (ws_n7) (u100000000))) (ISS (cz)) xs_s9_2_0 xs_d9_1_0))))
		(theorem F xs_e9_2_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop9_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e9_1_0) (SUC 5)))))))
		(theorem F xs_e9_3_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_nop9_2_0 (ax_mp (NAT 2) bkS_enKeepS)) xs_e9_2_0)))))
		(theorem F xs_r9_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s9_4_0 xs_d9_3_0))))
		(theorem F xs_e9_4_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop9_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e9_3_0) (SUC 6)))))))
		(theorem F xs_r9_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s9_5_0 xs_d9_4_0))))
		(theorem F xs_e9_5_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop9_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e9_4_0) (SUC 7)))))))
		(theorem F xs_r9_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (ws_xRet)) (ISS (fe_S0)) (ISS (cz)) xs_s9_6_0 xs_d9_5_0))))
		(theorem F xs_e9_6_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop9_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e9_5_0) (SUC 8)))))))
		(theorem F xs_o9_0_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) xs_s9_1_0 (NAT 0)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 0 9)) (xs_th0 sBT) (xs_te0 sBT) xs_d9_0_0
							(xs_ltFs xs_e9_0_0 (LT 4 64))) orl))))
		(theorem F xs_o9_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (pMul (ws_n7) (u100000000))) xs_s9_2_0 xs_d9_1_0
							(xs_ltFs xs_e9_1_0 (LT 5 64))
							(CLT (pMul (ws_n7) (u100000000)) 18446744073709551616)) orl))))
		(theorem F xs_o9_2_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n2)) (ISS (cz)) xs_s9_3_0
							xs_d9_2_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e9_2_0 (LT 1 6)
								(xs_tyS (NAT 0) (LT 0 2) xs_r9_0_0 xs_e9_0_0 xs_e9_2_0 (ADD1 4 1)))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e9_2_0 (LT 2 6)
								(xs_tyP (NAT 0) (LT 0 4) xs_k9 xs_e9_2_0 (Teqtr (ADD 6 0) (Teqcom (ADD 2 4))) (mpbir (xi_k_bk_nth_0 xs_sig9) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e9_2_0 (LT 0 6)
								(xs_tyS (NAT 1) (LT 1 2) xs_r9_1_0 xs_e9_1_0 xs_e9_2_0 (ADD1 5 0)))) orr))))
		(theorem F xs_o9_3_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s9_4_0 xs_d9_3_0 (xs_ltFs xs_e9_3_0 (LT 6 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o9_4_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n3)) (ISS (cz)) xs_s9_5_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d9_4_0 (xs_ltFs xs_e9_4_0 (LT 7 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e9_4_0 (LT 3 7)
								(xs_tyP (NAT 0) (LT 0 4) xs_k9 xs_e9_4_0 (Teqtr (ADD 7 0) (Teqcom (ADD 3 4))) (mpbir (xi_k_bk_nth_0 xs_sig9) xs_sn_fe_S0_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e9_4_0 (LT 0 7)
								(xs_tyS (NAT 3) (LT 3 4) xs_r9_3_0 xs_e9_3_0 xs_e9_4_0 (ADD1 6 0)))) orl))))
		(theorem F xs_o9_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (ws_xRet)) (ISS (fe_S0)) xs_s9_6_0 (BS 3) (NAT 3)
							(mpbir (ordLtCongR xs_nb) (LT 3 14)) xs_at3 xs_d9_5_0
							(xs_ltFs xs_e9_5_0 (LT 8 64))) orl))))
		(theorem F xs_q9_6_0_0 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n1)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e9_6_0 (LT 8 9)
								(xs_tyP (NAT 3) (LT 3 4) xs_k9 xs_e9_6_0 (Teqtr (ADD 9 3) (Teqcom (ADD 8 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig9) xs_sn_fe_S0_3))))))))
		(theorem F xs_q9_6_0_1 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n7)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n1)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e9_6_0 (LT 7 9)
								(xs_tyP (NAT 2) (LT 2 4) xs_k9 xs_e9_6_0 (Teqtr (ADD 9 2) (Teqcom (ADD 7 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig9) xs_sn_fe_S0_2))))))))
		(theorem F xs_q9_6_0_2 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n6))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n1)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e9_6_0 (LT 6 9)
								(xs_tyP (NAT 1) (LT 1 4) xs_k9 xs_e9_6_0 (Teqtr (ADD 9 1) (Teqcom (ADD 6 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig9) xs_sn_fe_S0_1))))))))
		(theorem F xs_q9_6_0_3 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n1 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n1))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n1)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e9_6_0 (LT 1 9)
								(xs_tyS (NAT 4) (LT 4 6) xs_r9_4_0 xs_e9_4_0 xs_e9_6_0 (ADD1 7 1))))))))
		(theorem F xs_o9_6_0 () #"bk_endOk xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz))))))
							(ISS (fe_S0)) xs_d9_6_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e9_6_0 (LT 0 9)
								(xs_tyS (NAT 5) (LT 5 6) xs_r9_5_0 xs_e9_5_0 xs_e9_6_0 (ADD1 8 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n8) (ir_n7) (ir_n6) (ir_n1))))
							(xs_nfs xs_e9_6_0 xs_slen_fe_S0 (ADD 9 4) (NAT 13) (LT 13 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (mz) (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz))))) (fe_S0) (cv t)) xs_q9_6_0_0 xs_q9_6_0_1 xs_q9_6_0_2 xs_q9_6_0_3))))))))
		(theorem F xs_g9_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz"
			'(xs_grpMid (xs_o9_0_0 sBT)))
		(theorem F xs_g9_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			'(xs_grpMid xs_o9_1_0))
		(theorem F xs_g9_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz))"
			'(xs_grpMid xs_o9_2_0))
		(theorem F xs_g9_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o9_3_0))
		(theorem F xs_g9_4 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o9_4_0))
		(theorem F xs_g9_5 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o9_5_0))
		(theorem F xs_gl9_0 () #"bk_gl xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d9_0_0)) (xi_nBrO (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s9_1_0))
									mEqId) orl))))))
		(theorem F xs_gl9_1 () #"bk_gl xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d9_1_0)) (xi_nBrO (ISS (ir_fConst64 (pMul (ws_n7) (u100000000)))) (ISS (cz)) xs_s9_2_0))
									mEqId) orl))))))
		(theorem F xs_gl9_2 () #"bk_gl xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d9_2_0)) (xi_nBrE (ISS (ir_eSet (ir_tWord (ir_w64)))) (ISS (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (cz) (cz))))) xs_s9_3_0))
									mEqId) orl))))))
		(theorem F xs_gl9_3 () #"bk_gl xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d9_3_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s9_4_0))
									mEqId) orl))))))
		(theorem F xs_gl9_4 () #"bk_gl xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d9_4_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s9_5_0))
									mEqId) orl))))))
		(theorem F xs_gl9_5 () #"bk_gl xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d9_5_0)) (xi_nBrO (ISS (ir_fAddr (ws_xRet) (fe_S0))) (ISS (cz)) xs_s9_6_0))
									mEqId) orl))))))
		(theorem F xs_gl9_6 () #"bk_gl xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d9_6_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n1) (cz))))))))
									mEqId) orl))))))
		(theorem F xs_ch9 () #"bk_chain xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 6)
							(iani xs_iend9_6_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop9_0_0 orl) orl) (ax_mp (ax_mp xs_iop9_1_0 orl) orl)
									(ax_mp (ax_mp xs_ieff9_2_0 orr) orl) (ax_mp (ax_mp xs_iop9_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop9_4_0 orl) orl) (ax_mp (ax_mp xs_iop9_5_0 orl) orl))))))))
		(theorem F xs_nsp9 () #"bk_n xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb1 (Tb1 mz)))"
			'(xi_nUniq xs_ch9))
		(theorem F xs_G9 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb1 (Tb1 mz))) m -> bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv m)) (xs_g9_0 sBT)
						xs_g9_1 xs_g9_2 xs_g9_3 xs_g9_4 xs_g9_5))))
		(theorem F xs_B9 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_blockOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 9) (GS 9) xs_s9_0_0 xs_at9 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch9 xs_o9_6_0
							(xs_G9 sBT))))))
		# Block 10: `(fe_brCode mz ws_xSeven)`
		(def F xs_n10_6_2 () class
			#"ir_jmp cz (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz))))")
		(theorem F xs_s10_6_2 () #"ir_isSet xs_n10_6_2"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz)))))))))))
		(def F xs_n10_6_1 () class #"ir_op (ir_fAddr fe_aRet fe_S0) cz xs_n10_6_2")
		(theorem F xs_s10_6_1 () #"ir_isSet xs_n10_6_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ir_pairIsSet (ISS (cz)) xs_s10_6_2))))))
		(def F xs_n10_8_5 () class
			#"ir_jmp cz (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n2 cz))))")
		(theorem F xs_s10_8_5 () #"ir_isSet xs_n10_8_5"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n2) (cz)))))))))))
		(def F xs_n10_8_4 () class
			#"ir_op (ir_fGet (ir_tCode fe_S0)) (ir_pair cz (ir_pair ir_n8 cz)) xs_n10_8_5")
		(theorem F xs_s10_8_4 () #"ir_isSet xs_n10_8_4"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n8) (cz)))) xs_s10_8_5))))))
		(def F xs_n10_8_3 () class #"ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz xs_n10_8_4")
		(theorem F xs_s10_8_3 () #"ir_isSet xs_n10_8_3"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (cz)) xs_s10_8_4))))))
		(def F xs_n10_8_2 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n6 cz)) xs_n10_8_3")
		(theorem F xs_s10_8_2 () #"ir_isSet xs_n10_8_2"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n6) (cz)))) xs_s10_8_3))))))
		(def F xs_n10_8_1 () class #"ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz xs_n10_8_2")
		(theorem F xs_s10_8_1 () #"ir_isSet xs_n10_8_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s10_8_2))))))
		(def F xs_n10_18_0 () class
			#"ir_jmp cz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz))))))))")
		(theorem F xs_s10_18_0 () #"ir_isSet xs_n10_18_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (ir_n3) (ir_pair (fe_i19) (ir_pair (fe_i14) (ir_pair (fe_i17) (ir_pair (ir_n1) (ir_pair (ir_n7) (ir_pair (ir_n5) (ir_pair (ir_n2) (cz)))))))))))))))
		(def F xs_n10_17_0 () class #"ir_op (ir_fAddr fe_aCp fe_sCp) cz xs_n10_18_0")
		(theorem F xs_s10_17_0 () #"ir_isSet xs_n10_17_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ir_pairIsSet (ISS (cz)) xs_s10_18_0))))))
		(def F xs_n10_16_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n3 (ir_pair ir_n5 cz)) xs_n10_17_0")
		(theorem F xs_s10_16_0 () #"ir_isSet xs_n10_16_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (ir_n5) (cz)))) xs_s10_17_0))))))
		(def F xs_n10_15_0 () class #"ir_op ir_fSub64 (ir_pair ir_n13 (ir_pair ir_n4 cz)) xs_n10_16_0")
		(theorem F xs_s10_15_0 () #"ir_isSet xs_n10_15_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n13) (ir_pair (ir_n4) (cz)))) xs_s10_16_0))))))
		(def F xs_n10_14_0 () class
			#"ir_op (ir_fGet (ir_tCode fe_S0)) (ir_pair cz (ir_pair ir_n10 cz)) xs_n10_15_0")
		(theorem F xs_s10_14_0 () #"ir_isSet xs_n10_14_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n10) (cz)))) xs_s10_15_0))))))
		(def F xs_n10_13_0 () class #"ir_op (ir_fTable fe_hC2 (ir_tCode fe_S0)) cz xs_n10_14_0")
		(theorem F xs_s10_13_0 () #"ir_isSet xs_n10_13_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (cz)) xs_s10_14_0))))))
		(def F xs_n10_12_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n8 cz)) xs_n10_13_0")
		(theorem F xs_s10_12_0 () #"ir_isSet xs_n10_12_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n8) (cz)))) xs_s10_13_0))))))
		(def F xs_n10_11_0 () class #"ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz xs_n10_12_0")
		(theorem F xs_s10_11_0 () #"ir_isSet xs_n10_11_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s10_12_0))))))
		(def F xs_n10_10_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n6 cz)) xs_n10_11_0")
		(theorem F xs_s10_10_0 () #"ir_isSet xs_n10_10_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n6) (cz)))) xs_s10_11_0))))))
		(def F xs_n10_9_0 () class #"ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz xs_n10_10_0")
		(theorem F xs_s10_9_0 () #"ir_isSet xs_n10_9_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s10_10_0))))))
		(def F xs_n10_8_0 () class #"ir_br cz xs_n10_8_1 xs_n10_9_0")
		(theorem F xs_s10_8_0 () #"ir_isSet xs_n10_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s10_8_1 xs_s10_9_0))))))
		(def F xs_n10_7_0 () class #"ir_op ir_fEq64 (ir_pair ir_n2 (ir_pair ir_n5 cz)) xs_n10_8_0")
		(theorem F xs_s10_7_0 () #"ir_isSet xs_n10_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fEq64))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (ir_n5) (cz)))) xs_s10_8_0))))))
		(def F xs_n10_6_0 () class #"ir_br cz xs_n10_6_1 xs_n10_7_0")
		(theorem F xs_s10_6_0 () #"ir_isSet xs_n10_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s10_6_1 xs_s10_7_0))))))
		(def F xs_n10_5_0 () class #"ir_op ir_fEq64 (ir_pair ir_n1 (ir_pair cz cz)) xs_n10_6_0")
		(theorem F xs_s10_5_0 () #"ir_isSet xs_n10_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fEq64))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s10_6_0))))))
		(def F xs_n10_4_0 () class #"ir_op (ir_fConst64 c2) cz xs_n10_5_0")
		(theorem F xs_s10_4_0 () #"ir_isSet xs_n10_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c2))) (ir_pairIsSet (ISS (cz)) xs_s10_5_0))))))
		(def F xs_n10_3_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n1 cz)) xs_n10_4_0")
		(theorem F xs_s10_3_0 () #"ir_isSet xs_n10_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s10_4_0))))))
		(def F xs_n10_2_0 () class #"ir_op (ir_fTable fe_hK (ir_tWord ir_w64)) cz xs_n10_3_0")
		(theorem F xs_s10_2_0 () #"ir_isSet xs_n10_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s10_3_0))))))
		(def F xs_n10_1_0 () class #"ir_op ir_fSub64 (ir_pair ir_n3 (ir_pair cz cz)) xs_n10_2_0")
		(theorem F xs_s10_1_0 () #"ir_isSet xs_n10_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s10_2_0))))))
		(def F xs_n10_0_0 () class #"ir_op (ir_fConst64 c1) cz xs_n10_1_0")
		(theorem F xs_s10_0_0 () #"ir_isSet xs_n10_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s10_1_0))))))
		(theorem F xs_sig10 () #"bk_sig xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 10) (GS 10) (BS 10) xs_at10))))
		(theorem F xs_k10 () #"bk_k xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig10 xs_sl_fe_S0))
		(theorem F xs_d10_0_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz mz = xs_n10_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 10) (GS 10) xs_s10_0_0 xs_at10) xs_s10_0_0))))
		(theorem F xs_iop10_0_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_0_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s10_1_0)))))
		(theorem F xs_d10_1_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz = xs_n10_1_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s10_1_0 xs_d10_0_0))))
		(theorem F xs_iop10_1_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_1_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s10_2_0)))))
		(theorem F xs_d10_2_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = xs_n10_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz))))
						xs_s10_2_0 xs_d10_1_0))))
		(theorem F xs_iop10_2_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_2_0)
						(xi_isOpI (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s10_3_0)))))
		(theorem F xs_d10_3_0 () #"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = xs_n10_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 2) (SUC 2) (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s10_3_0 xs_d10_2_0))))
		(theorem F xs_iop10_3_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_3_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s10_4_0)))))
		(theorem F xs_d10_4_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n10_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s10_4_0 xs_d10_3_0))))
		(theorem F xs_iop10_4_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_4_0)
						(xi_isOpI (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s10_5_0)))))
		(theorem F xs_d10_5_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n10_5_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s10_5_0 xs_d10_4_0))))
		(theorem F xs_iop10_5_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_5_0)
						(xi_isOpI (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s10_6_0)))))
		(theorem F xs_d10_6_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n10_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz))))
						xs_s10_6_0 xs_d10_5_0))))
		(theorem F xs_ibr10_6_0 ()
			#"bk_isBr (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d10_6_0) (xi_isBrI (ISS (cz)) xs_s10_6_1 xs_s10_7_0)))))
		(theorem F xs_nop10_6_0 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d10_6_0)) (xi_nOpB (ISS (cz)) xs_s10_6_1 xs_s10_7_0)))))
		(theorem F xs_d10_6_1 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = xs_n10_6_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s10_7_0 xs_s10_6_1 xs_d10_6_0))))
		(theorem F xs_iop10_6_1 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_6_1)
						(xi_isOpI (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ISS (cz)) xs_s10_6_2)))))
		(theorem F xs_d10_6_2 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) = xs_n10_6_2"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 1) (SUC 1) (ISS (ir_fAddr (fe_aRet) (fe_S0))) (ISS (cz)) xs_s10_6_2
						xs_d10_6_1))))
		(theorem F xs_iend10_6_2 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d10_6_2)
						(xi_isJmpI (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz)))))))))))
		(theorem F xs_d10_7_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n10_7_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 6) (SUC 6) (ISS (cz)) xs_s10_6_1 xs_s10_7_0 xs_d10_6_0))))
		(theorem F xs_iop10_7_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_7_0)
						(xi_isOpI (ISS (ir_fEq64)) (ISS (ir_pair (ir_n2) (ir_pair (ir_n5) (cz)))) xs_s10_8_0)))))
		(theorem F xs_d10_8_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n10_8_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 7) (SUC 7) (ISS (ir_fEq64))
						(ISS (ir_pair (ir_n2) (ir_pair (ir_n5) (cz)))) xs_s10_8_0 xs_d10_7_0))))
		(theorem F xs_ibr10_8_0 ()
			#"bk_isBr (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d10_8_0) (xi_isBrI (ISS (cz)) xs_s10_8_1 xs_s10_9_0)))))
		(theorem F xs_nop10_8_0 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d10_8_0)) (xi_nOpB (ISS (cz)) xs_s10_8_1 xs_s10_9_0)))))
		(theorem F xs_d10_8_1 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = xs_n10_8_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s10_9_0 xs_s10_8_1 xs_d10_8_0))))
		(theorem F xs_iop10_8_1 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_8_1)
						(xi_isOpI (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s10_8_2)))))
		(theorem F xs_d10_8_2 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) = xs_n10_8_2"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 1) (SUC 1) (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s10_8_2 xs_d10_8_1))))
		(theorem F xs_iop10_8_2 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_8_2)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n6) (cz)))) xs_s10_8_3)))))
		(theorem F xs_d10_8_3 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) = xs_n10_8_3"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 2) (SUC 2) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n6) (cz)))) xs_s10_8_3 xs_d10_8_2))))
		(theorem F xs_iop10_8_3 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_8_3)
						(xi_isOpI (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s10_8_4)))))
		(theorem F xs_d10_8_4 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) = xs_n10_8_4"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 3) (SUC 3) (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz))
						xs_s10_8_4 xs_d10_8_3))))
		(theorem F xs_iop10_8_4 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_8_4)
						(xi_isOpI (ISS (ir_fGet (ir_tCode (fe_S0))))
							(ISS (ir_pair (cz) (ir_pair (ir_n8) (cz)))) xs_s10_8_5)))))
		(theorem F xs_d10_8_5 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = xs_n10_8_5"
			(mm1-proof
				(xf-pf
					'(xi_nodeTO (NAT 4) (SUC 4) (ISS (ir_fGet (ir_tCode (fe_S0))))
						(ISS (ir_pair (cz) (ir_pair (ir_n8) (cz)))) xs_s10_8_5 xs_d10_8_4))))
		(theorem F xs_iend10_8_5 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d10_8_5)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n2) (cz)))))))))))
		(theorem F xs_d10_9_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n10_9_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 8) (SUC 8) (ISS (cz)) xs_s10_8_1 xs_s10_9_0 xs_d10_8_0))))
		(theorem F xs_iop10_9_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_9_0)
						(xi_isOpI (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s10_10_0)))))
		(theorem F xs_d10_10_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n10_10_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 9) (SUC 9) (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s10_10_0 xs_d10_9_0))))
		(theorem F xs_iop10_10_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_10_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n6) (cz)))) xs_s10_11_0)))))
		(theorem F xs_d10_11_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n10_11_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 10) (SUC 10) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n6) (cz)))) xs_s10_11_0 xs_d10_10_0))))
		(theorem F xs_iop10_11_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_11_0)
						(xi_isOpI (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s10_12_0)))))
		(theorem F xs_d10_12_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = xs_n10_12_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 11) (SUC 11) (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s10_12_0 xs_d10_11_0))))
		(theorem F xs_iop10_12_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_12_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n8) (cz)))) xs_s10_13_0)))))
		(theorem F xs_d10_13_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz = xs_n10_13_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 12) (SUC 12) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n8) (cz)))) xs_s10_13_0 xs_d10_12_0))))
		(theorem F xs_iop10_13_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_13_0)
						(xi_isOpI (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s10_14_0)))))
		(theorem F xs_d10_14_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz = xs_n10_14_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 13) (SUC 13) (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz))
						xs_s10_14_0 xs_d10_13_0))))
		(theorem F xs_iop10_14_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_14_0)
						(xi_isOpI (ISS (ir_fGet (ir_tCode (fe_S0))))
							(ISS (ir_pair (cz) (ir_pair (ir_n10) (cz)))) xs_s10_15_0)))))
		(theorem F xs_d10_15_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz = xs_n10_15_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 14) (SUC 14) (ISS (ir_fGet (ir_tCode (fe_S0))))
						(ISS (ir_pair (cz) (ir_pair (ir_n10) (cz)))) xs_s10_15_0 xs_d10_14_0))))
		(theorem F xs_iop10_15_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_15_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n13) (ir_pair (ir_n4) (cz))))
							xs_s10_16_0)))))
		(theorem F xs_d10_16_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz = xs_n10_16_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 15) (SUC 15) (ISS (ir_fSub64))
						(ISS (ir_pair (ir_n13) (ir_pair (ir_n4) (cz)))) xs_s10_16_0 xs_d10_15_0))))
		(theorem F xs_iop10_16_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_16_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (ir_n5) (cz)))) xs_s10_17_0)))))
		(theorem F xs_d10_17_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz = xs_n10_17_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 16) (SUC 16) (ISS (ir_fAdd64))
						(ISS (ir_pair (ir_n3) (ir_pair (ir_n5) (cz)))) xs_s10_17_0 xs_d10_16_0))))
		(theorem F xs_iop10_17_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d10_17_0)
						(xi_isOpI (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s10_18_0)))))
		(theorem F xs_d10_18_0 ()
			#"bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz = xs_n10_18_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 17) (SUC 17) (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s10_18_0
						xs_d10_17_0))))
		(theorem F xs_iend10_18_0 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d10_18_0)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (ir_n3) (ir_pair (fe_i19) (ir_pair (fe_i14) (ir_pair (fe_i17) (ir_pair (ir_n1) (ir_pair (ir_n7) (ir_pair (ir_n5) (ir_pair (ir_n2) (cz)))))))))))))))
		(theorem F xs_e10_0_0 () #"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k10))))
		(theorem F xs_r10_0_0 () #"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s10_1_0 xs_d10_0_0))))
		(theorem F xs_e10_1_0 () #"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop10_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_0_0) (SUC 4)))))))
		(theorem F xs_r10_1_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resSub (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s10_2_0 xs_d10_1_0))))
		(theorem F xs_e10_2_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop10_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_1_0) (SUC 5)))))))
		(theorem F xs_r10_2_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s10_3_0 xs_d10_2_0))))
		(theorem F xs_e10_3_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop10_2_0 (ax_mp (NAT 2) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_2_0) (SUC 6)))))))
		(theorem F xs_r10_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz))))
						xs_s10_4_0 xs_d10_3_0))))
		(theorem F xs_e10_4_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop10_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_3_0) (SUC 7)))))))
		(theorem F xs_r10_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c2)) (ISS (cz)) xs_s10_5_0 xs_d10_4_0))))
		(theorem F xs_e10_5_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop10_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_4_0) (SUC 8)))))))
		(theorem F xs_r10_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resEq (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s10_6_0 xs_d10_5_0))))
		(theorem F xs_e10_6_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop10_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_5_0) (SUC 9)))))))
		(theorem F xs_e10_6_1 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop10_6_0 (ax_mp (NAT 0) (ax_mp (NAT 6) bkS_enKeepT))) xs_e10_6_0)))))
		(theorem F xs_r10_6_1 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)) (ir_tCode fe_S0)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aRet)) (ISS (fe_S0)) (ISS (cz)) xs_s10_6_2 xs_d10_6_1))))
		(theorem F xs_e10_6_2 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop10_6_1 (ax_mp (NAT 1) (ax_mp (NAT 6) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e10_6_1) (SUC 10)))))))
		(theorem F xs_e10_7_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_nop10_6_0 (ax_mp (NAT 6) bkS_enKeepS)) xs_e10_6_0)))))
		(theorem F xs_r10_7_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w1)"
			(mm1-proof
				(xf-pf '(xs_resEq (ISS (ir_pair (ir_n2) (ir_pair (ir_n5) (cz)))) xs_s10_8_0 xs_d10_7_0))))
		(theorem F xs_e10_8_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop10_7_0 (ax_mp (NAT 7) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_7_0) (SUC 10)))))))
		(theorem F xs_e10_8_1 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop10_8_0 (ax_mp (NAT 0) (ax_mp (NAT 8) bkS_enKeepT))) xs_e10_8_0)))))
		(theorem F xs_r10_8_1 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s10_8_2 xs_d10_8_1))))
		(theorem F xs_e10_8_2 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop10_8_1 (ax_mp (NAT 1) (ax_mp (NAT 8) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e10_8_1) (SUC 11)))))))
		(theorem F xs_r10_8_2 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz))) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n6) (cz))))
						xs_s10_8_3 xs_d10_8_2))))
		(theorem F xs_e10_8_3 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop10_8_2 (ax_mp (NAT 2) (ax_mp (NAT 8) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e10_8_2) (SUC 12)))))))
		(theorem F xs_r10_8_3 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz))) (ir_tTable ir_w64 (ir_tCode fe_S0))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) (ISS (cz)) xs_s10_8_4 xs_d10_8_3))))
		(theorem F xs_e10_8_4 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop10_8_3 (ax_mp (NAT 3) (ax_mp (NAT 8) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e10_8_3) (SUC 13)))))))
		(theorem F xs_r10_8_4 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz)))) (ir_tCode fe_S0)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tCode (fe_S0))) (ISS (ir_pair (cz) (ir_pair (ir_n8) (cz))))
						xs_s10_8_5 xs_d10_8_4))))
		(theorem F xs_e10_8_5 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop10_8_4 (ax_mp (NAT 4) (ax_mp (NAT 8) bkS_enOpT)))
							(Teqtr (Tsuceq xs_e10_8_4) (SUC 14)))))))
		(theorem F xs_e10_9_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 8)))
						(Teqtr (ax_mp xs_nop10_8_0 (ax_mp (NAT 8) bkS_enKeepS)) xs_e10_8_0)))))
		(theorem F xs_r10_9_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s10_10_0 xs_d10_9_0))))
		(theorem F xs_e10_10_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 9)))
						(Teqtr (ax_mp xs_iop10_9_0 (ax_mp (NAT 9) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_9_0) (SUC 11)))))))
		(theorem F xs_r10_10_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n6) (cz))))
						xs_s10_11_0 xs_d10_10_0))))
		(theorem F xs_e10_11_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 10)))
						(Teqtr (ax_mp xs_iop10_10_0 (ax_mp (NAT 10) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_10_0) (SUC 12)))))))
		(theorem F xs_r10_11_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s10_12_0 xs_d10_11_0))))
		(theorem F xs_e10_12_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 11)))
						(Teqtr (ax_mp xs_iop10_11_0 (ax_mp (NAT 11) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_11_0) (SUC 13)))))))
		(theorem F xs_r10_12_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n8) (cz))))
						xs_s10_13_0 xs_d10_12_0))))
		(theorem F xs_e10_13_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 12)))
						(Teqtr (ax_mp xs_iop10_12_0 (ax_mp (NAT 12) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_12_0) (SUC 14)))))))
		(theorem F xs_r10_13_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz) (ir_tTable ir_w64 (ir_tCode fe_S0))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hC2)) (ISS (ir_tCode (fe_S0))) (ISS (cz)) xs_s10_14_0 xs_d10_13_0))))
		(theorem F xs_e10_14_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 13)))
						(Teqtr (ax_mp xs_iop10_13_0 (ax_mp (NAT 13) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_13_0) (SUC 15)))))))
		(theorem F xs_r10_14_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz) (ir_tCode fe_S0)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tCode (fe_S0))) (ISS (ir_pair (cz) (ir_pair (ir_n10) (cz))))
						xs_s10_15_0 xs_d10_14_0))))
		(theorem F xs_e10_15_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 14)))
						(Teqtr (ax_mp xs_iop10_14_0 (ax_mp (NAT 14) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_14_0) (SUC 16)))))))
		(theorem F xs_r10_15_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf '(xs_resSub (ISS (ir_pair (ir_n13) (ir_pair (ir_n4) (cz)))) xs_s10_16_0 xs_d10_15_0))))
		(theorem F xs_e10_16_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 15)))
						(Teqtr (ax_mp xs_iop10_15_0 (ax_mp (NAT 15) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_15_0) (SUC 17)))))))
		(theorem F xs_r10_16_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf '(xs_resAdd (ISS (ir_pair (ir_n3) (ir_pair (ir_n5) (cz)))) xs_s10_17_0 xs_d10_16_0))))
		(theorem F xs_e10_17_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 16)))
						(Teqtr (ax_mp xs_iop10_16_0 (ax_mp (NAT 16) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_16_0) (SUC 18)))))))
		(theorem F xs_r10_17_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz) (ir_tCode fe_sCp)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aCp)) (ISS (fe_sCp)) (ISS (cz)) xs_s10_18_0 xs_d10_17_0))))
		(theorem F xs_e10_18_0 ()
			#"bk_en xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 17)))
						(Teqtr (ax_mp xs_iop10_17_0 (ax_mp (NAT 17) bkS_enOpS))
							(Teqtr (Tsuceq xs_e10_17_0) (SUC 19)))))))
		(theorem F xs_o10_0_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s10_1_0 xs_d10_0_0 (xs_ltFs xs_e10_0_0 (LT 4 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o10_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n3)) (ISS (cz)) xs_s10_2_0 (ax_mp mEqId orr)
							xs_d10_1_0 (xs_ltFs xs_e10_1_0 (LT 5 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e10_1_0 (LT 3 5)
								(xs_tyP (NAT 2) (LT 2 4) xs_k10 xs_e10_1_0 (Teqtr (ADD 5 2) (Teqcom (ADD 3 4))) (mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_1_0 (LT 0 5)
								(xs_tyS (NAT 0) (LT 0 1) xs_r10_0_0 xs_e10_0_0 xs_e10_1_0 (ADD1 4 0)))) orl))))
		(theorem F xs_o10_2_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hK)) (ISS (ir_tWord (ir_w64))) xs_s10_3_0 (NAT 1)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 1 9)) (xs_th1 sBT) (xs_te1 sBT) xs_d10_2_0
							(xs_ltFs xs_e10_2_0 (LT 6 64))) orl))))
		(theorem F xs_o10_3_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n1)) xs_s10_4_0 xs_d10_3_0
							(xs_ltFs xs_e10_3_0 (LT 7 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_3_0 (LT 0 7)
								(xs_tyS (NAT 2) (LT 2 3) xs_r10_2_0 xs_e10_2_0 xs_e10_3_0 (ADD1 6 0)))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e10_3_0 (LT 1 7)
								(xs_tyS (NAT 1) (LT 1 3) xs_r10_1_0 xs_e10_1_0 xs_e10_3_0 (ADD1 5 1)))) orl))))
		(theorem F xs_o10_4_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c2)) xs_s10_5_0 xs_d10_4_0 (xs_ltFs xs_e10_4_0 (LT 8 64))
							(CLT (c2) 18446744073709551616)) orl))))
		(theorem F xs_o10_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fEq64)) (ISS (ir_n1)) (ISS (cz)) xs_s10_6_0
							(ax_mp (ax_mp mEqId orl) orl) xs_d10_5_0 (xs_ltFs xs_e10_5_0 (LT 9 64))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e10_5_0 (LT 1 9)
								(xs_tyS (NAT 3) (LT 3 5) xs_r10_3_0 xs_e10_3_0 xs_e10_5_0 (ADD1 7 1)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_5_0 (LT 0 9)
								(xs_tyS (NAT 4) (LT 4 5) xs_r10_4_0 xs_e10_4_0 xs_e10_5_0 (ADD1 8 0)))) orl))))
		(theorem F xs_o10_6_1 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aRet)) (ISS (fe_S0)) xs_s10_6_2 (BS 14) (NAT 13)
							(mpbir (ordLtCongR xs_nb) (LT 13 14)) xs_at13 xs_d10_6_1
							(xs_ltFs xs_e10_6_1 (LT 10 64))) orl))))
		(theorem F xs_q10_6_2_0 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n7)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e10_6_2 (LT 10 11)
								(xs_tyP (NAT 3) (LT 3 4) xs_k10 xs_e10_6_2 (Teqtr (ADD 11 3) (Teqcom (ADD 10 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_3))))))))
		(theorem F xs_q10_6_2_1 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n9)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n7)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e10_6_2 (LT 9 11)
								(xs_tyP (NAT 2) (LT 2 4) xs_k10 xs_e10_6_2 (Teqtr (ADD 11 2) (Teqcom (ADD 9 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_2))))))))
		(theorem F xs_q10_6_2_2 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n7)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e10_6_2 (LT 8 11)
								(xs_tyP (NAT 1) (LT 1 4) xs_k10 xs_e10_6_2 (Teqtr (ADD 11 1) (Teqcom (ADD 8 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_1))))))))
		(theorem F xs_q10_6_2_3 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n7))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n10) (ir_n9) (ir_n8) (ir_n7)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e10_6_2 (LT 7 11)
								(xs_tyP (NAT 0) (LT 0 4) xs_k10 xs_e10_6_2 (Teqtr (ADD 11 0) (Teqcom (ADD 7 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_0))))))))
		(theorem F xs_o10_6_2 ()
			#"bk_endOk xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz))))))
							(ISS (fe_S0)) xs_d10_6_2
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_6_2 (LT 0 11)
								(xs_tyT (NAT 1) (LT 1 2) xs_r10_6_1 xs_e10_6_1 xs_e10_6_2 (ADD1 10 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n10) (ir_n9) (ir_n8) (ir_n7))))
							(xs_nfs xs_e10_6_2 xs_slen_fe_S0 (ADD 11 4) (NAT 15) (LT 15 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (Tb0 (Tb1 (mz))) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n8) (ir_pair (ir_n7) (cz))))) (fe_S0) (cv t)) xs_q10_6_2_0 xs_q10_6_2_1 xs_q10_6_2_2 xs_q10_6_2_3))))))))
		(theorem F xs_o10_7_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fEq64)) (ISS (ir_n2)) (ISS (ir_n5)) xs_s10_8_0
							(ax_mp (ax_mp mEqId orl) orl) xs_d10_7_0 (xs_ltFs xs_e10_7_0 (LT 10 64))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e10_7_0 (LT 2 10)
								(xs_tyS (NAT 3) (LT 3 7) xs_r10_3_0 xs_e10_3_0 xs_e10_7_0 (ADD1 7 2)))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e10_7_0 (LT 5 10)
								(xs_tyS (NAT 0) (LT 0 7) xs_r10_0_0 xs_e10_0_0 xs_e10_7_0 (ADD1 4 5)))) orl))))
		(theorem F xs_o10_8_1 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) xs_s10_8_2 (NAT 3)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 3 9)) (xs_th3 sBT) (xs_te3 sBT) xs_d10_8_1
							(xs_ltFs xs_e10_8_1 (LT 11 64))) orl))))
		(theorem F xs_o10_8_2 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n6)) xs_s10_8_3 xs_d10_8_2
							(xs_ltFs xs_e10_8_2 (LT 12 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_8_2 (LT 0 12)
								(xs_tyT (NAT 1) (LT 1 2) xs_r10_8_1 xs_e10_8_1 xs_e10_8_2 (ADD1 11 0)))
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e10_8_2 (LT 6 12)
								(xs_tyS (NAT 1) (LT 1 8) xs_r10_1_0 xs_e10_1_0 xs_e10_8_2 (ADD1 5 6)))) orl))))
		(theorem F xs_o10_8_3 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) xs_s10_8_4 (NAT 6)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 6 9)) (xs_th6 sBT) (xs_te6 sBT) xs_d10_8_3
							(xs_ltFs xs_e10_8_3 (LT 13 64))) orl))))
		(theorem F xs_o10_8_4 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tCode (fe_S0))) (ISS (cz)) (ISS (ir_n8)) xs_s10_8_5 xs_d10_8_4
							(xs_ltFs xs_e10_8_4 (LT 14 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_8_4 (LT 0 14)
								(xs_tyT (NAT 3) (LT 3 4) xs_r10_8_3 xs_e10_8_3 xs_e10_8_4 (ADD1 13 0)))
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e10_8_4 (LT 8 14)
								(xs_tyS (NAT 1) (LT 1 8) xs_r10_1_0 xs_e10_1_0 xs_e10_8_4 (ADD1 5 8)))) orl))))
		(theorem F xs_q10_8_5_0 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n2 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (fe_i14))
							(ISS (ir_tWord (ir_w64))) (NTH ((fe_i14) (ir_n13) (ir_n12) (ir_n2)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 14) (Teqcom xs_num14) xs_e10_8_5 (LT 14 15)
								(xs_tyP (NAT 3) (LT 3 4) xs_k10 xs_e10_8_5 (Teqtr (ADD 15 3) (Teqcom (ADD 14 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_3))))))))
		(theorem F xs_q10_8_5_1 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n2 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n13)) (ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i14) (ir_n13) (ir_n12) (ir_n2)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e10_8_5 (LT 13 15)
								(xs_tyP (NAT 2) (LT 2 4) xs_k10 xs_e10_8_5 (Teqtr (ADD 15 2) (Teqcom (ADD 13 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_2))))))))
		(theorem F xs_q10_8_5_2 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n2 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n12))
							(ISS (ir_tWord (ir_w64))) (NTH ((fe_i14) (ir_n13) (ir_n12) (ir_n2)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e10_8_5 (LT 12 15)
								(xs_tyP (NAT 1) (LT 1 4) xs_k10 xs_e10_8_5 (Teqtr (ADD 15 1) (Teqcom (ADD 12 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_1))))))))
		(theorem F xs_q10_8_5_3 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n2 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n2))
							(ISS (ir_tWord (ir_w64))) (NTH ((fe_i14) (ir_n13) (ir_n12) (ir_n2)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e10_8_5 (LT 2 15)
								(xs_tyT (NAT 2) (LT 2 5) xs_r10_8_2 xs_e10_8_2 xs_e10_8_5 (ADD1 12 2))))))))
		(theorem F xs_o10_8_5 ()
			#"bk_endOk xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS (ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n2) (cz))))))
							(ISS (fe_S0)) xs_d10_8_5
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_8_5 (LT 0 15)
								(xs_tyT (NAT 4) (LT 4 5) xs_r10_8_4 xs_e10_8_4 xs_e10_8_5 (ADD1 14 0)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((fe_i14) (ir_n13) (ir_n12) (ir_n2))))
							(xs_nfs xs_e10_8_5 xs_slen_fe_S0 (ADD 15 4) (NAT 19) (LT 19 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (Tb1 (Tb0 (Tb1 (mz)))) (ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n2) (cz))))) (fe_S0) (cv t)) xs_q10_8_5_0 xs_q10_8_5_1 xs_q10_8_5_2 xs_q10_8_5_3))))))))
		(theorem F xs_o10_9_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) xs_s10_10_0 (NAT 2)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 2 9)) (xs_th2 sBT) (xs_te2 sBT) xs_d10_9_0
							(xs_ltFs xs_e10_9_0 (LT 11 64))) orl))))
		(theorem F xs_o10_10_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n6)) xs_s10_11_0 xs_d10_10_0
							(xs_ltFs xs_e10_10_0 (LT 12 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_10_0 (LT 0 12)
								(xs_tyS (NAT 9) (LT 9 10) xs_r10_9_0 xs_e10_9_0 xs_e10_10_0 (ADD1 11 0)))
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e10_10_0 (LT 6 12)
								(xs_tyS (NAT 1) (LT 1 10) xs_r10_1_0 xs_e10_1_0 xs_e10_10_0 (ADD1 5 6)))) orl))))
		(theorem F xs_o10_11_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) xs_s10_12_0 (NAT 3)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 3 9)) (xs_th3 sBT) (xs_te3 sBT) xs_d10_11_0
							(xs_ltFs xs_e10_11_0 (LT 13 64))) orl))))
		(theorem F xs_o10_12_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n8)) xs_s10_13_0 xs_d10_12_0
							(xs_ltFs xs_e10_12_0 (LT 14 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_12_0 (LT 0 14)
								(xs_tyS (NAT 11) (LT 11 12) xs_r10_11_0 xs_e10_11_0 xs_e10_12_0 (ADD1 13 0)))
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e10_12_0 (LT 8 14)
								(xs_tyS (NAT 1) (LT 1 12) xs_r10_1_0 xs_e10_1_0 xs_e10_12_0 (ADD1 5 8)))) orl))))
		(theorem F xs_o10_13_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hC2)) (ISS (ir_tCode (fe_S0))) xs_s10_14_0 (NAT 7)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 7 9)) (xs_th7 sBT) (xs_te7 sBT) xs_d10_13_0
							(xs_ltFs xs_e10_13_0 (LT 15 64))) orl))))
		(theorem F xs_o10_14_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tCode (fe_S0))) (ISS (cz)) (ISS (ir_n10)) xs_s10_15_0 xs_d10_14_0
							(xs_ltFs xs_e10_14_0 (LT 16 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_14_0 (LT 0 16)
								(xs_tyS (NAT 13) (LT 13 14) xs_r10_13_0 xs_e10_13_0 xs_e10_14_0 (ADD1 15 0)))
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e10_14_0 (LT 10 16)
								(xs_tyS (NAT 1) (LT 1 14) xs_r10_1_0 xs_e10_1_0 xs_e10_14_0 (ADD1 5 10)))) orl))))
		(theorem F xs_o10_15_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n13)) (ISS (ir_n4)) xs_s10_16_0 (ax_mp mEqId orr)
							xs_d10_15_0 (xs_ltFs xs_e10_15_0 (LT 17 64))
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e10_15_0 (LT 13 17)
								(xs_tyP (NAT 0) (LT 0 4) xs_k10 xs_e10_15_0 (Teqtr (ADD 17 0) (Teqcom (ADD 13 4))) (mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_0)))
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e10_15_0 (LT 4 17)
								(xs_tyS (NAT 10) (LT 10 15) xs_r10_10_0 xs_e10_10_0 xs_e10_15_0 (ADD1 12 4))))
						orl))))
		(theorem F xs_o10_16_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n3)) (ISS (ir_n5)) xs_s10_17_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d10_16_0 (xs_ltFs xs_e10_16_0 (LT 18 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e10_16_0 (LT 3 18)
								(xs_tyS (NAT 12) (LT 12 16) xs_r10_12_0 xs_e10_12_0 xs_e10_16_0 (ADD1 14 3)))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e10_16_0 (LT 5 18)
								(xs_tyS (NAT 10) (LT 10 16) xs_r10_10_0 xs_e10_10_0 xs_e10_16_0 (ADD1 12 5))))
						orl))))
		(theorem F xs_o10_17_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aCp)) (ISS (fe_sCp)) xs_s10_18_0 (BS 13) (NAT 12)
							(mpbir (ordLtCongR xs_nb) (LT 12 14)) xs_at12 xs_d10_17_0
							(xs_ltFs xs_e10_17_0 (LT 19 64))) orl))))
		(theorem F xs_q10_18_0_0 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz)))))))) fe_sCp mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 7) (NAT 8) xs_slen_fe_sCp (ADD1 7 0) xs_finZ (ISS (ir_n3))
							(ISS (ir_tCode (fe_S0)))
							(NTH ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2)) 0)
							xs_sn_fe_sCp_7
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e10_18_0 (LT 3 20)
								(xs_tyS (NAT 14) (LT 14 18) xs_r10_14_0 xs_e10_14_0 xs_e10_18_0 (ADD1 16 3))))))))
		(theorem F xs_q10_18_0_1 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 6) (NAT 8) xs_slen_fe_sCp (ADD1 6 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (fe_i19)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2)) 1)
							xs_sn_fe_sCp_6
							(xs_argI (NAT 19) (Teqcom xs_num19) xs_e10_18_0 (LT 19 20)
								(xs_tyP (NAT 3) (LT 3 4) xs_k10 xs_e10_18_0 (Teqtr (ADD 20 3) (Teqcom (ADD 19 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_3))))))))
		(theorem F xs_q10_18_0_2 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 5) (NAT 8) xs_slen_fe_sCp (ADD1 5 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (fe_i14))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2)) 2)
							xs_sn_fe_sCp_5
							(xs_argI (NAT 14) (Teqcom xs_num14) xs_e10_18_0 (LT 14 20)
								(xs_tyS (NAT 1) (LT 1 18) xs_r10_1_0 xs_e10_1_0 xs_e10_18_0 (ADD1 5 14))))))))
		(theorem F xs_q10_18_0_3 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 4) (NAT 8) xs_slen_fe_sCp (ADD1 4 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (fe_i17))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2)) 3)
							xs_sn_fe_sCp_4
							(xs_argI (NAT 17) (Teqcom xs_num17) xs_e10_18_0 (LT 17 20)
								(xs_tyP (NAT 1) (LT 1 4) xs_k10 xs_e10_18_0 (Teqtr (ADD 20 1) (Teqcom (ADD 17 4)))
									(mpbir (xi_k_bk_nth_0 xs_sig10) xs_sn_fe_S0_1))))))))
		(theorem F xs_q10_18_0_4 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_jT (NAT 4) (NAT 3) (NAT 8) xs_slen_fe_sCp (ADD1 3 4)
							(xs_finStep (NAT 3) (SUC 3)
								(xs_finStep (NAT 2) (SUC 2)
									(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))
							(ISS (ir_n1)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2)) 4)
							xs_sn_fe_sCp_3
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e10_18_0 (LT 1 20)
								(xs_tyS (NAT 16) (LT 16 18) xs_r10_16_0 xs_e10_16_0 xs_e10_18_0 (ADD1 18 1))))))))
		(theorem F xs_q10_18_0_5 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_jT (NAT 5) (NAT 2) (NAT 8) xs_slen_fe_sCp (ADD1 2 5)
							(xs_finStep (NAT 4) (SUC 4)
								(xs_finStep (NAT 3) (SUC 3)
									(xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))
							(ISS (ir_n7)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2)) 5)
							xs_sn_fe_sCp_2
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e10_18_0 (LT 7 20)
								(xs_tyS (NAT 10) (LT 10 18) xs_r10_10_0 xs_e10_10_0 xs_e10_18_0 (ADD1 12 7))))))))
		(theorem F xs_q10_18_0_6 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_jT (NAT 6) (NAT 1) (NAT 8) xs_slen_fe_sCp (ADD1 1 6)
							(xs_finStep (NAT 5) (SUC 5)
								(xs_finStep (NAT 4) (SUC 4)
									(xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))))
							(ISS (ir_n5)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2)) 6)
							xs_sn_fe_sCp_1
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e10_18_0 (LT 5 20)
								(xs_tyS (NAT 12) (LT 12 18) xs_r10_12_0 xs_e10_12_0 xs_e10_18_0 (ADD1 14 5))))))))
		(theorem F xs_q10_18_0_7 ()
			#"xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz (ir_pair ir_n3 (ir_pair fe_i19 (ir_pair fe_i14 (ir_pair fe_i17 (ir_pair ir_n1 (ir_pair ir_n7 (ir_pair ir_n5 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_jT (NAT 7) (NAT 0) (NAT 8) xs_slen_fe_sCp (ADD1 0 7)
							(xs_finStep (NAT 6) (SUC 6)
								(xs_finStep (NAT 5) (SUC 5)
									(xs_finStep (NAT 4) (SUC 4) (xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))))
							(ISS (ir_n2)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2)) 7)
							xs_sn_fe_sCp_0
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e10_18_0 (LT 2 20)
								(xs_tyS (NAT 15) (LT 15 18) xs_r10_15_0 xs_e10_15_0 xs_e10_18_0 (ADD1 17 2))))))))
		(theorem F xs_o10_18_0 ()
			#"bk_endOk xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS
								(ir_pair (ir_n3)
									(ir_pair (fe_i19) (ir_pair (fe_i14) (ir_pair (fe_i17) (ir_pair (ir_n1) (ir_pair (ir_n7) (ir_pair (ir_n5) (ir_pair (ir_n2) (cz))))))))))
							(ISS (fe_sCp)) xs_d10_18_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_18_0 (LT 0 20)
								(xs_tyS (NAT 17) (LT 17 18) xs_r10_17_0 xs_e10_17_0 xs_e10_18_0 (ADD1 19 0)))
							(mpbir (xs_listC1 xs_slen_fe_sCp)
								(LST ((ir_n3) (fe_i19) (fe_i14) (fe_i17) (ir_n1) (ir_n7) (ir_n5) (ir_n2))))
							(xs_nfs xs_e10_18_0 xs_slen_fe_sCp (ADD 20 8) (NAT 28) (LT 28 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_sCp)
									(BALL t (xs_jP xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (mz)))))) (mz) (ir_pair (ir_n3) (ir_pair (fe_i19) (ir_pair (fe_i14) (ir_pair (fe_i17) (ir_pair (ir_n1) (ir_pair (ir_n7) (ir_pair (ir_n5) (ir_pair (ir_n2) (cz))))))))) (fe_sCp) (cv t)) xs_q10_18_0_0 xs_q10_18_0_1 xs_q10_18_0_2 xs_q10_18_0_3 xs_q10_18_0_4 xs_q10_18_0_5 xs_q10_18_0_6 xs_q10_18_0_7))))))))
		(theorem F xs_g10_0 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz"
			'(xs_grpMid xs_o10_0_0))
		(theorem F xs_g10_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			'(xs_grpMid xs_o10_1_0))
		(theorem F xs_g10_2 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz))"
			'(xs_grpMid (xs_o10_2_0 sBT)))
		(theorem F xs_g10_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o10_3_0))
		(theorem F xs_g10_4 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o10_4_0))
		(theorem F xs_g10_5 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o10_5_0))
		(theorem F xs_glen10_6 ()
			#"bk_glen xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr10_6_0 (NAT 3) (LT 1 3) (NAT 2) (SUC 2) xs_iend10_6_2
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))) (bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (ax_mp xs_iop10_6_1 orr) orl)) (La1i (ax_mp (ax_mp (SUC 2) orl) orl))))))))
		(theorem F xs_g10_6 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s10_6_1 xs_s10_7_0 (NAT 3) xs_d10_6_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_6_0 (LT 0 10)
								(xs_tyS (NAT 5) (LT 5 6) xs_r10_5_0 xs_e10_5_0 xs_e10_6_0 (ADD1 9 0)))
							(xs_nfs1 xs_e10_6_0 (NAT 10) (LT 10 64)) xs_glen10_6
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_endOk xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t))) (wa (paLT (ms (cv t)) (Tb1 (Tb1 (mz)))) (bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (Tb1 (mz)))) (cv t)))))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 1)) (LT 2 3)) xs_o10_6_1) orr))
								(La1i (ax_mp (iani (SUC 2) xs_o10_6_2) orl))))))))
		(theorem F xs_g10_7 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o10_7_0))
		(theorem F xs_glen10_8 ()
			#"bk_glen xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr10_8_0 (NAT 6) (LT 1 6) (NAT 5) (SUC 5) xs_iend10_8_5
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb0 (Tb1 (Tb1 (mz))))) (bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv t)))) (bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv t)))))
								(La1i (ax_mp (ax_mp xs_iop10_8_1 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop10_8_2 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop10_8_3 orr) orl))
								(La1i (ax_mp (ax_mp xs_iop10_8_4 orr) orl)) (La1i (ax_mp (ax_mp (SUC 5) orl) orl))))))))
		(theorem F xs_g10_8 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s10_8_1 xs_s10_9_0 (NAT 6) xs_d10_8_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e10_8_0 (LT 0 11)
								(xs_tyS (NAT 7) (LT 7 8) xs_r10_7_0 xs_e10_7_0 xs_e10_8_0 (ADD1 10 0)))
							(xs_nfs1 xs_e10_8_0 (NAT 11) (LT 11 64)) xs_glen10_8
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb0 (Tb1 (Tb1 (mz))))) (bk_endOk xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv t))) (wa (paLT (ms (cv t)) (Tb0 (Tb1 (Tb1 (mz))))) (bk_midOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv t)))))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 1)) (LT 2 6)) (xs_o10_8_1 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 2)) (LT 3 6)) xs_o10_8_2) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 3)) (LT 4 6)) (xs_o10_8_3 sBT)) orr))
								(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC 4)) (LT 5 6)) xs_o10_8_4) orr))
								(La1i (ax_mp (iani (SUC 5) xs_o10_8_5) orl))))))))
		(theorem F xs_g10_9 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid (xs_o10_9_0 sBT)))
		(theorem F xs_g10_10 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o10_10_0))
		(theorem F xs_g10_11 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid (xs_o10_11_0 sBT)))
		(theorem F xs_g10_12 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o10_12_0))
		(theorem F xs_g10_13 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(xs_grpMid (xs_o10_13_0 sBT)))
		(theorem F xs_g10_14 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o10_14_0))
		(theorem F xs_g10_15 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o10_15_0))
		(theorem F xs_g10_16 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(xs_grpMid xs_o10_16_0))
		(theorem F xs_g10_17 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(xs_grpMid xs_o10_17_0))
		(theorem F xs_gl10_0 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_0_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s10_1_0))
									mEqId) orl))))))
		(theorem F xs_gl10_1 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_1_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s10_2_0))
									mEqId) orl))))))
		(theorem F xs_gl10_2 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_2_0)) (xi_nBrO (ISS (ir_fTable (fe_hK) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s10_3_0))
									mEqId) orl))))))
		(theorem F xs_gl10_3 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_3_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s10_4_0))
									mEqId) orl))))))
		(theorem F xs_gl10_4 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_4_0)) (xi_nBrO (ISS (ir_fConst64 (c2))) (ISS (cz)) xs_s10_5_0))
									mEqId) orl))))))
		(theorem F xs_gl10_5 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_5_0)) (xi_nBrO (ISS (ir_fEq64)) (ISS (ir_pair (ir_n1) (ir_pair (cz) (cz)))) xs_s10_6_0))
									mEqId) orl))))))
		(theorem F xs_gl10_6 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 (Tb1 mz))"
			'(xi_glUniq xs_glen10_6))
		(theorem F xs_gl10_7 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_7_0)) (xi_nBrO (ISS (ir_fEq64)) (ISS (ir_pair (ir_n2) (ir_pair (ir_n5) (cz)))) xs_s10_8_0))
									mEqId) orl))))))
		(theorem F xs_gl10_8 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb1 (Tb1 mz)))"
			'(xi_glUniq xs_glen10_8))
		(theorem F xs_gl10_9 () #"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_9_0)) (xi_nBrO (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s10_10_0))
									mEqId) orl))))))
		(theorem F xs_gl10_10 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_10_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n6) (cz)))) xs_s10_11_0))
									mEqId) orl))))))
		(theorem F xs_gl10_11 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_11_0)) (xi_nBrO (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s10_12_0))
									mEqId) orl))))))
		(theorem F xs_gl10_12 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_12_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n8) (cz)))) xs_s10_13_0))
									mEqId) orl))))))
		(theorem F xs_gl10_13 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_13_0)) (xi_nBrO (ISS (ir_fTable (fe_hC2) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s10_14_0))
									mEqId) orl))))))
		(theorem F xs_gl10_14 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_14_0)) (xi_nBrO (ISS (ir_fGet (ir_tCode (fe_S0)))) (ISS (ir_pair (cz) (ir_pair (ir_n10) (cz)))) xs_s10_15_0))
									mEqId) orl))))))
		(theorem F xs_gl10_15 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_15_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n13) (ir_pair (ir_n4) (cz)))) xs_s10_16_0))
									mEqId) orl))))))
		(theorem F xs_gl10_16 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_16_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n3) (ir_pair (ir_n5) (cz)))) xs_s10_17_0))
									mEqId) orl))))))
		(theorem F xs_gl10_17 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_17_0)) (xi_nBrO (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s10_18_0))
									mEqId) orl))))))
		(theorem F xs_gl10_18 ()
			#"bk_gl xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d10_18_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n3) (ir_pair (fe_i19) (ir_pair (fe_i14) (ir_pair (fe_i17) (ir_pair (ir_n1) (ir_pair (ir_n7) (ir_pair (ir_n5) (ir_pair (ir_n2) (cz))))))))))))
									mEqId) orl))))))
		(theorem F xs_ch10 () #"bk_chain xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 18)
							(iani xs_iend10_18_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop10_0_0 orl) orl) (ax_mp (ax_mp xs_iop10_1_0 orl) orl)
									(ax_mp (ax_mp xs_iop10_2_0 orl) orl) (ax_mp (ax_mp xs_iop10_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop10_4_0 orl) orl) (ax_mp (ax_mp xs_iop10_5_0 orl) orl)
									(ax_mp xs_ibr10_6_0 orr) (ax_mp (ax_mp xs_iop10_7_0 orl) orl)
									(ax_mp xs_ibr10_8_0 orr) (ax_mp (ax_mp xs_iop10_9_0 orl) orl)
									(ax_mp (ax_mp xs_iop10_10_0 orl) orl) (ax_mp (ax_mp xs_iop10_11_0 orl) orl)
									(ax_mp (ax_mp xs_iop10_12_0 orl) orl) (ax_mp (ax_mp xs_iop10_13_0 orl) orl)
									(ax_mp (ax_mp xs_iop10_14_0 orl) orl) (ax_mp (ax_mp xs_iop10_15_0 orl) orl)
									(ax_mp (ax_mp xs_iop10_16_0 orl) orl) (ax_mp (ax_mp xs_iop10_17_0 orl) orl))))))))
		(theorem F xs_nsp10 () #"bk_n xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(xi_nUniq xs_ch10))
		(theorem F xs_G10 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) m -> bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (cv m)) xs_g10_0 xs_g10_1
						(xs_g10_2 sBT) xs_g10_3 xs_g10_4 xs_g10_5 xs_g10_6 xs_g10_7 (xs_g10_8 sBT)
						(xs_g10_9 sBT) xs_g10_10 (xs_g10_11 sBT) xs_g10_12 (xs_g10_13 sBT) xs_g10_14 xs_g10_15
						xs_g10_16 xs_g10_17))))
		(theorem F xs_B10 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_blockOk xs_L (xs_D BT) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 10) (GS 10) xs_s10_0_0 xs_at10 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch10
							xs_o10_18_0 (xs_G10 sBT))))))
		# Block 11: `fe_aZf`
		(def F xs_n11_2_1 () class
			#"ir_jmp ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 (ir_pair ir_n4 cz))))")
		(theorem F xs_s11_2_1 () #"ir_isSet xs_n11_2_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (ir_n8))
							(ISS (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n5) (ir_pair (ir_n4) (cz)))))))))))
		(def F xs_n11_9_0 () class
			#"ir_jmp cz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz)))))))")
		(theorem F xs_s11_9_0 () #"ir_isSet xs_n11_9_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n1) (ir_pair (ir_n2) (cz))))))))))))))
		(def F xs_n11_8_0 () class #"ir_op (ir_fAddr fe_aZf fe_sZf) cz xs_n11_9_0")
		(theorem F xs_s11_8_0 () #"ir_isSet xs_n11_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ir_pairIsSet (ISS (cz)) xs_s11_9_0))))))
		(def F xs_n11_7_0 () class #"ir_op ir_fSub64 (ir_pair ir_n6 (ir_pair ir_n1 cz)) xs_n11_8_0")
		(theorem F xs_s11_7_0 () #"ir_isSet xs_n11_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))) xs_s11_8_0))))))
		(def F xs_n11_6_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n4 (ir_pair cz cz)) xs_n11_7_0")
		(theorem F xs_s11_6_0 () #"ir_isSet xs_n11_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n4) (ir_pair (cz) (cz)))) xs_s11_7_0))))))
		(def F xs_n11_5_0 () class #"ir_op (ir_fConst64 c1) cz xs_n11_6_0")
		(theorem F xs_s11_5_0 () #"ir_isSet xs_n11_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s11_6_0))))))
		(def F xs_n11_4_0 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n3 (ir_pair ir_n2 cz))) xs_n11_5_0")
		(theorem F xs_s11_4_0 () #"ir_isSet xs_n11_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n3) (ir_pair (ir_n2) (cz)))))
								xs_s11_5_0))))))
		(def F xs_n11_3_0 () class #"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz xs_n11_4_0")
		(theorem F xs_s11_3_0 () #"ir_isSet xs_n11_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s11_4_0))))))
		(def F xs_n11_2_0 () class #"ir_br cz xs_n11_2_1 xs_n11_3_0")
		(theorem F xs_s11_2_0 () #"ir_isSet xs_n11_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s11_2_1 xs_s11_3_0))))))
		(def F xs_n11_1_0 () class #"ir_op ir_fEq64 (ir_pair ir_n2 (ir_pair cz cz)) xs_n11_2_0")
		(theorem F xs_s11_1_0 () #"ir_isSet xs_n11_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fEq64))
							(ir_pairIsSet (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s11_2_0))))))
		(def F xs_n11_0_0 () class #"ir_op (ir_fConst64 cz) cz xs_n11_1_0")
		(theorem F xs_s11_0_0 () #"ir_isSet xs_n11_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (cz))) (ir_pairIsSet (ISS (cz)) xs_s11_1_0))))))
		(theorem F xs_sig11 () #"bk_sig xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = fe_sZf"
			(mm1-proof (xf-pf '(xs_sig (CS 12) (GS 12) (BS 12) xs_at11))))
		(theorem F xs_k11 () #"bk_k xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_k xs_sig11 xs_sl_fe_sZf))
		(theorem F xs_d11_0_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz mz = xs_n11_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 12) (GS 12) xs_s11_0_0 xs_at11) xs_s11_0_0))))
		(theorem F xs_iop11_0_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d11_0_0)
						(xi_isOpI (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s11_1_0)))))
		(theorem F xs_d11_1_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz = xs_n11_1_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s11_1_0 xs_d11_0_0))))
		(theorem F xs_iop11_1_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d11_1_0)
						(xi_isOpI (ISS (ir_fEq64)) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s11_2_0)))))
		(theorem F xs_d11_2_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = xs_n11_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fEq64)) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz))))
						xs_s11_2_0 xs_d11_1_0))))
		(theorem F xs_ibr11_2_0 () #"bk_isBr (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d11_2_0) (xi_isBrI (ISS (cz)) xs_s11_2_1 xs_s11_3_0)))))
		(theorem F xs_nop11_2_0 () #"~ bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d11_2_0)) (xi_nOpB (ISS (cz)) xs_s11_2_1 xs_s11_3_0)))))
		(theorem F xs_d11_2_1 ()
			#"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) = xs_n11_2_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s11_3_0 xs_s11_2_1 xs_d11_2_0))))
		(theorem F xs_iend11_2_1 ()
			#"bk_isEnd (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d11_2_1)
						(xi_isJmpI (ISS (ir_n8))
							(ISS (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n5) (ir_pair (ir_n4) (cz)))))))))))
		(theorem F xs_d11_3_0 () #"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = xs_n11_3_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 2) (SUC 2) (ISS (cz)) xs_s11_2_1 xs_s11_3_0 xs_d11_2_0))))
		(theorem F xs_iop11_3_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d11_3_0)
						(xi_isOpI (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s11_4_0)))))
		(theorem F xs_d11_4_0 ()
			#"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n11_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s11_4_0 xs_d11_3_0))))
		(theorem F xs_ieff11_4_0 ()
			#"bk_isEff (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d11_4_0)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n3) (ir_pair (ir_n2) (cz))))) xs_s11_5_0)))))
		(theorem F xs_nop11_4_0 ()
			#"~ bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d11_4_0))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n3) (ir_pair (ir_n2) (cz))))) xs_s11_5_0)))))
		(theorem F xs_d11_5_0 ()
			#"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n11_5_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 4) (SUC 4) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n3) (ir_pair (ir_n2) (cz))))) xs_s11_5_0 xs_d11_4_0))))
		(theorem F xs_iop11_5_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d11_5_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s11_6_0)))))
		(theorem F xs_d11_6_0 ()
			#"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n11_6_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s11_6_0 xs_d11_5_0))))
		(theorem F xs_iop11_6_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d11_6_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n4) (ir_pair (cz) (cz)))) xs_s11_7_0)))))
		(theorem F xs_d11_7_0 ()
			#"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n11_7_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 6) (SUC 6) (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n4) (ir_pair (cz) (cz))))
						xs_s11_7_0 xs_d11_6_0))))
		(theorem F xs_iop11_7_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d11_7_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))) xs_s11_8_0)))))
		(theorem F xs_d11_8_0 ()
			#"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n11_8_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 7) (SUC 7) (ISS (ir_fSub64))
						(ISS (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))) xs_s11_8_0 xs_d11_7_0))))
		(theorem F xs_iop11_8_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d11_8_0)
						(xi_isOpI (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ISS (cz)) xs_s11_9_0)))))
		(theorem F xs_d11_9_0 ()
			#"bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n11_9_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 8) (SUC 8) (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ISS (cz)) xs_s11_9_0
						xs_d11_8_0))))
		(theorem F xs_iend11_9_0 ()
			#"bk_isEnd (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d11_9_0)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n1) (ir_pair (ir_n2) (cz))))))))))))))
		(theorem F xs_e11_0_0 () #"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k11))))
		(theorem F xs_r11_0_0 () #"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (cz)) (ISS (cz)) xs_s11_1_0 xs_d11_0_0))))
		(theorem F xs_e11_1_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop11_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e11_0_0) (SUC 7)))))))
		(theorem F xs_r11_1_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resEq (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s11_2_0 xs_d11_1_0))))
		(theorem F xs_e11_2_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop11_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e11_1_0) (SUC 8)))))))
		(theorem F xs_e11_2_1 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop11_2_0 (ax_mp (NAT 0) (ax_mp (NAT 2) bkS_enKeepT))) xs_e11_2_0)))))
		(theorem F xs_e11_3_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_nop11_2_0 (ax_mp (NAT 2) bkS_enKeepS)) xs_e11_2_0)))))
		(theorem F xs_r11_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s11_4_0 xs_d11_3_0))))
		(theorem F xs_e11_4_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop11_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e11_3_0) (SUC 9)))))))
		(theorem F xs_e11_5_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_nop11_4_0 (ax_mp (NAT 4) bkS_enKeepS)) xs_e11_4_0)))))
		(theorem F xs_r11_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s11_6_0 xs_d11_5_0))))
		(theorem F xs_e11_6_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop11_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e11_5_0) (SUC 10)))))))
		(theorem F xs_r11_6_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n4) (ir_pair (cz) (cz)))) xs_s11_7_0 xs_d11_6_0))))
		(theorem F xs_e11_7_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_iop11_6_0 (ax_mp (NAT 6) bkS_enOpS))
							(Teqtr (Tsuceq xs_e11_6_0) (SUC 11)))))))
		(theorem F xs_r11_7_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf '(xs_resSub (ISS (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))) xs_s11_8_0 xs_d11_7_0))))
		(theorem F xs_e11_8_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop11_7_0 (ax_mp (NAT 7) bkS_enOpS))
							(Teqtr (Tsuceq xs_e11_7_0) (SUC 12)))))))
		(theorem F xs_r11_8_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tCode fe_sZf)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aZf)) (ISS (fe_sZf)) (ISS (cz)) xs_s11_9_0 xs_d11_8_0))))
		(theorem F xs_e11_9_0 ()
			#"bk_en xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 8)))
						(Teqtr (ax_mp xs_iop11_8_0 (ax_mp (NAT 8) bkS_enOpS))
							(Teqtr (Tsuceq xs_e11_8_0) (SUC 13)))))))
		(theorem F xs_o11_0_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (cz)) xs_s11_1_0 xs_d11_0_0 (xs_ltFs xs_e11_0_0 (LT 7 64))
							(CLT (cz) 18446744073709551616)) orl))))
		(theorem F xs_o11_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fEq64)) (ISS (ir_n2)) (ISS (cz)) xs_s11_2_0
							(ax_mp (ax_mp mEqId orl) orl) xs_d11_1_0 (xs_ltFs xs_e11_1_0 (LT 8 64))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e11_1_0 (LT 2 8)
								(xs_tyP (NAT 1) (LT 1 7) xs_k11 xs_e11_1_0 (Teqtr (ADD 8 1) (Teqcom (ADD 2 7))) (mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_1)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e11_1_0 (LT 0 8)
								(xs_tyS (NAT 0) (LT 0 1) xs_r11_0_0 xs_e11_0_0 xs_e11_1_0 (ADD1 7 0)))) orl))))
		(theorem F xs_q11_2_1_0 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 (ir_pair ir_n4 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n7))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n7) (ir_n6) (ir_n5) (ir_n4)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e11_2_1 (LT 7 9)
								(xs_tyP (NAT 5) (LT 5 7) xs_k11 xs_e11_2_1 (Teqtr (ADD 9 5) (Teqcom (ADD 7 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_5))))))))
		(theorem F xs_q11_2_1_1 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 (ir_pair ir_n4 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n6)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n7) (ir_n6) (ir_n5) (ir_n4)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e11_2_1 (LT 6 9)
								(xs_tyP (NAT 4) (LT 4 7) xs_k11 xs_e11_2_1 (Teqtr (ADD 9 4) (Teqcom (ADD 6 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_4))))))))
		(theorem F xs_q11_2_1_2 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 (ir_pair ir_n4 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n5))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n7) (ir_n6) (ir_n5) (ir_n4)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e11_2_1 (LT 5 9)
								(xs_tyP (NAT 3) (LT 3 7) xs_k11 xs_e11_2_1 (Teqtr (ADD 9 3) (Teqcom (ADD 5 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_3))))))))
		(theorem F xs_q11_2_1_3 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 (ir_pair ir_n4 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n4))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n7) (ir_n6) (ir_n5) (ir_n4)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e11_2_1 (LT 4 9)
								(xs_tyP (NAT 2) (LT 2 7) xs_k11 xs_e11_2_1 (Teqtr (ADD 9 2) (Teqcom (ADD 4 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_2))))))))
		(theorem F xs_o11_2_1 () #"bk_endOk xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (ir_n8))
							(ISS (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n5) (ir_pair (ir_n4) (cz))))))
							(ISS (fe_S0)) xs_d11_2_1
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e11_2_1 (LT 8 9)
								(xs_tyP (NAT 6) (LT 6 7) xs_k11 xs_e11_2_1 (Teqtr (ADD 9 6) (Teqcom (ADD 8 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_6)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n7) (ir_n6) (ir_n5) (ir_n4))))
							(xs_nfs xs_e11_2_1 xs_slen_fe_S0 (ADD 9 4) (NAT 13) (LT 13 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (Tb1 (mz)) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n5) (ir_pair (ir_n4) (cz))))) (fe_S0) (cv t)) xs_q11_2_1_0 xs_q11_2_1_1 xs_q11_2_1_2 xs_q11_2_1_3))))))))
		(theorem F xs_o11_3_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) xs_s11_4_0 (NAT 0)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 0 9)) (xs_th0 sBT) (xs_te0 sBT) xs_d11_3_0
							(xs_ltFs xs_e11_3_0 (LT 9 64))) orl))))
		(theorem F xs_o11_4_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n3)) (ISS (ir_n2)) xs_s11_5_0
							xs_d11_4_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e11_4_0 (LT 0 10)
								(xs_tyS (NAT 3) (LT 3 4) xs_r11_3_0 xs_e11_3_0 xs_e11_4_0 (ADD1 9 0)))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e11_4_0 (LT 3 10)
								(xs_tyP (NAT 0) (LT 0 7) xs_k11 xs_e11_4_0 (Teqtr (ADD 10 0) (Teqcom (ADD 3 7))) (mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_0)))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e11_4_0 (LT 2 10)
								(xs_tyS (NAT 0) (LT 0 4) xs_r11_0_0 xs_e11_0_0 xs_e11_4_0 (ADD1 7 2)))) orr))))
		(theorem F xs_o11_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s11_6_0 xs_d11_5_0 (xs_ltFs xs_e11_5_0 (LT 10 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o11_6_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n4)) (ISS (cz)) xs_s11_7_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d11_6_0 (xs_ltFs xs_e11_6_0 (LT 11 64))
							(xs_argI (NAT 4) (Teqcom xs_num4) xs_e11_6_0 (LT 4 11)
								(xs_tyP (NAT 0) (LT 0 7) xs_k11 xs_e11_6_0 (Teqtr (ADD 11 0) (Teqcom (ADD 4 7))) (mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e11_6_0 (LT 0 11)
								(xs_tyS (NAT 5) (LT 5 6) xs_r11_5_0 xs_e11_5_0 xs_e11_6_0 (ADD1 10 0)))) orl))))
		(theorem F xs_o11_7_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n6)) (ISS (ir_n1)) xs_s11_8_0 (ax_mp mEqId orr)
							xs_d11_7_0 (xs_ltFs xs_e11_7_0 (LT 12 64))
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e11_7_0 (LT 6 12)
								(xs_tyP (NAT 1) (LT 1 7) xs_k11 xs_e11_7_0 (Teqtr (ADD 12 1) (Teqcom (ADD 6 7))) (mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_1)))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e11_7_0 (LT 1 12)
								(xs_tyS (NAT 5) (LT 5 7) xs_r11_5_0 xs_e11_5_0 xs_e11_7_0 (ADD1 10 1)))) orl))))
		(theorem F xs_o11_8_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aZf)) (ISS (fe_sZf)) xs_s11_9_0 (BS 12) (NAT 11)
							(mpbir (ordLtCongR xs_nb) (LT 11 14)) xs_at11 xs_d11_8_0
							(xs_ltFs xs_e11_8_0 (LT 13 64))) orl))))
		(theorem F xs_q11_9_0_0 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz))))))) fe_sZf mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 6) (NAT 7) xs_slen_fe_sZf (ADD1 6 0) xs_finZ (ISS (ir_n13))
							(ISS (ir_tCode (fe_S0)))
							(NTH ((ir_n13) (ir_n12) (ir_n11) (ir_n10) (ir_n9) (ir_n1) (ir_n2)) 0) xs_sn_fe_sZf_6
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e11_9_0 (LT 13 14)
								(xs_tyP (NAT 6) (LT 6 7) xs_k11 xs_e11_9_0 (Teqtr (ADD 14 6) (Teqcom (ADD 13 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_6))))))))
		(theorem F xs_q11_9_0_1 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz))))))) fe_sZf (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 5) (NAT 7) xs_slen_fe_sZf (ADD1 5 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n12)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n13) (ir_n12) (ir_n11) (ir_n10) (ir_n9) (ir_n1) (ir_n2)) 1) xs_sn_fe_sZf_5
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e11_9_0 (LT 12 14)
								(xs_tyP (NAT 5) (LT 5 7) xs_k11 xs_e11_9_0 (Teqtr (ADD 14 5) (Teqcom (ADD 12 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_5))))))))
		(theorem F xs_q11_9_0_2 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz))))))) fe_sZf (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 4) (NAT 7) xs_slen_fe_sZf (ADD1 4 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n11))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n13) (ir_n12) (ir_n11) (ir_n10) (ir_n9) (ir_n1) (ir_n2)) 2) xs_sn_fe_sZf_4
							(xs_argI (NAT 11) (Teqcom xs_num11) xs_e11_9_0 (LT 11 14)
								(xs_tyP (NAT 4) (LT 4 7) xs_k11 xs_e11_9_0 (Teqtr (ADD 14 4) (Teqcom (ADD 11 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_4))))))))
		(theorem F xs_q11_9_0_3 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz))))))) fe_sZf (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 3) (NAT 7) xs_slen_fe_sZf (ADD1 3 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n10))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n13) (ir_n12) (ir_n11) (ir_n10) (ir_n9) (ir_n1) (ir_n2)) 3) xs_sn_fe_sZf_3
							(xs_argI (NAT 10) (Teqcom xs_num10) xs_e11_9_0 (LT 10 14)
								(xs_tyP (NAT 3) (LT 3 7) xs_k11 xs_e11_9_0 (Teqtr (ADD 14 3) (Teqcom (ADD 10 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_3))))))))
		(theorem F xs_q11_9_0_4 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz))))))) fe_sZf (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_jT (NAT 4) (NAT 2) (NAT 7) xs_slen_fe_sZf (ADD1 2 4)
							(xs_finStep (NAT 3) (SUC 3)
								(xs_finStep (NAT 2) (SUC 2)
									(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))
							(ISS (ir_n9)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n13) (ir_n12) (ir_n11) (ir_n10) (ir_n9) (ir_n1) (ir_n2)) 4) xs_sn_fe_sZf_2
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e11_9_0 (LT 9 14)
								(xs_tyP (NAT 2) (LT 2 7) xs_k11 xs_e11_9_0 (Teqtr (ADD 14 2) (Teqcom (ADD 9 7)))
									(mpbir (xi_k_bk_nth_0 xs_sig11) xs_sn_fe_sZf_2))))))))
		(theorem F xs_q11_9_0_5 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz))))))) fe_sZf (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_jT (NAT 5) (NAT 1) (NAT 7) xs_slen_fe_sZf (ADD1 1 5)
							(xs_finStep (NAT 4) (SUC 4)
								(xs_finStep (NAT 3) (SUC 3)
									(xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))
							(ISS (ir_n1)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n13) (ir_n12) (ir_n11) (ir_n10) (ir_n9) (ir_n1) (ir_n2)) 5) xs_sn_fe_sZf_1
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e11_9_0 (LT 1 14)
								(xs_tyS (NAT 7) (LT 7 9) xs_r11_7_0 xs_e11_7_0 xs_e11_9_0 (ADD1 12 1))))))))
		(theorem F xs_q11_9_0_6 ()
			#"xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n11 (ir_pair ir_n10 (ir_pair ir_n9 (ir_pair ir_n1 (ir_pair ir_n2 cz))))))) fe_sZf (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_jT (NAT 6) (NAT 0) (NAT 7) xs_slen_fe_sZf (ADD1 0 6)
							(xs_finStep (NAT 5) (SUC 5)
								(xs_finStep (NAT 4) (SUC 4)
									(xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))))
							(ISS (ir_n2)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n13) (ir_n12) (ir_n11) (ir_n10) (ir_n9) (ir_n1) (ir_n2)) 6) xs_sn_fe_sZf_0
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e11_9_0 (LT 2 14)
								(xs_tyS (NAT 6) (LT 6 9) xs_r11_6_0 xs_e11_6_0 xs_e11_9_0 (ADD1 11 2))))))))
		(theorem F xs_o11_9_0 () #"bk_endOk xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS
								(ir_pair (ir_n13)
									(ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n1) (ir_pair (ir_n2) (cz)))))))))
							(ISS (fe_sZf)) xs_d11_9_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e11_9_0 (LT 0 14)
								(xs_tyS (NAT 8) (LT 8 9) xs_r11_8_0 xs_e11_8_0 xs_e11_9_0 (ADD1 13 0)))
							(mpbir (xs_listC1 xs_slen_fe_sZf)
								(LST ((ir_n13) (ir_n12) (ir_n11) (ir_n10) (ir_n9) (ir_n1) (ir_n2))))
							(xs_nfs xs_e11_9_0 xs_slen_fe_sZf (ADD 14 7) (NAT 21) (LT 21 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_sZf)
									(BALL t (xs_jP xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (mz) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n1) (ir_pair (ir_n2) (cz)))))))) (fe_sZf) (cv t)) xs_q11_9_0_0 xs_q11_9_0_1 xs_q11_9_0_2 xs_q11_9_0_3 xs_q11_9_0_4 xs_q11_9_0_5 xs_q11_9_0_6))))))))
		(theorem F xs_g11_0 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz"
			'(xs_grpMid xs_o11_0_0))
		(theorem F xs_g11_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			'(xs_grpMid xs_o11_1_0))
		(theorem F xs_glen11_2 () #"bk_glen xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr11_2_0 (NAT 2) (LT 1 2) (NAT 1) (SUC 1) xs_iend11_2_1
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb0 (Tb1 (mz)))) (bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (cv t)))) (bk_isEff (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (cv t)))))
								(La1i (ax_mp (ax_mp (SUC 1) orl) orl))))))))
		(theorem F xs_g11_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s11_2_1 xs_s11_3_0 (NAT 2) xs_d11_2_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e11_2_0 (LT 0 9)
								(xs_tyS (NAT 1) (LT 1 2) xs_r11_1_0 xs_e11_1_0 xs_e11_2_0 (ADD1 8 0)))
							(xs_nfs1 xs_e11_2_0 (NAT 9) (LT 9 64)) xs_glen11_2
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb0 (Tb1 (mz)))) (bk_endOk xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (cv t))) (wa (paLT (ms (cv t)) (Tb0 (Tb1 (mz)))) (bk_midOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (cv t)))))
								(La1i (ax_mp (iani (SUC 1) xs_o11_2_1) orl))))))))
		(theorem F xs_g11_3 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz))"
			'(xs_grpMid (xs_o11_3_0 sBT)))
		(theorem F xs_g11_4 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o11_4_0))
		(theorem F xs_g11_5 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o11_5_0))
		(theorem F xs_g11_6 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o11_6_0))
		(theorem F xs_g11_7 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o11_7_0))
		(theorem F xs_g11_8 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o11_8_0))
		(theorem F xs_gl11_0 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_0_0)) (xi_nBrO (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s11_1_0))
									mEqId) orl))))))
		(theorem F xs_gl11_1 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_1_0)) (xi_nBrO (ISS (ir_fEq64)) (ISS (ir_pair (ir_n2) (ir_pair (cz) (cz)))) xs_s11_2_0))
									mEqId) orl))))))
		(theorem F xs_gl11_2 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) = (Tb0 (Tb1 mz))"
			'(xi_glUniq xs_glen11_2))
		(theorem F xs_gl11_3 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_3_0)) (xi_nBrO (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s11_4_0))
									mEqId) orl))))))
		(theorem F xs_gl11_4 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_4_0)) (xi_nBrE (ISS (ir_eSet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n3) (ir_pair (ir_n2) (cz))))) xs_s11_5_0))
									mEqId) orl))))))
		(theorem F xs_gl11_5 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_5_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s11_6_0))
									mEqId) orl))))))
		(theorem F xs_gl11_6 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_6_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n4) (ir_pair (cz) (cz)))) xs_s11_7_0))
									mEqId) orl))))))
		(theorem F xs_gl11_7 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_7_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n6) (ir_pair (ir_n1) (cz)))) xs_s11_8_0))
									mEqId) orl))))))
		(theorem F xs_gl11_8 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_8_0)) (xi_nBrO (ISS (ir_fAddr (fe_aZf) (fe_sZf))) (ISS (cz)) xs_s11_9_0))
									mEqId) orl))))))
		(theorem F xs_gl11_9 () #"bk_gl xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d11_9_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n11) (ir_pair (ir_n10) (ir_pair (ir_n9) (ir_pair (ir_n1) (ir_pair (ir_n2) (cz)))))))))))
									mEqId) orl))))))
		(theorem F xs_ch11 () #"bk_chain xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 9)
							(iani xs_iend11_9_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop11_0_0 orl) orl) (ax_mp (ax_mp xs_iop11_1_0 orl) orl)
									(ax_mp xs_ibr11_2_0 orr) (ax_mp (ax_mp xs_iop11_3_0 orl) orl)
									(ax_mp (ax_mp xs_ieff11_4_0 orr) orl) (ax_mp (ax_mp xs_iop11_5_0 orl) orl)
									(ax_mp (ax_mp xs_iop11_6_0 orl) orl) (ax_mp (ax_mp xs_iop11_7_0 orl) orl)
									(ax_mp (ax_mp xs_iop11_8_0 orl) orl))))))))
		(theorem F xs_nsp11 () #"bk_n xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(xi_nUniq xs_ch11))
		(theorem F xs_G11 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb1 (Tb0 (Tb0 (Tb1 mz)))) m -> bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (cv m)) xs_g11_0 xs_g11_1
						xs_g11_2 (xs_g11_3 sBT) xs_g11_4 xs_g11_5 xs_g11_6 xs_g11_7 xs_g11_8))))
		(theorem F xs_B11 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_blockOk xs_L (xs_D BT) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 12) (GS 12) xs_s11_0_0 xs_at11 xs_sl_fe_sZf xs_sok_fe_sZf xs_ch11
							xs_o11_9_0 (xs_G11 sBT))))))
		# Block 12: `fe_aCp`
		(def F xs_n12_2_1 () class
			#"ir_jmp ir_n9 (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 cz))))")
		(theorem F xs_s12_2_1 () #"ir_isSet xs_n12_2_1"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (ir_n9))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n5) (cz)))))))))))
		(def F xs_n12_11_0 () class
			#"ir_jmp cz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz))))))))")
		(theorem F xs_s12_11_0 () #"ir_isSet xs_n12_11_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (fe_i16) (ir_pair (fe_i15) (ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n3) (cz)))))))))))))))
		(def F xs_n12_10_0 () class #"ir_op (ir_fAddr fe_aCp fe_sCp) cz xs_n12_11_0")
		(theorem F xs_s12_10_0 () #"ir_isSet xs_n12_10_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ir_pairIsSet (ISS (cz)) xs_s12_11_0))))))
		(def F xs_n12_9_0 () class #"ir_op ir_fSub64 (ir_pair ir_n9 (ir_pair ir_n2 cz)) xs_n12_10_0")
		(theorem F xs_s12_9_0 () #"ir_isSet xs_n12_9_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n9) (ir_pair (ir_n2) (cz)))) xs_s12_10_0))))))
		(def F xs_n12_8_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n7 (ir_pair ir_n1 cz)) xs_n12_9_0")
		(theorem F xs_s12_8_0 () #"ir_isSet xs_n12_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n7) (ir_pair (ir_n1) (cz)))) xs_s12_9_0))))))
		(def F xs_n12_7_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n5 (ir_pair cz cz)) xs_n12_8_0")
		(theorem F xs_s12_7_0 () #"ir_isSet xs_n12_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s12_8_0))))))
		(def F xs_n12_6_0 () class #"ir_op (ir_fConst64 c1) cz xs_n12_7_0")
		(theorem F xs_s12_6_0 () #"ir_isSet xs_n12_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s12_7_0))))))
		(def F xs_n12_5_0 () class
			#"ir_eff (ir_eSet (ir_tWord ir_w64)) (ir_pair ir_n1 (ir_pair ir_n5 (ir_pair cz cz))) xs_n12_6_0")
		(theorem F xs_s12_5_0 () #"ir_isSet xs_n12_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n1IsSet
						(ir_pairIsSet (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (ir_n1) (ir_pair (ir_n5) (ir_pair (cz) (cz)))))
								xs_s12_6_0))))))
		(def F xs_n12_4_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n3 cz)) xs_n12_5_0")
		(theorem F xs_s12_4_0 () #"ir_isSet xs_n12_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n3) (cz)))) xs_s12_5_0))))))
		(def F xs_n12_3_0 () class #"ir_op (ir_fTable fe_hOS (ir_tWord ir_w64)) cz xs_n12_4_0")
		(theorem F xs_s12_3_0 () #"ir_isSet xs_n12_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s12_4_0))))))
		(def F xs_n12_2_0 () class #"ir_br cz xs_n12_2_1 xs_n12_3_0")
		(theorem F xs_s12_2_0 () #"ir_isSet xs_n12_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n2IsSet (ir_pairIsSet (ISS (cz)) (ir_pairIsSet xs_s12_2_1 xs_s12_3_0))))))
		(def F xs_n12_1_0 () class #"ir_op ir_fEq64 (ir_pair ir_n3 (ir_pair cz cz)) xs_n12_2_0")
		(theorem F xs_s12_1_0 () #"ir_isSet xs_n12_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fEq64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s12_2_0))))))
		(def F xs_n12_0_0 () class #"ir_op (ir_fConst64 cz) cz xs_n12_1_0")
		(theorem F xs_s12_0_0 () #"ir_isSet xs_n12_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (cz))) (ir_pairIsSet (ISS (cz)) xs_s12_1_0))))))
		(theorem F xs_sig12 () #"bk_sig xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = fe_sCp"
			(mm1-proof (xf-pf '(xs_sig (CS 13) (GS 13) (BS 13) xs_at12))))
		(theorem F xs_k12 () #"bk_k xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_k xs_sig12 xs_sl_fe_sCp))
		(theorem F xs_d12_0_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz mz = xs_n12_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 13) (GS 13) xs_s12_0_0 xs_at12) xs_s12_0_0))))
		(theorem F xs_iop12_0_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_0_0)
						(xi_isOpI (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s12_1_0)))))
		(theorem F xs_d12_1_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz = xs_n12_1_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s12_1_0 xs_d12_0_0))))
		(theorem F xs_iop12_1_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_1_0)
						(xi_isOpI (ISS (ir_fEq64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s12_2_0)))))
		(theorem F xs_d12_2_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = xs_n12_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fEq64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz))))
						xs_s12_2_0 xs_d12_1_0))))
		(theorem F xs_ibr12_2_0 () #"bk_isBr (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf '(mpbir (xi_k_bk_isBr_0 xs_d12_2_0) (xi_isBrI (ISS (cz)) xs_s12_2_1 xs_s12_3_0)))))
		(theorem F xs_nop12_2_0 () #"~ bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d12_2_0)) (xi_nOpB (ISS (cz)) xs_s12_2_1 xs_s12_3_0)))))
		(theorem F xs_d12_2_1 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) = xs_n12_2_1"
			(mm1-proof (xf-pf '(xi_nodeTB (NAT 0) (SUC 0) (ISS (cz)) xs_s12_3_0 xs_s12_2_1 xs_d12_2_0))))
		(theorem F xs_iend12_2_1 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz))"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d12_2_1)
						(xi_isJmpI (ISS (ir_n9))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n5) (cz)))))))))))
		(theorem F xs_d12_3_0 () #"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = xs_n12_3_0"
			(mm1-proof (xf-pf '(xi_nodeSB (NAT 2) (SUC 2) (ISS (cz)) xs_s12_2_1 xs_s12_3_0 xs_d12_2_0))))
		(theorem F xs_iop12_3_0 () #"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_3_0)
						(xi_isOpI (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s12_4_0)))))
		(theorem F xs_d12_4_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n12_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s12_4_0 xs_d12_3_0))))
		(theorem F xs_iop12_4_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_4_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n3) (cz)))) xs_s12_5_0)))))
		(theorem F xs_d12_5_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n12_5_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n3) (cz)))) xs_s12_5_0 xs_d12_4_0))))
		(theorem F xs_ieff12_5_0 ()
			#"bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEff_0 xs_d12_5_0)
						(xi_isEffI (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n5) (ir_pair (cz) (cz))))) xs_s12_6_0)))))
		(theorem F xs_nop12_5_0 ()
			#"~ bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mt (bi1i (xi_k_bk_isOp_0 xs_d12_5_0))
						(xi_nOpE (ISS (ir_eSet (ir_tWord (ir_w64))))
							(ISS (ir_pair (ir_n1) (ir_pair (ir_n5) (ir_pair (cz) (cz))))) xs_s12_6_0)))))
		(theorem F xs_d12_6_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n12_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSE (NAT 5) (SUC 5) (ISS (ir_eSet (ir_tWord (ir_w64))))
						(ISS (ir_pair (ir_n1) (ir_pair (ir_n5) (ir_pair (cz) (cz))))) xs_s12_6_0 xs_d12_5_0))))
		(theorem F xs_iop12_6_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_6_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s12_7_0)))))
		(theorem F xs_d12_7_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n12_7_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 6) (SUC 6) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s12_7_0 xs_d12_6_0))))
		(theorem F xs_iop12_7_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_7_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s12_8_0)))))
		(theorem F xs_d12_8_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n12_8_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 7) (SUC 7) (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz))))
						xs_s12_8_0 xs_d12_7_0))))
		(theorem F xs_iop12_8_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_8_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n7) (ir_pair (ir_n1) (cz)))) xs_s12_9_0)))))
		(theorem F xs_d12_9_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n12_9_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 8) (SUC 8) (ISS (ir_fAdd64))
						(ISS (ir_pair (ir_n7) (ir_pair (ir_n1) (cz)))) xs_s12_9_0 xs_d12_8_0))))
		(theorem F xs_iop12_9_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_9_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n9) (ir_pair (ir_n2) (cz)))) xs_s12_10_0)))))
		(theorem F xs_d12_10_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n12_10_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 9) (SUC 9) (ISS (ir_fSub64))
						(ISS (ir_pair (ir_n9) (ir_pair (ir_n2) (cz)))) xs_s12_10_0 xs_d12_9_0))))
		(theorem F xs_iop12_10_0 ()
			#"bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d12_10_0)
						(xi_isOpI (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s12_11_0)))))
		(theorem F xs_d12_11_0 ()
			#"bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n12_11_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 10) (SUC 10) (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s12_11_0
						xs_d12_10_0))))
		(theorem F xs_iend12_11_0 ()
			#"bk_isEnd (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d12_11_0)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (fe_i16) (ir_pair (fe_i15) (ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n3) (cz)))))))))))))))
		(theorem F xs_e12_0_0 () #"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k12))))
		(theorem F xs_r12_0_0 () #"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (cz)) (ISS (cz)) xs_s12_1_0 xs_d12_0_0))))
		(theorem F xs_e12_1_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop12_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_0_0) (SUC 8)))))))
		(theorem F xs_r12_1_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz) (ir_tWord ir_w1)"
			(mm1-proof (xf-pf '(xs_resEq (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s12_2_0 xs_d12_1_0))))
		(theorem F xs_e12_2_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop12_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_1_0) (SUC 9)))))))
		(theorem F xs_e12_2_1 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_3 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_nop12_2_0 (ax_mp (NAT 0) (ax_mp (NAT 2) bkS_enKeepT))) xs_e12_2_0)))))
		(theorem F xs_e12_3_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_nop12_2_0 (ax_mp (NAT 2) bkS_enKeepS)) xs_e12_2_0)))))
		(theorem F xs_r12_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s12_4_0 xs_d12_3_0))))
		(theorem F xs_e12_4_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop12_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_3_0) (SUC 10)))))))
		(theorem F xs_r12_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n3) (cz))))
						xs_s12_5_0 xs_d12_4_0))))
		(theorem F xs_e12_5_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop12_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_4_0) (SUC 11)))))))
		(theorem F xs_e12_6_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_nop12_5_0 (ax_mp (NAT 5) bkS_enKeepS)) xs_e12_5_0)))))
		(theorem F xs_r12_6_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s12_7_0 xs_d12_6_0))))
		(theorem F xs_e12_7_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_iop12_6_0 (ax_mp (NAT 6) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_6_0) (SUC 12)))))))
		(theorem F xs_r12_7_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resAdd (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s12_8_0 xs_d12_7_0))))
		(theorem F xs_e12_8_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop12_7_0 (ax_mp (NAT 7) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_7_0) (SUC 13)))))))
		(theorem F xs_r12_8_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf '(xs_resAdd (ISS (ir_pair (ir_n7) (ir_pair (ir_n1) (cz)))) xs_s12_9_0 xs_d12_8_0))))
		(theorem F xs_e12_9_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 8)))
						(Teqtr (ax_mp xs_iop12_8_0 (ax_mp (NAT 8) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_8_0) (SUC 14)))))))
		(theorem F xs_r12_9_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf '(xs_resSub (ISS (ir_pair (ir_n9) (ir_pair (ir_n2) (cz)))) xs_s12_10_0 xs_d12_9_0))))
		(theorem F xs_e12_10_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 9)))
						(Teqtr (ax_mp xs_iop12_9_0 (ax_mp (NAT 9) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_9_0) (SUC 15)))))))
		(theorem F xs_r12_10_0 ()
			#"bk_resTy (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz) (ir_tCode fe_sCp)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aCp)) (ISS (fe_sCp)) (ISS (cz)) xs_s12_11_0 xs_d12_10_0))))
		(theorem F xs_e12_11_0 ()
			#"bk_en xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 10)))
						(Teqtr (ax_mp xs_iop12_10_0 (ax_mp (NAT 10) bkS_enOpS))
							(Teqtr (Tsuceq xs_e12_10_0) (SUC 16)))))))
		(theorem F xs_o12_0_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (cz)) xs_s12_1_0 xs_d12_0_0 (xs_ltFs xs_e12_0_0 (LT 8 64))
							(CLT (cz) 18446744073709551616)) orl))))
		(theorem F xs_o12_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fEq64)) (ISS (ir_n3)) (ISS (cz)) xs_s12_2_0
							(ax_mp (ax_mp mEqId orl) orl) xs_d12_1_0 (xs_ltFs xs_e12_1_0 (LT 9 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e12_1_0 (LT 3 9)
								(xs_tyP (NAT 2) (LT 2 8) xs_k12 xs_e12_1_0 (Teqtr (ADD 9 2) (Teqcom (ADD 3 8))) (mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e12_1_0 (LT 0 9)
								(xs_tyS (NAT 0) (LT 0 1) xs_r12_0_0 xs_e12_0_0 xs_e12_1_0 (ADD1 8 0)))) orl))))
		(theorem F xs_q12_2_1_0 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 cz)))) fe_S0 mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 3) (NAT 4) xs_slen_fe_S0 (ADD1 3 0) xs_finZ (ISS (ir_n8))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n5)) 0) xs_sn_fe_S0_3
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e12_2_1 (LT 8 10)
								(xs_tyP (NAT 6) (LT 6 8) xs_k12 xs_e12_2_1 (Teqtr (ADD 10 6) (Teqcom (ADD 8 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_6))))))))
		(theorem F xs_q12_2_1_1 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 cz)))) fe_S0 (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 2) (NAT 4) xs_slen_fe_S0 (ADD1 2 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n7)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n5)) 1) xs_sn_fe_S0_2
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e12_2_1 (LT 7 10)
								(xs_tyP (NAT 5) (LT 5 8) xs_k12 xs_e12_2_1 (Teqtr (ADD 10 5) (Teqcom (ADD 7 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_5))))))))
		(theorem F xs_q12_2_1_2 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 cz)))) fe_S0 (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 1) (NAT 4) xs_slen_fe_S0 (ADD1 1 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n6))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n5)) 2) xs_sn_fe_S0_1
							(xs_argI (NAT 6) (Teqcom xs_num6) xs_e12_2_1 (LT 6 10)
								(xs_tyP (NAT 4) (LT 4 8) xs_k12 xs_e12_2_1 (Teqtr (ADD 10 4) (Teqcom (ADD 6 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_4))))))))
		(theorem F xs_q12_2_1_3 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz) (ir_pair ir_n8 (ir_pair ir_n7 (ir_pair ir_n6 (ir_pair ir_n5 cz)))) fe_S0 (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 0) (NAT 4) xs_slen_fe_S0 (ADD1 0 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n5))
							(ISS (ir_tWord (ir_w64))) (NTH ((ir_n8) (ir_n7) (ir_n6) (ir_n5)) 3) xs_sn_fe_S0_0
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e12_2_1 (LT 5 10)
								(xs_tyP (NAT 3) (LT 3 8) xs_k12 xs_e12_2_1 (Teqtr (ADD 10 3) (Teqcom (ADD 5 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_3))))))))
		(theorem F xs_o12_2_1 () #"bk_endOk xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_endJmp (ISS (ir_n9))
							(ISS (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n5) (cz))))))
							(ISS (fe_S0)) xs_d12_2_1
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e12_2_1 (LT 9 10)
								(xs_tyP (NAT 7) (LT 7 8) xs_k12 xs_e12_2_1 (Teqtr (ADD 10 7) (Teqcom (ADD 9 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_7)))
							(mpbir (xs_listC1 xs_slen_fe_S0) (LST ((ir_n8) (ir_n7) (ir_n6) (ir_n5))))
							(xs_nfs xs_e12_2_1 xs_slen_fe_S0 (ADD 10 4) (NAT 14) (LT 14 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_S0)
									(BALL t (xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (Tb1 (mz)) (ir_pair (ir_n8) (ir_pair (ir_n7) (ir_pair (ir_n6) (ir_pair (ir_n5) (cz))))) (fe_S0) (cv t)) xs_q12_2_1_0 xs_q12_2_1_1 xs_q12_2_1_2 xs_q12_2_1_3))))))))
		(theorem F xs_o12_3_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hOS)) (ISS (ir_tWord (ir_w64))) xs_s12_4_0 (NAT 0)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 0 9)) (xs_th0 sBT) (xs_te0 sBT) xs_d12_3_0
							(xs_ltFs xs_e12_3_0 (LT 10 64))) orl))))
		(theorem F xs_o12_4_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n3)) xs_s12_5_0 xs_d12_4_0
							(xs_ltFs xs_e12_4_0 (LT 11 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e12_4_0 (LT 0 11)
								(xs_tyS (NAT 3) (LT 3 4) xs_r12_3_0 xs_e12_3_0 xs_e12_4_0 (ADD1 10 0)))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e12_4_0 (LT 3 11)
								(xs_tyP (NAT 0) (LT 0 8) xs_k12 xs_e12_4_0 (Teqtr (ADD 11 0) (Teqcom (ADD 3 8))) (mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_0))))
						orl))))
		(theorem F xs_o12_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_effSet (ISS (ir_tWord (ir_w64))) (ISS (ir_n1)) (ISS (ir_n5)) (ISS (cz)) xs_s12_6_0
							xs_d12_5_0
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e12_5_0 (LT 1 12)
								(xs_tyS (NAT 3) (LT 3 5) xs_r12_3_0 xs_e12_3_0 xs_e12_5_0 (ADD1 10 1)))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e12_5_0 (LT 5 12)
								(xs_tyP (NAT 1) (LT 1 8) xs_k12 xs_e12_5_0 (Teqtr (ADD 12 1) (Teqcom (ADD 5 8))) (mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_1)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e12_5_0 (LT 0 12)
								(xs_tyS (NAT 4) (LT 4 5) xs_r12_4_0 xs_e12_4_0 xs_e12_5_0 (ADD1 11 0)))) orr))))
		(theorem F xs_o12_6_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s12_7_0 xs_d12_6_0 (xs_ltFs xs_e12_6_0 (LT 12 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o12_7_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n5)) (ISS (cz)) xs_s12_8_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d12_7_0 (xs_ltFs xs_e12_7_0 (LT 13 64))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e12_7_0 (LT 5 13)
								(xs_tyP (NAT 0) (LT 0 8) xs_k12 xs_e12_7_0 (Teqtr (ADD 13 0) (Teqcom (ADD 5 8))) (mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_0)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e12_7_0 (LT 0 13)
								(xs_tyS (NAT 6) (LT 6 7) xs_r12_6_0 xs_e12_6_0 xs_e12_7_0 (ADD1 12 0)))) orl))))
		(theorem F xs_o12_8_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n7)) (ISS (ir_n1)) xs_s12_9_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d12_8_0 (xs_ltFs xs_e12_8_0 (LT 14 64))
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e12_8_0 (LT 7 14)
								(xs_tyP (NAT 1) (LT 1 8) xs_k12 xs_e12_8_0 (Teqtr (ADD 14 1) (Teqcom (ADD 7 8))) (mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_1)))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e12_8_0 (LT 1 14)
								(xs_tyS (NAT 6) (LT 6 8) xs_r12_6_0 xs_e12_6_0 xs_e12_8_0 (ADD1 12 1)))) orl))))
		(theorem F xs_o12_9_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n9)) (ISS (ir_n2)) xs_s12_10_0 (ax_mp mEqId orr)
							xs_d12_9_0 (xs_ltFs xs_e12_9_0 (LT 15 64))
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e12_9_0 (LT 9 15)
								(xs_tyP (NAT 2) (LT 2 8) xs_k12 xs_e12_9_0 (Teqtr (ADD 15 2) (Teqcom (ADD 9 8))) (mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_2)))
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e12_9_0 (LT 2 15)
								(xs_tyS (NAT 6) (LT 6 9) xs_r12_6_0 xs_e12_6_0 xs_e12_9_0 (ADD1 12 2)))) orl))))
		(theorem F xs_o12_10_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aCp)) (ISS (fe_sCp)) xs_s12_11_0 (BS 13) (NAT 12)
							(mpbir (ordLtCongR xs_nb) (LT 12 14)) xs_at12 xs_d12_10_0
							(xs_ltFs xs_e12_10_0 (LT 16 64))) orl))))
		(theorem F xs_q12_11_0_0 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))) fe_sCp mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 7) (NAT 8) xs_slen_fe_sCp (ADD1 7 0) xs_finZ (ISS (fe_i16))
							(ISS (ir_tCode (fe_S0)))
							(NTH ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3)) 0)
							xs_sn_fe_sCp_7
							(xs_argI (NAT 16) (Teqcom xs_num16) xs_e12_11_0 (LT 16 17)
								(xs_tyP (NAT 7) (LT 7 8) xs_k12 xs_e12_11_0 (Teqtr (ADD 17 7) (Teqcom (ADD 16 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_7))))))))
		(theorem F xs_q12_11_0_1 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))) fe_sCp (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 6) (NAT 8) xs_slen_fe_sCp (ADD1 6 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (fe_i15)) (ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3)) 1)
							xs_sn_fe_sCp_6
							(xs_argI (NAT 15) (Teqcom xs_num15) xs_e12_11_0 (LT 15 17)
								(xs_tyP (NAT 6) (LT 6 8) xs_k12 xs_e12_11_0 (Teqtr (ADD 17 6) (Teqcom (ADD 15 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_6))))))))
		(theorem F xs_q12_11_0_2 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))) fe_sCp (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 5) (NAT 8) xs_slen_fe_sCp (ADD1 5 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (fe_i14))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3)) 2)
							xs_sn_fe_sCp_5
							(xs_argI (NAT 14) (Teqcom xs_num14) xs_e12_11_0 (LT 14 17)
								(xs_tyP (NAT 5) (LT 5 8) xs_k12 xs_e12_11_0 (Teqtr (ADD 17 5) (Teqcom (ADD 14 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_5))))))))
		(theorem F xs_q12_11_0_3 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))) fe_sCp (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 4) (NAT 8) xs_slen_fe_sCp (ADD1 4 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n13))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3)) 3)
							xs_sn_fe_sCp_4
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e12_11_0 (LT 13 17)
								(xs_tyP (NAT 4) (LT 4 8) xs_k12 xs_e12_11_0 (Teqtr (ADD 17 4) (Teqcom (ADD 13 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_4))))))))
		(theorem F xs_q12_11_0_4 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))) fe_sCp (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_jT (NAT 4) (NAT 3) (NAT 8) xs_slen_fe_sCp (ADD1 3 4)
							(xs_finStep (NAT 3) (SUC 3)
								(xs_finStep (NAT 2) (SUC 2)
									(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))
							(ISS (ir_n12)) (ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3)) 4)
							xs_sn_fe_sCp_3
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e12_11_0 (LT 12 17)
								(xs_tyP (NAT 3) (LT 3 8) xs_k12 xs_e12_11_0 (Teqtr (ADD 17 3) (Teqcom (ADD 12 8)))
									(mpbir (xi_k_bk_nth_0 xs_sig12) xs_sn_fe_sCp_3))))))))
		(theorem F xs_q12_11_0_5 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))) fe_sCp (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_jT (NAT 5) (NAT 2) (NAT 8) xs_slen_fe_sCp (ADD1 2 5)
							(xs_finStep (NAT 4) (SUC 4)
								(xs_finStep (NAT 3) (SUC 3)
									(xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))
							(ISS (ir_n1)) (ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3)) 5)
							xs_sn_fe_sCp_2
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e12_11_0 (LT 1 17)
								(xs_tyS (NAT 9) (LT 9 11) xs_r12_9_0 xs_e12_9_0 xs_e12_11_0 (ADD1 15 1))))))))
		(theorem F xs_q12_11_0_6 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))) fe_sCp (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_jT (NAT 6) (NAT 1) (NAT 8) xs_slen_fe_sCp (ADD1 1 6)
							(xs_finStep (NAT 5) (SUC 5)
								(xs_finStep (NAT 4) (SUC 4)
									(xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))))
							(ISS (ir_n2)) (ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3)) 6)
							xs_sn_fe_sCp_1
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e12_11_0 (LT 2 17)
								(xs_tyS (NAT 8) (LT 8 11) xs_r12_8_0 xs_e12_8_0 xs_e12_11_0 (ADD1 14 2))))))))
		(theorem F xs_q12_11_0_7 ()
			#"xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz (ir_pair fe_i16 (ir_pair fe_i15 (ir_pair fe_i14 (ir_pair ir_n13 (ir_pair ir_n12 (ir_pair ir_n1 (ir_pair ir_n2 (ir_pair ir_n3 cz)))))))) fe_sCp (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_jT (NAT 7) (NAT 0) (NAT 8) xs_slen_fe_sCp (ADD1 0 7)
							(xs_finStep (NAT 6) (SUC 6)
								(xs_finStep (NAT 5) (SUC 5)
									(xs_finStep (NAT 4) (SUC 4) (xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))))
							(ISS (ir_n3)) (ISS (ir_tWord (ir_w64)))
							(NTH ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3)) 7)
							xs_sn_fe_sCp_0
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e12_11_0 (LT 3 17)
								(xs_tyS (NAT 7) (LT 7 11) xs_r12_7_0 xs_e12_7_0 xs_e12_11_0 (ADD1 13 3))))))))
		(theorem F xs_o12_11_0 () #"bk_endOk xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS
								(ir_pair (fe_i16)
									(ir_pair (fe_i15) (ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n3) (cz))))))))))
							(ISS (fe_sCp)) xs_d12_11_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e12_11_0 (LT 0 17)
								(xs_tyS (NAT 10) (LT 10 11) xs_r12_10_0 xs_e12_10_0 xs_e12_11_0 (ADD1 16 0)))
							(mpbir (xs_listC1 xs_slen_fe_sCp)
								(LST ((fe_i16) (fe_i15) (fe_i14) (ir_n13) (ir_n12) (ir_n1) (ir_n2) (ir_n3))))
							(xs_nfs xs_e12_11_0 xs_slen_fe_sCp (ADD 17 8) (NAT 25) (LT 25 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_sCp)
									(BALL t (xs_jP xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (mz) (ir_pair (fe_i16) (ir_pair (fe_i15) (ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n3) (cz))))))))) (fe_sCp) (cv t)) xs_q12_11_0_0 xs_q12_11_0_1 xs_q12_11_0_2 xs_q12_11_0_3 xs_q12_11_0_4 xs_q12_11_0_5 xs_q12_11_0_6 xs_q12_11_0_7))))))))
		(theorem F xs_g12_0 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz"
			'(xs_grpMid xs_o12_0_0))
		(theorem F xs_g12_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz)"
			'(xs_grpMid xs_o12_1_0))
		(theorem F xs_glen12_2 () #"bk_glen xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_glenI xs_ibr12_2_0 (NAT 2) (LT 1 2) (NAT 1) (SUC 1) xs_iend12_2_1
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (or (wceq (ms (cv t)) (Tb0 (Tb1 (mz)))) (bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (cv t)))) (bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (cv t)))))
								(La1i (ax_mp (ax_mp (SUC 1) orl) orl))))))))
		(theorem F xs_g12_2 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_grpBr (ISS (cz)) xs_s12_2_1 xs_s12_3_0 (NAT 2) xs_d12_2_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e12_2_0 (LT 0 10)
								(xs_tyS (NAT 1) (LT 1 2) xs_r12_1_0 xs_e12_1_0 xs_e12_2_0 (ADD1 9 0)))
							(xs_nfs1 xs_e12_2_0 (NAT 10) (LT 10 64)) xs_glen12_2
							(CALL t
								(wi (paLT (mz) (cv t))
									(or (wa (wceq (ms (cv t)) (Tb0 (Tb1 (mz)))) (bk_endOk xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (cv t))) (wa (paLT (ms (cv t)) (Tb0 (Tb1 (mz)))) (bk_midOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (Tb0 (Tb1 (mz))) (cv t)))))
								(La1i (ax_mp (iani (SUC 1) xs_o12_2_1) orl))))))))
		(theorem F xs_g12_3 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz))"
			'(xs_grpMid (xs_o12_3_0 sBT)))
		(theorem F xs_g12_4 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o12_4_0))
		(theorem F xs_g12_5 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o12_5_0))
		(theorem F xs_g12_6 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o12_6_0))
		(theorem F xs_g12_7 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o12_7_0))
		(theorem F xs_g12_8 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o12_8_0))
		(theorem F xs_g12_9 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o12_9_0))
		(theorem F xs_g12_10 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o12_10_0))
		(theorem F xs_gl12_0 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_0_0)) (xi_nBrO (ISS (ir_fConst64 (cz))) (ISS (cz)) xs_s12_1_0))
									mEqId) orl))))))
		(theorem F xs_gl12_1 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_1_0)) (xi_nBrO (ISS (ir_fEq64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s12_2_0))
									mEqId) orl))))))
		(theorem F xs_gl12_2 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) = (Tb0 (Tb1 mz))"
			'(xi_glUniq xs_glen12_2))
		(theorem F xs_gl12_3 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_3_0)) (xi_nBrO (ISS (ir_fTable (fe_hOS) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s12_4_0))
									mEqId) orl))))))
		(theorem F xs_gl12_4 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_4_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n3) (cz)))) xs_s12_5_0))
									mEqId) orl))))))
		(theorem F xs_gl12_5 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_5_0)) (xi_nBrE (ISS (ir_eSet (ir_tWord (ir_w64)))) (ISS (ir_pair (ir_n1) (ir_pair (ir_n5) (ir_pair (cz) (cz))))) xs_s12_6_0))
									mEqId) orl))))))
		(theorem F xs_gl12_6 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_6_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s12_7_0))
									mEqId) orl))))))
		(theorem F xs_gl12_7 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_7_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n5) (ir_pair (cz) (cz)))) xs_s12_8_0))
									mEqId) orl))))))
		(theorem F xs_gl12_8 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_8_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n7) (ir_pair (ir_n1) (cz)))) xs_s12_9_0))
									mEqId) orl))))))
		(theorem F xs_gl12_9 () #"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_9_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n9) (ir_pair (ir_n2) (cz)))) xs_s12_10_0))
									mEqId) orl))))))
		(theorem F xs_gl12_10 ()
			#"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_10_0)) (xi_nBrO (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s12_11_0))
									mEqId) orl))))))
		(theorem F xs_gl12_11 ()
			#"bk_gl xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d12_11_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (fe_i16) (ir_pair (fe_i15) (ir_pair (fe_i14) (ir_pair (ir_n13) (ir_pair (ir_n12) (ir_pair (ir_n1) (ir_pair (ir_n2) (ir_pair (ir_n3) (cz))))))))))))
									mEqId) orl))))))
		(theorem F xs_ch12 () #"bk_chain xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 11)
							(iani xs_iend12_11_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop12_0_0 orl) orl) (ax_mp (ax_mp xs_iop12_1_0 orl) orl)
									(ax_mp xs_ibr12_2_0 orr) (ax_mp (ax_mp xs_iop12_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop12_4_0 orl) orl) (ax_mp (ax_mp xs_ieff12_5_0 orr) orl)
									(ax_mp (ax_mp xs_iop12_6_0 orl) orl) (ax_mp (ax_mp xs_iop12_7_0 orl) orl)
									(ax_mp (ax_mp xs_iop12_8_0 orl) orl) (ax_mp (ax_mp xs_iop12_9_0 orl) orl)
									(ax_mp (ax_mp xs_iop12_10_0 orl) orl))))))))
		(theorem F xs_nsp12 () #"bk_n xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(xi_nUniq xs_ch12))
		(theorem F xs_G12 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb1 (Tb1 (Tb0 (Tb1 mz)))) m -> bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (cv m)) xs_g12_0 xs_g12_1
						xs_g12_2 (xs_g12_3 sBT) xs_g12_4 xs_g12_5 xs_g12_6 xs_g12_7 xs_g12_8 xs_g12_9
						xs_g12_10))))
		(theorem F xs_B12 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_blockOk xs_L (xs_D BT) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 13) (GS 13) xs_s12_0_0 xs_at12 xs_sl_fe_sCp xs_sok_fe_sCp xs_ch12
							xs_o12_11_0 (xs_G12 sBT))))))
		# Block 13: `fe_aRet`
		(def F xs_n13_15_0 () class
			#"ir_jmp cz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz))))))))")
		(theorem F xs_s13_15_0 () #"ir_isSet xs_n13_15_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_n3IsSet
						(ir_pairIsSet (ISS (cz))
							(ISS
								(ir_pair (ir_n3) (ir_pair (ir_n5) (ir_pair (ir_n13) (ir_pair (ir_n7) (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (ir_n9) (ir_pair (ir_n2) (cz)))))))))))))))
		(def F xs_n13_14_0 () class #"ir_op (ir_fAddr fe_aCp fe_sCp) cz xs_n13_15_0")
		(theorem F xs_s13_14_0 () #"ir_isSet xs_n13_14_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ir_pairIsSet (ISS (cz)) xs_s13_15_0))))))
		(def F xs_n13_13_0 () class #"ir_op ir_fAdd64 (ir_pair ir_n7 (ir_pair ir_n9 cz)) xs_n13_14_0")
		(theorem F xs_s13_13_0 () #"ir_isSet xs_n13_13_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fAdd64))
							(ir_pairIsSet (ISS (ir_pair (ir_n7) (ir_pair (ir_n9) (cz)))) xs_s13_14_0))))))
		(def F xs_n13_12_0 () class #"ir_op ir_fSub64 (ir_pair ir_n12 (ir_pair ir_n8 cz)) xs_n13_13_0")
		(theorem F xs_s13_12_0 () #"ir_isSet xs_n13_12_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n12) (ir_pair (ir_n8) (cz)))) xs_s13_13_0))))))
		(def F xs_n13_11_0 () class
			#"ir_op (ir_fGet (ir_tCode fe_S0)) (ir_pair cz (ir_pair ir_n9 cz)) xs_n13_12_0")
		(theorem F xs_s13_11_0 () #"ir_isSet xs_n13_11_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n9) (cz)))) xs_s13_12_0))))))
		(def F xs_n13_10_0 () class #"ir_op (ir_fTable fe_hC1 (ir_tCode fe_S0)) cz xs_n13_11_0")
		(theorem F xs_s13_10_0 () #"ir_isSet xs_n13_10_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0))))
							(ir_pairIsSet (ISS (cz)) xs_s13_11_0))))))
		(def F xs_n13_9_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n7 cz)) xs_n13_10_0")
		(theorem F xs_s13_9_0 () #"ir_isSet xs_n13_9_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n7) (cz)))) xs_s13_10_0))))))
		(def F xs_n13_8_0 () class #"ir_op (ir_fTable fe_hU (ir_tWord ir_w64)) cz xs_n13_9_0")
		(theorem F xs_s13_8_0 () #"ir_isSet xs_n13_8_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s13_9_0))))))
		(def F xs_n13_7_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n5 cz)) xs_n13_8_0")
		(theorem F xs_s13_7_0 () #"ir_isSet xs_n13_7_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n5) (cz)))) xs_s13_8_0))))))
		(def F xs_n13_6_0 () class #"ir_op (ir_fTable fe_hF (ir_tWord ir_w64)) cz xs_n13_7_0")
		(theorem F xs_s13_6_0 () #"ir_isSet xs_n13_6_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s13_7_0))))))
		(def F xs_n13_5_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n3 cz)) xs_n13_6_0")
		(theorem F xs_s13_5_0 () #"ir_isSet xs_n13_5_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n3) (cz)))) xs_s13_6_0))))))
		(def F xs_n13_4_0 () class #"ir_op (ir_fTable fe_hB (ir_tWord ir_w64)) cz xs_n13_5_0")
		(theorem F xs_s13_4_0 () #"ir_isSet xs_n13_4_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s13_5_0))))))
		(def F xs_n13_3_0 () class
			#"ir_op (ir_fGet (ir_tWord ir_w64)) (ir_pair cz (ir_pair ir_n1 cz)) xs_n13_4_0")
		(theorem F xs_s13_3_0 () #"ir_isSet xs_n13_3_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s13_4_0))))))
		(def F xs_n13_2_0 () class #"ir_op (ir_fTable fe_hN (ir_tWord ir_w64)) cz xs_n13_3_0")
		(theorem F xs_s13_2_0 () #"ir_isSet xs_n13_2_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64))))
							(ir_pairIsSet (ISS (cz)) xs_s13_3_0))))))
		(def F xs_n13_1_0 () class #"ir_op ir_fSub64 (ir_pair ir_n3 (ir_pair cz cz)) xs_n13_2_0")
		(theorem F xs_s13_1_0 () #"ir_isSet xs_n13_1_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fSub64))
							(ir_pairIsSet (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s13_2_0))))))
		(def F xs_n13_0_0 () class #"ir_op (ir_fConst64 c1) cz xs_n13_1_0")
		(theorem F xs_s13_0_0 () #"ir_isSet xs_n13_0_0"
			(mm1-proof
				(xf-pf
					'(ir_pairIsSet ir_czIsSet
						(ir_pairIsSet (ISS (ir_fConst64 (c1))) (ir_pairIsSet (ISS (cz)) xs_s13_1_0))))))
		(theorem F xs_sig13 () #"bk_sig xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = fe_S0"
			(mm1-proof (xf-pf '(xs_sig (CS 14) (GS 14) (BS 14) xs_at13))))
		(theorem F xs_k13 () #"bk_k xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_k xs_sig13 xs_sl_fe_S0))
		(theorem F xs_d13_0_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz mz = xs_n13_0_0"
			(mm1-proof (xf-pf '(xi_node0 (xs_body (CS 14) (GS 14) xs_s13_0_0 xs_at13) xs_s13_0_0))))
		(theorem F xs_iop13_0_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_0_0)
						(xi_isOpI (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s13_1_0)))))
		(theorem F xs_d13_1_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz = xs_n13_1_0"
			(mm1-proof
				(xf-pf '(xi_nodeSO (NAT 0) (SUC 0) (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s13_1_0 xs_d13_0_0))))
		(theorem F xs_iop13_1_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_1_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s13_2_0)))))
		(theorem F xs_d13_2_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = xs_n13_2_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 1) (SUC 1) (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz))))
						xs_s13_2_0 xs_d13_1_0))))
		(theorem F xs_iop13_2_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_2_0)
						(xi_isOpI (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s13_3_0)))))
		(theorem F xs_d13_3_0 () #"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = xs_n13_3_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 2) (SUC 2) (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s13_3_0 xs_d13_2_0))))
		(theorem F xs_iop13_3_0 () #"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_3_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s13_4_0)))))
		(theorem F xs_d13_4_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = xs_n13_4_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 3) (SUC 3) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s13_4_0 xs_d13_3_0))))
		(theorem F xs_iop13_4_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_4_0)
						(xi_isOpI (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s13_5_0)))))
		(theorem F xs_d13_5_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = xs_n13_5_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 4) (SUC 4) (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s13_5_0 xs_d13_4_0))))
		(theorem F xs_iop13_5_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_5_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n3) (cz)))) xs_s13_6_0)))))
		(theorem F xs_d13_6_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = xs_n13_6_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 5) (SUC 5) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n3) (cz)))) xs_s13_6_0 xs_d13_5_0))))
		(theorem F xs_iop13_6_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_6_0)
						(xi_isOpI (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s13_7_0)))))
		(theorem F xs_d13_7_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = xs_n13_7_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 6) (SUC 6) (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s13_7_0 xs_d13_6_0))))
		(theorem F xs_iop13_7_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_7_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n5) (cz)))) xs_s13_8_0)))))
		(theorem F xs_d13_8_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n13_8_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 7) (SUC 7) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n5) (cz)))) xs_s13_8_0 xs_d13_7_0))))
		(theorem F xs_iop13_8_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_8_0)
						(xi_isOpI (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s13_9_0)))))
		(theorem F xs_d13_9_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = xs_n13_9_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 8) (SUC 8) (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64)))) (ISS (cz))
						xs_s13_9_0 xs_d13_8_0))))
		(theorem F xs_iop13_9_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_9_0)
						(xi_isOpI (ISS (ir_fGet (ir_tWord (ir_w64))))
							(ISS (ir_pair (cz) (ir_pair (ir_n7) (cz)))) xs_s13_10_0)))))
		(theorem F xs_d13_10_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n13_10_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 9) (SUC 9) (ISS (ir_fGet (ir_tWord (ir_w64))))
						(ISS (ir_pair (cz) (ir_pair (ir_n7) (cz)))) xs_s13_10_0 xs_d13_9_0))))
		(theorem F xs_iop13_10_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_10_0)
						(xi_isOpI (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s13_11_0)))))
		(theorem F xs_d13_11_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = xs_n13_11_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 10) (SUC 10) (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz))
						xs_s13_11_0 xs_d13_10_0))))
		(theorem F xs_iop13_11_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_11_0)
						(xi_isOpI (ISS (ir_fGet (ir_tCode (fe_S0))))
							(ISS (ir_pair (cz) (ir_pair (ir_n9) (cz)))) xs_s13_12_0)))))
		(theorem F xs_d13_12_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = xs_n13_12_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 11) (SUC 11) (ISS (ir_fGet (ir_tCode (fe_S0))))
						(ISS (ir_pair (cz) (ir_pair (ir_n9) (cz)))) xs_s13_12_0 xs_d13_11_0))))
		(theorem F xs_iop13_12_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_12_0)
						(xi_isOpI (ISS (ir_fSub64)) (ISS (ir_pair (ir_n12) (ir_pair (ir_n8) (cz))))
							xs_s13_13_0)))))
		(theorem F xs_d13_13_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz = xs_n13_13_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 12) (SUC 12) (ISS (ir_fSub64))
						(ISS (ir_pair (ir_n12) (ir_pair (ir_n8) (cz)))) xs_s13_13_0 xs_d13_12_0))))
		(theorem F xs_iop13_13_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_13_0)
						(xi_isOpI (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n7) (ir_pair (ir_n9) (cz)))) xs_s13_14_0)))))
		(theorem F xs_d13_14_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz = xs_n13_14_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 13) (SUC 13) (ISS (ir_fAdd64))
						(ISS (ir_pair (ir_n7) (ir_pair (ir_n9) (cz)))) xs_s13_14_0 xs_d13_13_0))))
		(theorem F xs_iop13_14_0 ()
			#"bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isOp_0 xs_d13_14_0)
						(xi_isOpI (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s13_15_0)))))
		(theorem F xs_d13_15_0 ()
			#"bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz = xs_n13_15_0"
			(mm1-proof
				(xf-pf
					'(xi_nodeSO (NAT 14) (SUC 14) (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s13_15_0
						xs_d13_14_0))))
		(theorem F xs_iend13_15_0 ()
			#"bk_isEnd (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz)"
			(mm1-proof
				(xf-pf
					'(mpbir (xi_k_bk_isEnd_0 xs_d13_15_0)
						(xi_isJmpI (ISS (cz))
							(ISS
								(ir_pair (ir_n3) (ir_pair (ir_n5) (ir_pair (ir_n13) (ir_pair (ir_n7) (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (ir_n9) (ir_pair (ir_n2) (cz)))))))))))))))
		(theorem F xs_e13_0_0 () #"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz mz = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof (xf-pf '(Teqtr bkS_enStart xs_k13))))
		(theorem F xs_r13_0_0 () #"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resC64 (ISS (c1)) (ISS (cz)) xs_s13_1_0 xs_d13_0_0))))
		(theorem F xs_e13_1_0 () #"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 0)))
						(Teqtr (ax_mp xs_iop13_0_0 (ax_mp (NAT 0) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_0_0) (SUC 4)))))))
		(theorem F xs_r13_1_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz) (ir_tWord ir_w64)"
			(mm1-proof (xf-pf '(xs_resSub (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s13_2_0 xs_d13_1_0))))
		(theorem F xs_e13_2_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 1)))
						(Teqtr (ax_mp xs_iop13_1_0 (ax_mp (NAT 1) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_1_0) (SUC 5)))))))
		(theorem F xs_r13_2_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s13_3_0 xs_d13_2_0))))
		(theorem F xs_e13_3_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz = (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 2)))
						(Teqtr (ax_mp xs_iop13_2_0 (ax_mp (NAT 2) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_2_0) (SUC 6)))))))
		(theorem F xs_r13_3_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz))))
						xs_s13_4_0 xs_d13_3_0))))
		(theorem F xs_e13_4_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 3)))
						(Teqtr (ax_mp xs_iop13_3_0 (ax_mp (NAT 3) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_3_0) (SUC 7)))))))
		(theorem F xs_r13_4_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s13_5_0 xs_d13_4_0))))
		(theorem F xs_e13_5_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 4)))
						(Teqtr (ax_mp xs_iop13_4_0 (ax_mp (NAT 4) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_4_0) (SUC 8)))))))
		(theorem F xs_r13_5_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n3) (cz))))
						xs_s13_6_0 xs_d13_5_0))))
		(theorem F xs_e13_6_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 5)))
						(Teqtr (ax_mp xs_iop13_5_0 (ax_mp (NAT 5) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_5_0) (SUC 9)))))))
		(theorem F xs_r13_6_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hF)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s13_7_0 xs_d13_6_0))))
		(theorem F xs_e13_7_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 6)))
						(Teqtr (ax_mp xs_iop13_6_0 (ax_mp (NAT 6) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_6_0) (SUC 10)))))))
		(theorem F xs_r13_7_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n5) (cz))))
						xs_s13_8_0 xs_d13_7_0))))
		(theorem F xs_e13_8_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 7)))
						(Teqtr (ax_mp xs_iop13_7_0 (ax_mp (NAT 7) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_7_0) (SUC 11)))))))
		(theorem F xs_r13_8_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tTable ir_w64 (ir_tWord ir_w64))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hU)) (ISS (ir_tWord (ir_w64))) (ISS (cz)) xs_s13_9_0 xs_d13_8_0))))
		(theorem F xs_e13_9_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 8)))
						(Teqtr (ax_mp xs_iop13_8_0 (ax_mp (NAT 8) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_8_0) (SUC 12)))))))
		(theorem F xs_r13_9_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tWord (ir_w64))) (ISS (ir_pair (cz) (ir_pair (ir_n7) (cz))))
						xs_s13_10_0 xs_d13_9_0))))
		(theorem F xs_e13_10_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 9)))
						(Teqtr (ax_mp xs_iop13_9_0 (ax_mp (NAT 9) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_9_0) (SUC 13)))))))
		(theorem F xs_r13_10_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz) (ir_tTable ir_w64 (ir_tCode fe_S0))"
			(mm1-proof
				(xf-pf '(xs_resTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) (ISS (cz)) xs_s13_11_0 xs_d13_10_0))))
		(theorem F xs_e13_11_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 10)))
						(Teqtr (ax_mp xs_iop13_10_0 (ax_mp (NAT 10) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_10_0) (SUC 14)))))))
		(theorem F xs_r13_11_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz) (ir_tCode fe_S0)"
			(mm1-proof
				(xf-pf
					'(xs_resGet (ISS (ir_tCode (fe_S0))) (ISS (ir_pair (cz) (ir_pair (ir_n9) (cz))))
						xs_s13_12_0 xs_d13_11_0))))
		(theorem F xs_e13_12_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 11)))
						(Teqtr (ax_mp xs_iop13_11_0 (ax_mp (NAT 11) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_11_0) (SUC 15)))))))
		(theorem F xs_r13_12_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf '(xs_resSub (ISS (ir_pair (ir_n12) (ir_pair (ir_n8) (cz)))) xs_s13_13_0 xs_d13_12_0))))
		(theorem F xs_e13_13_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 12)))
						(Teqtr (ax_mp xs_iop13_12_0 (ax_mp (NAT 12) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_12_0) (SUC 16)))))))
		(theorem F xs_r13_13_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz) (ir_tWord ir_w64)"
			(mm1-proof
				(xf-pf '(xs_resAdd (ISS (ir_pair (ir_n7) (ir_pair (ir_n9) (cz)))) xs_s13_14_0 xs_d13_13_0))))
		(theorem F xs_e13_14_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 13)))
						(Teqtr (ax_mp xs_iop13_13_0 (ax_mp (NAT 13) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_13_0) (SUC 17)))))))
		(theorem F xs_r13_14_0 ()
			#"bk_resTy (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz) (ir_tCode fe_sCp)"
			(mm1-proof (xf-pf '(xs_resAddr (ISS (fe_aCp)) (ISS (fe_sCp)) (ISS (cz)) xs_s13_15_0 xs_d13_14_0))))
		(theorem F xs_e13_15_0 ()
			#"bk_en xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(xf-pf
					'(Teqtr (xi_k_bk_en_2 (Teqcom (SUC 14)))
						(Teqtr (ax_mp xs_iop13_14_0 (ax_mp (NAT 14) bkS_enOpS))
							(Teqtr (Tsuceq xs_e13_14_0) (SUC 18)))))))
		(theorem F xs_o13_0_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opC64 (CNAT (c1)) xs_s13_1_0 xs_d13_0_0 (xs_ltFs xs_e13_0_0 (LT 4 64))
							(CLT (c1) 18446744073709551616)) orl))))
		(theorem F xs_o13_1_0 ((BT class)) #"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n3)) (ISS (cz)) xs_s13_2_0 (ax_mp mEqId orr)
							xs_d13_1_0 (xs_ltFs xs_e13_1_0 (LT 5 64))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e13_1_0 (LT 3 5)
								(xs_tyP (NAT 2) (LT 2 4) xs_k13 xs_e13_1_0 (Teqtr (ADD 5 2) (Teqcom (ADD 3 4))) (mpbir (xi_k_bk_nth_0 xs_sig13) xs_sn_fe_S0_2)))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e13_1_0 (LT 0 5)
								(xs_tyS (NAT 0) (LT 0 1) xs_r13_0_0 xs_e13_0_0 xs_e13_1_0 (ADD1 4 0)))) orl))))
		(theorem F xs_o13_2_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hN)) (ISS (ir_tWord (ir_w64))) xs_s13_3_0 (NAT 2)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 2 9)) (xs_th2 sBT) (xs_te2 sBT) xs_d13_2_0
							(xs_ltFs xs_e13_2_0 (LT 6 64))) orl))))
		(theorem F xs_o13_3_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n1)) xs_s13_4_0 xs_d13_3_0
							(xs_ltFs xs_e13_3_0 (LT 7 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e13_3_0 (LT 0 7)
								(xs_tyS (NAT 2) (LT 2 3) xs_r13_2_0 xs_e13_2_0 xs_e13_3_0 (ADD1 6 0)))
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e13_3_0 (LT 1 7)
								(xs_tyS (NAT 1) (LT 1 3) xs_r13_1_0 xs_e13_1_0 xs_e13_3_0 (ADD1 5 1)))) orl))))
		(theorem F xs_o13_4_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hB)) (ISS (ir_tWord (ir_w64))) xs_s13_5_0 (NAT 3)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 3 9)) (xs_th3 sBT) (xs_te3 sBT) xs_d13_4_0
							(xs_ltFs xs_e13_4_0 (LT 8 64))) orl))))
		(theorem F xs_o13_5_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n3)) xs_s13_6_0 xs_d13_5_0
							(xs_ltFs xs_e13_5_0 (LT 9 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e13_5_0 (LT 0 9)
								(xs_tyS (NAT 4) (LT 4 5) xs_r13_4_0 xs_e13_4_0 xs_e13_5_0 (ADD1 8 0)))
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e13_5_0 (LT 3 9)
								(xs_tyS (NAT 1) (LT 1 5) xs_r13_1_0 xs_e13_1_0 xs_e13_5_0 (ADD1 5 3)))) orl))))
		(theorem F xs_o13_6_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hF)) (ISS (ir_tWord (ir_w64))) xs_s13_7_0 (NAT 4)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 4 9)) (xs_th4 sBT) (xs_te4 sBT) xs_d13_6_0
							(xs_ltFs xs_e13_6_0 (LT 10 64))) orl))))
		(theorem F xs_o13_7_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n5)) xs_s13_8_0 xs_d13_7_0
							(xs_ltFs xs_e13_7_0 (LT 11 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e13_7_0 (LT 0 11)
								(xs_tyS (NAT 6) (LT 6 7) xs_r13_6_0 xs_e13_6_0 xs_e13_7_0 (ADD1 10 0)))
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e13_7_0 (LT 5 11)
								(xs_tyS (NAT 1) (LT 1 7) xs_r13_1_0 xs_e13_1_0 xs_e13_7_0 (ADD1 5 5)))) orl))))
		(theorem F xs_o13_8_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hU)) (ISS (ir_tWord (ir_w64))) xs_s13_9_0 (NAT 5)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 5 9)) (xs_th5 sBT) (xs_te5 sBT) xs_d13_8_0
							(xs_ltFs xs_e13_8_0 (LT 12 64))) orl))))
		(theorem F xs_o13_9_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tWord (ir_w64))) (ISS (cz)) (ISS (ir_n7)) xs_s13_10_0 xs_d13_9_0
							(xs_ltFs xs_e13_9_0 (LT 13 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e13_9_0 (LT 0 13)
								(xs_tyS (NAT 8) (LT 8 9) xs_r13_8_0 xs_e13_8_0 xs_e13_9_0 (ADD1 12 0)))
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e13_9_0 (LT 7 13)
								(xs_tyS (NAT 1) (LT 1 9) xs_r13_1_0 xs_e13_1_0 xs_e13_9_0 (ADD1 5 7)))) orl))))
		(theorem F xs_o13_10_0 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opTab (ISS (fe_hC1)) (ISS (ir_tCode (fe_S0))) xs_s13_11_0 (NAT 6)
							(mpbir (ordLtCongR (xs_nt sBT)) (LT 6 9)) (xs_th6 sBT) (xs_te6 sBT) xs_d13_10_0
							(xs_ltFs xs_e13_10_0 (LT 14 64))) orl))))
		(theorem F xs_o13_11_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opGet (ISS (ir_tCode (fe_S0))) (ISS (cz)) (ISS (ir_n9)) xs_s13_12_0 xs_d13_11_0
							(xs_ltFs xs_e13_11_0 (LT 15 64))
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e13_11_0 (LT 0 15)
								(xs_tyS (NAT 10) (LT 10 11) xs_r13_10_0 xs_e13_10_0 xs_e13_11_0 (ADD1 14 0)))
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e13_11_0 (LT 9 15)
								(xs_tyS (NAT 1) (LT 1 11) xs_r13_1_0 xs_e13_1_0 xs_e13_11_0 (ADD1 5 9)))) orl))))
		(theorem F xs_o13_12_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fSub64)) (ISS (ir_n12)) (ISS (ir_n8)) xs_s13_13_0 (ax_mp mEqId orr)
							xs_d13_12_0 (xs_ltFs xs_e13_12_0 (LT 16 64))
							(xs_argI (NAT 12) (Teqcom xs_num12) xs_e13_12_0 (LT 12 16)
								(xs_tyP (NAT 0) (LT 0 4) xs_k13 xs_e13_12_0 (Teqtr (ADD 16 0) (Teqcom (ADD 12 4))) (mpbir (xi_k_bk_nth_0 xs_sig13) xs_sn_fe_S0_0)))
							(xs_argI (NAT 8) (Teqcom xs_num8) xs_e13_12_0 (LT 8 16)
								(xs_tyS (NAT 3) (LT 3 12) xs_r13_3_0 xs_e13_3_0 xs_e13_12_0 (ADD1 7 8)))) orl))))
		(theorem F xs_o13_13_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opBin (ISS (ir_fAdd64)) (ISS (ir_n7)) (ISS (ir_n9)) xs_s13_14_0
							(ax_mp (ax_mp mEqId orr) orl) xs_d13_13_0 (xs_ltFs xs_e13_13_0 (LT 17 64))
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e13_13_0 (LT 7 17)
								(xs_tyS (NAT 5) (LT 5 13) xs_r13_5_0 xs_e13_5_0 xs_e13_13_0 (ADD1 9 7)))
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e13_13_0 (LT 9 17)
								(xs_tyS (NAT 3) (LT 3 13) xs_r13_3_0 xs_e13_3_0 xs_e13_13_0 (ADD1 7 9)))) orl))))
		(theorem F xs_o13_14_0 ((BT class))
			#"bk_midOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(xf-pf
					'(ax_mp
						(xs_opAddr (ISS (fe_aCp)) (ISS (fe_sCp)) xs_s13_15_0 (BS 13) (NAT 12)
							(mpbir (ordLtCongR xs_nb) (LT 12 14)) xs_at12 xs_d13_14_0
							(xs_ltFs xs_e13_14_0 (LT 18 64))) orl))))
		(theorem F xs_q13_15_0_0 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))) fe_sCp mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_jT (NAT 0) (NAT 7) (NAT 8) xs_slen_fe_sCp (ADD1 7 0) xs_finZ (ISS (ir_n3))
							(ISS (ir_tCode (fe_S0)))
							(NTH ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2)) 0)
							xs_sn_fe_sCp_7
							(xs_argI (NAT 3) (Teqcom xs_num3) xs_e13_15_0 (LT 3 19)
								(xs_tyS (NAT 11) (LT 11 15) xs_r13_11_0 xs_e13_11_0 xs_e13_15_0 (ADD1 15 3))))))))
		(theorem F xs_q13_15_0_1 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_jT (NAT 1) (NAT 6) (NAT 8) xs_slen_fe_sCp (ADD1 6 1)
							(xs_finStep (NAT 0) (SUC 0) xs_finZ) (ISS (ir_n5)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2)) 1)
							xs_sn_fe_sCp_6
							(xs_argI (NAT 5) (Teqcom xs_num5) xs_e13_15_0 (LT 5 19)
								(xs_tyS (NAT 9) (LT 9 15) xs_r13_9_0 xs_e13_9_0 xs_e13_15_0 (ADD1 13 5))))))))
		(theorem F xs_q13_15_0_2 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb0 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_jT (NAT 2) (NAT 5) (NAT 8) xs_slen_fe_sCp (ADD1 5 2)
							(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)) (ISS (ir_n13))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2)) 2)
							xs_sn_fe_sCp_5
							(xs_argI (NAT 13) (Teqcom xs_num13) xs_e13_15_0 (LT 13 19)
								(xs_tyS (NAT 1) (LT 1 15) xs_r13_1_0 xs_e13_1_0 xs_e13_15_0 (ADD1 5 13))))))))
		(theorem F xs_q13_15_0_3 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb1 (Tb1 mz))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_jT (NAT 3) (NAT 4) (NAT 8) xs_slen_fe_sCp (ADD1 4 3)
							(xs_finStep (NAT 2) (SUC 2)
								(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))) (ISS (ir_n7))
							(ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2)) 3)
							xs_sn_fe_sCp_4
							(xs_argI (NAT 7) (Teqcom xs_num7) xs_e13_15_0 (LT 7 19)
								(xs_tyS (NAT 7) (LT 7 15) xs_r13_7_0 xs_e13_7_0 xs_e13_15_0 (ADD1 11 7))))))))
		(theorem F xs_q13_15_0_4 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_jT (NAT 4) (NAT 3) (NAT 8) xs_slen_fe_sCp (ADD1 3 4)
							(xs_finStep (NAT 3) (SUC 3)
								(xs_finStep (NAT 2) (SUC 2)
									(xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))
							(ISS (ir_n1)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2)) 4)
							xs_sn_fe_sCp_3
							(xs_argI (NAT 1) (Teqcom xs_num1) xs_e13_15_0 (LT 1 19)
								(xs_tyS (NAT 13) (LT 13 15) xs_r13_13_0 xs_e13_13_0 xs_e13_15_0 (ADD1 17 1))))))))
		(theorem F xs_q13_15_0_5 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_jT (NAT 5) (NAT 2) (NAT 8) xs_slen_fe_sCp (ADD1 2 5)
							(xs_finStep (NAT 4) (SUC 4)
								(xs_finStep (NAT 3) (SUC 3)
									(xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))
							(ISS (ir_n11)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2)) 5)
							xs_sn_fe_sCp_2
							(xs_argI (NAT 11) (Teqcom xs_num11) xs_e13_15_0 (LT 11 19)
								(xs_tyS (NAT 3) (LT 3 15) xs_r13_3_0 xs_e13_3_0 xs_e13_15_0 (ADD1 7 11))))))))
		(theorem F xs_q13_15_0_6 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_jT (NAT 6) (NAT 1) (NAT 8) xs_slen_fe_sCp (ADD1 1 6)
							(xs_finStep (NAT 5) (SUC 5)
								(xs_finStep (NAT 4) (SUC 4)
									(xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ))))))
							(ISS (ir_n9)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2)) 6)
							xs_sn_fe_sCp_1
							(xs_argI (NAT 9) (Teqcom xs_num9) xs_e13_15_0 (LT 9 19)
								(xs_tyS (NAT 5) (LT 5 15) xs_r13_5_0 xs_e13_5_0 xs_e13_15_0 (ADD1 9 9))))))))
		(theorem F xs_q13_15_0_7 ()
			#"xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz (ir_pair ir_n3 (ir_pair ir_n5 (ir_pair ir_n13 (ir_pair ir_n7 (ir_pair ir_n1 (ir_pair ir_n11 (ir_pair ir_n9 (ir_pair ir_n2 cz)))))))) fe_sCp (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_jT (NAT 7) (NAT 0) (NAT 8) xs_slen_fe_sCp (ADD1 0 7)
							(xs_finStep (NAT 6) (SUC 6)
								(xs_finStep (NAT 5) (SUC 5)
									(xs_finStep (NAT 4) (SUC 4) (xs_finStep (NAT 3) (SUC 3) (xs_finStep (NAT 2) (SUC 2) (xs_finStep (NAT 1) (SUC 1) (xs_finStep (NAT 0) (SUC 0) xs_finZ)))))))
							(ISS (ir_n2)) (ISS (ir_tWord (ir_w64)))
							(NTH ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2)) 7)
							xs_sn_fe_sCp_0
							(xs_argI (NAT 2) (Teqcom xs_num2) xs_e13_15_0 (LT 2 19)
								(xs_tyS (NAT 12) (LT 12 15) xs_r13_12_0 xs_e13_12_0 xs_e13_15_0 (ADD1 16 2))))))))
		(theorem F xs_o13_15_0 () #"bk_endOk xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) mz"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_endJmp (ISS (cz))
							(ISS
								(ir_pair (ir_n3)
									(ir_pair (ir_n5) (ir_pair (ir_n13) (ir_pair (ir_n7) (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (ir_n9) (ir_pair (ir_n2) (cz))))))))))
							(ISS (fe_sCp)) xs_d13_15_0
							(xs_argI (NAT 0) (Teqcom xs_num0) xs_e13_15_0 (LT 0 19)
								(xs_tyS (NAT 14) (LT 14 15) xs_r13_14_0 xs_e13_14_0 xs_e13_15_0 (ADD1 18 0)))
							(mpbir (xs_listC1 xs_slen_fe_sCp)
								(LST ((ir_n3) (ir_n5) (ir_n13) (ir_n7) (ir_n1) (ir_n11) (ir_n9) (ir_n2))))
							(xs_nfs xs_e13_15_0 xs_slen_fe_sCp (ADD 19 8) (NAT 27) (LT 27 64))
							(xs_jall
								(xs_ballK (Teqcom xs_slen_fe_sCp)
									(BALL t (xs_jP xs_L (Tb1 (Tb0 (Tb1 (Tb1 (mz))))) (Tb1 (Tb1 (Tb1 (Tb1 (mz))))) (mz) (ir_pair (ir_n3) (ir_pair (ir_n5) (ir_pair (ir_n13) (ir_pair (ir_n7) (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (ir_n9) (ir_pair (ir_n2) (cz))))))))) (fe_sCp) (cv t)) xs_q13_15_0_0 xs_q13_15_0_1 xs_q13_15_0_2 xs_q13_15_0_3 xs_q13_15_0_4 xs_q13_15_0_5 xs_q13_15_0_6 xs_q13_15_0_7))))))))
		(theorem F xs_g13_0 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz"
			'(xs_grpMid xs_o13_0_0))
		(theorem F xs_g13_1 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz)"
			'(xs_grpMid xs_o13_1_0))
		(theorem F xs_g13_2 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz))"
			'(xs_grpMid (xs_o13_2_0 sBT)))
		(theorem F xs_g13_3 ((BT class)) #"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz))"
			'(xs_grpMid xs_o13_3_0))
		(theorem F xs_g13_4 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz)))"
			'(xs_grpMid (xs_o13_4_0 sBT)))
		(theorem F xs_g13_5 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			'(xs_grpMid xs_o13_5_0))
		(theorem F xs_g13_6 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			'(xs_grpMid (xs_o13_6_0 sBT)))
		(theorem F xs_g13_7 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz)))"
			'(xs_grpMid xs_o13_7_0))
		(theorem F xs_g13_8 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid (xs_o13_8_0 sBT)))
		(theorem F xs_g13_9 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o13_9_0))
		(theorem F xs_g13_10 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid (xs_o13_10_0 sBT)))
		(theorem F xs_g13_11 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(xs_grpMid xs_o13_11_0))
		(theorem F xs_g13_12 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o13_12_0))
		(theorem F xs_g13_13 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o13_13_0))
		(theorem F xs_g13_14 ((BT class))
			#"bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(xs_grpMid xs_o13_14_0))
		(theorem F xs_gl13_0 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) mz = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_0_0)) (xi_nBrO (ISS (ir_fConst64 (c1))) (ISS (cz)) xs_s13_1_0))
									mEqId) orl))))))
		(theorem F xs_gl13_1 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_1_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n3) (ir_pair (cz) (cz)))) xs_s13_2_0))
									mEqId) orl))))))
		(theorem F xs_gl13_2 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_2_0)) (xi_nBrO (ISS (ir_fTable (fe_hN) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s13_3_0))
									mEqId) orl))))))
		(theorem F xs_gl13_3 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_3_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n1) (cz)))) xs_s13_4_0))
									mEqId) orl))))))
		(theorem F xs_gl13_4 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_4_0)) (xi_nBrO (ISS (ir_fTable (fe_hB) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s13_5_0))
									mEqId) orl))))))
		(theorem F xs_gl13_5 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_5_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n3) (cz)))) xs_s13_6_0))
									mEqId) orl))))))
		(theorem F xs_gl13_6 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_6_0)) (xi_nBrO (ISS (ir_fTable (fe_hF) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s13_7_0))
									mEqId) orl))))))
		(theorem F xs_gl13_7 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_7_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n5) (cz)))) xs_s13_8_0))
									mEqId) orl))))))
		(theorem F xs_gl13_8 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_8_0)) (xi_nBrO (ISS (ir_fTable (fe_hU) (ir_tWord (ir_w64)))) (ISS (cz)) xs_s13_9_0))
									mEqId) orl))))))
		(theorem F xs_gl13_9 () #"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_9_0)) (xi_nBrO (ISS (ir_fGet (ir_tWord (ir_w64)))) (ISS (ir_pair (cz) (ir_pair (ir_n7) (cz)))) xs_s13_10_0))
									mEqId) orl))))))
		(theorem F xs_gl13_10 ()
			#"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_10_0)) (xi_nBrO (ISS (ir_fTable (fe_hC1) (ir_tCode (fe_S0)))) (ISS (cz)) xs_s13_11_0))
									mEqId) orl))))))
		(theorem F xs_gl13_11 ()
			#"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_11_0)) (xi_nBrO (ISS (ir_fGet (ir_tCode (fe_S0)))) (ISS (ir_pair (cz) (ir_pair (ir_n9) (cz)))) xs_s13_12_0))
									mEqId) orl))))))
		(theorem F xs_gl13_12 ()
			#"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_12_0)) (xi_nBrO (ISS (ir_fSub64)) (ISS (ir_pair (ir_n12) (ir_pair (ir_n8) (cz)))) xs_s13_13_0))
									mEqId) orl))))))
		(theorem F xs_gl13_13 ()
			#"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_13_0)) (xi_nBrO (ISS (ir_fAdd64)) (ISS (ir_pair (ir_n7) (ir_pair (ir_n9) (cz)))) xs_s13_14_0))
									mEqId) orl))))))
		(theorem F xs_gl13_14 ()
			#"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_14_0)) (xi_nBrO (ISS (ir_fAddr (fe_aCp) (fe_sCp))) (ISS (cz)) xs_s13_15_0))
									mEqId) orl))))))
		(theorem F xs_gl13_15 ()
			#"bk_gl xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xi_glUniq
							(ax_mp
								(iani
									(mt (bi1i (xi_k_bk_isBr_0 xs_d13_15_0)) (xi_nBrJ (ISS (cz)) (ISS (ir_pair (ir_n3) (ir_pair (ir_n5) (ir_pair (ir_n13) (ir_pair (ir_n7) (ir_pair (ir_n1) (ir_pair (ir_n11) (ir_pair (ir_n9) (ir_pair (ir_n2) (cz))))))))))))
									mEqId) orl))))))
		(theorem F xs_ch13 () #"bk_chain xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (NAT 15)
							(iani xs_iend13_15_0
								(BALL i
									(or (or (bk_isOp (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 (mz))))) (cv i) (mz))) (bk_isEff (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 (mz))))) (cv i) (mz)))) (bk_isBr (bk_node xs_L (Tb1 (Tb0 (Tb1 (Tb1 (mz))))) (cv i) (mz))))
									(ax_mp (ax_mp xs_iop13_0_0 orl) orl) (ax_mp (ax_mp xs_iop13_1_0 orl) orl)
									(ax_mp (ax_mp xs_iop13_2_0 orl) orl) (ax_mp (ax_mp xs_iop13_3_0 orl) orl)
									(ax_mp (ax_mp xs_iop13_4_0 orl) orl) (ax_mp (ax_mp xs_iop13_5_0 orl) orl)
									(ax_mp (ax_mp xs_iop13_6_0 orl) orl) (ax_mp (ax_mp xs_iop13_7_0 orl) orl)
									(ax_mp (ax_mp xs_iop13_8_0 orl) orl) (ax_mp (ax_mp xs_iop13_9_0 orl) orl)
									(ax_mp (ax_mp xs_iop13_10_0 orl) orl) (ax_mp (ax_mp xs_iop13_11_0 orl) orl)
									(ax_mp (ax_mp xs_iop13_12_0 orl) orl) (ax_mp (ax_mp xs_iop13_13_0 orl) orl)
									(ax_mp (ax_mp xs_iop13_14_0 orl) orl))))))))
		(theorem F xs_nsp13 () #"bk_n xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(xi_nUniq xs_ch13))
		(theorem F xs_G13 ((bound m set) (BT class) (sBT #"ir_isSet BT"))
			#"A. m (word_below (Tb1 (Tb1 (Tb1 (Tb1 mz)))) m -> bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) m)"
			(mm1-proof
				(xf-pf
					'(BALL m (bk_grpOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 (mz))))) (cv m)) xs_g13_0 xs_g13_1
						(xs_g13_2 sBT) xs_g13_3 (xs_g13_4 sBT) xs_g13_5 (xs_g13_6 sBT) xs_g13_7 (xs_g13_8 sBT)
						xs_g13_9 (xs_g13_10 sBT) xs_g13_11 xs_g13_12 xs_g13_13 xs_g13_14))))
		(theorem F xs_B13 ((BT class) (sBT #"ir_isSet BT"))
			#"bk_blockOk xs_L (xs_D BT) (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_blockOkI (CS 14) (GS 14) xs_s13_0_0 xs_at13 xs_sl_fe_S0 xs_sok_fe_S0 xs_ch13
							xs_o13_15_0 (xs_G13 sBT))))))
		# The program: every block supported, distinct code values, the class of the blocks
		(theorem F xs_Ball ((bound j set) (BT class) (sBT #"ir_isSet BT"))
			#"A. j (word_below (bk_nb xs_L) j -> bk_blockOk xs_L (xs_D BT) j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j (bk_blockOk xs_L (xs_D BT) (cv j)) xs_B0 (xs_B1 sBT) (xs_B2 sBT) (xs_B3 sBT)
							(xs_B4 sBT) (xs_B5 sBT) (xs_B6 sBT) (xs_B7 sBT) (xs_B8 sBT) (xs_B9 sBT)
							(xs_B10 sBT) (xs_B11 sBT) (xs_B12 sBT) (xs_B13 sBT))))))
		(theorem F xs_bv0 () #"bk_bv xs_L mz = fe_aEntry"
			(mm1-proof (xf-pf '(xs_bv (CS 11) (GS 11) (BS 11) xs_at0))))
		(theorem F xs_nth0 () #"bk_nth xs_L mz (ir_block fe_aEntry fe_S0 fe_tInvoke)"
			(mm1-proof (mm1-with-dummies (aux1) (xf-pf `(NTHP ,xs-Lp 0)))))
		(theorem F xs_bv1 () #"bk_bv xs_L (Tb1 mz) = fe_cInvoke"
			(mm1-proof (xf-pf '(xs_bv (CS 1) (GS 1) (BS 1) xs_at1))))
		(theorem F xs_nth1 ()
			#"bk_nth xs_L (Tb1 mz) (ir_block fe_cInvoke fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody mz))"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xf-pf `(NTHP ,xs-Lp 1)))))
		(theorem F xs_bv2 () #"bk_bv xs_L (Tb0 (Tb1 mz)) = mz"
			(mm1-proof (xf-pf '(xs_bv (CS 2) (GS 2) (BS 2) xs_at2))))
		(theorem F xs_nth2 () #"bk_nth xs_L (Tb0 (Tb1 mz)) (ir_block mz fe_S0 fe_tEnd)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xf-pf `(NTHP ,xs-Lp 2)))))
		(theorem F xs_bv3 () #"bk_bv xs_L (Tb1 (Tb1 mz)) = ws_xRet"
			(mm1-proof (xf-pf '(xs_bv (CS 3) (GS 3) (BS 3) xs_at3))))
		(theorem F xs_nth3 () #"bk_nth xs_L (Tb1 (Tb1 mz)) (ir_block ws_xRet fe_S0 fe_tRet)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (xf-pf `(NTHP ,xs-Lp 3)))))
		(theorem F xs_bv4 () #"bk_bv xs_L (Tb0 (Tb0 (Tb1 mz))) = ws_xBody"
			(mm1-proof (xf-pf '(xs_bv (CS 4) (GS 4) (BS 4) xs_at4))))
		(theorem F xs_nth4 ()
			#"bk_nth xs_L (Tb0 (Tb0 (Tb1 mz))) (ir_block ws_xBody fe_S0 (fe_tBlock cz mz ws_xArm ws_xTail))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xf-pf `(NTHP ,xs-Lp 4)))))
		(theorem F xs_bv5 () #"bk_bv xs_L (Tb1 (Tb0 (Tb1 mz))) = ws_xTail"
			(mm1-proof (xf-pf '(xs_bv (CS 5) (GS 5) (BS 5) xs_at5))))
		(theorem F xs_nth5 ()
			#"bk_nth xs_L (Tb1 (Tb0 (Tb1 mz))) (ir_block ws_xTail fe_S0 (fe_tConst mz ws_xCall))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xf-pf `(NTHP ,xs-Lp 5)))))
		(theorem F xs_bv6 () #"bk_bv xs_L (Tb0 (Tb1 (Tb1 mz))) = ws_xCall"
			(mm1-proof (xf-pf '(xs_bv (CS 6) (GS 6) (BS 6) xs_at6))))
		(theorem F xs_nth6 ()
			#"bk_nth xs_L (Tb0 (Tb1 (Tb1 mz))) (ir_block ws_xCall fe_S0 (fe_tCall (ms mz) mz (ms mz) ws_n4 (ms (ms (ms mz))) ws_xBody ws_xRet))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xf-pf `(NTHP ,xs-Lp 6)))))
		(theorem F xs_bv7 () #"bk_bv xs_L (Tb1 (Tb1 (Tb1 mz))) = ws_xArm"
			(mm1-proof (xf-pf '(xs_bv (CS 7) (GS 7) (BS 7) xs_at7))))
		(theorem F xs_nth7 ()
			#"bk_nth xs_L (Tb1 (Tb1 (Tb1 mz))) (ir_block ws_xArm fe_S0 (fe_tGet mz ws_xCond))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (xf-pf `(NTHP ,xs-Lp 7)))))
		(theorem F xs_bv8 () #"bk_bv xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = ws_xCond"
			(mm1-proof (xf-pf '(xs_bv (CS 8) (GS 8) (BS 8) xs_at8))))
		(theorem F xs_nth8 ()
			#"bk_nth xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (ir_block ws_xCond fe_S0 (fe_tBrIf ws_xSeven (fe_brCode mz ws_xSeven)))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (xf-pf `(NTHP ,xs-Lp 8)))))
		(theorem F xs_bv9 () #"bk_bv xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = ws_xSeven"
			(mm1-proof (xf-pf '(xs_bv (CS 9) (GS 9) (BS 9) xs_at9))))
		(theorem F xs_nth9 ()
			#"bk_nth xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (ir_block ws_xSeven fe_S0 (fe_tConst (pMul ws_n7 u100000000) ws_xRet))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (xf-pf `(NTHP ,xs-Lp 9)))))
		(theorem F xs_bv10 () #"bk_bv xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (fe_brCode mz ws_xSeven)"
			(mm1-proof (xf-pf '(xs_bv (CS 10) (GS 10) (BS 10) xs_at10))))
		(theorem F xs_nth10 ()
			#"bk_nth xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (ir_block (fe_brCode mz ws_xSeven) fe_S0 fe_tBr0)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (xf-pf `(NTHP ,xs-Lp 10)))))
		(theorem F xs_bv11 () #"bk_bv xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = fe_aZf"
			(mm1-proof (xf-pf '(xs_bv (CS 12) (GS 12) (BS 12) xs_at11))))
		(theorem F xs_nth11 () #"bk_nth xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (ir_block fe_aZf fe_sZf fe_tZf)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf `(NTHP ,xs-Lp 11)))))
		(theorem F xs_bv12 () #"bk_bv xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = fe_aCp"
			(mm1-proof (xf-pf '(xs_bv (CS 13) (GS 13) (BS 13) xs_at12))))
		(theorem F xs_nth12 () #"bk_nth xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (ir_block fe_aCp fe_sCp fe_tCp)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf `(NTHP ,xs-Lp 12)))))
		(theorem F xs_bv13 () #"bk_bv xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = fe_aRet"
			(mm1-proof (xf-pf '(xs_bv (CS 14) (GS 14) (BS 14) xs_at13))))
		(theorem F xs_nth13 () #"bk_nth xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) (ir_block fe_aRet fe_S0 fe_tHRet)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf `(NTHP ,xs-Lp 13)))))
		(theorem F xs_inj0 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L mz = bk_bv xs_L j -> mz = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j (wi (wceq (bk_bv xs_L (mz)) (bk_bv xs_L (cv j))) (wceq (mz) (cv j)))
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv1))) (FDNE 11 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv2))) (FDNE 11 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv3))) (FDNE 11 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv4))) (FDNE 11 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv5))) (FDNE 11 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv6))) (FDNE 11 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv7))) (FDNE 11 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv8))) (FDNE 11 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv9))) (FDNE 11 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv10))) (FDNE 11 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv11))) (FDNE 11 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv12))) (FDNE 11 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv0) (Teqeq2 xs_bv13))) (FDNE 11 14)) absurd))))))
		(theorem F xs_inj1 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb1 mz) = bk_bv xs_L j -> (Tb1 mz) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb1 (mz))) (bk_bv xs_L (cv j))) (wceq (Tb1 (mz)) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv0))) (FDNE 1 11)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv2))) (FDNE 1 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv3))) (FDNE 1 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv4))) (FDNE 1 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv5))) (FDNE 1 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv6))) (FDNE 1 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv7))) (FDNE 1 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv8))) (FDNE 1 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv9))) (FDNE 1 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv10))) (FDNE 1 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv11))) (FDNE 1 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv12))) (FDNE 1 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv1) (Teqeq2 xs_bv13))) (FDNE 1 14)) absurd))))))
		(theorem F xs_inj2 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb0 (Tb1 mz)) = bk_bv xs_L j -> (Tb0 (Tb1 mz)) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb0 (Tb1 (mz)))) (bk_bv xs_L (cv j)))
								(wceq (Tb0 (Tb1 (mz))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv0))) (FDNE 2 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv1))) (FDNE 2 1)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv3))) (FDNE 2 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv4))) (FDNE 2 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv5))) (FDNE 2 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv6))) (FDNE 2 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv7))) (FDNE 2 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv8))) (FDNE 2 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv9))) (FDNE 2 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv10))) (FDNE 2 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv11))) (FDNE 2 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv12))) (FDNE 2 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv2) (Teqeq2 xs_bv13))) (FDNE 2 14)) absurd))))))
		(theorem F xs_inj3 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb1 (Tb1 mz)) = bk_bv xs_L j -> (Tb1 (Tb1 mz)) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb1 (Tb1 (mz)))) (bk_bv xs_L (cv j)))
								(wceq (Tb1 (Tb1 (mz))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv0))) (FDNE 3 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv1))) (FDNE 3 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv2))) (FDNE 3 2)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv4))) (FDNE 3 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv5))) (FDNE 3 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv6))) (FDNE 3 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv7))) (FDNE 3 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv8))) (FDNE 3 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv9))) (FDNE 3 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv10))) (FDNE 3 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv11))) (FDNE 3 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv12))) (FDNE 3 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv3) (Teqeq2 xs_bv13))) (FDNE 3 14)) absurd))))))
		(theorem F xs_inj4 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb0 (Tb0 (Tb1 mz))) = bk_bv xs_L j -> (Tb0 (Tb0 (Tb1 mz))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb0 (Tb0 (Tb1 (mz))))) (bk_bv xs_L (cv j)))
								(wceq (Tb0 (Tb0 (Tb1 (mz)))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv0))) (FDNE 4 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv1))) (FDNE 4 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv2))) (FDNE 4 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv3))) (FDNE 4 3)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv5))) (FDNE 4 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv6))) (FDNE 4 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv7))) (FDNE 4 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv8))) (FDNE 4 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv9))) (FDNE 4 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv10))) (FDNE 4 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv11))) (FDNE 4 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv12))) (FDNE 4 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv4) (Teqeq2 xs_bv13))) (FDNE 4 14)) absurd))))))
		(theorem F xs_inj5 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb1 (Tb0 (Tb1 mz))) = bk_bv xs_L j -> (Tb1 (Tb0 (Tb1 mz))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb1 (Tb0 (Tb1 (mz))))) (bk_bv xs_L (cv j)))
								(wceq (Tb1 (Tb0 (Tb1 (mz)))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv0))) (FDNE 5 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv1))) (FDNE 5 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv2))) (FDNE 5 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv3))) (FDNE 5 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv4))) (FDNE 5 4)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv6))) (FDNE 5 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv7))) (FDNE 5 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv8))) (FDNE 5 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv9))) (FDNE 5 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv10))) (FDNE 5 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv11))) (FDNE 5 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv12))) (FDNE 5 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv5) (Teqeq2 xs_bv13))) (FDNE 5 14)) absurd))))))
		(theorem F xs_inj6 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb0 (Tb1 (Tb1 mz))) = bk_bv xs_L j -> (Tb0 (Tb1 (Tb1 mz))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb0 (Tb1 (Tb1 (mz))))) (bk_bv xs_L (cv j)))
								(wceq (Tb0 (Tb1 (Tb1 (mz)))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv0))) (FDNE 6 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv1))) (FDNE 6 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv2))) (FDNE 6 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv3))) (FDNE 6 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv4))) (FDNE 6 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv5))) (FDNE 6 5)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv7))) (FDNE 6 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv8))) (FDNE 6 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv9))) (FDNE 6 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv10))) (FDNE 6 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv11))) (FDNE 6 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv12))) (FDNE 6 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv6) (Teqeq2 xs_bv13))) (FDNE 6 14)) absurd))))))
		(theorem F xs_inj7 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb1 (Tb1 (Tb1 mz))) = bk_bv xs_L j -> (Tb1 (Tb1 (Tb1 mz))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb1 (Tb1 (Tb1 (mz))))) (bk_bv xs_L (cv j)))
								(wceq (Tb1 (Tb1 (Tb1 (mz)))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv0))) (FDNE 7 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv1))) (FDNE 7 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv2))) (FDNE 7 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv3))) (FDNE 7 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv4))) (FDNE 7 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv5))) (FDNE 7 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv6))) (FDNE 7 6)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv8))) (FDNE 7 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv9))) (FDNE 7 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv10))) (FDNE 7 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv11))) (FDNE 7 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv12))) (FDNE 7 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv7) (Teqeq2 xs_bv13))) (FDNE 7 14)) absurd))))))
		(theorem F xs_inj8 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = bk_bv xs_L j -> (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb0 (Tb0 (Tb0 (Tb1 (mz)))))) (bk_bv xs_L (cv j)))
								(wceq (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv0))) (FDNE 8 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv1))) (FDNE 8 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv2))) (FDNE 8 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv3))) (FDNE 8 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv4))) (FDNE 8 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv5))) (FDNE 8 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv6))) (FDNE 8 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv7))) (FDNE 8 7)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv9))) (FDNE 8 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv10))) (FDNE 8 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv11))) (FDNE 8 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv12))) (FDNE 8 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv8) (Teqeq2 xs_bv13))) (FDNE 8 14)) absurd))))))
		(theorem F xs_inj9 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = bk_bv xs_L j -> (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb1 (Tb0 (Tb0 (Tb1 (mz)))))) (bk_bv xs_L (cv j)))
								(wceq (Tb1 (Tb0 (Tb0 (Tb1 (mz))))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv0))) (FDNE 9 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv1))) (FDNE 9 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv2))) (FDNE 9 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv3))) (FDNE 9 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv4))) (FDNE 9 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv5))) (FDNE 9 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv6))) (FDNE 9 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv7))) (FDNE 9 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv8))) (FDNE 9 8)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv10))) (FDNE 9 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv11))) (FDNE 9 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv12))) (FDNE 9 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv9) (Teqeq2 xs_bv13))) (FDNE 9 14)) absurd))))))
		(theorem F xs_inj10 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = bk_bv xs_L j -> (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb0 (Tb1 (Tb0 (Tb1 (mz)))))) (bk_bv xs_L (cv j)))
								(wceq (Tb0 (Tb1 (Tb0 (Tb1 (mz))))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv0))) (FDNE 10 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv1))) (FDNE 10 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv2))) (FDNE 10 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv3))) (FDNE 10 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv4))) (FDNE 10 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv5))) (FDNE 10 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv6))) (FDNE 10 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv7))) (FDNE 10 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv8))) (FDNE 10 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv9))) (FDNE 10 9)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv11))) (FDNE 10 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv12))) (FDNE 10 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv10) (Teqeq2 xs_bv13))) (FDNE 10 14)) absurd))))))
		(theorem F xs_inj11 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = bk_bv xs_L j -> (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb1 (Tb1 (Tb0 (Tb1 (mz)))))) (bk_bv xs_L (cv j)))
								(wceq (Tb1 (Tb1 (Tb0 (Tb1 (mz))))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv0))) (FDNE 12 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv1))) (FDNE 12 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv2))) (FDNE 12 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv3))) (FDNE 12 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv4))) (FDNE 12 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv5))) (FDNE 12 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv6))) (FDNE 12 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv7))) (FDNE 12 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv8))) (FDNE 12 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv9))) (FDNE 12 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv10))) (FDNE 12 10)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv12))) (FDNE 12 13)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv11) (Teqeq2 xs_bv13))) (FDNE 12 14)) absurd))))))
		(theorem F xs_inj12 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = bk_bv xs_L j -> (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb0 (Tb0 (Tb1 (Tb1 (mz)))))) (bk_bv xs_L (cv j)))
								(wceq (Tb0 (Tb0 (Tb1 (Tb1 (mz))))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv0))) (FDNE 13 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv1))) (FDNE 13 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv2))) (FDNE 13 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv3))) (FDNE 13 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv4))) (FDNE 13 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv5))) (FDNE 13 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv6))) (FDNE 13 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv7))) (FDNE 13 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv8))) (FDNE 13 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv9))) (FDNE 13 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv10))) (FDNE 13 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv11))) (FDNE 13 12)) absurd)
							(La1i mEqId)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv12) (Teqeq2 xs_bv13))) (FDNE 13 14)) absurd))))))
		(theorem F xs_inj13 ((bound j set))
			#"A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = bk_bv xs_L j -> (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = j)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nb)
						(BALL j
							(wi (wceq (bk_bv xs_L (Tb1 (Tb0 (Tb1 (Tb1 (mz)))))) (bk_bv xs_L (cv j)))
								(wceq (Tb1 (Tb0 (Tb1 (Tb1 (mz))))) (cv j)))
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv0))) (FDNE 14 11)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv1))) (FDNE 14 1)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv2))) (FDNE 14 2)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv3))) (FDNE 14 3)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv4))) (FDNE 14 4)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv5))) (FDNE 14 5)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv6))) (FDNE 14 6)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv7))) (FDNE 14 7)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv8))) (FDNE 14 8)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv9))) (FDNE 14 9)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv10))) (FDNE 14 10)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv11))) (FDNE 14 12)) absurd)
							(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv13) (Teqeq2 xs_bv12))) (FDNE 14 13)) absurd)
							(La1i mEqId))))))
		(theorem F xs_injAll ((bound i j set))
			#"A. i A. j (word_below (bk_nb xs_L) i -> word_below (bk_nb xs_L) j -> bk_bv xs_L i = bk_bv xs_L j -> i = j)"
			(mm1-proof
				(xf-pf
					'(xs_al2
						(xs_ballK (Teqcom xs_nb)
							(BALL i
								(wal j (wi (word_below (bk_nb xs_L) j) (wi (wceq (bk_bv xs_L (cv i)) (bk_bv xs_L (cv j))) (wceq (cv i) (cv j)))))
								xs_inj0 xs_inj1 xs_inj2 xs_inj3 xs_inj4 xs_inj5 xs_inj6 xs_inj7 xs_inj8
								xs_inj9 xs_inj10 xs_inj11 xs_inj12 xs_inj13))))))
		(define (xs-fdisj) (tac-bind (xs-dbody 'fe_xProg) (lambda (%v1) (tac-return (nth 2 %v1)))))
		(theorem F xs_progIn ((bound j set) (b set))
			#"(E. j (word_below (bk_nb xs_L) j /\ bk_nth xs_L j b)) <-> b ec. fe_xProg"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(tac-bind (xs-fdisj)
							(lambda (%u2)
								(tac-return
									`(bitr4 (ibii (!! eex j (Lmpd anr (Lsyl (ax_mp (xs_ballK (Teqcom xs_nb) (BALL j (wi (bk_nth xs_L (cv j) (cv b)) ,%u2) (Lsyl (FINJ 11) (sylc xi_nthFun Lid (La1i xs_nth0))) (Lsyl (FINJ 1) (sylc xi_nthFun Lid (La1i xs_nth1))) (Lsyl (FINJ 2) (sylc xi_nthFun Lid (La1i xs_nth2))) (Lsyl (FINJ 3) (sylc xi_nthFun Lid (La1i xs_nth3))) (Lsyl (FINJ 4) (sylc xi_nthFun Lid (La1i xs_nth4))) (Lsyl (FINJ 5) (sylc xi_nthFun Lid (La1i xs_nth5))) (Lsyl (FINJ 6) (sylc xi_nthFun Lid (La1i xs_nth6))) (Lsyl (FINJ 7) (sylc xi_nthFun Lid (La1i xs_nth7))) (Lsyl (FINJ 8) (sylc xi_nthFun Lid (La1i xs_nth8))) (Lsyl (FINJ 9) (sylc xi_nthFun Lid (La1i xs_nth9))) (Lsyl (FINJ 10) (sylc xi_nthFun Lid (La1i xs_nth10))) (Lsyl (FINJ 12) (sylc xi_nthFun Lid (La1i xs_nth11))) (Lsyl (FINJ 13) (sylc xi_nthFun Lid (La1i xs_nth12))) (Lsyl (FINJ 14) (sylc xi_nthFun Lid (La1i xs_nth13))))) eal) anl))) (FORD (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 1) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 1 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (fe_cInvoke) (fe_S0) (fe_tCall (ms (mz)) (mz) (ms (mz)) (ws_n4) (ms (ms (ms (mz)))) (ws_xBody) (mz)))) j anr xs_nth1))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 2) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 2 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (mz) (fe_S0) (fe_tEnd))) j anr xs_nth2))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 3) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 3 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (ws_xRet) (fe_S0) (fe_tRet))) j anr xs_nth3))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 4) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 4 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (ws_xBody) (fe_S0) (fe_tBlock (cz) (mz) (ws_xArm) (ws_xTail)))) j anr xs_nth4))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 5) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 5 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (ws_xTail) (fe_S0) (fe_tConst (mz) (ws_xCall)))) j anr xs_nth5))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 6) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 6 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (ws_xCall) (fe_S0) (fe_tCall (ms (mz)) (mz) (ms (mz)) (ws_n4) (ms (ms (ms (mz)))) (ws_xBody) (ws_xRet)))) j anr xs_nth6))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 7) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 7 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (ws_xArm) (fe_S0) (fe_tGet (mz) (ws_xCond)))) j anr xs_nth7))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 8) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 8 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (ws_xCond) (fe_S0) (fe_tBrIf (ws_xSeven) (fe_brCode (mz) (ws_xSeven))))) j anr xs_nth8))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 9) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 9 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (ws_xSeven) (fe_S0) (fe_tConst (pMul (ws_n7) (u100000000)) (ws_xRet)))) j anr xs_nth9))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 10) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 10 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (fe_brCode (mz) (ws_xSeven)) (fe_S0) (fe_tBr0))) j anr xs_nth10))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 0) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 0 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (fe_aEntry) (fe_S0) (fe_tInvoke))) j anr xs_nth0))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 11) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 11 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (fe_aZf) (fe_sZf) (fe_tZf))) j anr xs_nth11))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 12) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 12 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (fe_aCp) (fe_sCp) (fe_tCp))) j anr xs_nth12))))) (exp (XTR (wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b)))) b anr (xs_exN (NAT 13) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT 13 14))))) (XTR (bk_nth xs_L (cv j) (ir_block (fe_aRet) (fe_S0) (fe_tHRet))) j anr xs_nth13))))))) (FMEM)))))
						(lambda (%v3) (xf-pf %v3))))))
		(theorem F xs_prog () #"bk_prog xs_L = fe_xProg"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind
						(tac-bind
							(xic-w xic-tab '(wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv x))))
								'((x Lid)))
							(lambda (%u4)
								(tac-return `(ax_gen (bitr (clabE (Lsyl ,%u4 (bi2i mSetEq))) xs_progIn)))))
						(lambda (%v5) (xf-pf %v5))))))
		(theorem F xs_hasC ((X S Xc Yc class)) #"Xc = Yc -> (fe_has Xc X S <-> fe_has Yc X S)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'fe_has 0))))
		(theorem F xs_vEnd ((bound t x set))
			#"A. t A. x (t = ir_tCode fe_S0 -> x = mz -> ir_val word_V (bk_prog xs_L) t x)"
			'(ax_mp (mpbir (xs_hasC xs_prog) fe_xhEnd) fek_vCode))
		(theorem F xs_pw16 () #"a64_pow2 u4 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof (xf-pf '(xs_pwV (NAT 16) (PW 4)))))
		(theorem F xs_srcI
			((bound j set) (D class) (hb #"A. j (word_below (bk_nb xs_L) j -> bk_blockOk xs_L D j)")
				(hd #"bk_dataOk xs_L D") (hv #"ir_valid (bk_prog xs_L)"))
			#"bk_src xs_L D"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(iani (iani (mpbir (xs_listC1 xs_nb) xs_Llist) (mpbir (ordLtCongR xs_nb) (LT 0 14)))
							(iani hb (iani (iani xs_injAll hd) hv)))))))
		# Data `xs_D8`
		(theorem F xs_sBT8 () #"ir_isSet (xs_c16 c1 c1 c1 c1 c1 c1 c1 c1 cz cz cz cz cz cz cz cz)"
			(mm1-proof
				(xf-pf
					'(ISS
						(xs_c16 (c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz)
							(cz))))))
		(theorem F xs_dk8 () #"bk_dk xs_D8 = u4"
			(mm1-proof
				(xf-pf
					'(xi_fst (ISS (u4))
						(ir_pairIsSet
							(ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz))))))
							(xs_dts0 xs_sBT8))))))
		(theorem F xs_dp8 () #"bk_dp xs_D8 = (ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(xi_snd (ISS (u4))
								(ir_pairIsSet (ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz)))))) (xs_dts0 xs_sBT8))))
						(xi_fst (ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz))))))
							(xs_dts0 xs_sBT8))))))
		(theorem F xs_nc8 () #"bk_ncell xs_D8 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(Teqtr (ax_mp tru (bkM_pow2D (La1i xs_dk8))) xs_pw16))
		(theorem F xs_ent8 ((bound i t x set))
			#"A. i (word_below (bk_k xs_L mz) i -> E. t E. x ((bk_nth (bk_sig xs_L mz) i t /\ bk_nth (bk_dp xs_D8) i x) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_ballK (Teqcom xs_k0)
							(BALL i
								(wex t
									(wex x (wa (wa (bk_nth (bk_sig xs_L (mz)) (cv i) (cv t)) (bk_nth (bk_dp (xs_D8)) (cv i) (cv x))) (ir_val (word_V) (bk_prog xs_L) t x))))
								(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_0)
									(mpbir (xi_k_bk_nth_0 xs_dp8) (NTH ((ms (mz)) (mz) (mz) (mz)) 0))
									(ISS (ir_tWord (ir_w64))) (ISS (ms (mz)))
									(xs_vW64 (CNAT (ms (mz))) (CLT (ms (mz)) 18446744073709551616)))
								(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_1)
									(mpbir (xi_k_bk_nth_0 xs_dp8) (NTH ((ms (mz)) (mz) (mz) (mz)) 1))
									(ISS (ir_tWord (ir_w64))) (ISS (mz))
									(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))
								(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_2)
									(mpbir (xi_k_bk_nth_0 xs_dp8) (NTH ((ms (mz)) (mz) (mz) (mz)) 2))
									(ISS (ir_tWord (ir_w64))) (ISS (mz))
									(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))
								(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_3)
									(mpbir (xi_k_bk_nth_0 xs_dp8) (NTH ((ms (mz)) (mz) (mz) (mz)) 3))
									(ISS (ir_tWord (ir_w64))) (ISS (mz))
									(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))))
		(theorem F xs_ce8_0_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) mz x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (pMul (ms (mz)) (u100000000))) (ISS (ir_tWord (ir_w64)))
							(xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (pMul (ms (mz)) (u100000000)))
								(CLT (pMul (ms (mz)) (u100000000)) 18446744073709551616)))))))
		(theorem F xs_ce8_0_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb1 mz) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_0_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 mz) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT8))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv8_0 () #"(bk_valTy (bk_te xs_D8 mz) /\ bk_list (bk_tc xs_D8 mz) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te0 xs_sBT8)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc0 xs_sBT8)) (xs_listC1 xs_nc8))
								(LST
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td8_0 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 mz = bk_th xs_D8 s -> mz = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s (wi (wceq (bk_th (xs_D8) (mz)) (bk_th (xs_D8) (cv s))) (wceq (mz) (cv s)))
							(La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT8)) (Teqeq2 (xs_th1 xs_sBT8)))) (IRNE 0 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT8)) (Teqeq2 (xs_th2 xs_sBT8)))) (IRNE 0 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT8)) (Teqeq2 (xs_th3 xs_sBT8)))) (IRNE 0 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT8)) (Teqeq2 (xs_th4 xs_sBT8)))) (IRNE 0 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT8)) (Teqeq2 (xs_th5 xs_sBT8)))) (IRNE 0 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT8)) (Teqeq2 (xs_th6 xs_sBT8)))) (IRNE 0 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT8)) (Teqeq2 (xs_th7 xs_sBT8)))) (IRNE 0 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT8)) (Teqeq2 (xs_th8 xs_sBT8)))) (IRNE 0 8))
								absurd))))))
		(theorem F xs_tc8_0 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 mz) i x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (mz)) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (mz)))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_0_0 xs_ce8_0_1 xs_ce8_0_2 xs_ce8_0_3 xs_ce8_0_4 xs_ce8_0_5 xs_ce8_0_6
							xs_ce8_0_7 xs_ce8_0_8 xs_ce8_0_9 xs_ce8_0_10 xs_ce8_0_11 xs_ce8_0_12 xs_ce8_0_13
							xs_ce8_0_14 xs_ce8_0_15)))))
		(theorem F xs_tb8_0 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 mz) /\ bk_list (bk_tc xs_D8 mz) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 mz = bk_th xs_D8 s -> mz = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 mz) i x /\ t = bk_te xs_D8 mz) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_0 (iani xs_td8_0 xs_tc8_0)))
		(theorem F xs_ce8_1_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) mz x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb1 mz) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_1_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv8_1 ()
			#"(bk_valTy (bk_te xs_D8 (Tb1 mz)) /\ bk_list (bk_tc xs_D8 (Tb1 mz)) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te1 xs_sBT8)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc1 xs_sBT8)) (xs_listC1 xs_nc8))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td8_1 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb1 mz) = bk_th xs_D8 s -> (Tb1 mz) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s
							(wi (wceq (bk_th (xs_D8) (Tb1 (mz))) (bk_th (xs_D8) (cv s)))
								(wceq (Tb1 (mz)) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT8)) (Teqeq2 (xs_th0 xs_sBT8)))) (IRNE 1 0))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT8)) (Teqeq2 (xs_th2 xs_sBT8)))) (IRNE 1 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT8)) (Teqeq2 (xs_th3 xs_sBT8)))) (IRNE 1 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT8)) (Teqeq2 (xs_th4 xs_sBT8)))) (IRNE 1 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT8)) (Teqeq2 (xs_th5 xs_sBT8)))) (IRNE 1 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT8)) (Teqeq2 (xs_th6 xs_sBT8)))) (IRNE 1 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT8)) (Teqeq2 (xs_th7 xs_sBT8)))) (IRNE 1 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT8)) (Teqeq2 (xs_th8 xs_sBT8)))) (IRNE 1 8))
								absurd))))))
		(theorem F xs_tc8_1 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) i x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (Tb1 (mz))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (Tb1 (mz))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_1_0 xs_ce8_1_1 xs_ce8_1_2 xs_ce8_1_3 xs_ce8_1_4 xs_ce8_1_5 xs_ce8_1_6
							xs_ce8_1_7 xs_ce8_1_8 xs_ce8_1_9 xs_ce8_1_10 xs_ce8_1_11 xs_ce8_1_12 xs_ce8_1_13
							xs_ce8_1_14 xs_ce8_1_15)))))
		(theorem F xs_tb8_1 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 (Tb1 mz)) /\ bk_list (bk_tc xs_D8 (Tb1 mz)) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb1 mz) = bk_th xs_D8 s -> (Tb1 mz) = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 mz)) i x /\ t = bk_te xs_D8 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_1 (iani xs_td8_1 xs_tc8_1)))
		(theorem F xs_ce8_2_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) mz x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb1 mz) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_2_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv8_2 ()
			#"(bk_valTy (bk_te xs_D8 (Tb0 (Tb1 mz))) /\ bk_list (bk_tc xs_D8 (Tb0 (Tb1 mz))) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te2 xs_sBT8)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc2 xs_sBT8)) (xs_listC1 xs_nc8))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td8_2 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb0 (Tb1 mz)) = bk_th xs_D8 s -> (Tb0 (Tb1 mz)) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s
							(wi (wceq (bk_th (xs_D8) (Tb0 (Tb1 (mz)))) (bk_th (xs_D8) (cv s)))
								(wceq (Tb0 (Tb1 (mz))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT8)) (Teqeq2 (xs_th0 xs_sBT8)))) (IRNE 2 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT8)) (Teqeq2 (xs_th1 xs_sBT8)))) (IRNE 2 1))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT8)) (Teqeq2 (xs_th3 xs_sBT8)))) (IRNE 2 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT8)) (Teqeq2 (xs_th4 xs_sBT8)))) (IRNE 2 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT8)) (Teqeq2 (xs_th5 xs_sBT8)))) (IRNE 2 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT8)) (Teqeq2 (xs_th6 xs_sBT8)))) (IRNE 2 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT8)) (Teqeq2 (xs_th7 xs_sBT8)))) (IRNE 2 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT8)) (Teqeq2 (xs_th8 xs_sBT8)))) (IRNE 2 8))
								absurd))))))
		(theorem F xs_tc8_2 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) i x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (Tb0 (Tb1 (mz)))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (Tb0 (Tb1 (mz)))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_2_0 xs_ce8_2_1 xs_ce8_2_2 xs_ce8_2_3 xs_ce8_2_4 xs_ce8_2_5 xs_ce8_2_6
							xs_ce8_2_7 xs_ce8_2_8 xs_ce8_2_9 xs_ce8_2_10 xs_ce8_2_11 xs_ce8_2_12 xs_ce8_2_13
							xs_ce8_2_14 xs_ce8_2_15)))))
		(theorem F xs_tb8_2 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 (Tb0 (Tb1 mz))) /\ bk_list (bk_tc xs_D8 (Tb0 (Tb1 mz))) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb0 (Tb1 mz)) = bk_th xs_D8 s -> (Tb0 (Tb1 mz)) = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 mz))) i x /\ t = bk_te xs_D8 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_2 (iani xs_td8_2 xs_tc8_2)))
		(theorem F xs_ce8_3_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) mz x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb1 mz) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_3_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv8_3 ()
			#"(bk_valTy (bk_te xs_D8 (Tb1 (Tb1 mz))) /\ bk_list (bk_tc xs_D8 (Tb1 (Tb1 mz))) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te3 xs_sBT8)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc3 xs_sBT8)) (xs_listC1 xs_nc8))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td8_3 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb1 (Tb1 mz)) = bk_th xs_D8 s -> (Tb1 (Tb1 mz)) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s
							(wi (wceq (bk_th (xs_D8) (Tb1 (Tb1 (mz)))) (bk_th (xs_D8) (cv s)))
								(wceq (Tb1 (Tb1 (mz))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT8)) (Teqeq2 (xs_th0 xs_sBT8)))) (IRNE 3 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT8)) (Teqeq2 (xs_th1 xs_sBT8)))) (IRNE 3 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT8)) (Teqeq2 (xs_th2 xs_sBT8)))) (IRNE 3 2))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT8)) (Teqeq2 (xs_th4 xs_sBT8)))) (IRNE 3 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT8)) (Teqeq2 (xs_th5 xs_sBT8)))) (IRNE 3 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT8)) (Teqeq2 (xs_th6 xs_sBT8)))) (IRNE 3 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT8)) (Teqeq2 (xs_th7 xs_sBT8)))) (IRNE 3 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT8)) (Teqeq2 (xs_th8 xs_sBT8)))) (IRNE 3 8))
								absurd))))))
		(theorem F xs_tc8_3 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) i x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (Tb1 (Tb1 (mz)))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (Tb1 (Tb1 (mz)))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_3_0 xs_ce8_3_1 xs_ce8_3_2 xs_ce8_3_3 xs_ce8_3_4 xs_ce8_3_5 xs_ce8_3_6
							xs_ce8_3_7 xs_ce8_3_8 xs_ce8_3_9 xs_ce8_3_10 xs_ce8_3_11 xs_ce8_3_12 xs_ce8_3_13
							xs_ce8_3_14 xs_ce8_3_15)))))
		(theorem F xs_tb8_3 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 (Tb1 (Tb1 mz))) /\ bk_list (bk_tc xs_D8 (Tb1 (Tb1 mz))) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb1 (Tb1 mz)) = bk_th xs_D8 s -> (Tb1 (Tb1 mz)) = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 mz))) i x /\ t = bk_te xs_D8 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_3 (iani xs_td8_3 xs_tc8_3)))
		(theorem F xs_ce8_4_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) mz x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_4_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv8_4 ()
			#"(bk_valTy (bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ bk_list (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te4 xs_sBT8)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc4 xs_sBT8)) (xs_listC1 xs_nc8))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td8_4 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb0 (Tb0 (Tb1 mz))) = bk_th xs_D8 s -> (Tb0 (Tb0 (Tb1 mz))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s
							(wi (wceq (bk_th (xs_D8) (Tb0 (Tb0 (Tb1 (mz))))) (bk_th (xs_D8) (cv s)))
								(wceq (Tb0 (Tb0 (Tb1 (mz)))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT8)) (Teqeq2 (xs_th0 xs_sBT8)))) (IRNE 4 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT8)) (Teqeq2 (xs_th1 xs_sBT8)))) (IRNE 4 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT8)) (Teqeq2 (xs_th2 xs_sBT8)))) (IRNE 4 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT8)) (Teqeq2 (xs_th3 xs_sBT8)))) (IRNE 4 3))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT8)) (Teqeq2 (xs_th5 xs_sBT8)))) (IRNE 4 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT8)) (Teqeq2 (xs_th6 xs_sBT8)))) (IRNE 4 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT8)) (Teqeq2 (xs_th7 xs_sBT8)))) (IRNE 4 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT8)) (Teqeq2 (xs_th8 xs_sBT8)))) (IRNE 4 8))
								absurd))))))
		(theorem F xs_tc8_4 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) i x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (Tb0 (Tb0 (Tb1 (mz))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (Tb0 (Tb0 (Tb1 (mz))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_4_0 xs_ce8_4_1 xs_ce8_4_2 xs_ce8_4_3 xs_ce8_4_4 xs_ce8_4_5 xs_ce8_4_6
							xs_ce8_4_7 xs_ce8_4_8 xs_ce8_4_9 xs_ce8_4_10 xs_ce8_4_11 xs_ce8_4_12 xs_ce8_4_13
							xs_ce8_4_14 xs_ce8_4_15)))))
		(theorem F xs_tb8_4 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ bk_list (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb0 (Tb0 (Tb1 mz))) = bk_th xs_D8 s -> (Tb0 (Tb0 (Tb1 mz))) = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb1 mz)))) i x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_4 (iani xs_td8_4 xs_tc8_4)))
		(theorem F xs_ce8_5_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) mz x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce8_5_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT8)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv8_5 ()
			#"(bk_valTy (bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ bk_list (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te5 xs_sBT8)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc5 xs_sBT8)) (xs_listC1 xs_nc8))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td8_5 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb1 (Tb0 (Tb1 mz))) = bk_th xs_D8 s -> (Tb1 (Tb0 (Tb1 mz))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s
							(wi (wceq (bk_th (xs_D8) (Tb1 (Tb0 (Tb1 (mz))))) (bk_th (xs_D8) (cv s)))
								(wceq (Tb1 (Tb0 (Tb1 (mz)))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT8)) (Teqeq2 (xs_th0 xs_sBT8)))) (IRNE 5 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT8)) (Teqeq2 (xs_th1 xs_sBT8)))) (IRNE 5 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT8)) (Teqeq2 (xs_th2 xs_sBT8)))) (IRNE 5 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT8)) (Teqeq2 (xs_th3 xs_sBT8)))) (IRNE 5 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT8)) (Teqeq2 (xs_th4 xs_sBT8)))) (IRNE 5 4))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT8)) (Teqeq2 (xs_th6 xs_sBT8)))) (IRNE 5 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT8)) (Teqeq2 (xs_th7 xs_sBT8)))) (IRNE 5 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT8)) (Teqeq2 (xs_th8 xs_sBT8)))) (IRNE 5 8))
								absurd))))))
		(theorem F xs_tc8_5 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) i x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (Tb1 (Tb0 (Tb1 (mz))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (Tb1 (Tb0 (Tb1 (mz))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_5_0 xs_ce8_5_1 xs_ce8_5_2 xs_ce8_5_3 xs_ce8_5_4 xs_ce8_5_5 xs_ce8_5_6
							xs_ce8_5_7 xs_ce8_5_8 xs_ce8_5_9 xs_ce8_5_10 xs_ce8_5_11 xs_ce8_5_12 xs_ce8_5_13
							xs_ce8_5_14 xs_ce8_5_15)))))
		(theorem F xs_tb8_5 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ bk_list (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb1 (Tb0 (Tb1 mz))) = bk_th xs_D8 s -> (Tb1 (Tb0 (Tb1 mz))) = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb0 (Tb1 mz)))) i x /\ t = bk_te xs_D8 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_5 (iani xs_td8_5 xs_tc8_5)))
		(theorem F xs_ce8_6_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) mz x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_6_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT8) xs_vEnd)))))
		(theorem F xs_tv8_6 ()
			#"(bk_valTy (bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ bk_list (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(tac-bind
						(tac-bind (xic-w xic-tab '(wceq (ir_tCode (fe_S0)) (ir_tCode (cv s))) '((s Lid)))
							(lambda (%u6)
								(tac-return
									`(iani (mpbir (xs_vtyC (xs_te6 xs_sBT8)) (ax_mp (xs_ex1 (ISS (fe_S0)) ,%u6 mEqId) orr)) (mpbir (bitr (xs_listC0 (xs_tc6 xs_sBT8)) (xs_listC1 xs_nc8)) (LST ((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))))))))
						(lambda (%v7) (xf-pf %v7))))))
		(theorem F xs_td8_6 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb0 (Tb1 (Tb1 mz))) = bk_th xs_D8 s -> (Tb0 (Tb1 (Tb1 mz))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s
							(wi (wceq (bk_th (xs_D8) (Tb0 (Tb1 (Tb1 (mz))))) (bk_th (xs_D8) (cv s)))
								(wceq (Tb0 (Tb1 (Tb1 (mz)))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT8)) (Teqeq2 (xs_th0 xs_sBT8)))) (IRNE 6 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT8)) (Teqeq2 (xs_th1 xs_sBT8)))) (IRNE 6 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT8)) (Teqeq2 (xs_th2 xs_sBT8)))) (IRNE 6 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT8)) (Teqeq2 (xs_th3 xs_sBT8)))) (IRNE 6 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT8)) (Teqeq2 (xs_th4 xs_sBT8)))) (IRNE 6 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT8)) (Teqeq2 (xs_th5 xs_sBT8)))) (IRNE 6 5))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT8)) (Teqeq2 (xs_th7 xs_sBT8)))) (IRNE 6 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT8)) (Teqeq2 (xs_th8 xs_sBT8)))) (IRNE 6 8))
								absurd))))))
		(theorem F xs_tc8_6 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) i x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (Tb0 (Tb1 (Tb1 (mz))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (Tb0 (Tb1 (Tb1 (mz))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_6_0 xs_ce8_6_1 xs_ce8_6_2 xs_ce8_6_3 xs_ce8_6_4 xs_ce8_6_5 xs_ce8_6_6
							xs_ce8_6_7 xs_ce8_6_8 xs_ce8_6_9 xs_ce8_6_10 xs_ce8_6_11 xs_ce8_6_12 xs_ce8_6_13
							xs_ce8_6_14 xs_ce8_6_15)))))
		(theorem F xs_tb8_6 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ bk_list (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb0 (Tb1 (Tb1 mz))) = bk_th xs_D8 s -> (Tb0 (Tb1 (Tb1 mz))) = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb1 (Tb1 mz)))) i x /\ t = bk_te xs_D8 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_6 (iani xs_td8_6 xs_tc8_6)))
		(theorem F xs_ce8_7_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) mz x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 mz) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_ce8_7_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT8))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT8) xs_vEnd)))))
		(theorem F xs_tv8_7 ()
			#"(bk_valTy (bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ bk_list (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(tac-bind
						(tac-bind (xic-w xic-tab '(wceq (ir_tCode (fe_S0)) (ir_tCode (cv s))) '((s Lid)))
							(lambda (%u8)
								(tac-return
									`(iani (mpbir (xs_vtyC (xs_te7 xs_sBT8)) (ax_mp (xs_ex1 (ISS (fe_S0)) ,%u8 mEqId) orr)) (mpbir (bitr (xs_listC0 (xs_tc7 xs_sBT8)) (xs_listC1 xs_nc8)) (LST ((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))))))))
						(lambda (%v9) (xf-pf %v9))))))
		(theorem F xs_td8_7 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb1 (Tb1 (Tb1 mz))) = bk_th xs_D8 s -> (Tb1 (Tb1 (Tb1 mz))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s
							(wi (wceq (bk_th (xs_D8) (Tb1 (Tb1 (Tb1 (mz))))) (bk_th (xs_D8) (cv s)))
								(wceq (Tb1 (Tb1 (Tb1 (mz)))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT8)) (Teqeq2 (xs_th0 xs_sBT8)))) (IRNE 7 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT8)) (Teqeq2 (xs_th1 xs_sBT8)))) (IRNE 7 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT8)) (Teqeq2 (xs_th2 xs_sBT8)))) (IRNE 7 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT8)) (Teqeq2 (xs_th3 xs_sBT8)))) (IRNE 7 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT8)) (Teqeq2 (xs_th4 xs_sBT8)))) (IRNE 7 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT8)) (Teqeq2 (xs_th5 xs_sBT8)))) (IRNE 7 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT8)) (Teqeq2 (xs_th6 xs_sBT8)))) (IRNE 7 6))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT8)) (Teqeq2 (xs_th8 xs_sBT8)))) (IRNE 7 8))
								absurd))))))
		(theorem F xs_tc8_7 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) i x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (Tb1 (Tb1 (Tb1 (mz))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (Tb1 (Tb1 (Tb1 (mz))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_7_0 xs_ce8_7_1 xs_ce8_7_2 xs_ce8_7_3 xs_ce8_7_4 xs_ce8_7_5 xs_ce8_7_6
							xs_ce8_7_7 xs_ce8_7_8 xs_ce8_7_9 xs_ce8_7_10 xs_ce8_7_11 xs_ce8_7_12 xs_ce8_7_13
							xs_ce8_7_14 xs_ce8_7_15)))))
		(theorem F xs_tb8_7 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ bk_list (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb1 (Tb1 (Tb1 mz))) = bk_th xs_D8 s -> (Tb1 (Tb1 (Tb1 mz))) = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb1 (Tb1 (Tb1 mz)))) i x /\ t = bk_te xs_D8 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_7 (iani xs_td8_7 xs_tc8_7)))
		(theorem F xs_ce8_8_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									0)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce8_8_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 mz) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									1)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce8_8_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									2)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce8_8_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									3)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce8_8_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									4)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce8_8_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									5)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce8_8_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									6)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce8_8_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									7)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce8_8_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									8)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce8_8_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									9)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce8_8_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									10)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce8_8_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									11)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce8_8_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									12)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce8_8_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									13)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce8_8_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									14)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce8_8_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT8))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									15)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT8)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_tv8_8 ()
			#"(bk_valTy (bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ bk_list (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (bk_ncell xs_D8))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te8 xs_sBT8)) (ax_mp (ax_mp mEqId orl) orl))
							(mpbir (bitr (xs_listC0 (xs_tc8 xs_sBT8)) (xs_listC1 xs_nc8))
								(LST
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz)))))))))
		(theorem F xs_td8_8 ((bound s set))
			#"A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = bk_th xs_D8 s -> (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT8))
						(BALL s
							(wi (wceq (bk_th (xs_D8) (Tb0 (Tb0 (Tb0 (Tb1 (mz)))))) (bk_th (xs_D8) (cv s)))
								(wceq (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT8)) (Teqeq2 (xs_th0 xs_sBT8)))) (IRNE 8 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT8)) (Teqeq2 (xs_th1 xs_sBT8)))) (IRNE 8 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT8)) (Teqeq2 (xs_th2 xs_sBT8)))) (IRNE 8 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT8)) (Teqeq2 (xs_th3 xs_sBT8)))) (IRNE 8 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT8)) (Teqeq2 (xs_th4 xs_sBT8)))) (IRNE 8 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT8)) (Teqeq2 (xs_th5 xs_sBT8)))) (IRNE 8 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT8)) (Teqeq2 (xs_th6 xs_sBT8)))) (IRNE 8 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT8)) (Teqeq2 (xs_th7 xs_sBT8)))) (IRNE 8 7))
								absurd) (La1i mEqId))))))
		(theorem F xs_tc8_8 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc8)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D8) (Tb0 (Tb0 (Tb0 (Tb1 (mz)))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (Tb0 (Tb0 (Tb0 (Tb1 (mz)))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce8_8_0 xs_ce8_8_1 xs_ce8_8_2 xs_ce8_8_3 xs_ce8_8_4 xs_ce8_8_5 xs_ce8_8_6
							xs_ce8_8_7 xs_ce8_8_8 xs_ce8_8_9 xs_ce8_8_10 xs_ce8_8_11 xs_ce8_8_12 xs_ce8_8_13
							xs_ce8_8_14 xs_ce8_8_15)))))
		(theorem F xs_tb8_8 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ bk_list (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (bk_ncell xs_D8)) /\ (A. s (word_below (bk_nt xs_D8) s -> bk_th xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = bk_th xs_D8 s -> (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = s) /\ A. i (word_below (bk_ncell xs_D8) i -> E. x E. t ((bk_nth (bk_tc xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i x /\ t = bk_te xs_D8 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv8_8 (iani xs_td8_8 xs_tc8_8)))
		(theorem F xs_data8 () #"bk_dataOk xs_L xs_D8"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(iani (iani (mpbir (bNatCong xs_dk8) (NAT 4)) (mpbir (word_ltCongL xs_dk8) (LT 4 32)))
							(iani
								(iani
									(iani (mpbir (bitr (xs_listC0 xs_dp8) (xs_listC1 xs_k0)) (LST ((ms (mz)) (mz) (mz) (mz)))) (mt (bi1i (ordLtCongR xs_k0)) (ax_mp (LT 4 64) (ax_mp (NAT 4) xs_asym))))
									xs_ent8)
								(iani
									(mpbir (bitr (xs_listC0 (xs_dt xs_sBT8)) (xs_listC1 (xs_nt xs_sBT8))) (xs_dlist xs_sBT8))
									(xs_ballK (Teqcom (xs_nt xs_sBT8)) (BALL r (wa (wa (bk_valTy (bk_te (xs_D8) (cv r))) (bk_list (bk_tc (xs_D8) (cv r)) (bk_ncell (xs_D8)))) (wa (wal s (wi (word_below (bk_nt (xs_D8)) s) (wi (wceq (bk_th (xs_D8) (cv r)) (bk_th (xs_D8) (cv s))) (wceq (cv r) (cv s))))) (wal i (wi (word_below (bk_ncell (xs_D8)) i) (wex x (wex t (wa (wa (bk_nth (bk_tc (xs_D8) (cv r)) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D8) (cv r)))) (ir_val (word_V) (bk_prog xs_L) t x)))))))) xs_tb8_0 xs_tb8_1 xs_tb8_2 xs_tb8_3 xs_tb8_4 xs_tb8_5 xs_tb8_6 xs_tb8_7 xs_tb8_8)))))))))
		(theorem F xs_src8 ((hv #"ir_valid (bk_prog xs_L)")) #"bk_src xs_L xs_D8"
			(mm1-proof (mm1-with-dummies (aux1) (xf-pf '(xs_srcI (xs_Ball xs_sBT8) xs_data8 hv)))))
		# Data `xs_D7`
		(theorem F xs_sBT7 () #"ir_isSet (xs_c16 c1 c1 c1 c1 c1 c1 c1 cz cz cz cz cz cz cz cz cz)"
			(mm1-proof
				(xf-pf
					'(ISS
						(xs_c16 (c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz)
							(cz))))))
		(theorem F xs_dk7 () #"bk_dk xs_D7 = u4"
			(mm1-proof
				(xf-pf
					'(xi_fst (ISS (u4))
						(ir_pairIsSet
							(ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz))))))
							(xs_dts0 xs_sBT7))))))
		(theorem F xs_dp7 () #"bk_dp xs_D7 = (ir_pair (ms mz) (ir_pair mz (ir_pair mz (ir_pair mz cz))))"
			(mm1-proof
				(xf-pf
					'(Teqtr
						(xi_k_bk_fst_0
							(xi_snd (ISS (u4))
								(ir_pairIsSet (ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz)))))) (xs_dts0 xs_sBT7))))
						(xi_fst (ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz))))))
							(xs_dts0 xs_sBT7))))))
		(theorem F xs_nc7 () #"bk_ncell xs_D7 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(Teqtr (ax_mp tru (bkM_pow2D (La1i xs_dk7))) xs_pw16))
		(theorem F xs_ent7 ((bound i t x set))
			#"A. i (word_below (bk_k xs_L mz) i -> E. t E. x ((bk_nth (bk_sig xs_L mz) i t /\ bk_nth (bk_dp xs_D7) i x) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_ballK (Teqcom xs_k0)
							(BALL i
								(wex t
									(wex x (wa (wa (bk_nth (bk_sig xs_L (mz)) (cv i) (cv t)) (bk_nth (bk_dp (xs_D7)) (cv i) (cv x))) (ir_val (word_V) (bk_prog xs_L) t x))))
								(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_0)
									(mpbir (xi_k_bk_nth_0 xs_dp7) (NTH ((ms (mz)) (mz) (mz) (mz)) 0))
									(ISS (ir_tWord (ir_w64))) (ISS (ms (mz)))
									(xs_vW64 (CNAT (ms (mz))) (CLT (ms (mz)) 18446744073709551616)))
								(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_1)
									(mpbir (xi_k_bk_nth_0 xs_dp7) (NTH ((ms (mz)) (mz) (mz) (mz)) 1))
									(ISS (ir_tWord (ir_w64))) (ISS (mz))
									(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))
								(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_2)
									(mpbir (xi_k_bk_nth_0 xs_dp7) (NTH ((ms (mz)) (mz) (mz) (mz)) 2))
									(ISS (ir_tWord (ir_w64))) (ISS (mz))
									(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))
								(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_3)
									(mpbir (xi_k_bk_nth_0 xs_dp7) (NTH ((ms (mz)) (mz) (mz) (mz)) 3))
									(ISS (ir_tWord (ir_w64))) (ISS (mz))
									(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))))
		(theorem F xs_ce7_0_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) mz x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (pMul (ms (mz)) (u100000000))) (ISS (ir_tWord (ir_w64)))
							(xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (pMul (ms (mz)) (u100000000)))
								(CLT (pMul (ms (mz)) (u100000000)) 18446744073709551616)))))))
		(theorem F xs_ce7_0_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb1 mz) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_0_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 mz) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc0 xs_sBT7))
								(NTH
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te0 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv7_0 () #"(bk_valTy (bk_te xs_D7 mz) /\ bk_list (bk_tc xs_D7 mz) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te0 xs_sBT7)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc0 xs_sBT7)) (xs_listC1 xs_nc7))
								(LST
									((pMul (ms (mz)) (u100000000)) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td7_0 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 mz = bk_th xs_D7 s -> mz = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s (wi (wceq (bk_th (xs_D7) (mz)) (bk_th (xs_D7) (cv s))) (wceq (mz) (cv s)))
							(La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT7)) (Teqeq2 (xs_th1 xs_sBT7)))) (IRNE 0 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT7)) (Teqeq2 (xs_th2 xs_sBT7)))) (IRNE 0 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT7)) (Teqeq2 (xs_th3 xs_sBT7)))) (IRNE 0 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT7)) (Teqeq2 (xs_th4 xs_sBT7)))) (IRNE 0 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT7)) (Teqeq2 (xs_th5 xs_sBT7)))) (IRNE 0 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT7)) (Teqeq2 (xs_th6 xs_sBT7)))) (IRNE 0 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT7)) (Teqeq2 (xs_th7 xs_sBT7)))) (IRNE 0 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th0 xs_sBT7)) (Teqeq2 (xs_th8 xs_sBT7)))) (IRNE 0 8))
								absurd))))))
		(theorem F xs_tc7_0 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 mz) i x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (mz)) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (mz)))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_0_0 xs_ce7_0_1 xs_ce7_0_2 xs_ce7_0_3 xs_ce7_0_4 xs_ce7_0_5 xs_ce7_0_6
							xs_ce7_0_7 xs_ce7_0_8 xs_ce7_0_9 xs_ce7_0_10 xs_ce7_0_11 xs_ce7_0_12 xs_ce7_0_13
							xs_ce7_0_14 xs_ce7_0_15)))))
		(theorem F xs_tb7_0 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 mz) /\ bk_list (bk_tc xs_D7 mz) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 mz = bk_th xs_D7 s -> mz = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 mz) i x /\ t = bk_te xs_D7 mz) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_0 (iani xs_td7_0 xs_tc7_0)))
		(theorem F xs_ce7_1_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) mz x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb1 mz) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_1_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc1 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te1 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv7_1 ()
			#"(bk_valTy (bk_te xs_D7 (Tb1 mz)) /\ bk_list (bk_tc xs_D7 (Tb1 mz)) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te1 xs_sBT7)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc1 xs_sBT7)) (xs_listC1 xs_nc7))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td7_1 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb1 mz) = bk_th xs_D7 s -> (Tb1 mz) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s
							(wi (wceq (bk_th (xs_D7) (Tb1 (mz))) (bk_th (xs_D7) (cv s)))
								(wceq (Tb1 (mz)) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT7)) (Teqeq2 (xs_th0 xs_sBT7)))) (IRNE 1 0))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT7)) (Teqeq2 (xs_th2 xs_sBT7)))) (IRNE 1 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT7)) (Teqeq2 (xs_th3 xs_sBT7)))) (IRNE 1 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT7)) (Teqeq2 (xs_th4 xs_sBT7)))) (IRNE 1 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT7)) (Teqeq2 (xs_th5 xs_sBT7)))) (IRNE 1 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT7)) (Teqeq2 (xs_th6 xs_sBT7)))) (IRNE 1 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT7)) (Teqeq2 (xs_th7 xs_sBT7)))) (IRNE 1 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th1 xs_sBT7)) (Teqeq2 (xs_th8 xs_sBT7)))) (IRNE 1 8))
								absurd))))))
		(theorem F xs_tc7_1 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) i x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (Tb1 (mz))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (Tb1 (mz))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_1_0 xs_ce7_1_1 xs_ce7_1_2 xs_ce7_1_3 xs_ce7_1_4 xs_ce7_1_5 xs_ce7_1_6
							xs_ce7_1_7 xs_ce7_1_8 xs_ce7_1_9 xs_ce7_1_10 xs_ce7_1_11 xs_ce7_1_12 xs_ce7_1_13
							xs_ce7_1_14 xs_ce7_1_15)))))
		(theorem F xs_tb7_1 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 (Tb1 mz)) /\ bk_list (bk_tc xs_D7 (Tb1 mz)) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb1 mz) = bk_th xs_D7 s -> (Tb1 mz) = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 mz)) i x /\ t = bk_te xs_D7 (Tb1 mz)) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_1 (iani xs_td7_1 xs_tc7_1)))
		(theorem F xs_ce7_2_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) mz x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb1 mz) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_2_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc2 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te2 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv7_2 ()
			#"(bk_valTy (bk_te xs_D7 (Tb0 (Tb1 mz))) /\ bk_list (bk_tc xs_D7 (Tb0 (Tb1 mz))) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te2 xs_sBT7)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc2 xs_sBT7)) (xs_listC1 xs_nc7))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td7_2 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb0 (Tb1 mz)) = bk_th xs_D7 s -> (Tb0 (Tb1 mz)) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s
							(wi (wceq (bk_th (xs_D7) (Tb0 (Tb1 (mz)))) (bk_th (xs_D7) (cv s)))
								(wceq (Tb0 (Tb1 (mz))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT7)) (Teqeq2 (xs_th0 xs_sBT7)))) (IRNE 2 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT7)) (Teqeq2 (xs_th1 xs_sBT7)))) (IRNE 2 1))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT7)) (Teqeq2 (xs_th3 xs_sBT7)))) (IRNE 2 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT7)) (Teqeq2 (xs_th4 xs_sBT7)))) (IRNE 2 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT7)) (Teqeq2 (xs_th5 xs_sBT7)))) (IRNE 2 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT7)) (Teqeq2 (xs_th6 xs_sBT7)))) (IRNE 2 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT7)) (Teqeq2 (xs_th7 xs_sBT7)))) (IRNE 2 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th2 xs_sBT7)) (Teqeq2 (xs_th8 xs_sBT7)))) (IRNE 2 8))
								absurd))))))
		(theorem F xs_tc7_2 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) i x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (Tb0 (Tb1 (mz)))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (Tb0 (Tb1 (mz)))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_2_0 xs_ce7_2_1 xs_ce7_2_2 xs_ce7_2_3 xs_ce7_2_4 xs_ce7_2_5 xs_ce7_2_6
							xs_ce7_2_7 xs_ce7_2_8 xs_ce7_2_9 xs_ce7_2_10 xs_ce7_2_11 xs_ce7_2_12 xs_ce7_2_13
							xs_ce7_2_14 xs_ce7_2_15)))))
		(theorem F xs_tb7_2 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 (Tb0 (Tb1 mz))) /\ bk_list (bk_tc xs_D7 (Tb0 (Tb1 mz))) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb0 (Tb1 mz)) = bk_th xs_D7 s -> (Tb0 (Tb1 mz)) = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 mz))) i x /\ t = bk_te xs_D7 (Tb0 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_2 (iani xs_td7_2 xs_tc7_2)))
		(theorem F xs_ce7_3_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) mz x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb1 mz) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_3_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc3 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te3 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv7_3 ()
			#"(bk_valTy (bk_te xs_D7 (Tb1 (Tb1 mz))) /\ bk_list (bk_tc xs_D7 (Tb1 (Tb1 mz))) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te3 xs_sBT7)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc3 xs_sBT7)) (xs_listC1 xs_nc7))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td7_3 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb1 (Tb1 mz)) = bk_th xs_D7 s -> (Tb1 (Tb1 mz)) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s
							(wi (wceq (bk_th (xs_D7) (Tb1 (Tb1 (mz)))) (bk_th (xs_D7) (cv s)))
								(wceq (Tb1 (Tb1 (mz))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT7)) (Teqeq2 (xs_th0 xs_sBT7)))) (IRNE 3 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT7)) (Teqeq2 (xs_th1 xs_sBT7)))) (IRNE 3 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT7)) (Teqeq2 (xs_th2 xs_sBT7)))) (IRNE 3 2))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT7)) (Teqeq2 (xs_th4 xs_sBT7)))) (IRNE 3 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT7)) (Teqeq2 (xs_th5 xs_sBT7)))) (IRNE 3 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT7)) (Teqeq2 (xs_th6 xs_sBT7)))) (IRNE 3 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT7)) (Teqeq2 (xs_th7 xs_sBT7)))) (IRNE 3 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th3 xs_sBT7)) (Teqeq2 (xs_th8 xs_sBT7)))) (IRNE 3 8))
								absurd))))))
		(theorem F xs_tc7_3 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) i x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (Tb1 (Tb1 (mz)))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (Tb1 (Tb1 (mz)))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_3_0 xs_ce7_3_1 xs_ce7_3_2 xs_ce7_3_3 xs_ce7_3_4 xs_ce7_3_5 xs_ce7_3_6
							xs_ce7_3_7 xs_ce7_3_8 xs_ce7_3_9 xs_ce7_3_10 xs_ce7_3_11 xs_ce7_3_12 xs_ce7_3_13
							xs_ce7_3_14 xs_ce7_3_15)))))
		(theorem F xs_tb7_3 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 (Tb1 (Tb1 mz))) /\ bk_list (bk_tc xs_D7 (Tb1 (Tb1 mz))) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb1 (Tb1 mz)) = bk_th xs_D7 s -> (Tb1 (Tb1 mz)) = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 mz))) i x /\ t = bk_te xs_D7 (Tb1 (Tb1 mz))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_3 (iani xs_td7_3 xs_tc7_3)))
		(theorem F xs_ce7_4_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) mz x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_4_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc4 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te4 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv7_4 ()
			#"(bk_valTy (bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ bk_list (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te4 xs_sBT7)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc4 xs_sBT7)) (xs_listC1 xs_nc7))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td7_4 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb0 (Tb0 (Tb1 mz))) = bk_th xs_D7 s -> (Tb0 (Tb0 (Tb1 mz))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s
							(wi (wceq (bk_th (xs_D7) (Tb0 (Tb0 (Tb1 (mz))))) (bk_th (xs_D7) (cv s)))
								(wceq (Tb0 (Tb0 (Tb1 (mz)))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT7)) (Teqeq2 (xs_th0 xs_sBT7)))) (IRNE 4 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT7)) (Teqeq2 (xs_th1 xs_sBT7)))) (IRNE 4 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT7)) (Teqeq2 (xs_th2 xs_sBT7)))) (IRNE 4 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT7)) (Teqeq2 (xs_th3 xs_sBT7)))) (IRNE 4 3))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT7)) (Teqeq2 (xs_th5 xs_sBT7)))) (IRNE 4 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT7)) (Teqeq2 (xs_th6 xs_sBT7)))) (IRNE 4 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT7)) (Teqeq2 (xs_th7 xs_sBT7)))) (IRNE 4 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th4 xs_sBT7)) (Teqeq2 (xs_th8 xs_sBT7)))) (IRNE 4 8))
								absurd))))))
		(theorem F xs_tc7_4 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) i x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (Tb0 (Tb0 (Tb1 (mz))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (Tb0 (Tb0 (Tb1 (mz))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_4_0 xs_ce7_4_1 xs_ce7_4_2 xs_ce7_4_3 xs_ce7_4_4 xs_ce7_4_5 xs_ce7_4_6
							xs_ce7_4_7 xs_ce7_4_8 xs_ce7_4_9 xs_ce7_4_10 xs_ce7_4_11 xs_ce7_4_12 xs_ce7_4_13
							xs_ce7_4_14 xs_ce7_4_15)))))
		(theorem F xs_tb7_4 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ bk_list (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb0 (Tb0 (Tb1 mz))) = bk_th xs_D7 s -> (Tb0 (Tb0 (Tb1 mz))) = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb1 mz)))) i x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_4 (iani xs_td7_4 xs_tc7_4)))
		(theorem F xs_ce7_5_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) mz x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 mz) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_ce7_5_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc5 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tWord (ir_w64))) (xs_te5 xs_sBT7)
							(xs_vW64 (CNAT (mz)) (CLT (mz) 18446744073709551616)))))))
		(theorem F xs_tv7_5 ()
			#"(bk_valTy (bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ bk_list (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te5 xs_sBT7)) (ax_mp (ax_mp mEqId orr) orl))
							(mpbir (bitr (xs_listC0 (xs_tc5 xs_sBT7)) (xs_listC1 xs_nc7))
								(LST
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz)))))))))
		(theorem F xs_td7_5 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb1 (Tb0 (Tb1 mz))) = bk_th xs_D7 s -> (Tb1 (Tb0 (Tb1 mz))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s
							(wi (wceq (bk_th (xs_D7) (Tb1 (Tb0 (Tb1 (mz))))) (bk_th (xs_D7) (cv s)))
								(wceq (Tb1 (Tb0 (Tb1 (mz)))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT7)) (Teqeq2 (xs_th0 xs_sBT7)))) (IRNE 5 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT7)) (Teqeq2 (xs_th1 xs_sBT7)))) (IRNE 5 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT7)) (Teqeq2 (xs_th2 xs_sBT7)))) (IRNE 5 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT7)) (Teqeq2 (xs_th3 xs_sBT7)))) (IRNE 5 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT7)) (Teqeq2 (xs_th4 xs_sBT7)))) (IRNE 5 4))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT7)) (Teqeq2 (xs_th6 xs_sBT7)))) (IRNE 5 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT7)) (Teqeq2 (xs_th7 xs_sBT7)))) (IRNE 5 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th5 xs_sBT7)) (Teqeq2 (xs_th8 xs_sBT7)))) (IRNE 5 8))
								absurd))))))
		(theorem F xs_tc7_5 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) i x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (Tb1 (Tb0 (Tb1 (mz))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (Tb1 (Tb0 (Tb1 (mz))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_5_0 xs_ce7_5_1 xs_ce7_5_2 xs_ce7_5_3 xs_ce7_5_4 xs_ce7_5_5 xs_ce7_5_6
							xs_ce7_5_7 xs_ce7_5_8 xs_ce7_5_9 xs_ce7_5_10 xs_ce7_5_11 xs_ce7_5_12 xs_ce7_5_13
							xs_ce7_5_14 xs_ce7_5_15)))))
		(theorem F xs_tb7_5 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ bk_list (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb1 (Tb0 (Tb1 mz))) = bk_th xs_D7 s -> (Tb1 (Tb0 (Tb1 mz))) = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb0 (Tb1 mz)))) i x /\ t = bk_te xs_D7 (Tb1 (Tb0 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_5 (iani xs_td7_5 xs_tc7_5)))
		(theorem F xs_ce7_6_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) mz x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_6_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc6 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te6 xs_sBT7) xs_vEnd)))))
		(theorem F xs_tv7_6 ()
			#"(bk_valTy (bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ bk_list (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(tac-bind
						(tac-bind (xic-w xic-tab '(wceq (ir_tCode (fe_S0)) (ir_tCode (cv s))) '((s Lid)))
							(lambda (%u10)
								(tac-return
									`(iani (mpbir (xs_vtyC (xs_te6 xs_sBT7)) (ax_mp (xs_ex1 (ISS (fe_S0)) ,%u10 mEqId) orr)) (mpbir (bitr (xs_listC0 (xs_tc6 xs_sBT7)) (xs_listC1 xs_nc7)) (LST ((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))))))))
						(lambda (%v11) (xf-pf %v11))))))
		(theorem F xs_td7_6 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb0 (Tb1 (Tb1 mz))) = bk_th xs_D7 s -> (Tb0 (Tb1 (Tb1 mz))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s
							(wi (wceq (bk_th (xs_D7) (Tb0 (Tb1 (Tb1 (mz))))) (bk_th (xs_D7) (cv s)))
								(wceq (Tb0 (Tb1 (Tb1 (mz)))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT7)) (Teqeq2 (xs_th0 xs_sBT7)))) (IRNE 6 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT7)) (Teqeq2 (xs_th1 xs_sBT7)))) (IRNE 6 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT7)) (Teqeq2 (xs_th2 xs_sBT7)))) (IRNE 6 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT7)) (Teqeq2 (xs_th3 xs_sBT7)))) (IRNE 6 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT7)) (Teqeq2 (xs_th4 xs_sBT7)))) (IRNE 6 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT7)) (Teqeq2 (xs_th5 xs_sBT7)))) (IRNE 6 5))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT7)) (Teqeq2 (xs_th7 xs_sBT7)))) (IRNE 6 7))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th6 xs_sBT7)) (Teqeq2 (xs_th8 xs_sBT7)))) (IRNE 6 8))
								absurd))))))
		(theorem F xs_tc7_6 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) i x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (Tb0 (Tb1 (Tb1 (mz))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (Tb0 (Tb1 (Tb1 (mz))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_6_0 xs_ce7_6_1 xs_ce7_6_2 xs_ce7_6_3 xs_ce7_6_4 xs_ce7_6_5 xs_ce7_6_6
							xs_ce7_6_7 xs_ce7_6_8 xs_ce7_6_9 xs_ce7_6_10 xs_ce7_6_11 xs_ce7_6_12 xs_ce7_6_13
							xs_ce7_6_14 xs_ce7_6_15)))))
		(theorem F xs_tb7_6 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ bk_list (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb0 (Tb1 (Tb1 mz))) = bk_th xs_D7 s -> (Tb0 (Tb1 (Tb1 mz))) = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb1 (Tb1 mz)))) i x /\ t = bk_te xs_D7 (Tb0 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_6 (iani xs_td7_6 xs_tc7_6)))
		(theorem F xs_ce7_7_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) mz x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									0)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 mz) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									1)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									2)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									3)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									4)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									5)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									6)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									7)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									8)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									9)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									10)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									11)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									12)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									13)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									14)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_ce7_7_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc7 xs_sBT7))
								(NTH
									((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))
									15)) (ISS (mz)) (ISS (ir_tCode (fe_S0))) (xs_te7 xs_sBT7) xs_vEnd)))))
		(theorem F xs_tv7_7 ()
			#"(bk_valTy (bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ bk_list (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(tac-bind
						(tac-bind (xic-w xic-tab '(wceq (ir_tCode (fe_S0)) (ir_tCode (cv s))) '((s Lid)))
							(lambda (%u12)
								(tac-return
									`(iani (mpbir (xs_vtyC (xs_te7 xs_sBT7)) (ax_mp (xs_ex1 (ISS (fe_S0)) ,%u12 mEqId) orr)) (mpbir (bitr (xs_listC0 (xs_tc7 xs_sBT7)) (xs_listC1 xs_nc7)) (LST ((mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz) (mz))))))))
						(lambda (%v13) (xf-pf %v13))))))
		(theorem F xs_td7_7 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb1 (Tb1 (Tb1 mz))) = bk_th xs_D7 s -> (Tb1 (Tb1 (Tb1 mz))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s
							(wi (wceq (bk_th (xs_D7) (Tb1 (Tb1 (Tb1 (mz))))) (bk_th (xs_D7) (cv s)))
								(wceq (Tb1 (Tb1 (Tb1 (mz)))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT7)) (Teqeq2 (xs_th0 xs_sBT7)))) (IRNE 7 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT7)) (Teqeq2 (xs_th1 xs_sBT7)))) (IRNE 7 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT7)) (Teqeq2 (xs_th2 xs_sBT7)))) (IRNE 7 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT7)) (Teqeq2 (xs_th3 xs_sBT7)))) (IRNE 7 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT7)) (Teqeq2 (xs_th4 xs_sBT7)))) (IRNE 7 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT7)) (Teqeq2 (xs_th5 xs_sBT7)))) (IRNE 7 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT7)) (Teqeq2 (xs_th6 xs_sBT7)))) (IRNE 7 6))
								absurd) (La1i mEqId)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th7 xs_sBT7)) (Teqeq2 (xs_th8 xs_sBT7)))) (IRNE 7 8))
								absurd))))))
		(theorem F xs_tc7_7 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) i x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (Tb1 (Tb1 (Tb1 (mz))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (Tb1 (Tb1 (Tb1 (mz))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_7_0 xs_ce7_7_1 xs_ce7_7_2 xs_ce7_7_3 xs_ce7_7_4 xs_ce7_7_5 xs_ce7_7_6
							xs_ce7_7_7 xs_ce7_7_8 xs_ce7_7_9 xs_ce7_7_10 xs_ce7_7_11 xs_ce7_7_12 xs_ce7_7_13
							xs_ce7_7_14 xs_ce7_7_15)))))
		(theorem F xs_tb7_7 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ bk_list (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb1 (Tb1 (Tb1 mz))) = bk_th xs_D7 s -> (Tb1 (Tb1 (Tb1 mz))) = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb1 (Tb1 (Tb1 mz)))) i x /\ t = bk_te xs_D7 (Tb1 (Tb1 (Tb1 mz)))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_7 (iani xs_td7_7 xs_tc7_7)))
		(theorem F xs_ce7_8_0 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) mz x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									0)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce7_8_1 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 mz) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									1)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce7_8_2 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									2)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce7_8_3 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb1 mz)) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									3)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce7_8_4 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									4)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce7_8_5 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb0 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									5)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce7_8_6 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									6)) (ISS (c1)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (c1)) (CLT (c1) 2)))))))
		(theorem F xs_ce7_8_7 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb1 (Tb1 mz))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									7)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce7_8_8 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									8)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce7_8_9 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									9)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce7_8_10 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									10)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce7_8_11 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									11)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce7_8_12 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									12)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce7_8_13 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									13)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce7_8_14 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									14)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_ce7_8_15 ((bound t x set))
			#"E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(xf-pf
						'(xs_cellV
							(mpbir (xi_k_bk_nth_0 (xs_tc8 xs_sBT7))
								(NTH
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz))
									15)) (ISS (cz)) (ISS (ir_tWord (ir_w1))) (xs_te8 xs_sBT7)
							(xs_vW1 (CNAT (cz)) (CLT (cz) 2)))))))
		(theorem F xs_tv7_8 ()
			#"(bk_valTy (bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ bk_list (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (bk_ncell xs_D7))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(xf-pf
						'(iani (mpbir (xs_vtyC (xs_te8 xs_sBT7)) (ax_mp (ax_mp mEqId orl) orl))
							(mpbir (bitr (xs_listC0 (xs_tc8 xs_sBT7)) (xs_listC1 xs_nc7))
								(LST
									((c1) (c1) (c1) (c1) (c1) (c1) (c1) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz) (cz)))))))))
		(theorem F xs_td7_8 ((bound s set))
			#"A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = bk_th xs_D7 s -> (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = s)"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom (xs_nt xs_sBT7))
						(BALL s
							(wi (wceq (bk_th (xs_D7) (Tb0 (Tb0 (Tb0 (Tb1 (mz)))))) (bk_th (xs_D7) (cv s)))
								(wceq (Tb0 (Tb0 (Tb0 (Tb1 (mz))))) (cv s)))
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT7)) (Teqeq2 (xs_th0 xs_sBT7)))) (IRNE 8 0))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT7)) (Teqeq2 (xs_th1 xs_sBT7)))) (IRNE 8 1))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT7)) (Teqeq2 (xs_th2 xs_sBT7)))) (IRNE 8 2))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT7)) (Teqeq2 (xs_th3 xs_sBT7)))) (IRNE 8 3))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT7)) (Teqeq2 (xs_th4 xs_sBT7)))) (IRNE 8 4))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT7)) (Teqeq2 (xs_th5 xs_sBT7)))) (IRNE 8 5))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT7)) (Teqeq2 (xs_th6 xs_sBT7)))) (IRNE 8 6))
								absurd)
							(ax_mp
								(mt (bi1i (bitr (Teqeq1 (xs_th8 xs_sBT7)) (Teqeq2 (xs_th7 xs_sBT7)))) (IRNE 8 7))
								absurd) (La1i mEqId))))))
		(theorem F xs_tc7_8 ((bound i t x set))
			#"A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x))"
			(mm1-proof
				(xf-pf
					'(xs_ballK (Teqcom xs_nc7)
						(BALL i
							(wex x
								(wex t (wa (wa (bk_nth (bk_tc (xs_D7) (Tb0 (Tb0 (Tb0 (Tb1 (mz)))))) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (Tb0 (Tb0 (Tb0 (Tb1 (mz)))))))) (ir_val (word_V) (bk_prog xs_L) t x))))
							xs_ce7_8_0 xs_ce7_8_1 xs_ce7_8_2 xs_ce7_8_3 xs_ce7_8_4 xs_ce7_8_5 xs_ce7_8_6
							xs_ce7_8_7 xs_ce7_8_8 xs_ce7_8_9 xs_ce7_8_10 xs_ce7_8_11 xs_ce7_8_12 xs_ce7_8_13
							xs_ce7_8_14 xs_ce7_8_15)))))
		(theorem F xs_tb7_8 ((bound i s t x set))
			#"(bk_valTy (bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ bk_list (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) (bk_ncell xs_D7)) /\ (A. s (word_below (bk_nt xs_D7) s -> bk_th xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = bk_th xs_D7 s -> (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = s) /\ A. i (word_below (bk_ncell xs_D7) i -> E. x E. t ((bk_nth (bk_tc xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) i x /\ t = bk_te xs_D7 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) /\ ir_val word_V (bk_prog xs_L) t x)))"
			'(iani xs_tv7_8 (iani xs_td7_8 xs_tc7_8)))
		(theorem F xs_data7 () #"bk_dataOk xs_L xs_D7"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(xf-pf
						'(iani (iani (mpbir (bNatCong xs_dk7) (NAT 4)) (mpbir (word_ltCongL xs_dk7) (LT 4 32)))
							(iani
								(iani
									(iani (mpbir (bitr (xs_listC0 xs_dp7) (xs_listC1 xs_k0)) (LST ((ms (mz)) (mz) (mz) (mz)))) (mt (bi1i (ordLtCongR xs_k0)) (ax_mp (LT 4 64) (ax_mp (NAT 4) xs_asym))))
									xs_ent7)
								(iani
									(mpbir (bitr (xs_listC0 (xs_dt xs_sBT7)) (xs_listC1 (xs_nt xs_sBT7))) (xs_dlist xs_sBT7))
									(xs_ballK (Teqcom (xs_nt xs_sBT7)) (BALL r (wa (wa (bk_valTy (bk_te (xs_D7) (cv r))) (bk_list (bk_tc (xs_D7) (cv r)) (bk_ncell (xs_D7)))) (wa (wal s (wi (word_below (bk_nt (xs_D7)) s) (wi (wceq (bk_th (xs_D7) (cv r)) (bk_th (xs_D7) (cv s))) (wceq (cv r) (cv s))))) (wal i (wi (word_below (bk_ncell (xs_D7)) i) (wex x (wex t (wa (wa (bk_nth (bk_tc (xs_D7) (cv r)) (cv i) (cv x)) (wceq (cv t) (bk_te (xs_D7) (cv r)))) (ir_val (word_V) (bk_prog xs_L) t x)))))))) xs_tb7_0 xs_tb7_1 xs_tb7_2 xs_tb7_3 xs_tb7_4 xs_tb7_5 xs_tb7_6 xs_tb7_7 xs_tb7_8)))))))))
		(theorem F xs_src7 ((hv #"ir_valid (bk_prog xs_L)")) #"bk_src xs_L xs_D7"
			(mm1-proof (mm1-with-dummies (aux1) (xf-pf '(xs_srcI (xs_Ball xs_sBT7) xs_data7 hv)))))))
