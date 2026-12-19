# Bridges of the frontend's block body `fe_tmpl` and its helpers (`fe/defs`), and `fe_hval` (`fe/mem`)
(define-library (SX bridge cc front)
	(import (owl toplevel)
		(core file)
		(only (SX bridge bridge) sxb-isnat sxb-natv)
		(only (SX bridge cc tmpl) sxc-tmpl-proof)
		(only (SX enc gen) sx-sym-ne)
		(prefix (only (SX bridge cc tmpl) F) SX/bridge/cc/tmpl:)
		(prefix (only (SX bridge nat arith) F) SX/bridge/nat/arith:)
		(prefix (only (SX bridge cc wasmfn) F) SX/bridge/cc/wasmfn:)
		(prefix (only (SX cc export fe front) F) SX/cc/export/fe/front:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/front"))
		(import-unit F SX/bridge/cc/tmpl:F)
		(import-unit F SX/bridge/cc/wasmfn:F)
		(import-unit F SX/bridge/nat/arith:F)
		(import-unit F SX/cc/export/fe/front:F)
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define n32 4294967296)
		# the templates at any old arguments equal to the decoded ones
		(theorem F pub sxc_fe_tConstG ((K A1 A2 Y1 Y2 class))
			#"sx_isNat A1 -> sx_isc_Code A2 -> ws_isSet (sxb_ap K A2) -> natv A1 = Y1 -> sxb_ap K A2 = Y2 -> sxb_tm (sxb_cvG K) (c_fe_tConst A1 A2) = fe_tConst Y1 Y2"
			(sxc-tmpl-proof 'fe-tConst #t))
		(theorem F pub sxc_fe_tGetG ((K A1 A2 Y1 Y2 class))
			#"sx_isNat A1 -> sx_isc_Code A2 -> ws_isSet (sxb_ap K A2) -> natv A1 = Y1 -> sxb_ap K A2 = Y2 -> sxb_tm (sxb_cvG K) (c_fe_tGet A1 A2) = fe_tGet Y1 Y2"
			(sxc-tmpl-proof 'fe-tGet #t))
		(theorem F pub sxc_fe_tSetG ((K A1 A2 Y1 Y2 class))
			#"sx_isNat A1 -> sx_isc_Code A2 -> ws_isSet (sxb_ap K A2) -> natv A1 = Y1 -> sxb_ap K A2 = Y2 -> sxb_tm (sxb_cvG K) (c_fe_tSet A1 A2) = fe_tSet Y1 Y2"
			(sxc-tmpl-proof 'fe-tSet #t))
		(theorem F pub sxc_fe_tAddG ((K A1 Y1 class))
			#"sx_isc_Code A1 -> ws_isSet (sxb_ap K A1) -> sxb_ap K A1 = Y1 -> sxb_tm (sxb_cvG K) (c_fe_tAdd A1) = fe_tAdd Y1"
			(sxc-tmpl-proof 'fe-tAdd #t))
		(theorem F pub sxc_fe_tSubG ((K A1 Y1 class))
			#"sx_isc_Code A1 -> ws_isSet (sxb_ap K A1) -> sxb_ap K A1 = Y1 -> sxb_tm (sxb_cvG K) (c_fe_tSub A1) = fe_tSub Y1"
			(sxc-tmpl-proof 'fe-tSub #t))
		(theorem F pub sxc_fe_tEqG ((K A1 A2 Y1 Y2 class))
			#"sx_isNat A1 -> sx_isc_Code A2 -> ws_isSet (sxb_ap K A2) -> natv A1 = Y1 -> sxb_ap K A2 = Y2 -> sxb_tm (sxb_cvG K) (c_fe_tEq A1 A2) = fe_tEq Y1 Y2"
			(sxc-tmpl-proof 'fe-tEq #t))
		(theorem F pub sxc_fe_tEqzG ((K A1 A2 Y1 Y2 class))
			#"sx_isNat A1 -> sx_isc_Code A2 -> ws_isSet (sxb_ap K A2) -> natv A1 = Y1 -> sxb_ap K A2 = Y2 -> sxb_tm (sxb_cvG K) (c_fe_tEqz A1 A2) = fe_tEqz Y1 Y2"
			(sxc-tmpl-proof 'fe-tEqz #t))
		(theorem F pub sxc_fe_tBrIfG ((K A1 A2 Y1 Y2 class))
			#"sx_isc_Code A1 -> ws_isSet (sxb_ap K A1) -> sx_isc_Code A2 -> ws_isSet (sxb_ap K A2) -> sxb_ap K A1 = Y1 -> sxb_ap K A2 = Y2 -> sxb_tm (sxb_cvG K) (c_fe_tBrIf A1 A2) = fe_tBrIf Y1 Y2"
			(sxc-tmpl-proof 'fe-tBrIf #t))
		(theorem F pub sxc_fe_tBrUpG ((K A1 Y1 class))
			#"sx_isc_Code A1 -> ws_isSet (sxb_ap K A1) -> sxb_ap K A1 = Y1 -> sxb_tm (sxb_cvG K) (c_fe_tBrUp A1) = fe_tBrUp Y1"
			(sxc-tmpl-proof 'fe-tBrUp #t))
		(theorem F pub sxc_fe_tBlockG ((K A1 A2 A3 A4 Y1 Y2 Y3 Y4 class))
			#"sx_isNat A1 -> sx_isNat A2 -> sx_isc_Code A3 -> ws_isSet (sxb_ap K A3) -> sx_isc_Code A4 -> ws_isSet (sxb_ap K A4) -> natv A1 = Y1 -> natv A2 = Y2 -> sxb_ap K A3 = Y3 -> sxb_ap K A4 = Y4 -> sxb_tm (sxb_cvG K) (c_fe_tBlock A1 A2 A3 A4) = fe_tBlock Y1 Y2 Y3 Y4"
			(sxc-tmpl-proof 'fe-tBlock #t))
		(theorem F pub sxc_fe_tCallG ((K A1 A2 A3 A4 A5 A6 Y1 Y2 Y3 Y4 Y5 Y6 class))
			#"sx_isNat A1 -> sx_isNat A2 -> sx_isNat A3 -> sx_isNat A4 -> sx_isc_Code A5 -> ws_isSet (sxb_ap K A5) -> sx_isc_Code A6 -> ws_isSet (sxb_ap K A6) -> natv A1 = Y1 -> natv A2 = Y2 -> natv A3 = Y3 -> natv A4 = Y4 -> sxb_ap K A5 = Y5 -> sxb_ap K A6 = Y6 -> sxb_tm (sxb_cvG K) (c_fe_tCall A1 A2 A3 A4 A5 A6) = fe_tCall Y1 Y2 Y3 Y4 Y5 Y6"
			(sxc-tmpl-proof 'fe-tCall #t))
		(theorem F pub sxc_fe_tLoadG ((K A1 A2 A3 Y1 Y2 Y3 class))
			#"sx_isNat A1 -> sx_isNat A2 -> sx_isc_Code A3 -> ws_isSet (sxb_ap K A3) -> natv A1 = Y1 -> natv A2 = Y2 -> sxb_ap K A3 = Y3 -> sxb_tm (sxb_cvG K) (c_fe_tLoad A1 A2 A3) = fe_tLoad Y1 Y2 Y3"
			(sxc-tmpl-proof 'fe-tLoad #t))
		(theorem F pub sxc_fe_tStoreG ((K A1 A2 A3 Y1 Y2 Y3 class))
			#"sx_isNat A1 -> sx_isNat A2 -> sx_isc_Code A3 -> ws_isSet (sxb_ap K A3) -> natv A1 = Y1 -> natv A2 = Y2 -> sxb_ap K A3 = Y3 -> sxb_tm (sxb_cvG K) (c_fe_tStore A1 A2 A3) = fe_tStore Y1 Y2 Y3"
			(sxc-tmpl-proof 'fe-tStore #t))
		(theorem F pub sxc_fe_l32 ((X class)) #"sx_isNat X -> natv (c_fe_l32 X) = fe_l32 (natv X)"
			`(mEqTrd (sylc sxa_mulV Lid (La1i ,(sxb-isnat n32)))
				(mEqTrd (sylc pMulEq ,refl ,(sxb-natv n32)) ,(sym '(Lsyl ws_ifT natvNat)))))
		(theorem F sxc_pNatEq ((A B class)) #"A = B -> (pNat A <-> pNat B)" '(!! exeqd n (aneq2d Teqeq2)))
		(theorem F sxc_l32Eq ((A B class)) #"A = B -> fe_l32 A = fe_l32 B" `(sxn_syl3 ws_ifEq sxc_pNatEq (sylc pMulEq Lid ,refl) ,refl))
		(theorem F sxc_w64Eq ((A B class)) #"A = B -> (ws_w64 A <-> ws_w64 B)"
			`(aneqd sxc_pNatEq (!! exeqd d (aneq2d (Lsyl Teqeq1 (sylc pAddEq (Lsyl Tsuceq Lid) ,refl))))))
		(theorem F sxc_litEq ((A B class)) #"A = B -> fe_lit A = fe_lit B" `(sxn_syl3 ws_ifEq sxc_w64Eq Lid ,refl))
		(theorem F pub sxc_fe_lit ((X class)) #"sx_isNat X -> natv (c_fe_lit X) = fe_lit (natv X)"
			`(casesd
				(exp (mEqTrd (Lsyl natvEq (Lsyl ws_ifT anr)) ,(sym '(Lsyl ws_ifT (mpbid (Lsyl sxc_w64 anl) anr)))))
				(exp (mEqTrd (mEqTrd (Lsyl natvEq (Lsyl ws_ifF anr)) (La1i natv_Z))
					,(sym '(Lsyl ws_ifF (mtbird (Lsyl bicom (Lsyl sxc_w64 anl)) anr)))))))
		(theorem F pub sxc_fe_hz ((M class)) #"sx_isc_Module M -> natv (c_fe_hz M) = fe_hz (sxb_mod M)"
			'(mEqTrd (Lsyl sxc_fe_lit c_mem_sizeTy) (Lsyl sxc_litEq sxc_mem_size)))
		# `fe_tmpl` at one instruction: the SX `ws_if` chain on heads and the old one on tags take the same arm
		(define (app thm . hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs))
		(define (ws-nat n) (if (= n 0) 'pZeroNat `(pSuccNat ,(ws-nat (- n 1)))))
		(define (ws-ne k j) (if (= j 0) `(pPeano1 ,(ws-nat (- k 1))) `(mtbir (pPeano2 ,(ws-nat (- k 1)) ,(ws-nat (- j 1))) ,(ws-ne (- k 1) (- j 1)))))
		(define (skip hd ne js)
			(let ((n1 (λ (j) `(mtbird (Lsyl Teqeq1 ,hd) (La1i ,(ne j))))))
				`(Lsyl ws_ifF ,(if (null? (cdr js)) (n1 (car js)) `(mpbird (La1i notor) (iand ,(n1 (car js)) ,(n1 (cadr js))))))))
		(define (take hd k js) `(Lsyl ws_ifT ,(cond ((null? (cdr js)) hd) ((equal? k (car js)) `(Lsyl orl ,hd)) (else `(Lsyl orr ,hd)))))
		# the chain from arm list `arms` to the arm holding `k`; `last` the proof at the final else
		(define (chain hd ne k arms last)
			(cond ((null? arms) last)
				((member k (car arms)) (take hd k (car arms)))
				(else `(mEqTrd ,(skip hd ne (car arms)) ,(chain hd ne k (cdr arms) last)))))
		(define sx-arms '((C32) (C64) (A32 A64) (S32 S64) (E32) (E64) (Z32) (Z64) (Get) (Set) (Block) (Loop) (Br) (BrIf) (Call) (Ret) (Load) (Store)))
		(define old-arms '((0) (1) (2 3) (4 5) (6) (7) (8) (9) (10) (11) (12) (13) (14) (15) (16) (17) (18) (19) (20)))
		(define hI '(mEqTrd (Lsyl sx_headEq (La1i sx_arg1Node)) (La1i sx_headNode)))
		(define neNil `(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne 'CCons 'CNil)))))
		(define (sx-chain K) `(mEqTrd ,neNil ,(chain hI (λ (j) (sx-sym-ne K j)) K sx-arms refl)))
		# `X = fe_set Z` from `X = Z` and `ws_isSet X`
		(define (fs eqp setp) `(mEqTrd ,eqp ,(sym `(Lsyl ws_ifT (sylc sxb_setEq ,eqp ,setp)))))
		(define (kset h) `(sylc sxb_setEq ,(sym `(Lsyl sxb_codeGAt ,h)) (Lsyl sxb_codeSet (Lsyl anl ,h))))
		(define (natset h) `(Lsyl ws_natSet (Lsyl natvNat ,h)))
		(define a11 '(mEqTrd (Lsyl ws_fstEq (Lsyl sx_argsEq (La1i sx_arg1Node))) (La1i sx_arg1Node)))
		(define a12 '(mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq (La1i sx_arg1Node)))) (La1i sx_arg2Node)))
		(define a2 '(La1i sx_arg2Node))
		(define (index x l) (if (eq? (car l) x) 0 (+ 1 (index x (cdr l)))))
		# the case of tag `k` (SX head `K`) with hypotheses `hyps`, `R` the rest; `mk` gives the SX arm's congruence
		# and the template's bridge from the hypothesis paths, `fe_imm C`, `fe_rest C` and the rest's bridge
		(define (tcase K k hyps instT instEq mk)
			(lets ((m (length hyps))
					(h (λ (x) (let ((i (index x hyps)))
						(cond ((= m 1) 'Lid) ((= i 0) (Ll (rep 'anl (- m 1)))) (else (Ll (cons 'anr (rep 'anl (- m 1 i)))))))))
					(hR (h 'R))
					(eqCC `(mEqTrd (sylc sxb_codeCons ,(instT h) ,hR) (sylc ws_prEq ,(instEq h) ,refl)))
					(inner `(mEqTrd (Lsyl ws_fstEq ,eqCC) (La1i ws_fstPr)))
					(opK `(mEqTrd (Lsyl ws_fstEq ,inner) (La1i ws_fstPr)))
					(immK `(mEqTrd (Lsyl ws_sndEq ,inner) (La1i ws_sndPr)))
					(restK `(mEqTrd (Lsyl ws_sndEq ,eqCC) (La1i ws_sndPr)))
					(rest-eq (fs `(mEqTrd (Lsyl sxb_codeGAt ,hR) ,(sym restK)) (kset hR)))
					(old `(mEqTrd (Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,eqCC) (La1i ws_prNe))) ,(chain opK (λ (j) (ws-ne k j)) k old-arms #f)))
					(r (mk h immK restK rest-eq))
					(eq `(mEqTrd (Lsyl sxb_trEq (mEqTrd ,(sx-chain K) ,(car r))) (mEqTrd ,(cadr r) ,(sym old)))))
				(fold (λ (acc _) `(exp ,acc)) eq (cdr hyps))))
		(define (inst0 c) (list (λ (h) `(La1i ,(string->symbol (string-append "sx_isc_Instr_" c))))
			(λ (h) `(La1i ,(string->symbol (string-append "sxb_inst" c))))))
		(define (inst1 c) (list (λ (h) `(Lsyl ,(string->symbol (string-append "sx_isc_Instr_" c)) ,(h 'V)))
			(λ (h) `(Lsyl ,(string->symbol (string-append "sxb_inst" c)) ,(h 'V)))))
		(define (case0 K k c mk) (apply tcase (append (list K k '(R)) (inst0 c) (list mk))))
		(define (case1 K k c mk) (apply tcase (append (list K k '(V R)) (inst1 c) (list mk))))
		# the arms on `rest` alone: `fe_tAdd`, `fe_tSub`
		(define (rest-arm cg g) (λ (h immK restK re) (list `(Lsyl ,cg ,a2) (app g (h 'R) (kset (h 'R)) re))))
		# `fe_tEq`, `fe_tEqz` on the constant 2^32
		(define (k32-arm cg g) (λ (h immK restK re)
			(list `(sylc ,cg ,refl ,a2) (app g `(La1i ,(sxb-isnat n32)) (h 'R) (kset (h 'R)) (sxb-natv n32) re))))
		# `fe_tConst`, `fe_tGet`, `fe_tSet` on the immediate
		(define (imm-arm cg g) (λ (h immK restK re)
			(list `(sylc ,cg ,a11 ,a2) (app g (h 'V) (h 'R) (kset (h 'R)) (fs (sym immK) (natset (h 'V))) re))))
		(theorem F pub sxc_tmplCNil ((M class))
			#"sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M sx_CNil) = fe_tmpl (sxb_mod M) (sxb_code sx_CNil)"
			`(ax_mp ir_czIsSet (mEqTrd (Lsyl sxb_trEq (Lsyl ws_ifT (La1i sx_headNode)))
				(mEqTrd (La1i sxc_fe_tEnd) ,(sym '(Lsyl ws_ifT (La1i sxb_codeNil)))))))
		(theorem F pub sxc_tmplC32 ((M V R class))
			#"sx_isNat V -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_C32 V) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_C32 V) R))"
			(case1 'C32 0 "C32" (λ (h immK restK re)
				(lets ((hV (h 'V)) (hR (h 'R))
						(l32 `(mEqTrd (Lsyl sxc_fe_l32 ,hV) (Lsyl sxc_l32Eq ,(sym immK)))))
					(list `(sylc c_fe_tConstEq (Lsyl c_fe_l32Eq ,a11) ,a2)
						(app 'sxc_fe_tConstG `(Lsyl c_fe_l32Ty ,hV) hR (kset hR) (fs l32 (natset `(Lsyl c_fe_l32Ty ,hV))) re))))))
		(theorem F pub sxc_tmplC64 ((M V R class))
			#"sx_isNat V -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_C64 V) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_C64 V) R))"
			(case1 'C64 1 "C64" (imm-arm 'c_fe_tConstEq 'sxc_fe_tConstG)))
		(theorem F pub sxc_tmplGet ((M V R class))
			#"sx_isNat V -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_Get V) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_Get V) R))"
			(case1 'Get 10 "Get" (imm-arm 'c_fe_tGetEq 'sxc_fe_tGetG)))
		(theorem F pub sxc_tmplSet ((M V R class))
			#"sx_isNat V -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_Set V) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_Set V) R))"
			(case1 'Set 11 "Set" (imm-arm 'c_fe_tSetEq 'sxc_fe_tSetG)))
		(theorem F pub sxc_tmplA32 ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_A32 R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_A32 R))"
			(case0 'A32 2 "A32" (rest-arm 'c_fe_tAddEq 'sxc_fe_tAddG)))
		(theorem F pub sxc_tmplA64 ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_A64 R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_A64 R))"
			(case0 'A64 3 "A64" (rest-arm 'c_fe_tAddEq 'sxc_fe_tAddG)))
		(theorem F pub sxc_tmplS32 ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_S32 R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_S32 R))"
			(case0 'S32 4 "S32" (rest-arm 'c_fe_tSubEq 'sxc_fe_tSubG)))
		(theorem F pub sxc_tmplS64 ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_S64 R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_S64 R))"
			(case0 'S64 5 "S64" (rest-arm 'c_fe_tSubEq 'sxc_fe_tSubG)))
		(theorem F pub sxc_tmplE32 ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_E32 R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_E32 R))"
			(case0 'E32 6 "E32" (k32-arm 'c_fe_tEqEq 'sxc_fe_tEqG)))
		(theorem F pub sxc_tmplE64 ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_E64 R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_E64 R))"
			(case0 'E64 7 "E64" (k32-arm 'c_fe_tEqEq 'sxc_fe_tEqG)))
		(theorem F pub sxc_tmplZ32 ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_Z32 R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_Z32 R))"
			(case0 'Z32 8 "Z32" (k32-arm 'c_fe_tEqzEq 'sxc_fe_tEqzG)))
		(theorem F pub sxc_tmplZ64 ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_Z64 R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_Z64 R))"
			(case0 'Z64 9 "Z64" (k32-arm 'c_fe_tEqzEq 'sxc_fe_tEqzG)))
		(theorem F pub sxc_tmplRet ((M R class))
			#"sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_Ret R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_Ret R))"
			(case0 'Ret 17 "Ret" (λ (h immK restK re) (list refl '(La1i sxc_fe_tRet)))))
		(theorem F pub sxc_tmplBrIf ((M V R class))
			#"sx_isNat V -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_BrIf V) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_BrIf V) R))"
			(case1 'BrIf 15 "BrIf" (λ (h immK restK re)
				(lets ((hV (h 'V)) (hR (h 'R))
						(bT `(sylc sx_isc_Code_CCons (Lsyl sx_isc_Instr_Br ,hV) ,hR))
						(bC `(mEqTrd (sylc sxb_codeCons (Lsyl sx_isc_Instr_Br ,hV) ,hR)
							(sylc ws_prEq (mEqTrd (Lsyl sxb_instBr ,hV) (sylc ws_prEq ,refl ,(sym immK))) ,(sym restK)))))
					(list `(sylc c_fe_tBrIfEq ,a2 (sylc c_fe_brCodeEq ,a11 ,a2))
						(app 'sxc_fe_tBrIfG hR (kset hR) bT (kset bT) re (fs `(mEqTrd (Lsyl sxb_codeGAt ,bT) ,bC) (kset bT))))))))
		(theorem F pub sxc_tmplSize ((M R class))
			#"sx_isc_Module M -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons sx_Size R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons sx_Size R))"
			(tcase 'Size 20 '(M R) (λ (h) '(La1i sx_isc_Instr_Size)) (λ (h) '(La1i sxb_instSize))
				(λ (h immK restK re)
					(lets ((hM (h 'M)) (hR (h 'R)) (pT `(Lsyl c_fe_l32Ty (Lsyl c_mod_pagesTy ,hM)))
							(e1 `(mEqTrd (Lsyl sxc_fe_l32 (Lsyl c_mod_pagesTy ,hM)) (Lsyl sxc_l32Eq (Lsyl sxc_mod_pages ,hM)))))
						(list `(sylc c_fe_tConstEq ,refl ,a2) (app 'sxc_fe_tConstG pT hR (kset hR) (fs e1 (natset pT)) re))))))
		# `Block` and `Loop`: the result count and the body from the immediate pair
		(define (block-case K k nT nE)
			(tcase K k '(S B R)
				(λ (h) `(sylc ,(string->symbol (string-append "sx_isc_Instr_" (symbol->string K))) ,(h 'S) ,(h 'B)))
				(λ (h) `(sylc ,(string->symbol (string-append "sxb_inst" (symbol->string K))) ,(h 'S) ,(h 'B)))
				(λ (h immK restK re)
					(lets ((hS (h 'S)) (hB (h 'B)) (hR (h 'R)) (lT `(Lsyl sxc_vtsLenT ,hS))
							(fstI `(mEqTrd (Lsyl ws_fstEq ,immK) (La1i ws_fstPr)))
							(sndI `(mEqTrd (Lsyl ws_sndEq ,immK) (La1i ws_sndPr)))
							(e2 (fs `(mEqTrd (Lsyl sxc_vtsLen ,hS) (Lsyl ws_lenEq ,(sym fstI))) (natset lT)))
							(e3 (fs `(mEqTrd (Lsyl sxb_codeGAt ,hB) ,(sym sndI)) (kset hB))))
						(list (app 'c_fe_tBlockEq refl `(Lsyl c_seq_lenEq ,a11) a12 a2)
							(app 'sxc_fe_tBlockG nT lT hB (kset hB) hR (kset hR) nE e2 e3 re))))))
		(theorem F pub sxc_tmplBlock ((M S B R class))
			#"sx_isc_Seq sxt_c_ValTy S -> sx_isc_Code B -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_Block S B) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_Block S B) R))"
			(block-case 'Block 12 '(La1i sx_isNat_Z) `(mEqTrd (La1i natv_Z) ,(sym '(La1i fe_czMz)))))
		(theorem F pub sxc_tmplLoop ((M S B R class))
			#"sx_isc_Seq sxt_c_ValTy S -> sx_isc_Code B -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_Loop S B) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_Loop S B) R))"
			(block-case 'Loop 13 `(La1i ,(sxb-isnat 1)) `(mEqTrd ,(sxb-natv 1) (mEqTrd (La1i sxb_u1) ,(sym '(La1i fe_c1Ms))))))
		# `Load` and `Store`: the offset through `fe_lit`, the heap size of the module
		(define (mem-case K k cg g)
			(tcase K k '(M A V R)
				(λ (h) `(sylc ,(string->symbol (string-append "sx_isc_Instr_" (symbol->string K))) ,(h 'A) ,(h 'V)))
				(λ (h) `(sylc ,(string->symbol (string-append "sxb_inst" (symbol->string K))) ,(h 'A) ,(h 'V)))
				(λ (h immK restK re)
					(lets ((hM (h 'M)) (hV (h 'V)) (hR (h 'R))
							(sndI `(mEqTrd (Lsyl ws_sndEq ,immK) (La1i ws_sndPr)))
							(e1 `(mEqTrd (Lsyl sxc_fe_lit ,hV) (Lsyl sxc_litEq ,(sym sndI)))))
						(list (app cg `(Lsyl c_fe_litEq ,a12) refl a2)
							(app g `(Lsyl c_fe_litTy ,hV) `(Lsyl c_fe_hzTy ,hM) hR (kset hR) e1 `(Lsyl sxc_fe_hz ,hM) re))))))
		(theorem F pub sxc_tmplLoad ((M A V R class))
			#"sx_isc_Module M -> sx_isNat A -> sx_isNat V -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_Load A V) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_Load A V) R))"
			(mem-case 'Load 18 'c_fe_tLoadEq 'sxc_fe_tLoadG))
		(theorem F pub sxc_tmplStore ((M A V R class))
			#"sx_isc_Module M -> sx_isNat A -> sx_isNat V -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_Store A V) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_Store A V) R))"
			(mem-case 'Store 19 'c_fe_tStoreEq 'sxc_fe_tStoreG))
		# `Br`: depth 0 exits, any other branches up through the code of the one-less branch
		(theorem F pub sxc_tmplBr ((M V R class))
			#"sx_isNat V -> sx_isc_Code R -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M (sx_CCons (sx_Br V) R)) = fe_tmpl (sxb_mod M) (sxb_code (sx_CCons (sx_Br V) R))"
			(case1 'Br 14 "Br" (λ (h immK restK re)
				(lets ((hV `(Lsyl ,(h 'V) anl)) (hz 'anr) (pT `(Lsyl nat_predTy ,hV))
						(immZ `(mEqTrd (Lsyl ,immK anl) (Lsyl natvEq ,hz)))
						(z `(mEqTrd (Lsyl sxb_trEq (Lsyl ws_ifT (mEqTrd (Lsyl sx_headEq ,hz) (La1i sx_headNode))))
							(mEqTrd (La1i sxc_fe_tBr0) ,(sym `(Lsyl ws_ifT (mEqTrd ,immZ (La1i natv_Z)))))))
						(pV `(sylc sxa_predV ,hV ,hz))
						(predE `(mEqTrd (Lsyl ws_predEq (mEqTrd (Lsyl ,immK anl) ,(sym pV))) (Lsyl ws_predS (Lsyl natvNat ,pT))))
						(bT `(sylc sx_isc_Code_CCons (Lsyl sx_isc_Instr_Br ,pT) (La1i sx_isc_Code_CNil)))
						(bC `(mEqTrd (sylc sxb_codeCons (Lsyl sx_isc_Instr_Br ,pT) (La1i sx_isc_Code_CNil))
							(sylc ws_prEq (mEqTrd (Lsyl sxb_instBr ,pT) (sylc ws_prEq ,refl ,(sym predE))) (La1i sxb_codeNil))))
						(up (app 'sxc_fe_tBrUpG bT (kset bT) (fs `(mEqTrd (Lsyl sxb_codeGAt ,bT) ,bC) (kset bT))))
						(nz `(mEqTrd (Lsyl sxb_trEq (Lsyl ws_ifF (sylc sxc_headNz ,hV ,hz)))
							(mEqTrd ,up ,(sym `(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 (mEqTrd (Lsyl ,immK anl) ,(sym pV))) (Lsyl pPeano1 (Lsyl natvNat ,pT)))))))))
					(list `(sxn_syl3 ws_ifEq (Lsyl Teqeq1 (Lsyl sx_headEq ,a11)) ,refl (Lsyl c_fe_tBrUpEq (sylc c_fe_brCodeEq (Lsyl nat_predEq ,a11) ,refl)))
						`(casesd (exp ,z) (exp ,nz)))))))))
