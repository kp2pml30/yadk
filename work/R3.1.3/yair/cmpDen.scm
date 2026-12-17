# Transpiled once from R3.1.3/yair/cmpDen.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 yair cmpDen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R2.3.2b yair sumDen) F) R3.1.3/stage/R2.3.2b/yair/sumDen:)
		(prefix (only (R3.1.3 yair cmpValid) F) R3.1.3/yair/cmpValid:)
		(only (R3.1.3 stage R2.3.2b yair sumDen) czS fS hgT hgW hrG lS lastPf lv nS opS pS prj pushE startPf lv%m))
	(export F cmpS3 cmpS2 cmpS1 cmpS0 cmpId)
	(begin
		(define F (unit "R3.1.3/yair/cmpDen"))
		(import-unit F R3.1.3/stage/R2.3.2b/yair/sumDen:F)
		(import-unit F R3.1.3/yair/cmpValid:F)
		# What the body of the comparison example does with its outcome `o`, in any word model
		(def F cmp_out ((V class) (o set) (dummy cv k tv xv yv set)) wff
			#"yRes o T. xv (wNum V c64 cmp_lit xv /\ wW V c64 xv) (yRes o (wW V c64 xv) tv (E. k (wNum V c64 cz k /\ wByte V c64 xv k tv) /\ wW V c8 tv) (yRes o (wW V c8 tv) yv (wZext V c8 c64 tv yv /\ wW V c64 yv) (yRes o (wW V c64 yv /\ wW V c64 xv) cv ((wLt V c64 yv xv /\ wNum V c1 c1 cv \/ ~ wLt V c64 yv xv /\ wNum V c1 cz cv) /\ wW V c1 cv) (yExit V o cv))))")
		(define cmpS3 (list (fS 11) (lS czS (nS 2)) (pS (nS 4) czS)))
		(define cmpS2 (list (fS 5) (lS czS) (mm1-apply-spread opS cmpS3)))
		(define cmpS1 (list (fS 12) (lS czS) (mm1-apply-spread opS cmpS2)))
		(define cmpS0 (list (pS (nS 1) 'cv_litSet) czS (mm1-apply-spread opS cmpS1)))
		(define cmpId '(La1i biid))
		(theorem F cd_bodySet () #"ir_isSet cmp_body"
			(mm1-apply-spread opS cmpS0))
		(theorem F cd_L4
			((bound i y set) (V P class) (G wff) (ph b g st q s o cv set)
				(hc #"G -> i = cz -> (ir_look g i y <-> y =s cv)"))
			#"G -> zEmpty ph -> b = ir_exit cz -> ir_state ph b g st q s -> (ir_out V P s o <-> yExit V o cv)"
			'(den_rExit ir_czIsSet hc))
		(theorem F cd_L3
			((bound i y cv set) (V P class) (G wff) (ph b g st q s o xv yv set)
				(hy #"G -> i = cz -> (ir_look g i y <-> y =s yv)")
				(hx #"G -> i = ir_n2 -> (ir_look g i y <-> y =s xv)"))
			#"G -> zEmpty ph -> b = ir_op ir_fLtU64 (ir_l2 cz ir_n2) (ir_exit cz) -> ir_state ph b g st q s -> (ir_out V P s o <-> yRes o (wW V c64 yv /\ wW V c64 xv) cv ((wLt V c64 yv xv /\ wNum V c1 c1 cv \/ ~ wLt V c64 yv xv /\ wNum V c1 cz cv) /\ wW V c1 cv) (yExit V o cv))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
					(lv%m cmpS3 '((yv 0 hy) (xv 2 hx)) '(yv xv) (hgW 'ir_semLtU64 2)
						(hrG 'ir_semLtU64 'ir_gateLtU64 2) cmpId pushE 'cv 'cd_L4 '(cv)))))
		(theorem F cd_L2
			((bound i y yv cv set) (V P class) (G wff) (ph b g st q s o xv tv set)
				(ht #"G -> i = cz -> (ir_look g i y <-> y =s tv)")
				(hx #"G -> i = ir_n1 -> (ir_look g i y <-> y =s xv)"))
			#"G -> zEmpty ph -> b = ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fLtU64 (ir_l2 cz ir_n2) (ir_exit cz)) -> ir_state ph b g st q s -> (ir_out V P s o <-> yRes o (wW V c8 tv) yv (wZext V c8 c64 tv yv /\ wW V c64 yv) (yRes o (wW V c64 yv /\ wW V c64 xv) cv ((wLt V c64 yv xv /\ wNum V c1 c1 cv \/ ~ wLt V c64 yv xv /\ wNum V c1 cz cv) /\ wW V c1 cv) (yExit V o cv)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(lv%m cmpS2 '((tv 0 ht) (xv 1 hx)) '(tv) (hgW 'ir_semZext8 1)
						(hrG 'ir_semZext8 'ir_gateZext8 1) cmpId pushE 'yv 'cd_L3 '(yv xv)))))
		(theorem F cd_L1
			((bound i y k tv yv cv set) (V P class) (G wff) (ph b g st q s o xv set)
				(hx #"G -> i = cz -> (ir_look g i y <-> y =s xv)"))
			#"G -> zEmpty ph -> b = ir_op ir_fTrunc8 (ir_l1 cz) (ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fLtU64 (ir_l2 cz ir_n2) (ir_exit cz))) -> ir_state ph b g st q s -> (ir_out V P s o <-> yRes o (wW V c64 xv) tv (E. k (wNum V c64 cz k /\ wByte V c64 xv k tv) /\ wW V c8 tv) (yRes o (wW V c8 tv) yv (wZext V c8 c64 tv yv /\ wW V c64 yv) (yRes o (wW V c64 yv /\ wW V c64 xv) cv ((wLt V c64 yv xv /\ wNum V c1 c1 cv \/ ~ wLt V c64 yv xv /\ wNum V c1 cz cv) /\ wW V c1 cv) (yExit V o cv))))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(lv%m cmpS1 '((xv 0 hx)) '(xv) (hgW 'ir_semTrunc8 1) (hrG 'ir_semTrunc8 'ir_gateTrunc8 1)
						cmpId pushE 'tv 'cd_L2 '(tv xv)))))
		(theorem F cd_L0 ((V P class) (G wff) (ph b g st q s o set))
			#"G -> zEmpty ph -> b = cmp_body -> ir_state ph b g st q s -> (ir_out V P s o <-> cmp_out V o)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m cmpS0 '() '() (hgT '(ir_semConst64 cv_litSet) 0)
						(hrG '(ir_semConst64 cv_litSet) '(ir_gateConst64 cv_litSet) 0) cmpId pushE 'xv 'cd_L1
						'(xv)))))
		(theorem F cd_start
			((bound s set) (V P class) (G wff) (e b o st b1 set) (h1 #"G -> zOp st b1 e")
				(h2 #"G -> zEmpty b1") (hb #"G -> b = cmp_body"))
			#"G -> (E. s (ir_start b e s /\ ir_out V P s o) <-> cmp_out V o)"
			(startPf (lastPf '(h1) 'h1 'h2) 'cd_L0))
		(theorem F cd_ent ((bound s x r set) (V P class) (e o q b set))
			#"q = cz -> b = cmp_body -> (ir_typed V P e q /\ E. s (ir_start b e s /\ ir_out V P s o) <-> yDec e yAnyT x r (yNil r (cmp_out V o)))"
			(list 'exp
				(list 'den_peelEnd '(Lsyl (bi2i ir_emptyCz) anl)
					(list 'cd_start (prj 1 3) (prj 2 3) (list 'Lsyl 'anr (prj 0 3))))))
		(theorem F cd_progMem ((u x set)) #"x ec. cmp_prog u <-> x = ir_block u cz cmp_body"
			'(!! clabE aux1 den_eqCongS))
		(theorem F cd_elProg ((u set) (A class))
			#"ir_isSet A -> (A e. cmp_prog u <-> A = ir_block u cz cmp_body)"
			'(ibid
				(La1i @ sylbi df_clel @ !! eex x @ Lmpd (Lsyl (bi1i cd_progMem) anr)
					(Lsyl ir_eqtr (Lsyl ir_eqcom anl)))
				(!! eex a @ exp @ sylibr df_clel @ Lsyl iex @ iand anl
					(Lsyl (bi2i cd_progMem) (Lmpd anr (Lsyl ir_eqtr anl))))))
		(theorem F cd_blkIff ((u v q b set))
			#"ir_block v q b e. cmp_prog u <-> v =s u /\ q = cz /\ b = cmp_body"
			(list 'ibii
				(list 'sylbi (list 'cd_elProg (pS 'ir_setIsSet (pS 'ir_setIsSet 'ir_setIsSet)))
					'(Lsyl (iand (iand (Lsyl (bi1i mSetEq) anl) anrl) anrr)
						(den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet ir_czIsSet cd_bodySet)))
				(list 'sylibr (list 'cd_elProg (pS 'ir_setIsSet (pS 'ir_setIsSet 'ir_setIsSet)))
					'(sylc ir_pairEq (Lsyl (bi2i mSetEq) anll) (sylc ir_pairEq anlr anr)))))
		(theorem F cd_run ((bound v e x r set) (V class) (u c o set))
			#"yRun (ir_den V (cmp_prog u)) c o <-> E. v E. e (zOp v e c /\ (v =s u /\ yDec e yAnyT x r (yNil r (cmp_out V o))))"
			'(bitr ir_denRun @ exeqi @ exeqi @ aneq2i @ bitr
				(exeqi @ exeqi @ bitr (aneq1i @ aneq1i cd_blkIff) anass)
				(!! den_exPick aux1 aux2 ir_czIsSet cd_bodySet (!! cd_ent aux3))))
		(theorem F cd_entIff ((bound v e x r set) (V class) (u c set))
			#"c ec. ir_ent V (cmp_prog u) <-> E. v E. e (zOp v e c /\ (v =s u /\ E. x E. r (zEmpty r /\ zOp x r e)))"
			'(bitr ir_entMem @ exeqi @ exeqi @ aneq2i @ bitr (exeqi @ exeqi @ aneq1i cd_blkIff)
				(!! den_exPick aux1 aux2 ir_czIsSet cd_bodySet (exp @ Lsyl ir_typedEnd @ Lsyl (bi2i ir_emptyCz) anl))))
		# An admitted entry decodes as `<u, <st, nil>>`, and the run then depends on the outcome alone
		(theorem F cd_put ((bound x r set) (F wff) (e set))
			#"F -> E. x E. r (zEmpty r /\ zOp x r e) -> E. x E. r (zOp x r e /\ x ec. yAnyT /\ (zEmpty r /\ F))"
			'(!! eximd x @ !! eximd r @ exp @ iand (iand (Lsyl anr anr) (La1i den_anyIn))
				(iand (Lsyl anl anr) anl)))
		(theorem F cd_pick ((bound v e x r set) (A (wff v e)) (B (wff v)) (F wff))
			#"E. v E. e (A /\ (B /\ E. x E. r (zEmpty r /\ zOp x r e))) -> (E. v E. e (A /\ (B /\ E. x E. r (zOp x r e /\ x ec. yAnyT /\ (zEmpty r /\ F)))) <-> F)"
			'(ibid (La1i @ !! eex v @ !! eex e @ Lsyl (!! eex x @ !! eex r @ Lsyl anr anr) (Lsyl anr anr))
				(Lcom12 @ !! eximd v @ !! eximd e @ exp @ iand (Lsyl anl anr) @ iand (Lsyl anl @ Lsyl anr anr)
					@ Lmpd (Lsyl anr @ Lsyl anr anr) (Lsyl cd_put anl))))
		# Every admitted entry of the executed comparison example runs to exactly the outcomes of `cmp_out`
		(theorem F cmp_runEnt ((V class) (u c o set))
			#"c ec. ir_ent V (cmp_prog u) -> (yRun (ir_machine V (cmp_prog u)) c o <-> cmp_out V o)"
			'(sylbi cd_entIff @ syl5bb (bitr (bitr ir_machineRun (ax_mp cmp_valid bian1)) (!! cd_run aux1 aux2 aux3 aux4)) cd_pick))))
