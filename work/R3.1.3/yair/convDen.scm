# Transpiled once from R3.1.3/yair/convDen.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 yair convDen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R2.3.2b yair sumDen) F) R3.1.3/stage/R2.3.2b/yair/sumDen:)
		(prefix (only (R3.1.3 yair convValid) F) R3.1.3/yair/convValid:)
		(only (R3.1.3 stage R2.3.2b yair sumDen) czS fS hgT hgW hrG lS lastPf lv nS opS pS prj pushE startPf lv%m))
	(export F convS6 convS5 convS4 convS3 convS2 convS1 convS0 convId)
	(begin
		(define F (unit "R3.1.3/yair/convDen"))
		(import-unit F R3.1.3/stage/R2.3.2b/yair/sumDen:F)
		(import-unit F R3.1.3/yair/convValid:F)
		# What the body of the conversion example does with its outcome `o`, in any word model, from its last step back
		(def F conv_o6 ((V class) (o sv kv set) (dummy cv set)) wff
			#"yRes o (wW V c64 sv /\ wW V c64 kv) cv ((sv =s kv /\ wNum V c1 c1 cv \/ ~ sv =s kv /\ wNum V c1 cz cv) /\ wW V c1 cv) (yExit V o cv)")
		(def F conv_o5 ((V class) (o sv set) (dummy kv set)) wff
			#"yRes o T. kv (wNum V c64 u100000000 kv /\ wW V c64 kv) (conv_o6 V o sv kv)")
		(def F conv_o4 ((V class) (o zv set) (dummy k l sv set)) wff
			#"yRes o (wW V c64 zv) sv (E. l E. k (wNum V c64 l zv /\ wNum V c64 k sv /\ paRem (pMul l u100000000) word_mod64 k) /\ wW V c64 sv) (conv_o5 V o sv)")
		(def F conv_o3 ((V class) (o tv set) (dummy zv set)) wff
			#"yRes o (wW V c8 tv) zv (wZext V c8 c64 tv zv /\ wW V c64 zv) (conv_o4 V o zv)")
		(def F conv_o2 ((V class) (o yv set) (dummy k tv set)) wff
			#"yRes o (wW V c64 yv) tv (E. k (wNum V c64 cz k /\ wByte V c64 yv k tv) /\ wW V c8 tv) (conv_o3 V o tv)")
		(def F conv_o1 ((V class) (o xv set) (dummy k l yv set)) wff
			#"yRes o (wW V c64 xv) yv (E. l E. k (wNum V c64 l xv /\ wNum V c64 k yv /\ word_div l u100000000 k) /\ wW V c64 yv) (conv_o2 V o yv)")
		(def F conv_out ((V class) (o set) (dummy xv set)) wff
			#"yRes o T. xv (wNum V c64 conv_lit xv /\ wW V c64 xv) (conv_o1 V o xv)")
		(define convS6 (list (fS 2) (lS (nS 1) czS) (pS (nS 4) czS)))
		(define convS5 (list (pS (nS 1) 'vv_kSet) czS (mm1-apply-spread opS convS6)))
		(define convS4 (list (fS 14) (lS czS) (mm1-apply-spread opS convS5)))
		(define convS3 (list (fS 5) (lS czS) (mm1-apply-spread opS convS4)))
		(define convS2 (list (fS 12) (lS czS) (mm1-apply-spread opS convS3)))
		(define convS1 (list (fS 13) (lS czS) (mm1-apply-spread opS convS2)))
		(define convS0 (list (pS (nS 1) 'vv_litSet) czS (mm1-apply-spread opS convS1)))
		(define convId '(La1i biid))
		(theorem F dv_bodySet () #"ir_isSet conv_body"
			(mm1-apply-spread opS convS0))
		(theorem F dv_L7
			((bound i y set) (V P class) (G wff) (ph b g st q s o cv set)
				(hc #"G -> i = cz -> (ir_look g i y <-> y =s cv)"))
			#"G -> zEmpty ph -> b = ir_exit cz -> ir_state ph b g st q s -> (ir_out V P s o <-> yExit V o cv)"
			'(den_rExit ir_czIsSet hc))
		(theorem F dv_L6
			((bound i y set) (V P class) (G wff) (ph b g st q s o kv sv set)
				(hk #"G -> i = cz -> (ir_look g i y <-> y =s kv)")
				(hs #"G -> i = ir_n1 -> (ir_look g i y <-> y =s sv)"))
			#"G -> zEmpty ph -> b = ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz) -> ir_state ph b g st q s -> (ir_out V P s o <-> conv_o6 V o sv kv)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
					(lv%m convS6 '((kv 0 hk) (sv 1 hs)) '(sv kv) (hgW 'ir_semEq64 2)
						(hrG 'ir_semEq64 'ir_gateEq64 2) convId pushE 'cv 'dv_L7 '(cv)))))
		(theorem F dv_L5
			((bound i y set) (V P class) (G wff) (ph b g st q s o sv set)
				(hs #"G -> i = cz -> (ir_look g i y <-> y =s sv)"))
			#"G -> zEmpty ph -> b = ir_op (ir_fConst64 u100000000) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz)) -> ir_state ph b g st q s -> (ir_out V P s o <-> conv_o5 V o sv)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(lv%m convS5 '((sv 0 hs)) '() (hgT '(ir_semConst64 vv_kSet) 0)
						(hrG '(ir_semConst64 vv_kSet) '(ir_gateConst64 vv_kSet) 0) convId pushE 'kv 'dv_L6
						'(kv sv)))))
		(theorem F dv_L4
			((bound i y set) (V P class) (G wff) (ph b g st q s o zv set)
				(hz #"G -> i = cz -> (ir_look g i y <-> y =s zv)"))
			#"G -> zEmpty ph -> b = ir_op ir_fShl32 (ir_l1 cz) (ir_op (ir_fConst64 u100000000) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz))) -> ir_state ph b g st q s -> (ir_out V P s o <-> conv_o4 V o zv)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
					(lv%m convS4 '((zv 0 hz)) '(zv) (hgW 'ir_semShl32 1) (hrG 'ir_semShl32 'ir_gateShl32 1)
						convId pushE 'sv 'dv_L5 '(sv)))))
		(theorem F dv_L3
			((bound i y set) (V P class) (G wff) (ph b g st q s o tv set)
				(ht #"G -> i = cz -> (ir_look g i y <-> y =s tv)"))
			#"G -> zEmpty ph -> b = ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fShl32 (ir_l1 cz) (ir_op (ir_fConst64 u100000000) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz)))) -> ir_state ph b g st q s -> (ir_out V P s o <-> conv_o3 V o tv)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(lv%m convS3 '((tv 0 ht)) '(tv) (hgW 'ir_semZext8 1) (hrG 'ir_semZext8 'ir_gateZext8 1)
						convId pushE 'zv 'dv_L4 '(zv)))))
		(theorem F dv_L2
			((bound i y set) (V P class) (G wff) (ph b g st q s o yv set)
				(hy #"G -> i = cz -> (ir_look g i y <-> y =s yv)"))
			#"G -> zEmpty ph -> b = ir_op ir_fTrunc8 (ir_l1 cz) (ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fShl32 (ir_l1 cz) (ir_op (ir_fConst64 u100000000) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz))))) -> ir_state ph b g st q s -> (ir_out V P s o <-> conv_o2 V o yv)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
					(lv%m convS2 '((yv 0 hy)) '(yv) (hgW 'ir_semTrunc8 1) (hrG 'ir_semTrunc8 'ir_gateTrunc8 1)
						convId pushE 'tv 'dv_L3 '(tv)))))
		(theorem F dv_L1
			((bound i y set) (V P class) (G wff) (ph b g st q s o xv set)
				(hx #"G -> i = cz -> (ir_look g i y <-> y =s xv)"))
			#"G -> zEmpty ph -> b = ir_op ir_fShr32 (ir_l1 cz) (ir_op ir_fTrunc8 (ir_l1 cz) (ir_op ir_fZext8 (ir_l1 cz) (ir_op ir_fShl32 (ir_l1 cz) (ir_op (ir_fConst64 u100000000) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz)))))) -> ir_state ph b g st q s -> (ir_out V P s o <-> conv_o1 V o xv)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
					(lv%m convS1 '((xv 0 hx)) '(xv) (hgW 'ir_semShr32 1) (hrG 'ir_semShr32 'ir_gateShr32 1)
						convId pushE 'yv 'dv_L2 '(yv)))))
		(theorem F dv_L0 ((V P class) (G wff) (ph b g st q s o set))
			#"G -> zEmpty ph -> b = conv_body -> ir_state ph b g st q s -> (ir_out V P s o <-> conv_out V o)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(lv%m convS0 '() '() (hgT '(ir_semConst64 vv_litSet) 0)
						(hrG '(ir_semConst64 vv_litSet) '(ir_gateConst64 vv_litSet) 0) convId pushE 'xv 'dv_L1
						'(xv)))))
		(theorem F dv_start
			((bound s set) (V P class) (G wff) (e b o st b1 set) (h1 #"G -> zOp st b1 e")
				(h2 #"G -> zEmpty b1") (hb #"G -> b = conv_body"))
			#"G -> (E. s (ir_start b e s /\ ir_out V P s o) <-> conv_out V o)"
			(startPf (lastPf '(h1) 'h1 'h2) 'dv_L0))
		(theorem F dv_ent ((bound s x r set) (V P class) (e o q b set))
			#"q = cz -> b = conv_body -> (ir_typed V P e q /\ E. s (ir_start b e s /\ ir_out V P s o) <-> yDec e yAnyT x r (yNil r (conv_out V o)))"
			(list 'exp
				(list 'den_peelEnd '(Lsyl (bi2i ir_emptyCz) anl)
					(list 'dv_start (prj 1 3) (prj 2 3) (list 'Lsyl 'anr (prj 0 3))))))
		(theorem F dv_progMem ((u x set)) #"x ec. conv_prog u <-> x = ir_block u cz conv_body"
			'(!! clabE aux1 den_eqCongS))
		(theorem F dv_elProg ((u set) (A class))
			#"ir_isSet A -> (A e. conv_prog u <-> A = ir_block u cz conv_body)"
			'(ibid
				(La1i @ sylbi df_clel @ !! eex x @ Lmpd (Lsyl (bi1i dv_progMem) anr)
					(Lsyl ir_eqtr (Lsyl ir_eqcom anl)))
				(!! eex a @ exp @ sylibr df_clel @ Lsyl iex @ iand anl
					(Lsyl (bi2i dv_progMem) (Lmpd anr (Lsyl ir_eqtr anl))))))
		(theorem F dv_blkIff ((u v q b set))
			#"ir_block v q b e. conv_prog u <-> v =s u /\ q = cz /\ b = conv_body"
			(list 'ibii
				(list 'sylbi (list 'dv_elProg (pS 'ir_setIsSet (pS 'ir_setIsSet 'ir_setIsSet)))
					'(Lsyl (iand (iand (Lsyl (bi1i mSetEq) anl) anrl) anrr)
						(den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet ir_czIsSet dv_bodySet)))
				(list 'sylibr (list 'dv_elProg (pS 'ir_setIsSet (pS 'ir_setIsSet 'ir_setIsSet)))
					'(sylc ir_pairEq (Lsyl (bi2i mSetEq) anll) (sylc ir_pairEq anlr anr)))))
		(theorem F dv_run ((bound v e x r set) (V class) (u c o set))
			#"yRun (ir_den V (conv_prog u)) c o <-> E. v E. e (zOp v e c /\ (v =s u /\ yDec e yAnyT x r (yNil r (conv_out V o))))"
			'(bitr ir_denRun @ exeqi @ exeqi @ aneq2i @ bitr
				(exeqi @ exeqi @ bitr (aneq1i @ aneq1i dv_blkIff) anass)
				(!! den_exPick aux1 aux2 ir_czIsSet dv_bodySet (!! dv_ent aux3))))
		(theorem F dv_entIff ((bound v e x r set) (V class) (u c set))
			#"c ec. ir_ent V (conv_prog u) <-> E. v E. e (zOp v e c /\ (v =s u /\ E. x E. r (zEmpty r /\ zOp x r e)))"
			'(bitr ir_entMem @ exeqi @ exeqi @ aneq2i @ bitr (exeqi @ exeqi @ aneq1i dv_blkIff)
				(!! den_exPick aux1 aux2 ir_czIsSet dv_bodySet (exp @ Lsyl ir_typedEnd @ Lsyl (bi2i ir_emptyCz) anl))))
		# An admitted entry decodes as `<u, <st, nil>>`, and the run then depends on the outcome alone
		(theorem F dv_put ((bound x r set) (F wff) (e set))
			#"F -> E. x E. r (zEmpty r /\ zOp x r e) -> E. x E. r (zOp x r e /\ x ec. yAnyT /\ (zEmpty r /\ F))"
			'(!! eximd x @ !! eximd r @ exp @ iand (iand (Lsyl anr anr) (La1i den_anyIn))
				(iand (Lsyl anl anr) anl)))
		(theorem F dv_pick ((bound v e x r set) (A (wff v e)) (B (wff v)) (F wff))
			#"E. v E. e (A /\ (B /\ E. x E. r (zEmpty r /\ zOp x r e))) -> (E. v E. e (A /\ (B /\ E. x E. r (zOp x r e /\ x ec. yAnyT /\ (zEmpty r /\ F)))) <-> F)"
			'(ibid (La1i @ !! eex v @ !! eex e @ Lsyl (!! eex x @ !! eex r @ Lsyl anr anr) (Lsyl anr anr))
				(Lcom12 @ !! eximd v @ !! eximd e @ exp @ iand (Lsyl anl anr) @ iand (Lsyl anl @ Lsyl anr anr)
					@ Lmpd (Lsyl anr @ Lsyl anr anr) (Lsyl dv_put anl))))
		# Every admitted entry of the executed conversion example runs to exactly the outcomes of `conv_out`
		(theorem F conv_runEnt ((V class) (u c o set))
			#"c ec. ir_ent V (conv_prog u) -> (yRun (ir_machine V (conv_prog u)) c o <-> conv_out V o)"
			'(sylbi dv_entIff @ syl5bb (bitr (bitr ir_machineRun (ax_mp conv_valid bian1)) (!! dv_run aux1 aux2 aux3 aux4)) dv_pick))))
