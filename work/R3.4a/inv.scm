# Transpiled once from R3.4a/inv.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a inv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a step) F) R3.4a/step:)
		(only (R3.1.2 fe valid) fev-by)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe)
		(prefix (only (R3.4a step) bkSc-tab) step:)
		(only (R3.2.3 bk bkScong) bkSc-lemma)
		(only (R3.4a step) r34t-cong))
	(export F r34t-p4 r34t-p3 r34t-p2 r34t-hd r34t-L r34t-S r34t-oB r34t-oW r34t-oLB r34t-oLW r34t-oPN r34t-oPI r34t-oIN r34t-jH r34t-jC r34t-jD r34t-jR r34t-jS r34t-r1 r34t-r2 r34t-r3 r34t-rA r34t-mkO r34t-mkJ r34t-mkR r34t-succs r34t-succs%m)
	(begin
		(define F (unit "R3.4a/inv"))
		# step's table
		(define bkSc-tab step:bkSc-tab)
		(import-unit F R3.4a/step:F)
		# The helper blocks emitted at the start
		(def F r34t_hz () class #"ir_block fe_aZf fe_sZf fe_tZf")
		(def F r34t_hc () class #"ir_block fe_aCp fe_sCp fe_tCp")
		(def F r34t_hr () class #"ir_block fe_aRet fe_S0 fe_tHRet")
		# Code `D` has a block in `B` or waits in `W`
		(def F r34t_sw ((B W D class) (dummy j set)) wff #"r34_seen B D \/ E. j bk_nth W j D")
		# A listed block: a helper, or the block of a reachable code
		(def F r34t_cls ((M X class) (dummy c set)) wff
			#"((X = r34t_hz \/ X = r34t_hc) \/ X = r34t_hr) \/ E. c (c ec. fe_sub M /\ X = r34_blk M c)")
		(def F r34t_hasH ((B class) (dummy j set)) wff
			#"(E. j bk_nth B j r34t_hz /\ E. j bk_nth B j r34t_hc) /\ E. j bk_nth B j r34t_hr")
		(def F r34t_clsAll ((M B class) (dummy j x set)) wff #"A. j A. x (bk_nth B j x -> r34t_cls M x)")
		(def F r34t_dist ((B class) (dummy c i k s s2 t t2 set)) wff
			#"A. i A. k A. c A. s A. t A. s2 A. t2 (bk_nth B i (ir_block c s t) -> bk_nth B k (ir_block c s2 t2) -> i = k)")
		(def F r34t_roots ((M B W I class) (dummy i set)) wff
			#"((r34t_sw B W fe_cInvoke /\ r34t_sw B W mz) /\ r34t_sw B W fe_cRet) /\ A. i (word_below I i -> r34t_sw B W (fe_set (ws_body (fe_fn M i))))")
		(def F r34t_succs ((M B W class) (dummy c d j set)) wff
			#"A. c A. d (E. j bk_nth B j (r34_blk M c) -> ~ c = fe_aZf -> ~ c = fe_aCp -> ~ c = fe_aRet -> fe_succ c d -> r34t_sw B W d)")
		(def F r34t_J ((M B W I class)) wff
			#"(r34t_hasH B /\ r34t_clsAll M B) /\ r34t_dist B /\ (r34t_roots M B W I /\ r34t_succs M B W)")
		# `r34_ok` without the state equation
		(def F r34t_okD ((M B W I class) (dummy j x set)) wff
			#"(ir_isSet B /\ ir_isSet W) /\ ((bk_list B (bk_len B) /\ bk_list W (bk_len W)) /\ ((pNat I /\ ~ paLT (ws_len (ws_funcs M)) I) /\ A. j A. x (bk_nth W j x -> x ec. fe_sub M)))")
		# Invariant of a reached state
		(def F r34t_inv ((M U class)) wff
			#"U = r34_st (r34_B U) (r34_W U) (r34_I U) /\ (r34t_okD M (r34_B U) (r34_W U) (r34_I U) /\ r34t_J M (r34_B U) (r34_W U) (r34_I U))")
		(theorem F r34t_seenCongC ((B Xc Yc class)) #"Xc = Yc -> (r34_seen B Xc <-> r34_seen B Yc)"
			(mm1-proof (r34t-cong bkSc-tab 'r34_seen 1)))
		(theorem F r34t_swCongW ((B D Xc Yc class)) #"Xc = Yc -> (r34t_sw B Xc D <-> r34t_sw B Yc D)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_sw 1)))
		(theorem F r34t_swCongD ((B W Xc Yc class)) #"Xc = Yc -> (r34t_sw B W Xc <-> r34t_sw B W Yc)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_sw 2)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'r34_seen mm1-undef 'r34t_seenCongC))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'r34t_sw mm1-undef 'r34t_swCongW 'r34t_swCongD))
		(theorem F r34t_okDB ((M W I Xc Yc class)) #"Xc = Yc -> (r34t_okD M Xc W I <-> r34t_okD M Yc W I)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_okD 1)))
		(theorem F r34t_okDW ((M B I Xc Yc class)) #"Xc = Yc -> (r34t_okD M B Xc I <-> r34t_okD M B Yc I)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_okD 2)))
		(theorem F r34t_okDI ((M B W Xc Yc class)) #"Xc = Yc -> (r34t_okD M B W Xc <-> r34t_okD M B W Yc)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_okD 3)))
		(theorem F r34t_JB ((M W I Xc Yc class)) #"Xc = Yc -> (r34t_J M Xc W I <-> r34t_J M Yc W I)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_J 1)))
		(theorem F r34t_JW ((M B I Xc Yc class)) #"Xc = Yc -> (r34t_J M B Xc I <-> r34t_J M B Yc I)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_J 2)))
		(theorem F r34t_JI ((M B W Xc Yc class)) #"Xc = Yc -> (r34t_J M B W Xc <-> r34t_J M B W Yc)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_J 3)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'r34t_okD mm1-undef 'r34t_okDB 'r34t_okDW 'r34t_okDI))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'r34t_J mm1-undef 'r34t_JB 'r34t_JW 'r34t_JI))
		(theorem F r34t_invCong ((M Xc Yc class)) #"Xc = Yc -> (r34t_inv M Xc <-> r34t_inv M Yc)"
			(mm1-proof (r34t-cong bkSc-tab 'r34t_inv 1)))
		# A state built from its components
		(theorem F r34t_invSt ((M B W I class))
			#"ir_isSet B -> ir_isSet W -> ir_isSet I -> r34t_okD M B W I -> r34t_J M B W I -> r34t_inv M (r34_st B W I)"
			(begin (define EB '(sylc r34_stB an4l an3lr))
				(define EB2 '(Lmpd anllr (sylc r34_stB an4l an3lr)))
				(define EW2 '(Lmpd anllr (sylc r34_stW an4l an3lr)))
				(define EI2 '(Lmpd anllr (sylc r34_stI an4l an3lr)))
				`(exp
					(exp
						(exp
							(exp (iand (sylc ir_pairEq (Lsyl ir_eqcom ,EB2) (sylc ir_pairEq (Lsyl ir_eqcom ,EW2) (Lsyl ir_eqcom ,EI2))) (iand (mpbird (bitrd (Lsyl r34t_okDB ,EB2) (bitrd (Lsyl r34t_okDW ,EW2) (Lsyl r34t_okDI ,EI2))) anlr) (mpbird (bitrd (Lsyl r34t_JB ,EB2) (bitrd (Lsyl r34t_JW ,EW2) (Lsyl r34t_JI ,EI2))) anr)))))))))
		# Lists: a nonempty worklist is its top before its rest; pushes
		(theorem F r34t_lenNat ((S class)) #"pNat (ws_len S)"
			'(ax_mp tru @ casesd (La1i @ !! eex n @ mpbird (Lsyl bNatCong ws_lenOf) seq_nat)
				(La1i @ mpbird
					(Lsyl bNatCong @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
						(exp @ sylc absurd anl (Lsyl (!! eximi n anl) (Lsyl (bi1i ws_lenAt) anr)))
						(exp @ Lsyl (absurd mNoBits) anr)) (La1i pZeroNat))))
		(theorem F r34t_wDecomp ((W class))
			#"ir_isSet W -> bk_list W (bk_len W) -> ~ W = cz -> W = ir_pair (bk_fst W) (bk_snd W) /\ bk_list (bk_snd W) (bk_len (bk_snd W))"
			(with-dummies (aux1)
				(begin (define LW '(Lsyl anlr anl)) (define (C1 x) `(Lsyl ,x anl))
					(define (C2 x) `(Lsyl ,x (Lsyl anl anl)))
					(define Z
						`(exp
							(sylc absurd ,(C1 '(Lsyl anr anl))
								(sylc ir_eqtr3 ,(C1 'anr) (Lsyl bkS_slist0 (mpbid (Lsyl r34t_listCongL (Lsyl ir_eqcom ,(C1 'anr))) (mpbid (Lsyl r34t_listCongN anr) ,(C1 LW))))))))
					(define Lwk
						`(mpbid (Lsyl r34t_listCongL (Lsyl ir_eqcom ,(C1 'anr)))
							(mpbid (Lsyl r34t_listCongN (Lsyl anr anr)) ,(C1 LW))))
					(define PK '(Lsyl indNatCv (Lsyl anl anr)))
					(define EX `(Lmpd (Lsyl bkS_NzLtS ,PK) (Lmpd (La1i pZeroNat) (Lsyl bkS_listNth ,Lwk))))
					(define WEQ4 (C2 (C1 'anr))) (define FST `(Lsyl r34t_fstIs (iand ,WEQ4 anr)))
					(define SND `(Lsyl bkS_TsndIs (iand ,WEQ4 anr)))
					(define PAIR
						`(mEqTrd (Lsyl ir_eqcom ,WEQ4)
							(mEqTrd (Lsyl (bi1i ir_pairOp) anr)
								(sylc ir_pairEq (Lsyl ir_eqcom ,FST) (Lsyl ir_eqcom ,SND)))))
					(define TAIL
						`(Lsyl r34t_listSelf
							(mpbid (Lsyl r34t_listCongL (Lsyl ir_eqcom ,SND))
								(Lmpd ,(C2 Lwk) (sylc bkS_slistS ,(C2 PK) anr)))))
					(define S
						`(!! opsElim k
							(exp
								(Lmpd ,EX (!! opsElim x (exp (Lmpd (Lsyl bkS_snth0E anr) (!! opsElim r (exp (iand ,PAIR ,TAIL))))))))))
					`(exp (exp (!! ir_use w anll (Lmpd (Lsyl r34t_natCase (Lsyl anl ,LW)) (eord ,Z ,S))))))))
		(define (r34t-p4 isr) (list 'Lsyl '(ir_pairIsSet r34t_s4S) isr))
		(define (r34t-p3 isr) (list 'Lsyl '(ir_pairIsSet r34t_s3S) (r34t-p4 isr)))
		(define (r34t-p2 isr) (list 'Lsyl '(ir_pairIsSet r34t_s2S) (r34t-p3 isr)))
		# Index `i` (0 to 3) of the push onto `R`, from a proof of `ir_isSet R`
		(define (r34t-hd i isr)
			(let ((%m0 i))
				(cond ((mm1-equal? %m0 0) (list 'Lsyl '(r34t_nthHead r34t_s1S) (r34t-p2 isr)))
					((mm1-equal? %m0 1)
						(list 'sylc '(r34t_nthCons r34t_s1S) (r34t-p2 isr)
							(list 'Lsyl '(r34t_nthHead r34t_s2S) (r34t-p3 isr))))
					((mm1-equal? %m0 2)
						(list 'sylc '(r34t_nthCons r34t_s1S) (r34t-p2 isr)
							(list 'sylc '(r34t_nthCons r34t_s2S) (r34t-p3 isr)
								(list 'Lsyl '(r34t_nthHead r34t_s3S) (r34t-p4 isr)))))
					((mm1-equal? %m0 3)
						(list 'sylc '(r34t_nthCons r34t_s1S) (r34t-p2 isr)
							(list 'sylc '(r34t_nthCons r34t_s2S) (r34t-p3 isr)
								(list 'sylc '(r34t_nthCons r34t_s3S) (r34t-p4 isr) (list 'Lsyl '(r34t_nthHead r34t_s4S) isr)))))
					(else (error "match: no arm matches" %m0)))))
		(theorem F r34t_pushL ((C R class))
			#"ir_isSet R -> bk_list R (bk_len R) -> bk_list (r34_push C R) (bk_len (r34_push C R))"
			(begin (define L4 '(sylc (r34t_listCons r34t_s4S) anl anr))
				(define L3 `(sylc (r34t_listCons r34t_s3S) ,(r34t-p4 'anl) ,L4))
				(define L2 `(sylc (r34t_listCons r34t_s2S) ,(r34t-p3 'anl) ,L3))
				(define L1 `(sylc (r34t_listCons r34t_s1S) ,(r34t-p2 'anl) ,L2))
				`(exp (Lsyl r34t_listSelf ,L1))))
		(theorem F r34t_codeEq ((v s t set) (C S T class))
			#"ir_isSet C -> ir_isSet (ir_pair S T) -> ir_block v s t = ir_block C S T -> v = C"
			'(exp @ exp @ Lsyl anl @ Lmpd anr @ Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anl anl) @ La1i
				(ir_pairInjC ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
		(theorem F r34t_neZC () #"~ fe_aZf = fe_aCp"
			`(mt (Lsyl anr (ir_pairInjC ir_czIsSet ir_n1IsSet ir_czIsSet ir_n2IsSet)) ,(ir_numNe 1 2)))
		(theorem F r34t_neZR () #"~ fe_aZf = fe_aRet"
			`(mt (Lsyl anr (ir_pairInjC ir_czIsSet ir_n1IsSet ir_czIsSet ir_n3IsSet)) ,(ir_numNe 1 3)))
		(theorem F r34t_neCR () #"~ fe_aCp = fe_aRet"
			`(mt (Lsyl anr (ir_pairInjC ir_czIsSet ir_n2IsSet ir_czIsSet ir_n3IsSet)) ,(ir_numNe 2 3)))
		(def F r34t_inSub ((M W class) (dummy j x set)) wff #"A. j A. x (bk_nth W j x -> x ec. fe_sub M)")
		(theorem F r34t_subTail ((M W X R class))
			#"ir_isSet X -> ir_isSet R -> W = ir_pair X R -> r34t_inSub M W -> r34t_inSub M R"
			(begin (define (C x) `(Lsyl ,x (Lsyl anl anl)))
				(define NTHW
					`(mpbird (Lsyl bkS_LnthCongL ,(C 'anlr))
						(mpbird (Lsyl bkS_LnthCongJ anr)
							(Lmpd anlr (sylc r34t_nthCons ,(C 'an3l) ,(C 'anllr))))))
				`(exp
					(exp
						(exp
							(!! iald j2 (!! iald x2 (exp (!! ir_use m (La1i (r34t_msS ir_setIsSet)) (Lmpd ,NTHW (Lsyl (!! eal x2) (Lsyl (!! get j (bi1d (!! aleqd x2 (imeq1d (Lsyl bkS_LnthCongJ (Lsyl (bi2i mSetEq) Lid)))))) ,(C 'anr)))))))))))))
		# Seen or waiting codes through a step
		(theorem F r34t_swHead ((B X R class)) #"ir_isSet X -> ir_isSet R -> r34t_sw B (ir_pair X R) X"
			'(exp @ !! opsUseZero e @ Lsyl orr @ Lsyl (!! iex e) @ mpbird
				(Lsyl bkS_LnthCongJ (Lsyl mZeroBridge anr))
				(sylc r34t_nthHead (Lsyl anl anl) (Lsyl anr anl))))
		(theorem F r34t_swCons ((B X R D class))
			#"ir_isSet X -> ir_isSet R -> r34t_sw B R D -> r34t_sw B (ir_pair X R) D"
			(with-dummies (aux1)
				'(exp @ exp @ Lmpd anr @ eord (La1i orl) @ !! opsElim j @ exp @ !! ir_use m
					(La1i (r34t_msS ir_setIsSet)) @ Lsyl orr @ Lsyl (!! iex m) @ mpbird
					(Lsyl bkS_LnthCongJ anr)
					(Lmpd anlr (sylc r34t_nthCons (Lsyl anll (Lsyl anl anl)) (Lsyl anlr (Lsyl anl anl)))))))
		(theorem F r34t_swPush ((bound k set) (B C R D class))
			#"ir_isSet R -> E. k bk_nth R k D -> r34t_sw B (r34_push C R) D"
			(begin (define ISR 'anll) (define N4 `(Lmpd anlr (sylc r34t_nthCons (La1i r34t_s4S) ,ISR)))
				(define N3 `(Lmpd ,N4 (sylc r34t_nthCons (La1i r34t_s3S) ,(r34t-p4 ISR))))
				(define N2 `(Lmpd ,N3 (sylc r34t_nthCons (La1i r34t_s2S) ,(r34t-p3 ISR))))
				(define N1 `(Lmpd ,N2 (sylc r34t_nthCons (La1i r34t_s1S) ,(r34t-p2 ISR))))
				`(Lcom12
					(!! eex k
						(Lcom12
							(exp (!! ir_use j (La1i (r34t_msS (r34t_msS (r34t_msS (r34t_msS ir_setIsSet))))) (Lsyl orr (Lsyl (!! iex j) (mpbird (Lsyl bkS_LnthCongJ anr) ,N1))))))))))
		(theorem F r34t_swP ((B W D class)) #"r34t_sw B cz D -> r34t_sw B W D"
			(with-dummies (aux1) '(eori orl (!! eex j (absurd r34t_nthCz)))))
		(theorem F r34t_swD ((B X R D class))
			#"ir_isSet X -> ir_isSet R -> r34_seen B X -> r34t_sw B (ir_pair X R) D -> r34t_sw B R D"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ exp @ Lmpd anr @ eord (La1i orl) @ !! opsElim j @ exp @ Lmpd
					(Lmpd anr (sylc r34t_nthPair an4l an3lr)) @ eord
					(exp @ Lsyl orl @ mpbird (Lsyl r34t_seenCongC anrr) (Lsyl anllr anl))
					(syl6 orr (La1i (!! eximi k anrr))))))
		(theorem F r34t_swA ((M B X R D class))
			#"ir_isSet X -> ir_isSet R -> ir_isSet B -> r34t_sw B (ir_pair X R) D -> r34t_sw (ir_pair (r34_blk M X) B) (r34_push X R) D"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ exp @ Lmpd anr @ eord
					(exp @ Lsyl orl @ Lmpd anr
						(sylc r34_seenMono (Lsyl r34t_blkS (Lsyl an3l anl)) (Lsyl anlr anl)))
					(!! opsElim j @ exp @ Lmpd (Lmpd anr (sylc r34t_nthPair an4l an3lr)) @ eord
						(exp @ Lsyl orl @ mpbird (Lsyl r34t_seenCongC anrr)
							(sylc r34_seenNew (Lsyl an4l anl) (Lsyl anllr anl)))
						(exp @ sylc r34t_swPush (Lsyl an3lr anl) (Lsyl (!! eximi k anrr) anr))))))
		(theorem F r34t_swSucc ((B R class) (c d set))
			#"ir_isSet R -> fe_succ c d -> r34t_sw B (r34_push c R) d"
			(begin
				(define (E i idx)
					`(exp
						(!! ir_use j (La1i ,idx)
							(Lsyl orr (Lsyl (!! iex j) (mpbird (Lsyl bkS_LnthCongJ anr) (mpbird (Lsyl bkS_LnthCongX (Lsyl anr anl)) ,(r34t-hd i '(Lsyl anl (Lsyl anl anl))))))))))
				`(exp
					(Lmpd (Lsyl (bi1i r34_succIff) anr)
						(eord
							(eord (eord ,(E 0 'fev_mzS) ,(E 1 '(r34t_msS fev_mzS))) ,(E 2 '(r34t_msS (r34t_msS fev_mzS))))
							,(E 3 '(r34t_msS (r34t_msS (r34t_msS fev_mzS)))))))))
		(theorem F r34t_pushCases ((C R J D class) (bound k set))
			#"ir_isSet R -> bk_nth (r34_push C R) J D -> (((D = r34_s1 C \/ D = r34_s2 C) \/ D = r34_s3 C) \/ D = r34_s4 C) \/ E. k bk_nth R k D"
			(begin (define I0 'anl) (define I1 '(Lsyl anl anl)) (define I2 '(Lsyl anl (Lsyl anl anl)))
				(define I3 '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (define (Z o) `(exp (Lsyl ,o anrr)))
				(define S4 '(syl6 orr (La1i (!! eximi k anrr))))
				(define S3
					`(!! opsElim k3
						(exp
							(Lmpd (sylc (r34t_nthPair r34t_s4S) ,I3 (Lsyl anrr anr)) (eord ,(Z '(Lsyl orl orr)) ,S4)))))
				(define S2
					`(!! opsElim k2
						(exp
							(Lmpd (sylc (r34t_nthPair r34t_s3S) ,(r34t-p4 I2) (Lsyl anrr anr)) (eord ,(Z '(Lsyl orl (Lsyl orl orr))) ,S3)))))
				(define S1
					`(!! opsElim k1
						(exp
							(Lmpd (sylc (r34t_nthPair r34t_s2S) ,(r34t-p3 I1) (Lsyl anrr anr)) (eord ,(Z '(Lsyl orl (Lsyl orl (Lsyl orl orr)))) ,S2)))))
				`(exp
					(Lmpd (sylc (r34t_nthPair r34t_s1S) ,(r34t-p2 I0) anr)
						(eord ,(Z '(Lsyl orl (Lsyl orl (Lsyl orl orl)))) ,S1)))))
		(theorem F r34t_swPW ((B W W2 D class)) #"W = cz -> r34t_sw B W D -> r34t_sw B W2 D"
			'(exp @ Lsyl r34t_swP (mpbid (Lsyl r34t_swCongW anl) anr)))
		(theorem F r34t_nltSucc ((I N class)) #"pNat I -> pNat N -> paLT I N -> ~ paLT N (ms I)"
			'(exp @ exp @ inotda @ Lmpd (mpbid (sylc bkS_TltSucc anllr an3l) anr) @ eord
				(exp @ sylc absurd (Lsyl ordIrrefl (Lsyl an3l anl))
					(Lmpd anr (Lmpd (Lsyl anlr anl) (Lsyl ordTrans (Lsyl an3l anl)))))
				(exp @ sylc absurd (Lsyl ordIrrefl (Lsyl an3l anl))
					(mpbid (Lsyl ordLtCongR anr) (Lsyl anlr anl)))))
		(theorem F r34t_inSubP ((M I class))
			#"pNat I -> r34t_inSub M (ir_pair (fe_set (ws_body (fe_fn M I))) cz)"
			'(!! iald j @ !! iald x @ exp @ Lmpd
				(Lmpd anr (sylc r34t_nthPair (La1i fev_setS) (La1i ir_czIsSet))) @ eord
				(exp @ !! ir_use i (Lsyl ws_natSet (Lsyl anl anl)) @ Lsyl fev_subRoot @ Lsyl
					(fev_rootCall ir_setIsSet) @ mEqTrd (Lsyl anrr anl)
					(Lsyl fev_bodyEq (Lsyl ir_eqcom anr)))
				(La1i (!! eex k (Lsyl (absurd r34t_nthCz) anrr)))))
		(define (r34t-L n x) (if (= n 0) x (list 'Lsyl (r34t-L (- n 1) x) 'anl)))
		(define (r34t-S a x) (list 'Lsyl a x))
		# Parts of `r34t_okD` and `r34t_J` proofs
		(define (r34t-oB o) (r34t-S 'anll o))
		(define (r34t-oW o) (r34t-S 'anlr o))
		(define (r34t-oLB o) (r34t-S 'anll (r34t-S 'anr o)))
		(define (r34t-oLW o) (r34t-S 'anlr (r34t-S 'anr o)))
		(define (r34t-oPN o) (r34t-S 'anl (r34t-S 'anrr o)))
		(define (r34t-oPI o) (r34t-S 'anll (r34t-S 'anrr o)))
		(define (r34t-oIN o) (r34t-S 'anr (r34t-S 'anrr o)))
		(define (r34t-jH j) (r34t-S 'anll (r34t-S 'anl j)))
		(define (r34t-jC j) (r34t-S 'anlr (r34t-S 'anl j)))
		(define (r34t-jD j) (r34t-S 'anr (r34t-S 'anl j)))
		(define (r34t-jR j) (r34t-S 'anl (r34t-S 'anr j)))
		(define (r34t-jS j) (r34t-S 'anr (r34t-S 'anr j)))
		(define (r34t-r1 r) (r34t-S 'anll (r34t-S 'anl r)))
		(define (r34t-r2 r) (r34t-S 'anlr (r34t-S 'anl r)))
		(define (r34t-r3 r) (r34t-S 'anr (r34t-S 'anl r)))
		(define (r34t-rA r) (r34t-S 'anr r))
		(define (r34t-mkO b w lb lw pn in)
			(list 'iand (list 'iand b w) (list 'iand (list 'iand lb lw) (list 'iand pn in))))
		(define (r34t-mkJ h c d r s) (list 'iand (list 'iand (list 'iand h c) d) (list 'iand r s)))
		(define (r34t-mkR k1 k2 k3 a) (list 'iand (list 'iand (list 'iand k1 k2) k3) a))
		# Successor clause from the old one through `tr` (a function of the lift depth and the old `sw` proof)
		(define (r34t-succs J tr)
			(list '!! 'iald 'c
				(list '!! 'iald 'd
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'exp (list 'exp (tr 5 (list 'Lmpd 'anr (list 'Lmpd 'anlr (list 'Lmpd 'anllr (list 'Lmpd 'an3lr (list 'Lmpd 'an4lr (list 'Lsyl '(!! eal d) (list 'Lsyl '(!! eal c) (r34t-L 5 (r34t-jS J))))))))))))))))))
		(define (r34t-succs%m J tr)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (mm1-call tr 5 (list 'Lmpd 'anr (list 'Lmpd 'anlr (list 'Lmpd 'anllr (list 'Lmpd 'an3lr (list 'Lmpd 'an4lr (list 'Lsyl '(!! eal d) (list 'Lsyl '(!! eal c) (r34t-L 5 (r34t-jS J)))))))))) (lambda (%v2) (tac-return (list 'exp %v2)))) (lambda (%v3) (tac-return (list 'exp %v3)))) (lambda (%v4) (tac-return (list 'exp %v4))))
								(lambda (%v5) (tac-return (list 'exp %v5))))
							(lambda (%v6) (tac-return (list 'exp %v6))))
						(lambda (%v7) (tac-return (list '!! 'iald 'd %v7))))
					(lambda (%v8) (tac-return (list '!! 'iald 'c %v8))))))
		(theorem F r34t_caseP ((M B W I class))
			#"r34t_okD M B W I -> r34t_J M B W I -> W = cz -> paLT I (ws_len (ws_funcs M)) -> r34t_okD M B (ir_pair (fe_set (ws_body (fe_fn M I))) cz) (ms I) /\ r34t_J M B (ir_pair (fe_set (ws_body (fe_fn M I))) cz) (ms I)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
				(begin (define O 'an3l) (define J 'anllr) (define WCZ 'anlr) (define PI (r34t-oPI O))
					(define (tr n x) (list 'Lmpd x (list 'Lsyl 'r34t_swPW (r34t-L n WCZ))))
					(define OK
						(r34t-mkO (r34t-oB O) '(La1i (ir_pairIsSet fev_setS ir_czIsSet)) (r34t-oLB O)
							'(La1i (r34t_listSelf (r34t_listCons fev_setS ir_czIsSet r34t_listCz)))
							(list 'iand (list 'Lsyl 'pSuccNat PI)
								(list 'Lmpd 'anr (list 'sylc 'r34t_nltSucc PI '(La1i r34t_lenNat))))
							(list 'Lsyl 'r34t_inSubP PI))) (define R (r34t-jR J))
					(define RA
						(list '!! 'iald 'i
							(list 'exp
								(list 'Lmpd (list 'mpbid (list 'Lsyl 'wrCode_belowSucc (r34t-L 1 PI)) 'anr) (list 'eord (list 'exp (tr 2 (list 'Lmpd 'anr (list 'Lsyl '(!! eal i) (r34t-L 2 (r34t-rA R)))))) '(exp (mpbird (Lsyl r34t_swCongD (Lsyl fev_bodyEq anr)) (La1i (r34t_swHead fev_setS ir_czIsSet)))))))))
					(define JJ
						(r34t-mkJ (r34t-jH J) (r34t-jC J) (r34t-jD J)
							(r34t-mkR (tr 0 (r34t-r1 R)) (tr 0 (r34t-r2 R)) (tr 0 (r34t-r3 R)) RA)
							(r34t-succs J tr))) (list 'exp (list 'exp (list 'exp (list 'iand OK JJ)))))))
		(theorem F r34t_caseD ((M B W I class))
			#"r34t_okD M B W I -> r34t_J M B W I -> ~ W = cz -> r34_seen B (bk_fst W) -> r34t_okD M B (bk_snd W) I /\ r34t_J M B (bk_snd W) I"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38)
				(begin (define O 'an3l) (define J 'anllr) (define NE 'anlr) (define SEEN 'anr)
					(define DEC (list 'Lmpd NE (list 'sylc 'r34t_wDecomp (r34t-oW O) (r34t-oLW O))))
					(define WEQ (list 'Lsyl 'anl DEC))
					(define (tr n x)
						(list 'Lmpd (list 'mpbid (list 'Lsyl 'r34t_swCongW (r34t-L n WEQ)) x)
							(list 'Lmpd (r34t-L n SEEN) '(La1i (r34t_swD r34t_fstS r34t_sndS)))))
					(define OK
						(r34t-mkO (r34t-oB O) '(La1i r34t_sndS) (r34t-oLB O) (list 'Lsyl 'anr DEC)
							(r34t-oPN O)
							(list 'Lmpd (r34t-oIN O)
								(list 'Lmpd WEQ '(La1i (r34t_subTail r34t_fstS r34t_sndS))))))
					(define R (r34t-jR J))
					(define RA
						(list '!! 'iald 'i
							(list 'exp
								(tr 1 (list 'Lmpd 'anr (list 'Lsyl '(!! eal i) (r34t-L 1 (r34t-rA R))))))))
					(define JJ
						(r34t-mkJ (r34t-jH J) (r34t-jC J) (r34t-jD J)
							(r34t-mkR (tr 0 (r34t-r1 R)) (tr 0 (r34t-r2 R)) (tr 0 (r34t-r3 R)) RA)
							(r34t-succs J tr))) (list 'exp (list 'exp (list 'exp (list 'iand OK JJ)))))))
		# Emitting a block
		(theorem F r34t_inSubEx ((M R class) (bound x k set))
			#"r34t_inSub M R -> E. k bk_nth R k x -> x ec. fe_sub M"
			'(Lcom12 @ !! eex k @ Lcom12 @ Lsyl (!! eal x) (!! eal k)))
		(theorem F r34t_clsEx ((M B class) (bound x k set))
			#"r34t_clsAll M B -> E. k bk_nth B k x -> r34t_cls M x"
			'(Lcom12 @ !! eex k @ Lcom12 @ Lsyl (!! eal x) (!! eal k)))
		(theorem F r34t_inSubHd ((M R class) (y set))
			#"ir_isSet R -> r34t_inSub M (ir_pair y R) -> y ec. fe_sub M"
			'(exp @ !! opsUseZero e @ Lmpd
				(mpbird (Lsyl bkS_LnthCongJ (Lsyl mZeroBridge anr))
					(Lsyl (r34t_nthHead ir_setIsSet) (Lsyl anl anl))) @ Lsyl
				(!! get y0 (bi1d (imeqd (Lsyl bkS_LnthCongX (Lsyl (bi2i mSetEq) Lid)) ws_elCong))) @ Lsyl
				(!! eal e) (Lsyl anr anl)))
		(theorem F r34t_hasHCons ((X B class))
			#"ir_isSet X -> ir_isSet B -> r34t_hasH B -> r34t_hasH (ir_pair X B)"
			(begin (define (C x) `(Lsyl ,x (Lsyl anl (Lsyl anl anr))))
				(define (A h)
					`(Lmpd ,h
						(!! opsElim j
							(exp (!! ir_use m (La1i (r34t_msS ir_setIsSet)) (!! put j2 (exp (mpbird (Lsyl bkS_LnthCongJ (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr))) (Lmpd (Lsyl anlr anr) (sylc r34t_nthCons ,(C 'anll) ,(C 'anlr)))))))))))
				`(exp (exp (iand (iand ,(A '(Lsyl anll anr)) ,(A '(Lsyl anlr anr))) ,(A '(Lsyl anr anr)))))))
		(theorem F r34t_distCons ((M B class) (cc set))
			#"ir_isSet B -> ~ r34_seen B cc -> r34t_dist B -> r34t_dist (ir_pair (r34_blk M cc) B)"
			(begin (define ISBLK '(La1i (r34t_blkS ir_setIsSet))) (define ISB '(Lsyl anll (Lsyl anl anl)))
				(define NS '(Lsyl anlr (Lsyl anl anl))) (define D '(Lsyl anr (Lsyl anl anl)))
				(define P1 `(Lmpd anlr (sylc r34t_nthPair ,ISBLK ,ISB)))
				(define P2 `(Lmpd anr (sylc r34t_nthPair ,ISBLK ,ISB)))
				(define CEQ '(La1i (r34t_codeEq ir_setIsSet (ir_pairIsSet r34t_S0S r34t_tmplS))))
				(define ZZ '(exp (sylc ir_eqtr4 (Lsyl anrl anl) anrl)))
				(define ZS
					`(!! opsElim k2
						(exp
							(sylc absurd ,(r34t-L 2 NS) (mpbid (Lsyl r34t_seenCongC (Lmpd (Lsyl anrr anl) ,CEQ)) (Lsyl (!! iex k2) (Lsyl (!! iex s2) (Lsyl (!! iex t2) (Lsyl anrr anr)))))))))
				(define SZ
					`(exp
						(sylc absurd ,(r34t-L 2 NS)
							(mpbid (Lsyl r34t_seenCongC (Lmpd anrr ,CEQ)) (Lsyl (!! iex k1) (Lsyl (!! iex s) (Lsyl (!! iex t) (Lsyl anrr (Lsyl anr anl)))))))))
				(define OLD
					`(Lmpd (Lsyl anrr anr)
						(Lmpd (Lsyl anrr (Lsyl anr anl))
							(Lsyl (!! eal t2) (Lsyl (!! eal s2) (Lsyl (!! eal t) (Lsyl (!! eal s) (Lsyl (!! eal c2) (Lsyl (!! eal k2) (Lsyl (!! eal k1) ,(r34t-L 2 D)))))))))))
				(define SS
					`(!! opsElim k2
						(exp
							(mEqTrd (Lsyl anrl (Lsyl anr anl)) (mEqTrd (Lsyl Tsuceq ,OLD) (Lsyl ir_eqcom (Lsyl anrl anr)))))))
				`(exp
					(exp
						(!! iald i
							(!! iald k (!! iald c2 (!! iald s (!! iald t (!! iald s2 (!! iald t2 (exp (exp (Lmpd ,P1 (eord (exp (Lmpd (Lsyl ,P2 anl) (eord ,ZZ ,ZS))) (!! opsElim k1 (exp (Lmpd (Lsyl ,P2 anl) (eord ,SZ ,SS)))))))))))))))))))
		(theorem F r34t_succCong ((d set) (Xc Yc class)) #"Xc = Yc -> (fe_succ Xc d <-> fe_succ Yc d)"
			(mm1-proof (r34t-cong bkSc-tab 'fe_succ 0)))
		(theorem F r34t_caseA1 ((M B class) (cc set) (R I class))
			#"ir_isSet R -> bk_list R (bk_len R) -> r34t_okD M B (ir_pair cc R) I -> r34t_J M B (ir_pair cc R) I -> ~ r34_seen B cc -> r34t_okD M (ir_pair (r34_blk M cc) B) (r34_push cc R) I /\ r34t_J M (ir_pair (r34_blk M cc) B) (r34_push cc R) I"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30)
				(begin (define ISR 'an4l) (define LR 'an3lr) (define O 'anllr) (define J 'anlr)
					(define NS 'anr) (define ISB (r34t-oB O)) (define ISBLK '(La1i (r34t_blkS ir_setIsSet)))
					(define C0IN (list 'sylc 'r34t_inSubHd ISR (r34t-oIN O)))
					(define INR
						(list 'Lmpd (r34t-oIN O)
							(list 'Lmpd '(La1i mEqId) (list 'sylc 'r34t_subTail '(La1i ir_setIsSet) ISR))))
					(define (E o)
						(list 'exp
							(list '!! 'ir_use 'c1 '(La1i ir_setIsSet)
								(list 'Lmpd (list 'mpbird '(Lsyl r34t_succCong anr) (list 'Lsyl '(bi2i r34_succIff) (list 'Lsyl o '(Lsyl anr anl)))) (list 'Lsyl 'fev_subSucc (list 'mpbird '(Lsyl ws_elCong (Lsyl (bi1i mSetEq) anr)) (r34t-L 3 C0IN)))))))
					(define ET (list 'exp (list 'sylc 'r34t_inSubEx (r34t-L 2 INR) 'anr)))
					(define INP
						(list '!! 'iald 'j
							(list '!! 'iald 'x
								(list 'exp (list 'Lmpd (list 'Lmpd 'anr (list 'Lsyl 'r34t_pushCases (r34t-L 1 ISR))) (list 'eord (list 'eord (list 'eord (list 'eord (E '(Lsyl orl (Lsyl orl orl))) (E '(Lsyl orl (Lsyl orl orr)))) (E '(Lsyl orl orr))) (E 'orr)) ET))))))
					(define OK
						(r34t-mkO (list 'sylc 'ir_pairIsSet ISBLK ISB) (list 'Lsyl 'r34t_pushS ISR)
							(list 'Lsyl 'r34t_listSelf
								(list 'sylc '(r34t_listCons (r34t_blkS ir_setIsSet)) ISB (r34t-oLB O)))
							(list 'sylc 'r34t_pushL ISR LR) (r34t-oPN O) INP))
					(define HH (list 'Lmpd (r34t-jH J) (list 'sylc 'r34t_hasHCons ISBLK ISB)))
					(define CC
						(list '!! 'iald 'j
							(list '!! 'iald 'x
								(list 'exp (list 'Lmpd (list 'Lmpd 'anr (list 'sylc 'r34t_nthPair ISBLK (r34t-L 1 ISB))) (list 'eord (list 'exp (list 'Lsyl 'orr (list '!! 'put 'c3 (list 'exp (list 'iand (list 'mpbird '(Lsyl ws_elCong anl) (list 'Lsyl (r34t-L 2 C0IN) 'anr)) '(mEqTrd (Lsyl anrr anr) (Lsyl r34t_blkEq (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl))))))))) (list 'exp (list 'sylc 'r34t_clsEx (r34t-L 2 (r34t-jC J)) '(Lsyl (!! eximi k anrr) anr)))))))))
					(define DD (list 'Lmpd (r34t-jD J) (list 'sylc 'r34t_distCons ISB NS)))
					(define (TA n x)
						(list 'Lmpd x
							(list 'Lmpd (r34t-L n ISB)
								(list 'sylc 'r34t_swA '(La1i ir_setIsSet) (r34t-L n ISR)))))
					(define R (r34t-jR J))
					(define RA
						(list '!! 'iald 'i
							(list 'exp
								(TA 1 (list 'Lmpd 'anr (list 'Lsyl '(!! eal i) (r34t-L 1 (r34t-rA R))))))))
					(define PINJ
						'(La1i
							(ir_pairInjC ir_setIsSet (ir_pairIsSet r34t_S0S r34t_tmplS) ir_setIsSet
								(ir_pairIsSet r34t_S0S r34t_tmplS))))
					(define SZ
						(list 'exp
							(list 'Lmpd
								(list 'mpbid (list 'Lsyl 'r34t_succCong (list 'Lsyl 'anl (list 'Lmpd 'anrr PINJ))) '(Lsyl anr anl))
								(list 'Lsyl 'r34t_swSucc (r34t-L 6 ISR)))))
					(define SS
						(list 'exp
							(TA 6
								(list 'Lmpd '(Lsyl anr anl) (list 'Lmpd '(Lsyl anlr anl) (list 'Lmpd '(Lsyl anllr anl) (list 'Lmpd '(Lsyl an3lr anl) (list 'Lmpd '(Lsyl (!! eximi k anrr) anr) (list 'Lsyl '(!! eal d) (list 'Lsyl '(!! eal c2) (r34t-L 6 (r34t-jS J))))))))))))
					(define SU
						(list '!! 'iald 'c2
							(list '!! 'iald 'd
								(list '!! 'opsElim 'j1 (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd (list 'Lmpd 'an4lr (list 'sylc 'r34t_nthPair ISBLK (r34t-L 5 ISB))) (list 'eord SZ SS)))))))))))
					(define JJ
						(r34t-mkJ HH CC DD
							(r34t-mkR (TA 0 (r34t-r1 R)) (TA 0 (r34t-r2 R)) (TA 0 (r34t-r3 R)) RA) SU))
					(list 'exp (list 'exp (list 'exp (list 'exp (list 'iand OK JJ))))))))
		(theorem F r34t_caseA ((M B W I class))
			#"r34t_okD M B W I -> r34t_J M B W I -> ~ W = cz -> ~ r34_seen B (bk_fst W) -> r34t_okD M (ir_pair (r34_blk M (bk_fst W)) B) (r34_push (bk_fst W) (bk_snd W)) I /\ r34t_J M (ir_pair (r34_blk M (bk_fst W)) B) (r34_push (bk_fst W) (bk_snd W)) I"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(begin (define O 'an3l) (define J 'anllr) (define NE 'anlr) (define NS 'anr)
					(define DEC (list 'Lmpd NE (list 'sylc 'r34t_wDecomp (r34t-oW O) (r34t-oLW O))))
					(define WC
						(list 'mEqTrd (r34t-L 1 (list 'Lsyl 'anl DEC))
							'(sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId))))
					(define O1 (list 'mpbid (list 'Lsyl 'r34t_okDW WC) (r34t-L 1 O)))
					(define J1 (list 'mpbid (list 'Lsyl 'r34t_JW WC) (r34t-L 1 J)))
					(define NS1
						(list 'mpbid '(noteqd (Lsyl r34t_seenCongC (Lsyl ir_eqcom anr))) (r34t-L 1 NS)))
					(define RES
						(list 'Lmpd NS1
							(list 'Lmpd J1
								(list 'Lmpd O1 (list 'sylc 'r34t_caseA1 '(La1i r34t_sndS) (r34t-L 1 (list 'Lsyl 'anr DEC)))))))
					(define BEQ '(sylc ir_pairEq (Lsyl r34t_blkEq anr) (La1i mEqId)))
					(define PEQ '(Lsyl r34t_pushEq anr))
					(list 'exp
						(list 'exp
							(list 'exp
								(list '!! 'ir_use 'c '(La1i r34t_fstS) (list 'iand (list 'mpbid (list 'bitrd (list 'Lsyl 'r34t_okDB BEQ) (list 'Lsyl 'r34t_okDW PEQ)) (list 'Lsyl 'anl RES)) (list 'mpbid (list 'bitrd (list 'Lsyl 'r34t_JB BEQ) (list 'Lsyl 'r34t_JW PEQ)) (list 'Lsyl 'anr RES))))))))))
		# One step keeps the invariant
		(theorem F r34t_invNext ((M U class)) #"r34t_inv M U -> r34t_inv M (r34_next M U)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(begin (define O (r34t-L 2 '(Lsyl anl anr))) (define J (r34t-L 2 '(Lsyl anr anr)))
					(define C1 '(Lsyl anr anl)) (define C2 'anr) (define ISB (r34t-oB O))
					(define ISI (list 'Lsyl 'ws_natSet (r34t-oPI O)))
					(define (FIN neq res isb isw isi)
						(list 'mpbird (list 'Lsyl 'r34t_invCong neq)
							(list 'Lmpd (list 'Lsyl 'anr res)
								(list 'Lmpd (list 'Lsyl 'anl res) (list 'Lmpd isi (list 'Lmpd isw (list 'Lsyl 'r34t_invSt isb)))))))
					(define (RES th) (list 'Lmpd C2 (list 'Lmpd C1 (list 'sylc th O J))))
					(define P
						(FIN (list 'Lmpd C2 (list 'Lsyl 'r34_nextP C1)) (RES 'r34t_caseP) ISB
							'(La1i (ir_pairIsSet fev_setS ir_czIsSet)) (list 'Lsyl 'r34t_msS ISI)))
					(define S
						(list 'mpbird (list 'Lsyl 'r34t_invCong (list 'Lsyl 'r34_nextS (list 'iand C1 C2)))
							'(Lsyl anl anl)))
					(define D
						(FIN (list 'Lmpd C2 (list 'Lsyl 'r34_nextD C1)) (RES 'r34t_caseD) ISB
							'(La1i r34t_sndS) ISI))
					(define A
						(FIN (list 'Lmpd C2 (list 'Lsyl 'r34_nextA C1)) (RES 'r34t_caseA)
							(list 'sylc 'ir_pairIsSet '(La1i (r34t_blkS r34t_fstS)) ISB)
							'(La1i (r34t_pushS r34t_sndS)) ISI))
					(list 'casesd (list 'exp (list 'casesd (list 'exp P) (list 'exp S)))
						(list 'exp (list 'casesd (list 'exp D) (list 'exp A)))))))
		(theorem F r34t_invOk ((M U class)) #"r34t_inv M U -> r34_ok M U"
			(with-dummies (aux1 aux2 aux3 aux4) '(iand (iand anl (Lsyl anl (Lsyl anl anr))) (Lsyl anr (Lsyl anl anr)))))
		# The start state
		(theorem F r34t_hzS () #"ir_isSet r34t_hz"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_hcS () #"ir_isSet r34t_hc"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_hrS () #"ir_isSet r34t_hr"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_hb1S () #"ir_isSet (ir_pair r34t_hc (ir_pair r34t_hr cz))"
			'(ir_pairIsSet r34t_hcS (ir_pairIsSet r34t_hrS ir_czIsSet)))
		(theorem F r34t_wb1S () #"ir_isSet (ir_pair mz (ir_pair fe_cRet cz))"
			'(ir_pairIsSet fev_mzS (ir_pairIsSet fev_cRetS ir_czIsSet)))
		(theorem F r34t_b0X ((J X class))
			#"bk_nth (ir_pair r34t_hz (ir_pair r34t_hc (ir_pair r34t_hr cz))) J X -> ((J = mz /\ X = r34t_hz) \/ (J = ms mz /\ X = r34t_hc)) \/ (J = ms (ms mz) /\ X = r34t_hr)"
			'(Lmpd (Lmpd Lid (sylc r34t_nthPair (La1i r34t_hzS) (La1i r34t_hb1S))) @ eord
				(La1i @ Lsyl orl @ Lsyl orl Lid)
				(!! opsElim k1 @ exp @ Lmpd
					(Lmpd (Lsyl anrr anr)
						(sylc r34t_nthPair (La1i r34t_hcS) (La1i (ir_pairIsSet r34t_hrS ir_czIsSet)))) @
					eord
					(exp @ Lsyl orl @ Lsyl orr @ iand
						(mEqTrd (Lsyl anrl (Lsyl anr anl)) (Lsyl Tsuceq anrl)) anrr)
					(!! opsElim k2 @ exp @ Lmpd
						(Lmpd (Lsyl anrr anr) (sylc r34t_nthPair (La1i r34t_hrS) (La1i ir_czIsSet))) @
						eord
						(exp @ Lsyl orr @ iand
							(mEqTrd (Lsyl anrl (Lsyl anr (Lsyl anl anl))) (Lsyl Tsuceq (mEqTrd (Lsyl anrl (Lsyl anr anl)) (Lsyl Tsuceq anrl))))
							anrr) (La1i (!! eex k3 (Lsyl (absurd r34t_nthCz) anrr)))))))
		(theorem F r34t_aZfS () #"ir_isSet fe_aZf"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_aCpS () #"ir_isSet fe_aCp"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_aRetS () #"ir_isSet fe_aRet"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_sZfTS () #"ir_isSet (ir_pair fe_sZf fe_tZf)"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_sCpTS () #"ir_isSet (ir_pair fe_sCp fe_tCp)"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_sRetTS () #"ir_isSet (ir_pair fe_S0 fe_tHRet)"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		# Code value of a helper block, for a block given by set or class parts
		(theorem F r34t_hCode ((V P class))
			#"ir_isSet V -> ir_isSet P -> (((ir_pair V P = r34t_hz -> V = fe_aZf) /\ (ir_pair V P = r34t_hc -> V = fe_aCp)) /\ (ir_pair V P = r34t_hr -> V = fe_aRet))"
			'(exp @ iand
				(iand (syl6 anl (Lmpd (La1i r34t_sZfTS) (Lmpd (La1i r34t_aZfS) (sylc ir_pairInjC anl anr))))
					(syl6 anl (Lmpd (La1i r34t_sCpTS) (Lmpd (La1i r34t_aCpS) (sylc ir_pairInjC anl anr)))))
				(syl6 anl (Lmpd (La1i r34t_sRetTS) (Lmpd (La1i r34t_aRetS) (sylc ir_pairInjC anl anr))))))
		(theorem F r34t_ok0 ((M class))
			#"r34t_okD M (ir_pair r34t_hz (ir_pair r34t_hc (ir_pair r34t_hr cz))) (ir_pair fe_cInvoke (ir_pair mz (ir_pair fe_cRet cz))) mz"
			(with-dummies (aux1 aux2 aux3)
				(begin (define (Zr o) (list 'exp (list 'Lsyl 'fev_subRoot (list 'Lsyl o 'anrr))))
					(define S3 '(La1i (!! eex k3 (Lsyl (absurd r34t_nthCz) anrr))))
					(define S2
						(list '!! 'opsElim 'k2
							(list 'exp
								(list 'Lmpd '(Lmpd (Lsyl anrr anr) (sylc r34t_nthPair (La1i fev_cRetS) (La1i ir_czIsSet))) (list 'eord (Zr '(Lsyl orl orr)) S3)))))
					(define S1
						(list '!! 'opsElim 'k1
							(list 'exp
								(list 'Lmpd '(Lmpd (Lsyl anrr anr) (sylc r34t_nthPair (La1i fev_mzS) (La1i (ir_pairIsSet fev_cRetS ir_czIsSet)))) (list 'eord (Zr '(Lsyl orl (Lsyl orl orr))) S2)))))
					(define IN
						(list '!! 'iald 'j
							(list '!! 'iald 'x
								(list 'exp (list 'Lmpd '(Lmpd anr (sylc r34t_nthPair (La1i fev_cInvS) (La1i r34t_wb1S))) (list 'eord (Zr '(Lsyl orl (Lsyl orl orl))) S1))))))
					(list 'ax_mp 'tru
						(r34t-mkO '(La1i (ir_pairIsSet r34t_hzS r34t_hb1S))
							'(La1i (ir_pairIsSet fev_cInvS r34t_wb1S))
							'(La1i
								(r34t_listSelf (r34t_listCons r34t_hzS r34t_hb1S (r34t_listCons r34t_hcS (ir_pairIsSet r34t_hrS ir_czIsSet) (r34t_listCons r34t_hrS ir_czIsSet r34t_listCz)))))
							'(La1i
								(r34t_listSelf (r34t_listCons fev_cInvS r34t_wb1S (r34t_listCons fev_mzS (ir_pairIsSet fev_cRetS ir_czIsSet) (r34t_listCons fev_cRetS ir_czIsSet r34t_listCz)))))
							'(La1i (iani pZeroNat (ordZeroLeast r34t_lenNat))) IN)))))
		(theorem F r34t_J0 ((M class))
			#"r34t_J M (ir_pair r34t_hz (ir_pair r34t_hc (ir_pair r34t_hr cz))) (ir_pair fe_cInvoke (ir_pair mz (ir_pair fe_cRet cz))) mz"
			(with-dummies (aux1 aux2 aux3)
				(begin (define (BI x) (list 'r34t_nthCons 'r34t_hzS 'r34t_hb1S x))
					(define B2 '(ir_pairIsSet r34t_hrS ir_czIsSet))
					(define (EX idx eq nth)
						(list 'ax_mp idx
							(list '!! 'eex 'e
								(list '!! 'put 'j (list 'exp (list 'mpbird (list 'Lsyl 'bkS_LnthCongJ (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) eq)) (list 'La1i nth)))))))
					(define HH
						(list 'La1i
							(list 'iani
								(list 'iani (EX 'emptySet '(Lsyl mZeroBridge anr) '(r34t_nthHead r34t_hzS r34t_hb1S)) (EX '(r34t_msS fev_mzS) 'anr (BI '(r34t_nthHead r34t_hcS (ir_pairIsSet r34t_hrS ir_czIsSet)))))
								(EX '(r34t_msS (r34t_msS fev_mzS)) 'anr (BI (list 'r34t_nthCons 'r34t_hcS B2 '(r34t_nthHead r34t_hrS ir_czIsSet)))))))
					(define (CZ o) (list 'exp (list 'Lsyl o 'anrr)))
					(define CC
						(list '!! 'iald 'j
							(list '!! 'iald 'x
								(list 'exp (list 'Lmpd '(Lsyl r34t_b0X anr) (list 'eord (list 'eord (CZ '(Lsyl orl (Lsyl orl orl))) (CZ '(Lsyl orl (Lsyl orl orr)))) (CZ '(Lsyl orl orr))))))))
					(define HC '(La1i (r34t_hCode ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
					(define (SEL a)
						(let ((%m8 a))
							(cond ((mm1-equal? %m8 1) 'anll) ((mm1-equal? %m8 2) 'anlr)
								((mm1-equal? %m8 3) 'anr) (else (error "match: no arm matches" %m8)))))
					(define (NE a b)
						(let ((%m9 (list a b)))
							(cond
								((and (mm1-pair? %m9) (mm1-equal? (car %m9) 1) (mm1-pair? (cdr %m9)) (mm1-equal? (car (cdr %m9)) 2) (mm1-null? (cdr (cdr %m9)))) 'r34t_neZC)
								((and (mm1-pair? %m9) (mm1-equal? (car %m9) 2) (mm1-pair? (cdr %m9)) (mm1-equal? (car (cdr %m9)) 1) (mm1-null? (cdr (cdr %m9)))) '(mt ir_eqcom r34t_neZC))
								((and (mm1-pair? %m9) (mm1-equal? (car %m9) 1) (mm1-pair? (cdr %m9)) (mm1-equal? (car (cdr %m9)) 3) (mm1-null? (cdr (cdr %m9)))) 'r34t_neZR)
								((and (mm1-pair? %m9) (mm1-equal? (car %m9) 3) (mm1-pair? (cdr %m9)) (mm1-equal? (car (cdr %m9)) 1) (mm1-null? (cdr (cdr %m9)))) '(mt ir_eqcom r34t_neZR))
								((and (mm1-pair? %m9) (mm1-equal? (car %m9) 2) (mm1-pair? (cdr %m9)) (mm1-equal? (car (cdr %m9)) 3) (mm1-null? (cdr (cdr %m9)))) 'r34t_neCR)
								((and (mm1-pair? %m9) (mm1-equal? (car %m9) 3) (mm1-pair? (cdr %m9)) (mm1-equal? (car (cdr %m9)) 2) (mm1-null? (cdr (cdr %m9)))) '(mt ir_eqcom r34t_neCR))
								(else (error "match: no arm matches" %m9)))))
					(define (BB a b)
						(if (= a b) '(exp (sylc ir_eqtr4 (Lsyl anrl anl) anrl))
							(list 'exp
								(list 'sylc 'absurd (list 'La1i (NE a b)) (list 'sylc 'ir_eqtr3 (list 'Lmpd '(Lsyl anrr anl) (list 'Lsyl (SEL a) HC)) (list 'Lmpd 'anrr (list 'Lsyl (SEL b) HC)))))))
					(define (AA a)
						(list 'exp
							(list 'Lmpd '(Lsyl r34t_b0X (Lsyl anr anl))
								(list 'eord (list 'eord (BB a 1) (BB a 2)) (BB a 3)))))
					(define DD
						(list '!! 'iald 'i
							(list '!! 'iald 'k
								(list '!! 'iald 'c (list '!! 'iald 's (list '!! 'iald 't (list '!! 'iald 's2 (list '!! 'iald 't2 (list 'exp (list 'exp (list 'Lmpd '(Lsyl r34t_b0X anlr) (list 'eord (list 'eord (AA 1) (AA 2)) (AA 3)))))))))))))
					(define RR
						(r34t-mkR '(La1i (r34t_swHead fev_cInvS r34t_wb1S))
							'(La1i
								(r34t_swCons fev_cInvS r34t_wb1S (r34t_swHead fev_mzS (ir_pairIsSet fev_cRetS ir_czIsSet))))
							'(La1i
								(r34t_swCons fev_cInvS r34t_wb1S (r34t_swCons fev_mzS (ir_pairIsSet fev_cRetS ir_czIsSet) (r34t_swHead fev_cRetS ir_czIsSet))))
							'(!! iald i
								(exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr))) (Lsyl anr anr))))))
					(define HC2 '(La1i (r34t_hCode ir_setIsSet (ir_pairIsSet r34t_S0S r34t_tmplS))))
					(define (NA a)
						(let ((%m10 a))
							(cond ((mm1-equal? %m10 1) 'an3lr) ((mm1-equal? %m10 2) 'anllr)
								((mm1-equal? %m10 3) 'anlr) (else (error "match: no arm matches" %m10)))))
					(define (SZ a)
						(list 'exp
							(list 'sylc 'absurd (list 'Lsyl (NA a) 'anl)
								(list 'Lmpd 'anrr (list 'Lsyl (SEL a) HC2)))))
					(define SS
						(list '!! 'iald 'c
							(list '!! 'iald 'd
								(list '!! 'opsElim 'j (list 'exp (list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd '(Lsyl r34t_b0X an4lr) (list 'eord (list 'eord (SZ 1) (SZ 2)) (SZ 3))))))))))))
					(list 'ax_mp 'tru (r34t-mkJ HH CC DD RR SS)))))
		(theorem F r34t_inv0 ((M class)) #"r34t_inv M r34_z0"
			'(r34t_invSt (ir_pairIsSet r34t_hzS r34t_hb1S) (ir_pairIsSet fev_cInvS r34t_wb1S) fev_mzS r34t_ok0
				r34t_J0))
		# Every reached state satisfies the invariant
		(def F local r34t_IP ((M class) (z set) (dummy a b set)) class
			#"relationClass a b (z = r34_z0 -> r34t_inv M b)")
		(theorem F r34t_IPAt ((M class) (z m w set))
			#"iterEdge m w (r34t_IP M z) <-> (z = r34_z0 -> r34t_inv M w)"
			'(!! relationAt a b @ exp @ imeq2d (Lsyl r34t_invCong (Lsyl (bi2i mSetEq) anr))))
		(theorem F r34t_IPstable ((M class) (z set)) #"foldStable z (r34_R M) (r34t_IP M z)"
			'(iani (!! ax_gen e @ La1i @ mpbir r34t_IPAt @ mpbiri r34t_inv0 (Lsyl r34t_invCong Lid))
				(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl (bi2i r34t_IPAt)
					@ exp @ mpbird (Lsyl r34t_invCong (Lsyl (bi1i r34_RAt) (Lsyl anr anl)))
					(Lsyl r34t_invNext (Lmpd anr (Lsyl (bi1i r34t_IPAt) (Lsyl anll anl)))))))
		(theorem F r34t_runInv ((M class) (z n s set))
			#"z = r34_z0 -> foldVal z (r34_R M) n s -> r34t_inv M s"
			'(Lcom12 (Lsyl (bi1i r34t_IPAt) (foldInduction r34t_IPstable))))
		(theorem F pub r34_runOk ((M class) (z n s set))
			#"z = r34_z0 -> foldVal z (r34_R M) n s -> r34_ok M s"
			'(syl6 r34t_invOk r34t_runInv))))
