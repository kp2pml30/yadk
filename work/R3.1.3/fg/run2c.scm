# Transpiled once from R3.1.3/fg/run2c.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fg run2c)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fg run2b) F) R3.1.3/stage/R3.1.2/fg/run2b:)
		(rename (only (R3.1.2 fg rules) pair-cc) (pair-cc ws-cc))
		(only (R3.1.1 stage R2.2-zf.1b run step) ws-nat ws-ne)
		(only (R3.1.3 stage R2.3.2b yair sumDen) nth))
	(export F fgr-conds fgr-ne fgr-neg1 fgr-neg fgr-pos fgr-skip fgr-chain fgr-op fgr-rest fgr-imm fgr-two fgr-sBr)
	(begin
		(define F (unit "R3.1.3/fg/run2c"))
		(import-unit F R3.1.3/stage/R3.1.2/fg/run2b:F)
		# Templates by the first instruction
		# Congruences of the templates, one argument at a time; `ir_pair` by its lemma, not by unfolding
		(theorem F fgr_tConst1 ((A C B class)) #"A = C -> fe_tConst A B = fe_tConst C B"
			(mm1-proof (tac-bind (ws-cc '(fe_tConst A B) 'A) (lambda (%v1) (fresh %v1)))))
		(theorem F fgr_tConst2 ((B D A class)) #"B = D -> fe_tConst A B = fe_tConst A D"
			(mm1-proof (tac-bind (ws-cc '(fe_tConst A B) 'B) (lambda (%v2) (fresh %v2)))))
		(theorem F fgr_tAdd1 ((A C class)) #"A = C -> fe_tAdd A = fe_tAdd C"
			(mm1-proof (tac-bind (ws-cc '(fe_tAdd A) 'A) (lambda (%v3) (fresh %v3)))))
		(theorem F fgr_tSub1 ((A C class)) #"A = C -> fe_tSub A = fe_tSub C"
			(mm1-proof (tac-bind (ws-cc '(fe_tSub A) 'A) (lambda (%v4) (fresh %v4)))))
		(theorem F fgr_tEq2 ((B D A class)) #"B = D -> fe_tEq A B = fe_tEq A D"
			(mm1-proof (tac-bind (ws-cc '(fe_tEq A B) 'B) (lambda (%v5) (fresh %v5)))))
		(theorem F fgr_tEqz2 ((B D A class)) #"B = D -> fe_tEqz A B = fe_tEqz A D"
			(mm1-proof (tac-bind (ws-cc '(fe_tEqz A B) 'B) (lambda (%v6) (fresh %v6)))))
		(theorem F fgr_tGet1 ((A C B class)) #"A = C -> fe_tGet A B = fe_tGet C B"
			(mm1-proof (tac-bind (ws-cc '(fe_tGet A B) 'A) (lambda (%v7) (fresh %v7)))))
		(theorem F fgr_tGet2 ((B D A class)) #"B = D -> fe_tGet A B = fe_tGet A D"
			(mm1-proof (tac-bind (ws-cc '(fe_tGet A B) 'B) (lambda (%v8) (fresh %v8)))))
		(theorem F fgr_tSet1 ((A C B class)) #"A = C -> fe_tSet A B = fe_tSet C B"
			(mm1-proof (tac-bind (ws-cc '(fe_tSet A B) 'A) (lambda (%v9) (fresh %v9)))))
		(theorem F fgr_tSet2 ((B D A class)) #"B = D -> fe_tSet A B = fe_tSet A D"
			(mm1-proof (tac-bind (ws-cc '(fe_tSet A B) 'B) (lambda (%v10) (fresh %v10)))))
		(theorem F fgr_tBlock1 ((K L N B R class)) #"K = L -> fe_tBlock K N B R = fe_tBlock L N B R"
			(mm1-proof (tac-bind (ws-cc '(fe_tBlock K N B R) 'K) (lambda (%v11) (fresh %v11)))))
		(theorem F fgr_tBlock2 ((N L K B R class)) #"N = L -> fe_tBlock K N B R = fe_tBlock K L B R"
			(mm1-proof (tac-bind (ws-cc '(fe_tBlock K N B R) 'N) (lambda (%v12) (fresh %v12)))))
		(theorem F fgr_tBlock3 ((B L K N R class)) #"B = L -> fe_tBlock K N B R = fe_tBlock K N L R"
			(mm1-proof (tac-bind (ws-cc '(fe_tBlock K N B R) 'B) (lambda (%v13) (fresh %v13)))))
		(theorem F fgr_tBlock4 ((R L K N B class)) #"R = L -> fe_tBlock K N B R = fe_tBlock K N B L"
			(mm1-proof (tac-bind (ws-cc '(fe_tBlock K N B R) 'R) (lambda (%v14) (fresh %v14)))))
		(theorem F fgr_tBrUp1 ((A C class)) #"A = C -> fe_tBrUp A = fe_tBrUp C"
			(mm1-proof (tac-bind (ws-cc '(fe_tBrUp A) 'A) (lambda (%v15) (fresh %v15)))))
		(theorem F fgr_tBrIf1 ((A C B class)) #"A = C -> fe_tBrIf A B = fe_tBrIf C B"
			(mm1-proof (tac-bind (ws-cc '(fe_tBrIf A B) 'A) (lambda (%v16) (fresh %v16)))))
		(theorem F fgr_tBrIf2 ((B D A class)) #"B = D -> fe_tBrIf A B = fe_tBrIf A D"
			(mm1-proof (tac-bind (ws-cc '(fe_tBrIf A B) 'B) (lambda (%v17) (fresh %v17)))))
		(theorem F fgr_callOf2 ((A C M R class)) #"A = C -> fe_tCallOf M A R = fe_tCallOf M C R"
			(mm1-proof (tac-bind (ws-cc '(fe_tCallOf M A R) 'A) (lambda (%v18) (fresh %v18)))))
		(theorem F fgr_callOf3 ((R D M A class)) #"R = D -> fe_tCallOf M A R = fe_tCallOf M A D"
			(mm1-proof (tac-bind (ws-cc '(fe_tCallOf M A R) 'R) (lambda (%v19) (fresh %v19)))))
		(theorem F fgr_callFn ((G F R class))
			#"G = F -> fe_tCall (fe_set (ws_len (ws_params G))) (fe_set (ws_len (ws_locals G))) (fe_set (ws_len (ws_results G))) (fe_set (ws_cost G)) (fe_set (ws_body G)) R = fe_tCall (fe_set (ws_len (ws_params F))) (fe_set (ws_len (ws_locals F))) (fe_set (ws_len (ws_results F))) (fe_set (ws_cost F)) (fe_set (ws_body F)) R"
			(mm1-proof
				(tac-bind
					(ws-cc
						'(fe_tCall (fe_set (ws_len (ws_params G))) (fe_set (ws_len (ws_locals G)))
							(fe_set (ws_len (ws_results G))) (fe_set (ws_cost G)) (fe_set (ws_body G)) R) 'G)
					(lambda (%v20) (fresh %v20)))))
		(theorem F fgr_setL32Eq ((A B class)) #"A = B -> fe_set (fe_l32 A) = fe_set (fe_l32 B)"
			(mm1-proof (tac-bind (ws-cc '(fe_set (fe_l32 A)) 'A) (lambda (%v21) (fresh %v21)))))
		(theorem F fgr_setLenEq ((A B class))
			#"A = B -> fe_set (ws_len (ws_fst A)) = fe_set (ws_len (ws_fst B))"
			(mm1-proof (tac-bind (ws-cc '(fe_set (ws_len (ws_fst A))) 'A) (lambda (%v22) (fresh %v22)))))
		# Tags of the `ws_if` chain of `fe_tmpl`, after `C = mz`
		(define fgr-conds
			'((0) (1) (2 3) (4 5) (6) (7) (8) (9) (10) (11) (12) (13) (14) (15) (16) (17) (18) (19) (20)))
		(define (fgr-ne k t) (if (> k t) (ws-ne k t) (list 'mt 'Teqcom (ws-ne t k))))
		(define (fgr-neg1 k t opk) (list 'mtbird (list 'Lsyl 'Teqeq1 opk) (list 'La1i (fgr-ne k t))))
		(define (fgr-neg k ts opk)
			(if (mm1-null? (cdr ts)) (fgr-neg1 k (car ts) opk)
				(list 'Lsyl '(bi2i notor) (list 'iand (fgr-neg1 k (car ts) opk) (fgr-neg1 k (nth 1 ts) opk)))))
		(define (fgr-pos k ts opk)
			(if (mm1-null? (cdr ts)) opk (if (= k (car ts)) (list 'Lsyl 'orl opk) (list 'Lsyl 'orr opk))))
		(define (fgr-skip k p j cs opk)
			(if (= j p) (list 'Lsyl 'ws_ifT (fgr-pos k (car cs) opk))
				(list 'mEqTrd (list 'Lsyl 'ws_ifF (fgr-neg k (car cs) opk))
					(fgr-skip k p (+ j 1) (cdr cs) opk))))
		# `G -> fe_tmpl M C = ` branch `p` (from 1) of a code `C = ws_cons ..` given `opk: G -> fe_op C = t_k`
		(define (fgr-chain k p opk) (list 'mEqTrd '(La1i (ws_ifF ws_prNe)) (fgr-skip k p 1 fgr-conds opk)))
		(define fgr-op '(La1i fgr_opC))
		(define (fgr-rest s) (list 'mEqTrd '(La1i (fgr_setEq fgr_restC)) (list 'Lsyl 'fgr_setT s)))
		(define (fgr-imm s) (list 'mEqTrd '(La1i (fgr_setEq fgr_immC)) (list 'Lsyl 'fgr_setT s)))
		# A disjunctive tag hypothesis `h`: one chain per case
		(define (fgr-two h k1 k2 p conv)
			(list 'Lmpd h
				(list 'eord (list 'exp (list 'mEqTrd (fgr-chain k1 p '(mEqTrd (La1i fgr_opC) anr)) conv))
					(list 'exp (list 'mEqTrd (fgr-chain k2 p '(mEqTrd (La1i fgr_opC) anr)) conv)))))
		(define fgr-sBr (list 'La1i (list 'ws_natSet (ws-nat 14))))
		(theorem F fg_tmplEnd ((M class)) #"fe_tmpl M mz = fe_tEnd"
			'(ws_ifT mEqId))
		(theorem F fg_tmplC32 ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tC32 I) R) = fe_tConst (fe_set (fe_l32 I)) R"
			(list 'exp
				(list 'mEqTrd (fgr-chain 0 1 fgr-op)
					(list 'mEqTrd '(La1i (fgr_tConst1 (fgr_setL32Eq fgr_immC)))
						(list 'Lsyl 'fgr_tConst2 (fgr-rest 'anr))))))
		(theorem F fg_tmplC64 ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tC64 I) R) = fe_tConst I R"
			(list 'exp
				(list 'mEqTrd (fgr-chain 1 2 fgr-op)
					(list 'mEqTrd (list 'Lsyl 'fgr_tConst1 (fgr-imm 'anl))
						(list 'Lsyl 'fgr_tConst2 (fgr-rest 'anr))))))
		(theorem F fg_tmplAdd ((M O I R class))
			#"O = ws_tA32 \/ O = ws_tA64 -> ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst O I) R) = fe_tAdd R"
			(list 'exp (list 'exp (fgr-two 'anll 2 3 3 (list 'Lsyl 'fgr_tAdd1 (fgr-rest '(Lsyl anr anl)))))))
		(theorem F fg_tmplSub ((M O I R class))
			#"O = ws_tS32 \/ O = ws_tS64 -> ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst O I) R) = fe_tSub R"
			(list 'exp (list 'exp (fgr-two 'anll 4 5 4 (list 'Lsyl 'fgr_tSub1 (fgr-rest '(Lsyl anr anl)))))))
		(theorem F fg_tmplEq ((M O I R class))
			#"O = ws_tE32 \/ O = ws_tE64 -> ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst O I) R) = fe_tEq u100000000 R"
			(list 'exp
				(list 'exp
					(list 'Lmpd 'anll
						(list 'eord
							(list 'exp
								(list 'mEqTrd (fgr-chain 6 5 '(mEqTrd (La1i fgr_opC) anr)) (list 'Lsyl 'fgr_tEq2 (fgr-rest '(Lsyl anr anl)))))
							(list 'exp
								(list 'mEqTrd (fgr-chain 7 6 '(mEqTrd (La1i fgr_opC) anr)) (list 'Lsyl 'fgr_tEq2 (fgr-rest '(Lsyl anr anl))))))))))
		(theorem F fg_tmplEqz ((M O I R class))
			#"O = ws_tZ32 \/ O = ws_tZ64 -> ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst O I) R) = fe_tEqz u100000000 R"
			(list 'exp
				(list 'exp
					(list 'Lmpd 'anll
						(list 'eord
							(list 'exp
								(list 'mEqTrd (fgr-chain 8 7 '(mEqTrd (La1i fgr_opC) anr)) (list 'Lsyl 'fgr_tEqz2 (fgr-rest '(Lsyl anr anl)))))
							(list 'exp
								(list 'mEqTrd (fgr-chain 9 8 '(mEqTrd (La1i fgr_opC) anr)) (list 'Lsyl 'fgr_tEqz2 (fgr-rest '(Lsyl anr anl))))))))))
		(theorem F fg_tmplGet ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tGet I) R) = fe_tGet I R"
			(list 'exp
				(list 'mEqTrd (fgr-chain 10 9 fgr-op)
					(list 'mEqTrd (list 'Lsyl 'fgr_tGet1 (fgr-imm 'anl))
						(list 'Lsyl 'fgr_tGet2 (fgr-rest 'anr))))))
		(theorem F fg_tmplSet ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tSet I) R) = fe_tSet I R"
			(list 'exp
				(list 'mEqTrd (fgr-chain 11 10 fgr-op)
					(list 'mEqTrd (list 'Lsyl 'fgr_tSet1 (fgr-imm 'anl))
						(list 'Lsyl 'fgr_tSet2 (fgr-rest 'anr))))))
		(theorem F fg_tmplBlock ((M O Kd I R class))
			#"O = ws_tBlock /\ Kd = cz \/ O = ws_tLoop /\ Kd = c1 -> ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst O I) R) = fe_tBlock Kd (fe_set (ws_len (ws_fst I))) (ws_snd I) R"
			(begin
				(define conv
					(list 'mEqTrd '(Lsyl fgr_tBlock1 (opsSym (Lsyl anr anr)))
						(list 'mEqTrd '(La1i (fgr_tBlock2 (fgr_setLenEq fgr_immC)))
							(list 'mEqTrd
								(list 'Lsyl 'fgr_tBlock3 '(mEqTrd (La1i (fgr_setEq (ws_sndEq fgr_immC))) (Lsyl fgr_setT (Lsyl fgr_sndSet (Lsyl anlr anl)))))
								(list 'Lsyl 'fgr_tBlock4 (fgr-rest '(Lsyl anr anl)))))))
				(list 'exp
					(list 'exp
						(list 'Lmpd 'anll
							(list 'eord
								(list 'exp (list 'mEqTrd (fgr-chain 12 11 '(mEqTrd (La1i fgr_opC) (Lsyl anl anr))) conv))
								(list 'exp (list 'mEqTrd (fgr-chain 13 12 '(mEqTrd (La1i fgr_opC) (Lsyl anl anr))) conv))))))))
		(theorem F fg_tmplBr0 ((M R class))
			#"ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tBr mz) R) = fe_tBr0"
			(list 'mEqTrd (fgr-chain 14 13 fgr-op) '(La1i (ws_ifT fgr_immC))))
		(theorem F fg_tmplBrUp ((M I R class))
			#"~ I = mz -> ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tBr I) R) = fe_tBrUp (fe_brCode (ws_pred I) mz)"
			(begin
				(define s
					(list 'sylc 'ws_prSet (list 'sylc 'ws_prSet fgr-sBr '(Lsyl fgr_predSet (Lsyl anr anl)))
						'(La1i (ws_natSet pZeroNat))))
				(list 'exp
					(list 'exp
						(list 'mEqTrd (fgr-chain 14 13 fgr-op)
							(list 'mEqTrd '(Lsyl ws_ifF (mtbird (La1i (Teqeq1 fgr_immC)) (Lsyl anl anl)))
								(list 'Lsyl 'fgr_tBrUp1 (list 'mEqTrd '(La1i (fgr_setEq (fgr_brEq (ws_predEq fgr_immC) mEqId))) (list 'Lsyl 'fgr_setT s)))))))))
		(theorem F fg_tmplBrIf ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tBrIf I) R) = fe_tBrIf R (fe_brCode I R)"
			(begin (define s (list 'sylc 'ws_prSet (list 'sylc 'ws_prSet fgr-sBr 'anl) 'anr))
				(list 'exp
					(list 'mEqTrd (fgr-chain 15 14 fgr-op)
						(list 'mEqTrd (list 'Lsyl 'fgr_tBrIf1 (fgr-rest 'anr))
							(list 'Lsyl 'fgr_tBrIf2
								(list 'mEqTrd '(La1i (fgr_setEq (fgr_brEq fgr_immC fgr_restC))) (list 'Lsyl 'fgr_setT s))))))))
		(theorem F fg_tmplCall ((M I R F class))
			#"ws_isSet I -> ws_isSet R -> fe_fn M I = F -> ~ F = mz -> fe_tmpl M (ws_cons (ws_inst ws_tCall I) R) = fe_tCall (fe_set (ws_len (ws_params F))) (fe_set (ws_len (ws_locals F))) (fe_set (ws_len (ws_results F))) (fe_set (ws_cost F)) (fe_set (ws_body F)) R"
			(list 'exp
				(list 'exp
					(list 'exp
						(list 'mEqTrd (fgr-chain 16 15 fgr-op)
							(list 'mEqTrd (list 'Lsyl 'fgr_callOf2 (fgr-imm 'an3l))
								(list 'mEqTrd (list 'Lsyl 'fgr_callOf3 (fgr-rest '(Lsyl anr anll))) '(mEqTrd (Lsyl ws_ifF (mtbird (Lsyl Teqeq1 anlr) anr)) (Lsyl fgr_callFn anlr)))))))))
		(theorem F fg_tmplRet ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tRet I) R) = fe_tRet"
			(list 'exp (fgr-chain 17 16 fgr-op)))
		(theorem F fg_tmplSize ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tSize I) R) = fe_tConst (fe_set (fe_l32 (ws_pages M))) R"
			(list 'exp (list 'mEqTrd (fgr-chain 20 19 fgr-op) (list 'Lsyl 'fgr_tConst2 (fgr-rest 'anr)))))
		(theorem F fgr_tLoad1 ((A C Z R class)) #"A = C -> fe_tLoad A Z R = fe_tLoad C Z R"
			(mm1-proof (tac-bind (ws-cc '(fe_tLoad A Z R) 'A) (lambda (%v23) (fresh %v23)))))
		(theorem F fgr_tLoad3 ((R D A Z class)) #"R = D -> fe_tLoad A Z R = fe_tLoad A Z D"
			(mm1-proof (tac-bind (ws-cc '(fe_tLoad A Z R) 'R) (lambda (%v24) (fresh %v24)))))
		(theorem F fgr_tStore1 ((A C Z R class)) #"A = C -> fe_tStore A Z R = fe_tStore C Z R"
			(mm1-proof (tac-bind (ws-cc '(fe_tStore A Z R) 'A) (lambda (%v25) (fresh %v25)))))
		(theorem F fgr_tStore3 ((R D A Z class)) #"R = D -> fe_tStore A Z R = fe_tStore A Z D"
			(mm1-proof (tac-bind (ws-cc '(fe_tStore A Z R) 'R) (lambda (%v26) (fresh %v26)))))
		(theorem F fgr_litEq ((A B class)) #"A = B -> fe_lit (ws_snd A) = fe_lit (ws_snd B)"
			(mm1-proof (tac-bind (ws-cc '(fe_lit (ws_snd A)) 'A) (lambda (%v27) (fresh %v27)))))
		(theorem F fg_tmplLoad ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tLoad I) R) = fe_tLoad (fe_lit (ws_snd I)) (fe_hz M) R"
			(list 'exp
				(list 'mEqTrd (fgr-chain 18 17 fgr-op)
					(list 'mEqTrd '(La1i (fgr_tLoad1 (fgr_litEq fgr_immC)))
						(list 'Lsyl 'fgr_tLoad3 (fgr-rest 'anr))))))
		(theorem F fg_tmplStore ((M I R class))
			#"ws_isSet I -> ws_isSet R -> fe_tmpl M (ws_cons (ws_inst ws_tStore I) R) = fe_tStore (fe_lit (ws_snd I)) (fe_hz M) R"
			(list 'exp
				(list 'mEqTrd (fgr-chain 19 18 fgr-op)
					(list 'mEqTrd '(La1i (fgr_tStore1 (fgr_litEq fgr_immC)))
						(list 'Lsyl 'fgr_tStore3 (fgr-rest 'anr))))))))
