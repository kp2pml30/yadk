(define-library (model yair ghosts program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model yair bottom access) pS sel)
		(prefix (only (model yair ghosts code) F) model/yair/ghosts/code:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/program"))
		(import-unit F model/yair/ghosts/code:F)
		(def F yg_of ((C B class) (dummy x set)) class #"{x | pr B x e. C}")
		(def F yg_pre ((Q J G class) (dummy h set)) class #"{h | pr J (pr G h) e. Q}")
		(def F yg_codes ((P L C class) (n set) (dummy b s k w set)) wff
			#"A. b A. s A. k A. w (pr b (pr s k) e. P /\ pr b w e. L -> yg_code P L n s w (yg_of C b))")
		(def F yg_blocks ((P L C class) (dummy n b s k g set)) wff
			#"A. n A. b A. s A. k A. g ((finiteNat n /\ pr b (pr s k) e. P) /\ ((yg_env g /\ yb_types g = s) /\ yg_codes P L C n) -> yg_ok P L n (yg_pre (yg_of C b) n g) g k)")
		(theorem F yg_ofBit ((C B class) (x set)) #"x ec. yg_of C B <-> pr B x e. C" '(!! mBeta y (Lsyl yg_elC (Lsyl yg_prEq2 (bi2i mSetEq)))))
		(theorem F pub yg_ofAt ((C B X class)) #"yg_set X -> (X e. yg_of C B <-> pr B X e. C)"
			'(!! opsUse x Lid (ibid
				(exp (Lmpd (Lsyl (bi1i (!! df_clel x)) anr) (La1i (!! eex x (sylc yg_elL (Lsyl yg_prEq2 anl) (Lsyl (bi1i yg_ofBit) anr))))))
				(exp (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anlr (Lsyl (bi2i yg_ofBit) (sylc yg_elL (Lsyl yg_prEq2 (opsSym anlr)) anr)))))))))
		(theorem F pub yg_preAt ((Q J G class) (h set)) #"h ec. yg_pre Q J G <-> pr J (pr G h) e. Q"
			'(!! mBeta x (Lsyl yg_elC (Lsyl yg_prEq2 (Lsyl yg_prEq2 (bi2i mSetEq))))))
		(theorem F yg_blocksAt ((P L C class) (bound n b s k g set))
			#"yg_blocks P L C -> (finiteNat n /\ pr b (pr s k) e. P) /\ ((yg_env g /\ yb_types g = s) /\ yg_codes P L C n) -> yg_ok P L n (yg_pre (yg_of C b) n g) g k"
			'(Lsyl (!! eal g) (Lsyl (!! eal k) (Lsyl (!! eal s) (Lsyl (!! eal b) (!! eal n))))))
		# 2 blocks with 1 word are the same but for their contracts
		(theorem F yg_layoutOne ((P L class) (bound b c w d e set))
			#"yb_layout P L -> pr b w e. L -> pr c w e. L -> pr b d e. P -> pr c e e. P -> d = e"
			(named '(Lsyl (!! eal e) (Lsyl (!! eal d) (Lsyl (!! eal w) (Lsyl (!! eal c) (Lsyl (!! eal b) anr)))))))
		(theorem F yg_sameBody ((P L class) (bound b c w s k j set))
			#"(yb_layout P L /\ (pr b w e. L /\ pr c w e. L)) /\ (pr b (pr s k) e. P /\ pr c (pr s j) e. P) -> pr b (pr s j) e. P"
			`(!! opsUse d (La1i ,(pS 'yg_setS 'yg_setS)) (!! opsUse e (La1i ,(pS 'yg_setS 'yg_setS))
				(sylc yg_elL (Lsyl yg_prEq2 (mEqTrd (opsSym ,(at 2 1)) (mEqTrd
						(Lmpd (sylc yg_elL (Lsyl yg_prEq2 (opsSym ,(at 2 2))) ,(sel (up 2) 'anr 'anr))
							(Lmpd (sylc yg_elL (Lsyl yg_prEq2 (opsSym ,(at 2 1))) ,(sel (up 2) 'anr 'anl))
								(Lmpd ,(sel (up 2) 'anl 'anr 'anr) (Lmpd ,(sel (up 2) 'anl 'anr 'anl)
									(Lsyl (!! yg_layoutOne b c w d e) ,(sel (up 2) 'anl 'anl))))))
						,(at 2 2))))
					,(sel (up 2) 'anr 'anl)))))
		# Induction over the number of steps: a jump into a block takes 1
		(theorem F yg_codesEq ((P L C class) (a b set)) #"a =s b -> (yg_codes P L C a <-> yg_codes P L C b)"
			(named '(!! aleqd q (!! aleqd s (!! aleqd k (!! aleqd w (imeq2d (aneq2d (!! aleqd j (!! aleqd g (!! aleqd h (!! aleqd m (!! aleqd i
				(imeq1d (aneq1d (aneq1d sp_flipE))))))))))))))))
		(def F local yg_upto ((P L C class) (dummy n set)) class #"{n | yg_codes P L C n}")
		(theorem F yg_codesAt ((P L C class) (a set)) #"a ec. yg_upto P L C <-> yg_codes P L C a" '(!! mBeta n yg_codesEq))
		(theorem F yg_blockE ((P L S W K class) (bound b set)) #"yb_blockAt P L S W K -> E. b (pr b W e. L /\ pr b (pr S K) e. P)" 'Lid)
		(theorem F yg_blockI ((P L S W K class) (bound b set)) #"pr b W e. L /\ pr b (pr S K) e. P -> yb_blockAt P L S W K" '(!! iex b))
		(theorem F yg_blockKC ((P L S W K J class)) #"K = J -> (yb_blockAt P L S W K <-> yb_blockAt P L S W J)" (proof (by congr)))
		(theorem F yg_blockSome ((P L S W class) (k set) (bound b i set)) #"pr b W e. L /\ pr b (pr S k) e. P -> E. i yb_blockAt P L S W i"
			'(!! put i (syl5 (!! yg_blockI b) (bi2d (Lsyl yg_blockKC (bi2i mSetEq))))))
		(def F local yg_fine((P L C class) (n set)) wff #"((yb_layout P L /\ yg_blocks P L C) /\ finiteNat n) /\ yg_codes P L C n")
		(theorem F yg_fineRun ((P L C class) (bound n b s k w g h m i set))
			#"(yg_fine P L C n /\ (pr b (pr s k) e. P /\ pr b w e. L)) /\ ((yb_blockAt P L s w i /\ ((yg_env g /\ yb_types g = s) /\ pr n (pr g h) e. yg_of C b)) /\ (yg_mem m /\ yg_in m h)) -> yg_safe P L n m g i"
			(uses '(c) (list 'Lsyl '(!! yg_blockE c) (sel 'anr 'anl 'anl))
				(lets ((f (sel (up 1) 'anl 'anl)) (q (sel (up 1) 'anr 'anl 'anr)))
					`(sylc (!! yg_okAt m h)
						(sylc (!! yg_blocksAt n b s i g) ,(sel f 'anl 'anl 'anr) (iand
							(iand ,(sel f 'anl 'anr) (Lsyl (!! yg_sameBody b c w s k i) (iand
								(iand ,(sel f 'anl 'anl 'anl) (iand ,(sel (up 1) 'anl 'anr 'anr) (Lsyl anl anr)))
								(iand ,(sel (up 1) 'anl 'anr 'anl) (Lsyl anr anr)))))
							(iand ,(sel q 'anl) ,(sel f 'anr))))
						(iand ,(sel (up 1) 'anr 'anr) (Lsyl (bi2i yg_preAt) ,(sel q 'anr)))))))
		(def F local yg_low ((P L C class) (n set) (dummy m set)) wff #"finiteNat n /\ A. m (m es. n -> m ec. yg_upto P L C)")
		(theorem F yg_lowAt ((P L C class) (bound n j set)) #"(yb_layout P L /\ yg_blocks P L C) /\ yg_low P L C n -> j es. n -> yg_fine P L C j"
			(named '(exp (iand (iand anll (Lmpd anr (Lsyl (!! sp_finEl n j) (Lsyl anl anlr))))
				(Lsyl (bi1i yg_codesAt) (Lmpd anr (Lsyl (!! eal j) (Lsyl anr anlr))))))))
		(theorem F yg_codesStep ((P L C class) (bound n set)) #"(yb_layout P L /\ yg_blocks P L C) /\ yg_low P L C n -> yg_codes P L C n"
			(named '(!! iald b (!! iald s (!! iald k (!! iald w (exp (iand
				(Lsyl (!! yg_blockSome b i) (iand (Lsyl anr anr) (Lsyl anl anr)))
				(!! iald j (!! iald g (!! iald h (!! iald m (!! iald i (exp (exp (Lsyl (!! yg_fineRun j b s k w g h m i) (iand
					(iand (sylc (!! yg_lowAt n j) (Lsyl anl anll) (Lsyl (Lsyl anl anl) anlr)) (Lsyl anr anll))
					(iand (iand (Lsyl (Lsyl anr anl) anlr) (Lsyl anr anlr)) anr))))))))))))))))))
		(theorem F pub yg_codesAll ((P L C class) (n set)) #"yb_layout P L /\ yg_blocks P L C -> finiteNat n -> yg_codes P L C n"
			'(syl6 (bi1i yg_codesAt) (Lsyl (!! sp_below i m) (!! iald i (exp (Lsyl (bi2i yg_codesAt) (!! yg_codesStep i)))))))

		# The start: nothing is mapped, there are no names and no ghosts, and all of these are the empty set
		(theorem F yg_emptyEl ((z set) (C class) (q wff)) #"zEmpty z -> C e. z -> q"
			'(syl5 (!! yg_elE x) (Lcom12 (!! eex x (Lcom12 (syl5 anr (Lsyl absurd emptyNo)))))))
		(theorem F yg_emptyAt ((z i b set) (q wff)) #"zEmpty z -> bytes_at z i b -> q"
			'(Lcom12 (!! eex p (Lcom12 (syl5 anr (syl5 (bi1i mMember) (Lsyl absurd emptyNo)))))))
		(theorem F yg_emptyMem ((z set)) #"zEmpty z -> yg_mem z"
			(named '(iand (!! iald i (!! iald b yg_emptyAt)) (!! iald i (!! iald b (!! iald c yg_emptyAt))))))
		(theorem F yg_emptyIn ((M class) (z set)) #"zEmpty z -> yg_in M z"
			(named '(iand (!! iald u (!! iald i (!! iald b (iand (eord yg_emptyEl yg_emptyEl) yg_emptyEl))))
				(!! iald u (!! iald i (!! iald b (!! iald c (Lsyl inot (syl5 anl yg_emptyEl)))))))))
		(theorem F yg_emptyEnv ((z set)) #"zEmpty z -> yg_env z" (named '(iand (La1i yg_setS) (!! iald a (!! iald v (!! iald w yg_emptyEl))))))
		(theorem F yg_emptyTypes ((z set)) #"zEmpty z -> yb_types z = mz" '(mEqTrd (Lsyl yg_typesC mZeroBridge) (La1i yg_noTypes)))
		(theorem F yg_startE ((P class) (s set) (bound k set)) #"s ec. yb_start P -> E. k (pr mz (pr mz k) e. P /\ s = yb_state mz mz k)"
			'(bi1i (!! mBeta x (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F yg_safeOf ((P L M G K class) (n s set)) #"yg_safe P L n M G K -> s = yb_state M G K -> sp_safe (yg_go P L) (yg_bad P L) n s"
			'(!! get t (bi1d (imeqd (Lsyl Teqeq1 (bi2i mSetEq)) sp_safeEq))))
		(theorem F yg_ofC ((X C B D class)) #"B = D -> (X e. yg_of C B <-> X e. yg_of C D)" (proof (by congr)))
		(theorem F yg_entersN ((n m set) (R G Q class)) #"n =s m -> (yg_enters n R G Q <-> yg_enters m R G Q)" (named '(!! aleqd j (!! aleqd h (imeq1d (aneq1d sp_flipE))))))
		(theorem F yg_badAt ((P L class) (s set)) #"s ec. yg_bad P L <-> run_ub (yb_step P L) s"
			'(!! mBeta x (aneqd (noteqd (Lsyl Teqeq1 (bi2i mSetEq))) (noteqd (!! exeqd p (Lsyl yg_elC (Lsyl yg_prEq1 (bi2i mSetEq))))))))
		(def F local yg_opens ((C class) (dummy n set)) wff #"A. n (finiteNat n -> yg_enters n sp_emp mz (yg_of C mz))")
		(theorem F yg_opensAt ((C class) (n set)) #"yg_opens C -> finiteNat n -> yg_enters n sp_emp mz (yg_of C mz)" (named '(!! get i (bi1d (imeqd bFin yg_entersN)))))
		(theorem F yg_startSafe ((P L C class) (s set) (bound n set))
			#"(((yb_layout P L /\ yg_blocks P L C) /\ yg_opens C) /\ s ec. yb_start P) /\ finiteNat n -> sp_safe (yg_go P L) (yg_bad P L) n s"
			(lets
				((zero (λ (i) `(opsSym (Lsyl mZeroBridge ,(at 7 i))))) (rule (sel (up 7) 'anl 'anl 'anl)) (fin (snd (up 7)))
					(enter `(sylc (!! yg_entersAt n h)
						(Lmpd (sylc finiteStep ,fin anr) (Lsyl yg_opensAt ,(sel (up 7) 'anl 'anl 'anr)))
						(iand (Lsyl yg_predIn anr) (Lsyl sp_empI ,(at 7 5)))))
					(ok `(sylc (!! yg_blocksAt n b c k g) (Lsyl anr ,rule) (iand
						(iand ,fin (sylc yg_elL (sylc yg_prEq ,(zero 1) (Lsyl yg_prEq1 ,(zero 2))) ,(fst (at 7 6))))
						(iand (iand (Lsyl yg_emptyEnv ,(at 7 3)) (mEqTrd (Lsyl yg_emptyTypes ,(at 7 3)) ,(zero 2)))
							(sylc yg_codesAll ,rule ,fin))))))
				`(!! opsUseZero b (!! opsUseZero c (!! opsUseZero g (!! opsUseZero m (!! opsUseZero h ,(uses '(k) `(Lsyl (!! yg_startE k) ,(snd (fst (up 5))))
					`(!! opsUseSucc q (Lmpd (mEqTrd ,(snd (at 7 6)) (sylc yg_prEq ,(zero 4) (Lsyl yg_prEq1 ,(zero 3))))
						(Lsyl yg_safeOf (sylc (!! yg_okAt m h) ,ok (iand (iand (Lsyl yg_emptyMem ,(at 7 4)) (Lsyl yg_emptyIn ,(at 7 5)))
							(Lsyl (bi2i yg_preAt) (sylc yg_elL (Lsyl yg_prEq2 (Lsyl yg_prEq1 ,(zero 3))) (mpbid (Lsyl yg_ofC ,(zero 1)) ,enter))))))))))))))))
		(theorem F yg_startRun ((P L C class) (s k t set))
			#"((yb_layout P L /\ yg_blocks P L C) /\ yg_opens C) /\ s ec. yb_start P -> foldVal s (yg_go P L) k t -> ~ t ec. yg_bad P L"
			'(Lsyl (!! sp_sound n) (!! iald n (exp (!! yg_startSafe n)))))
		(theorem F pub yg_program ((P L C class) (s k t set) (bound n set))
			#"yb_layout P L /\ yg_blocks P L C -> A. n (finiteNat n -> yg_enters n sp_emp mz (yg_of C mz)) -> s ec. yb_start P -> foldVal s (yg_go P L) k t -> ~ run_ub (yb_step P L) t"
			'(exp (exp (syl6 (ax_mp (bi2i yg_badAt) con3) yg_startRun))))
))
