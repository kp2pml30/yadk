(define-library (model yair link match)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(prefix (only (model yair link transfer) F) model/yair/link/transfer:))
	(export F out-set)
	(begin
		(define F (unit "model/yair/link/match"))
		(import-unit F model/yair/link/transfer:F)
		(def F yl_fits ((P1 P2 N1 N class) (dummy b s c k set)) wff
			#"(A. b (~ (yl_has P1 b /\ (yl_has P2 b \/ yl_has N b)) /\ ~ (yl_has P2 b /\ yl_has N b)) /\ yl_fun P2) /\ (A. b A. s A. c (pr b (pr s c) e. N1 -> E. k pr b (pr s k) e. P2) /\ E. k pr mz (pr mz k) e. P1)")
		(def F yl_up ((P1 N1 N class)) class #"yl_open P1 (yl_or N1 N)")
		(def F yl_lo ((P1 P2 N class)) class #"yl_open (yl_or P1 P2) N")
		(def F yl_twinOf ((P2 N1 N P S Q class) (dummy b c k set)) wff
			#"P = Q /\ (E. k (k = Q /\ yl_body k) \/ E. b E. c (Q = yl_out b /\ pr b (pr S c) e. N)) \/ E. b E. c ((P = yl_out b /\ pr b (pr S c) e. N1) /\ pr b (pr S Q) e. P2)")
		(def F yl_twin ((P2 N1 N class) (dummy x p s q set)) class
			#"{x | E. p E. s E. q (x = pr p (pr s q) /\ yl_twinOf P2 N1 N p s q)}")
		(define F (congr-lemmas F '((yl_twinOf 6 #t))))
		(define out-set (pS (num 13) V))
		(define P3 (vars 3))

		(theorem F ylMemR ((A C class) (bound z set)) #"z = A /\ z ec. C -> A e. C" '(Lsyl (bi2i (!! df_clel z)) (!! iex z)))
		(theorem F ylMemB ((A C class) (bound z set)) #"z = A -> (A e. C <-> z ec. C)" '(ibid (exp ylMem) (exp (!! ylMemR z))))
		(theorem F ylOrAt ((A X Y class) (bound z x set) (ha #"xSet A")) #"A e. yl_or X Y <-> A e. X \/ A e. Y"
			(let ((m '(Lsyl (!! ylMemB z) anr)))
				`(ax_mp tru ,(wits '((z ha)) `(bitrd ,m (bitrd (La1i (!! mBeta x (oreqd xClel xClel))) (bicomd (oreqd ,m ,m))))))))
		(theorem F ylOpenAt ((P N A class) (bound z x b s c set) (ha #"xSet A"))
			#"A e. yl_open P N <-> A e. P \/ E. b E. s E. c (A = pr b (pr s (yl_out b)) /\ pr b (pr s c) e. N)"
			(let ((m '(Lsyl (!! ylMemB z) anr)) (ex3 (λ (p) `(!! exeqd b @ !! exeqd s @ !! exeqd c @ aneq1d @ Lsyl Teqeq1 ,p))))
				`(ax_mp tru ,(wits '((z ha))
						`(bitrd ,m (bitrd (La1i (!! mBeta x (oreqd xClel ,(ex3 '(bi2i mSetEq))))) (bicomd (oreqd ,m ,(ex3 '(opsSym anr))))))))))
		(theorem F ylOpenE ((P N X class) (b set) (bound s c set) (hx #"xSet X"))
			#"pr b X e. yl_open P N -> pr b X e. P \/ E. s E. c (X = pr s (yl_out b) /\ pr b (pr s c) e. N)"
			(let ((e (inj V 'hx V (pS V out-set) 'anl)))
				`(Lsyl (orim2 (!! eex b1 @ !! eximi s @ !! eximi c @ iand
						(mEqTrd ,(snd e) (Lsyl xEq2 (Lsyl xEq2 (opsSym ,(fst e))))) (sylc xElL (Lsyl xEq1 (opsSym ,(fst e))) anr)))
					(bi1i (!! ylOpenAt z w b1 s c ,(pS V 'hx))))))
		(theorem F ylOpenL ((P N A class) (ha #"xSet A")) #"A e. P -> A e. yl_open P N"
			(named '(Lsyl (bi2i (!! ylOpenAt z w b1 s1 c1 ha)) orl)))
		(theorem F ylOpenR ((P N S class) (b c set) (hs #"xSet S")) #"pr b (pr S c) e. N -> pr b (pr S (yl_out b)) e. yl_open P N"
			(let ((at-row (λ (x) (cong2 (at 3 1) (cong2 (at 3 2) x)))))
				`(Lsyl (bi2i (!! ylOpenAt z w b1 s1 c1 ,(pS V 'hs out-set))) @ orrd
					,(put-as 'b1 V (put-as 's1 'hs (put-as 'c1 V
						`(iand (opsSym ,(at-row `(Lsyl xEq2 ,(at 3 1)))) (sylc xElL (opsSym ,(at-row (at 3 3))) ,(up 3)))))))))
		(theorem F ylHasE ((P B class) (bound x set)) #"yl_has P B -> E. x pr B x e. P" 'Lid)
		(define has-b '(Lsyl congr_yl_has (iand (La1i mEqId) (bi2i mSetEq))))

		(theorem F ylFitsAt ((P1 P2 N1 N class) (bound b s c k set))
			#"yl_fits P1 P2 N1 N <-> (A. b (~ (yl_has P1 b /\ (yl_has P2 b \/ yl_has N b)) /\ ~ (yl_has P2 b /\ yl_has N b)) /\ yl_fun P2) /\ (A. b A. s A. c (pr b (pr s c) e. N1 -> E. k pr b (pr s k) e. P2) /\ E. k pr mz (pr mz k) e. P1)"
			'(ibii Lid Lid))
		(theorem F ylFitsB ((P1 P2 N1 N class) (b set) (bound b0 s c k set))
			#"yl_fits P1 P2 N1 N -> ~ (yl_has P1 b /\ (yl_has P2 b \/ yl_has N b)) /\ ~ (yl_has P2 b /\ yl_has N b)"
			`(Lsyl (!! get b0 (bi1d (aneqd (noteqd (aneqd ,has-b (oreqd ,has-b ,has-b))) (noteqd (aneqd ,has-b ,has-b)))))
				,(fst (fst '(bi1i (!! ylFitsAt b0 s c k))))))
		(theorem F ylFits12 ((P1 P2 N1 N class) (b set) (Q wff)) #"yl_fits P1 P2 N1 N -> yl_has P1 b -> yl_has P2 b -> Q"
			`(exp @ exp @ sylc absurd ,(fst '(Lsyl (!! ylFitsB b0 s c k) anll)) (iand anlr (orld anr))))
		(theorem F ylFits1N ((P1 P2 N1 N class) (b set) (Q wff)) #"yl_fits P1 P2 N1 N -> yl_has P1 b -> yl_has N b -> Q"
			`(exp @ exp @ sylc absurd ,(fst '(Lsyl (!! ylFitsB b0 s c k) anll)) (iand anlr (orrd anr))))
		(theorem F ylFits2N ((P1 P2 N1 N class) (b set) (Q wff)) #"yl_fits P1 P2 N1 N -> yl_has P2 b -> yl_has N b -> Q"
			`(exp @ exp @ sylc absurd ,(snd '(Lsyl (!! ylFitsB b0 s c k) anll)) (iand anlr anr)))
		(theorem F ylFitsT ((P1 P2 N1 N class) (b s c set) (bound k set))
			#"yl_fits P1 P2 N1 N -> pr b (pr s c) e. N1 -> E. k pr b (pr s k) e. P2"
			(let ((e (λ (p) `(Lsyl ylElL ,p))) (s '(bi2i mSetEq)))
				`(Lsyl (!! get c0 (bi1d (imeq1d ,(e `(Lsyl xEq2 (Lsyl xEq2 ,s))))))
					(Lsyl (!! get s0 (bi1d (!! aleqd c0 (imeqd ,(e `(Lsyl xEq2 (Lsyl xEq1 ,s))) (!! exeqd k ,(e `(Lsyl xEq2 (Lsyl xEq1 ,s))))))))
						(Lsyl (!! get b0 (bi1d (!! aleqd s0 (!! aleqd c0 (imeqd ,(e `(Lsyl xEq1 ,s)) (!! exeqd k ,(e `(Lsyl xEq1 ,s))))))))
							,(fst (snd '(bi1i (!! ylFitsAt b0 s0 c0 k)))))))))
		(theorem F ylFitsH ((P1 P2 N1 N class) (b s c set)) #"yl_fits P1 P2 N1 N -> pr b (pr s c) e. N1 -> yl_has P2 b"
			`(syl6 (!! eex k (yoHasI ,(vars 2))) (!! ylFitsT k)))

		(theorem F ylTwinAt ((P2 N1 N A class) (bound z x p s q set) (ha #"xSet A"))
			#"A e. yl_twin P2 N1 N <-> E. p E. s E. q (A = pr p (pr s q) /\ yl_twinOf P2 N1 N p s q)"
			(let ((ex3 (λ (p) `(!! exeqd p @ !! exeqd s @ !! exeqd q @ aneq1d @ Lsyl Teqeq1 ,p))))
				`(ax_mp tru ,(wits '((z ha)) `(bitrd (Lsyl (!! ylMemB z) anr)
							(bitrd (La1i (!! mBeta x ,(ex3 '(bi2i mSetEq)))) (bicomd ,(ex3 '(opsSym anr)))))))))
		(theorem F pub yl_twinE ((P2 N1 N S class) (p q set) (hs #"xSet S"))
			#"pr p (pr S q) e. yl_twin P2 N1 N -> yl_twinOf P2 N1 N p S q"
			(let* ((e (inj V (pS 'hs V) V (vars 2) (fst 'anr))) (f (inj 'hs V V V (snd e))))
				(uses '(p1 s1 q1) `(bi1i (!! ylTwinAt z x p1 s1 q1 ,(pS V 'hs V)))
					`(mpbird (Lsyl congr_yl_twinOf ,(iands same same same (fst e) (fst f) (snd f))) ,(snd 'anr)))))
		(theorem F ylTwinI ((P2 N1 N P S Q class) (hp #"xSet P") (hs #"xSet S") (hq #"xSet Q"))
			#"yl_twinOf P2 N1 N P S Q -> pr P (pr S Q) e. yl_twin P2 N1 N"
			`(Lsyl (bi2i (!! ylTwinAt z x p1 s1 q1 ,(pS 'hp 'hs 'hq)))
				,(put-as 'p1 'hp (put-as 's1 'hs (put-as 'q1 'hq
					`(iand (opsSym ,(cong2 (at 3 1) (cong2 (at 3 2) (at 3 3))))
						(mpbird (Lsyl congr_yl_twinOf ,(iands same same same (at 3 1) (at 3 2) (at 3 3))) ,(up 3))))))))

		(theorem F ylBodyC ((a b set) (bound j c set)) #"a =s b -> (yl_body a <-> yl_body b)" (named '(!! aleqd j @ !! aleqd c @ imeq1d ylChainL)))
		(theorem F ylTwinB ((P2 N1 N S class) (q set)) #"yl_body q -> yl_twinOf P2 N1 N q S q"
			(named `(orld (iand ,same (orld ,(put-as 'k V '(iand anr (mpbird (Lsyl ylBodyC (Lsyl (bi1i mSetEq) anr)) anl))))))))
		(theorem F ylTwinN ((P2 N1 N S class) (b c q set) (hs #"xSet S")) #"q = yl_out b /\ pr b (pr S c) e. N -> yl_twinOf P2 N1 N q S q"
			(named `(orld (iand ,same (orrd ,(put-as 'b1 V (put-as 'c1 V
				`(iand (mEqTrd ,(fst (up 2)) (Lsyl xEq2 (opsSym ,(at 2 1)))) (sylc xElL (opsSym ,(cong2 (at 2 1) `(Lsyl xEq2 ,(at 2 2)))) ,(snd (up 2)))))))))))
		(theorem F ylTwin1 ((P2 N1 N S class) (b c q set) (hs #"xSet S"))
			#"pr b (pr S c) e. N1 /\ pr b (pr S q) e. P2 -> yl_twinOf P2 N1 N (yl_out b) S q"
			(named `(orrd ,(put-as 'b1 V (put-as 'c1 V
				`(iand (iand (Lsyl xEq2 (opsSym ,(at 2 1))) (sylc xElL (opsSym ,(cong2 (at 2 1) `(Lsyl xEq2 ,(at 2 2)))) ,(fst (up 2))))
					(sylc xElL (Lsyl xEq1 (opsSym ,(at 2 1))) ,(snd (up 2)))))))))
		(define (or-in side p) `(Lsyl (bi2i (!! ylOrAt z x ,P3)) (,side ,p)))
		(define (or-cases p) `(Lsyl (bi1i (!! ylOrAt z x ,P3)) ,p))
		(define (open-cases set p) `(Lsyl (!! ylOpenE s1 c1 ,set) ,p))
		(theorem F pub yl_hasUp ((P1 P2 N1 N class) (b set))
			#"yl_fits P1 P2 N1 N -> yl_has (yl_up P1 N1 N) b -> yl_has (yl_lo P1 P2 N) b"
			`(exp ,(uses '(x) '(Lsyl (!! ylHasE x) anr)
					(split-ex (open-cases V 'anr)
						`(Lsyl (yoHasI ,V) (Lsyl (ylOpenL ,(vars 2)) (Lsyl (bi2i (!! ylOrAt z w ,(vars 2))) (orld anr))))
						'(s1 c1)
						(split (or-cases (snd 'anr))
							(uses '(k) `(sylc (!! ylFitsT k) ,(fst (up 3)) anr)
								`(Lsyl (yoHasI ,(vars 2)) (Lsyl (ylOpenL ,P3) ,(or-in 'orrd 'anr))))
							`(Lsyl (yoHasI ,(pS V out-set)) (Lsyl (ylOpenR ,V) anr)))))))
		(theorem F ylAll ((A class) (bound x set) (ha #"xSet A")) #"A e. {x | x = x}"
			`(ax_mp tru ,(wits '((z ha)) '(Lsyl (!! ylMemR z) (iand anr (La1i (ax_mp (! mEqId (cv z)) (bi2i (!! mBeta x (ibid (La1i (La1i mEqId)) (La1i (La1i mEqId))))))))))))
		(theorem F ylPutP ((B M K class) (b s q set) (bound p set) (hk #"xSet K"))
			#"pr b (pr s K) e. B /\ pr K (pr s q) e. M -> E. p (pr b (pr s p) e. B /\ pr p (pr s q) e. M)"
			(put-as 'p 'hk `(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) ,(fst 'anl)) (sylc xElL (Lsyl xEq1 (opsSym anr)) ,(snd 'anl)))))
		# a match from its cases at the names b, s and q
		(define (match-of body) `(Lsyl (bi2i (!! yoMatchAt b s q p)) @ !! iald b @ !! iald s @ !! iald q @ exp @ exp ,body))
		(theorem F pub yl_matchUp ((P1 P2 N1 N class) (bound x set))
			#"yl_fits P1 P2 N1 N -> yl_match (yl_up P1 N1 N) (yl_lo P1 P2 N) {x | x = x}"
			(let ((all `(La1i (!! ylAll x ,P3))) (e (inj V V V out-set (fst (at 2 1)))))
				(match-of
					(split-ex (open-cases (vars 2) 'anr)
						`(Lsyl (!! ylPutP p ,V) (iand (Lsyl (ylOpenL ,P3) ,(or-in 'orld 'anr)) ,all))
						'(s1 c1)
						(split (or-cases (snd 'anr))
							(uses '(k) `(sylc (!! ylFitsT k) ,(fst (up 3)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst e)))) anr))
								`(Lsyl (!! ylPutP p ,V) (iand (Lsyl (ylOpenL ,P3) ,(or-in 'orrd 'anr)) ,all)))
							`(Lsyl (!! ylPutP p ,out-set) (iand (Lsyl (ylOpenR ,V) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst e)))) anr))
									(La1i (!! ylAll x ,(pS out-set V V))))))))))
		(theorem F ylFits2 ((P1 P2 N1 N class)) #"yl_fits P1 P2 N1 N -> yl_fun P2" (snd (fst '(bi1i (!! ylFitsAt b0 s0 c0 k0)))))
		(theorem F ylPlainE ((P class) (b s k set) (bound b0 s0 k0 j c set)) #"yl_plain P -> pr b (pr s k) e. P -> yl_body k"
			(let ((e (λ (p) `(Lsyl ylElL ,p))) (s '(bi2i mSetEq)))
				(named `(Lsyl (!! get k0 (bi1d (imeqd ,(e `(Lsyl xEq2 (Lsyl xEq2 ,s))) ylBodyC)))
					(Lsyl (!! get s0 (bi1d (!! aleqd k0 (imeq1d ,(e `(Lsyl xEq2 (Lsyl xEq1 ,s)))))))
						(Lsyl (!! get b0 (bi1d (!! aleqd s0 (!! aleqd k0 (imeq1d ,(e `(Lsyl xEq1 ,s))))))) Lid))))))
		(theorem F pub yl_matchLo ((P1 P2 N1 N class))
			#"yl_fits P1 P2 N1 N /\ yl_plain P1 -> yl_match (yl_lo P1 P2 N) (yl_up P1 N1 N) (yl_twin P2 N1 N)"
			(let* ((fits (λ (d) (fst (fst (fst (up d)))))) (in-twin (λ (k p) `(Lsyl (ylTwinI ,k ,V ,V) ,p))))
				(match-of
					(split-ex (open-cases (vars 2) 'anr)
						(split (or-cases 'anr)
							`(Lsyl (!! ylPutP p ,V) (iand (Lsyl (ylOpenL ,P3) anr)
									,(in-twin V `(Lsyl ylTwinB (sylc (!! ylPlainE b0 s0 k0 j c) ,(snd (fst (fst (up 2)))) anr)))))
							(uses '(x1) `(Lsyl (!! ylHasE x1) ,(snd (up 3)))
								(split-ex (open-cases V 'anr)
									`(Lmpd (Lsyl (yoHasI ,(vars 2)) ,(at 4 2)) (sylc ylFits12 ,(fits 4) (Lsyl (yoHasI ,V) anr)))
									'(s1 c1)
									(split (or-cases (snd 'anr))
										(uses '(k1) `(sylc (!! ylFitsT k1) ,(fits 5) anr)
											(let* ((s-eq (fst (inj V V V V `(Lsyl (ylFunE ,V ,(vars 2) ,(vars 2)) (iand (Lsyl ylFits2 ,(fits 6)) (iand anr ,(at 6 2)))))))
													(row `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,s-eq)) ,(at 6 5))))
												`(Lsyl (!! ylPutP p ,out-set) (iand (Lsyl (ylOpenR ,V) ,(or-in 'orld row))
														,(in-twin out-set `(Lsyl (ylTwin1 ,V) (iand ,row ,(at 6 2))))))))
										`(Lmpd (Lsyl (yoHasI ,(vars 2)) anr) (sylc ylFits2N ,(fits 5) (Lsyl (yoHasI ,(vars 2)) ,(at 5 2))))))))
						'(s1 c1)
						(let ((e (inj V V V out-set (fst 'anr))))
							`(Lsyl (!! ylPutP p ,V) (iand (sylc xElL (Lsyl xEq2 (opsSym ,(fst 'anr))) (Lsyl (ylOpenR ,V) ,(or-in 'orrd (snd 'anr))))
									,(in-twin V `(Lsyl (ylTwinN ,V) (iand ,(snd e) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst e)))) ,(snd 'anr))))))))))))))
