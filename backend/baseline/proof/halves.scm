# The words of an item in 2 parts: the first V ones, and those behind them
(define-library (backend baseline proof halves)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (backend baseline proof words) F) backend/baseline/proof/words:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/halves"))
		(import-unit F backend/baseline/proof/words:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))
		(define (eqs p) `(Lsyl (bi2i mSetEq) ,p))

		(def F blr_prefix ((X V class) (dummy j w set)) class #"relationClass j w (pr j w e. X /\ paLT j V)")
		(def F blr_suffix ((X V class) (dummy j w set)) class #"relationClass j w (pNat j /\ pr (pAdd V j) w e. X)")
		(theorem F blr_prefixC ((X V class) (j w h z set)) #"j = h /\ w = z -> (pr j w e. X /\ paLT j V <-> pr h z e. X /\ paLT h V)" (proof (by congr)))
		(theorem F blr_suffixC ((X V class) (j w h z set)) #"j = h /\ w = z -> (pNat j /\ pr (pAdd V j) w e. X <-> pNat h /\ pr (pAdd V h) z e. X)" (proof (by congr)))
		(theorem F blr_prefixAt ((X V class) (j w set)) #"pr j w e. blr_prefix X V <-> pr j w e. X /\ paLT j V"
			(named `(bitr3 xEdge (!! relationAt x1 y1 (exp (Lsyl blr_prefixC (iand ,(eqs 'anl) ,(eqs 'anr))))))))
		(theorem F blr_suffixAt ((X V class) (j w set)) #"pr j w e. blr_suffix X V <-> pNat j /\ pr (pAdd V j) w e. X"
			(named `(bitr3 xEdge (!! relationAt x1 y1 (exp (Lsyl blr_suffixC (iand ,(eqs 'anl) ,(eqs 'anr))))))))
		(theorem F blr_rowMoved ((I J W X class)) "I = J -> (pr I W e. X <-> pr J W e. X)" (proof (by congr)))
		(theorem F blr_atMovedC ((M T I J X class)) #"I = J -> (mem_raw_loadRel M I u8 X /\ (pNat I /\ blm_under I (pAdd I u8) T) <-> mem_raw_loadRel M J u8 X /\ (pNat J /\ blm_under J (pAdd J u8) T))" (proof (by congr)))
		(theorem F blr_atMoved ((M T L K Q J X class)) "pAdd L K = pAdd Q J -> (blt_at M T L K X <-> blt_at M T Q J X)" 'blr_atMovedC)

		(theorem F blr_inFirst ((J V E class)) #"((pNat J /\ pNat V) /\ pNat E) /\ (paLT J V /\ ~ paLT E V) -> paLT J E" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_behindBelow ((J V D class)) #"((pNat J /\ pNat V) /\ pNat D) /\ paLT J D -> paLT (pAdd V J) (pAdd D V)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_behindLess ((J V D class)) #"((pNat J /\ pNat V) /\ pNat D) /\ paLT (pAdd V J) (pAdd D V) -> paLT J D" (proof (by lia :cert ((0 1)))))
		(theorem F blr_behindPlace ((L V K J class)) #"((pNat L /\ pNat V) /\ (pNat K /\ pNat J)) /\ pAdd mz K = pAdd V J -> pAdd L (pMul u8 K) = pAdd (pAdd L (pMul u8 V)) (pMul u8 J)" (proof (by lia :cert ((0 8)))))

		(theorem F pub blr_wordsPrefix ((M T Q L S E V X class))
			#"blt_words M T Q mz L S E X /\ ((pNat E /\ pNat V) /\ ~ paLT E V) -> blt_words M T Q mz L S V (blr_prefix X V)"
			(let* ((is '(Lsyl (bi1i blr_prefixAt) anr)) (word `(Lmpd ,(fst is) (Lsyl (!! blr_wordOf j w) anll))))
				(named `(iand
					(!! iald j (exp (Lmpd (Lmpd (iand anrl (Lsyl blr_inFirst (iand (iand (iand anrl ,(on 'anl 'anr 'anl 'anr)) ,(on 'anl 'anr 'anl 'anl)) (iand anrr ,(on 'anl 'anr 'anr))))) (Lsyl (!! blr_wordHas j w) anll))
						(!! eximd w (exp (Lsyl (bi2i blr_prefixAt) (iand anr ,(on 'anl 'anr 'anr))))))))
					(!! iald j (!! iald w (exp (iand (iand ,(pth word 'anl 'anl) ,(snd is)) ,(snd word)))))))))
		(theorem F pub blr_wordsSuffix ((M T Q L S E V D X class))
			#"blt_words M T Q mz L S E X /\ (((pNat L /\ pNat V) /\ pNat D) /\ pAdd D V = E) -> blt_words M T Q mz (pAdd L (pMul u8 V)) S D (blr_suffix X V)"
			# K deep behind what is given and the row
			(let* ((given (λ (k . steps) (apply pth (cons (up (+ k 1)) steps)))) (row (λ (k) (at (+ k 1) 1))) (nat-l (λ (k) (given k 'anr 'anl 'anl 'anl))) (nat-v (λ (k) (given k 'anr 'anl 'anl 'anr))) (nat-d (λ (k) (given k 'anr 'anl 'anr)))
					(nats (λ (k j) `(iand (iand ,j ,(nat-v k)) ,(nat-d k)))) (less (λ (k i) (congr 'congr_paLT i (given k 'anr 'anr)))) (nat-i (λ (p) `(mpbird (Lsyl bNatCong ,p) (sylc pAddNat ,(nat-v 1) ,(fst (row 1))))))
					(is (λ (k) `(Lsyl (bi1i blr_suffixAt) ,(row k)))) (nat-j (λ (k) (fst (is k)))) (nat-sum `(mpbird (Lsyl bNatCong anr) (sylc pAddNat ,(nat-v 1) ,(nat-j 1))))
					(word `(Lmpd (mpbird (Lsyl blr_rowMoved anr) ,(snd (is 1))) (Lsyl (!! blr_wordOf i w) ,(given 1 'anl))))
					(back (λ steps (apply pth (cons (at 3 2) steps))))
					(place `(Lsyl blr_behindPlace (iand (iand (iand ,(nat-l 3) ,(nat-v 3)) (iand ,(back 'anl 'anl) (mpbird (Lsyl bNatCong anr) ,(nat-j 3))))
						(mEqTrd ,(back 'anl 'anr) (mEqTrd ,(at 3 1) (opsSym (Lsyl Taddeq2 anr))))))))
				(named `(iand
					(!! iald j (exp (!! opsUseNat i (sylc pAddNat ,(nat-v 0) anrl)
						(Lmpd (Lmpd (iand ,(nat-i 'anr) (mpbird ,(less 1 'anr) (mpbid ,(congr 'congr_paLT same same) (Lsyl blr_behindBelow (iand ,(nats 1 (fst (row 1))) ,(snd (row 1))))))) (Lsyl (!! blr_wordHas i w) ,(given 1 'anl)))
							(!! eximd w (exp (Lsyl (bi2i blr_suffixAt) (iand ,(fst (row 2)) (mpbid (Lsyl blr_rowMoved anlr) anr)))))))))
					(!! iald j (!! iald w (exp (iand
						(iand ,(nat-j 0) (!! opsUseNat i (sylc pAddNat ,(nat-v 0) ,(nat-j 0))
							(Lsyl blr_behindLess (iand ,(nats 1 (nat-j 1)) (mpbid ,(congr 'congr_paLT 'anr `(opsSym ,(given 1 'anr 'anr))) ,(pth word 'anl 'anr))))))
						(!! opsUseNat i (sylc pAddNat ,(nat-v 0) ,(nat-j 0)) (Lmpd (Lsyl (!! blr_wordOut k v) ,(snd word)) (eord
							(exp (sylc absurd (Lsyl blr_notBelow (Lsyl ,nat-sum anl)) anrl))
							(!! opsElim k (!! opsElim v (exp (!! opsUse h (La1i xSetS) (Lsyl (!! blr_wordBack h v) (iand
								(iand (mpbird (Lsyl bNatCong anr) ,(nat-j 3)) (mEqTrd (Lsyl blr_zeroPlus (mpbird (Lsyl bNatCong anr) ,(nat-j 3))) anr))
								(iand (iand (mpbid (Lsyl blr_atMoved ,place) ,(back 'anr 'anl 'anl)) (mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl Taddeq1 ,place))) ,(back 'anr 'anl 'anr)))
									,(back 'anr 'anr)))))))))))))))))))

		# --The 2nd part begins at a number of 64 bits: the word before it lies below 2^47
		(define start "(pAdd L (pAdd mz (pMul u8 V)))")
		(theorem F blr_behindFits ((L V H I class))
			(str #"((pNat I /\ pNat L) /\ (pNat V /\ pNat H)) /\ ((pAdd mz H = I /\ pAdd u1 I = V) /\ ~ paLT u800000000000 (pAdd (pAdd L (pMul u8 H)) u8)) -> pNat " start #" /\ paLT " start " " (number-text (expt 2 64)))
			(proof (by lia :cert (#false ((0 -8) (1 -8) (2 1))))))
		(theorem F blr_behindNone ((L V class)) (str #"(pNat L /\ pNat V) /\ ms V = u1 -> " start " = L") (proof (by lia :cert ((0 8)))))
		(theorem F blr_halfBelowOne ((V class)) #"pNat V /\ paLT (ms V) u1 -> paLT V mz" (proof (by lia :cert ((0 1)))))
		(theorem F blr_startBits ((M T Q L S E V X class) (bound i j v h z set))
			(str #"(blt_words M T Q mz L S E X /\ ((pNat E /\ pNat V) /\ ~ paLT E V)) /\ yb_bits u40 L -> yb_bits u40 " start)
			(let* ((given (λ (k . steps) (apply pth (cons (up (+ k 1)) steps)))) (words (λ (k) (given k 'anl))) (nat-e (λ (k) (given k 'anr 'anl 'anl))) (nat-v (λ (k) (given k 'anr 'anl 'anr)))
					(nat-l (λ (k) (fst (snd `(Lsyl anr ,(up k)))))) (turn (λ (k . steps) (apply pth (cons (at k 2) steps)))))
				`(Lmpd (sylc word_compare ,(nat-v 0) ,(n 1)) (eord
					(exp (Lmpd (Lsyl (!! blr_diff i j) (iand (iand ,(n 1) ,(nat-v 1)) anr)) (!! opsElim i (exp
						(Lmpd (Lmpd (iand anrl (Lsyl blr_inFirst (iand (iand (iand anrl ,(nat-v 2)) ,(nat-e 2)) (iand (Lsyl blr_firstBelow (iand (iand anrl ,(nat-v 2)) anrr)) ,(given 2 'anr 'anr))))) (Lsyl (!! blr_wordHas i v) ,(words 2)))
							(!! opsElim v (exp (Lmpd (Lsyl (!! blr_wordOut h z) ,(snd `(Lmpd anr (Lsyl (!! blr_wordOf i v) ,(words 3))))) (eord
								(exp (sylc absurd (Lsyl blr_notBelow ,(turn 4 'anl)) anrl))
								(!! opsElim h (!! opsElim z (exp (Lsyl blm_bitsOf (Lsyl blr_behindFits (iand
									(iand (iand ,(turn 4 'anl) ,(nat-l 4)) (iand ,(nat-v 4) ,(on 'anr 'anl 'anl)))
									(iand (iand ,(on 'anr 'anl 'anr) ,(turn 4 'anr)) ,(on 'anr 'anr 'anl 'anr)))))))))))))))))
					(exp (Lmpd (sylc ordSuccBound ,(nat-v 1) anr) (eord
						(exp (mpbird ,(congr 'congr_yb_bits same `(Lsyl blr_behindNone (iand (iand ,(nat-l 2) ,(nat-v 2)) anr))) (Lsyl anr ,(up 2))))
						(exp (sylc absurd (Lsyl blr_notBelow ,(nat-v 2)) (Lsyl blr_halfBelowOne (iand ,(nat-v 2) anr)))))))))))
	))
