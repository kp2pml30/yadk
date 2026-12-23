# A text is at most 1 list of datums
(define-library (frontend sx text unique)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (logic nat peano ops summand) F) logic/nat/peano/ops/summand:)
		(prefix (only (frontend sx text rules) F) frontend/sx/text/rules:))
	(export F mono left right)
	(begin
		(define F (unit "frontend/sx/text/unique"))
		(import-unit F frontend/sx/text/rules:F)
		(import-unit F logic/nat/peano/ops/summand:F)

		# -- Octets and digits

		(theorem F sxuMid ((B C D class)) #"pNat B -> pNat C -> paLT C (ms B) -> paLT D (ms C) -> paLT B D -> paLT C C"
			(proof (by lia :cert ((2 1) (1 1) (0 1)))))
		(theorem F sxuApart ((B C D class) (Q wff) (nb #"pNat B") (l #"paLT B D")) #"pNat C -> paLT C (ms B) /\ paLT D (ms C) -> Q"
			'(exp @ sylc absurd (Lsyl ordIrrefl anl) @ Lmpd (La1i l) @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anl anr) @ Lmpd anl (La1i (ax_mp nb sxuMid))))
		(theorem F sxuPred ((A class)) #"xSet A -> pNat (ms A) -> pNat A"
			`(exp @ !! opsUse a anl @ !! opsUse b (La1i successorExists) @ mpbid (Lsyl bNatCong ,(at 2 1)) @ Lsyl indNatCv @
				sylc finitePred anr @ sylc (!! natSet n) (mpbird (Lsyl bNatCong (Lsyl Tsuceq ,(at 2 1))) ,(snd (up 2))) (Lsyl mSuccBridge anr)))
		(theorem F sxuBelow ((G wff) (C B class) (nb #"pNat B") (hc #"G -> xSet C") (h #"G -> paLT C (ms B)")) #"G -> pNat C"
			'(sylc sxuPred hc @ Lsyl (!! eex d @ Lmpd (mpbird (Lsyl bNatCong anr) (La1i (pSuccNat nb))) @ Lmpd (Lsyl indNatCv anl) @
				Lsyl pAddNatL (mpbird (Lsyl (noteqd Teqeq1) anr) (La1i (ax_mp nb pPeano1)))) h))
		(define (is-nat n) `(mpbird (Lsyl bNatCong anr) (La1i ,(nat n))))
		(define (below e) `(sxuBelow ,(nat e) anl ,(snd 'anr)))
		(theorem F sxuLetterNat ((C class)) #"xSet C -> sxt_letter C -> pNat C"
			`(eord (eord (exp ,(below 122)) (exp ,(below 90))) (exp ,(is-nat 95))))
		(theorem F sxuDecimalNat ((C class)) #"xSet C -> sxt_decimal C -> pNat C" `(exp ,(below 57)))
		(theorem F sxuInnerNat ((C class)) #"xSet C -> sxt_inner C -> pNat C"
			(let ((is (λ (n) `(exp ,(is-nat n)))))
				`(eord (eord sxuLetterNat sxuDecimalNat) (eord (eord ,(is 42) ,(is 43)) (eord ,(is 45) (eord ,(is 62) ,(is 63)))))))
		(theorem F sxuCancel ((V W K class)) #"pNat V -> pNat W -> pNat K -> pAdd V K = pAdd W K -> V = W" (proof (by lia :cert ((0 1)))))
		(theorem F sxuNz0 ((C class)) #"pNat C -> paLT sxt_c0 (ms C) -> ~ C = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F sxuNzA ((C class)) #"pNat C -> paLT sxt_cA (ms C) -> ~ pAdd C (Tb0 (Tb1 (Tb0 u1))) = mz" (proof (by lia)))
		(theorem F sxuNza ((C class)) #"pNat C -> paLT sxt_a (ms C) -> ~ pAdd C (Tb0 (Tb1 (Tb0 u1))) = mz" (proof (by lia)))
		# of S = V + K not 0, that V is a natural, and the only one
		(theorem F sxuPart ((G wff) (S V K class) (nk #"pNat K") (ns #"G -> pNat S") (nz #"G -> ~ S = mz") (e #"G -> S = pAdd V K")) #"G -> pNat V"
			'(Lmpd (mpbid (Lsyl bNatCong e) ns) @ Lmpd (La1i nk) @ Lsyl pAddNatL (mpbid (Lsyl (noteqd Teqeq1) e) nz)))
		(theorem F sxuParts ((G wff) (S V W K class) (nk #"pNat K") (ns #"G -> pNat S") (nz #"G -> ~ S = mz") (e #"G -> S = pAdd V K")
				(f #"G -> S = pAdd W K"))
			#"G -> V = W"
			'(Lmpd (sylc Teqtr3 e f) @ Lmpd (La1i nk) @ Lmpd (sxuPart nk ns nz f) @ Lsyl sxuCancel (sxuPart nk ns nz e)))

		# The cases of a digit by its base, and of a hexadecimal letter. K of a case, its proof and its depth behind G; for the
		# last 3 the proof is of the range and the sum
		(define (digits p k)
			(split '((name . decimal) . hex) p
				(λ (t p d)
					(if (eq? t 'hex) (split '(low . high) (snd p) (λ (t q e) (k t q (+ d e) (downs e (fst p))))) (k t (snd p) d (fst p))))))
		(define last-of '((decimal . 57) (low . 102) (high . 70)))
		(define (octet t hc p) `(sxuBelow ,(nat (cdr (assq t last-of))) ,hc ,(snd (fst p))))
		# for sxuPart and sxuParts: K, and that the sum is a natural and not 0
		(define (sum t hc p)
			(let ((c (octet t hc p)) (ten (λ (c) `(sylc pAddNat ,c (La1i ,(nat 10))))))
				(define (nz lemma) `(sylc ,lemma ,c ,(fst (fst p))))
				(case t
					((decimal) (list (nat 48) c (nz 'sxuNz0)))
					((low) (list (nat 97) (ten c) (nz 'sxuNza)))
					(else (list (nat 65) (ten c) (nz 'sxuNzA))))))
		(theorem F sxuDigitNat ((B C V class)) #"xSet C /\ sxt_digit B C V -> pNat V"
			(digits 'anr
				(λ (t p d b)
					(let ((hc (downs d 'anl)))
						(if (eq? t 'name) `(mpbird (Lsyl bNatCong ,(snd p)) (sylc sxuInnerNat ,hc ,(fst p)))
							`(sxuPart ,@(sum t hc p) ,(snd p)))))))
		(theorem F sxuDigitInner ((B C V class)) #"xSet C /\ sxt_digit B C V -> sxt_inner C"
			(digits 'anr
				(λ (t p d b)
					(define (widen e f)
						`(iand ,(fst (fst p))
							(Lmpd (La1i (mpbir (ax_mp ,(suc e) word_ltCongL) (mpbir (ax_mp ,(suc f) ordLtCongR) ,(lt (+ e 1) (+ f 1)))))
								(Lmpd ,(snd (fst p)) (Lsyl ordTrans ,(octet t (downs d 'anl) p))))))
					(case t
						((name) (fst p))
						((decimal) `(orld (orrd ,(fst p))))
						((low) `(orld (orld (orld (orld ,(widen 102 122))))))
						(else `(orld (orld (orld (orrd ,(widen 70 90))))))))))
		(define bases '((name = 256) (decimal or (= 10) (= 16)) (low = 16) (high = 16)))
		(define ranges '((decimal in 48 57) (low in 97 102) (high in 65 70)))
		(theorem F sxuDigitFun ((B C V W class)) #"(xSet C /\ sxt_digit B C V) /\ sxt_digit B C W -> V = W"
			(digits '(Lsyl anr anl)
				(λ (t p d b)
					(digits (downs d 'anr)
						(λ (u q e a)
							(lets ((p (downs e p)) (b (downs e b)) (hc (downs (+ d e) '(Lsyl anl anl))))
								(cond
									((and (eq? t 'name) (eq? u 'name)) (to (snd p) (snd q)))
									((eq? t u) `(sxuParts ,@(sum t hc p) ,(snd p) ,(snd q)))
									((or (eq? t 'name) (eq? u 'name)) (clash (cdr (assq t bases)) (cdr (assq u bases)) b a #false))
									(else (clash (cdr (assq t ranges)) (cdr (assq u ranges)) (fst p) (fst q) (octet t hc p))))))))))

		# -- Induction

		(theorem F sxuCons ((G wff) (c d set) (K L class) (hk #"G -> sxrSeq K") (hl #"G -> sxrSeq L") (e #"G -> seq_cons c K = seq_cons d L"))
			#"G -> c = d /\ K = L"
			`(!! opsUse n hk @ !! opsUse m (Lsyl hl anl) @ iand
				(sxn_syl3 seq_consInjX ,(at 2 1) ,(at 2 2) (Lsyl e ,(up 2))) (sxn_syl3 seq_consInjS ,(at 2 1) ,(at 2 2) (Lsyl e ,(up 2)))))
		(theorem F sxuSub ((bound z set) (r set) (P T class)) #"A. z (z es. r -> z ec. P) -> T e. r -> T e. P"
			`(exp @ !! opsUse u (Lsyl (bi1i (!! df_clel u)) anr) @ Lsyl (bi2i (!! df_clel u)) @ Lsyl (!! iex u) @ iand ,(fst 'anr)
				(sylc (!! sx_hypAt z) ,(fst 'anl) (Lsyl (bi1i mMember) ,(snd 'anr)))))
		(def F local sxuOf ((R class) (dummy x set)) class #"{x | sx_ind R x}")
		(theorem F sxuOfAt ((R T class)) #"T e. sxuOf R -> sx_ind R T" '(!! sx_abE x v sx_indCong))
		(theorem F sxuOfAll ((R class) (j set) (bound z set)) #"A. z (z es. j -> sx_ind R z) -> A. z (z es. j -> z ec. sxuOf R)"
			'(bi2i (!! aleqi z (imeq2i (ax_mp mEqId (!! indBeta x sx_indCong))))))
		(theorem F sxuInv
			((R X class) (Q wff) (bound x j z set) (m #"sx_mono R")
				(h #"(A. z (z es. j -> z ec. sxuOf R) /\ iterEdge j x R) /\ x = X -> Q"))
			#"sx_ind R X -> Q"
			`(Lsyl
				(!! eex x (sylc (Lcom12 (!! eex j (exp (Lsyl h (iand (iand (Lsyl (!! sxuOfAll z) ,(fst 'anl)) ,(snd 'anl)) anr))))) anl anr))
				(ax_mp m (!! sx_indInv x j z))))
		(theorem F sxuIncl ((bound z set) (i j set) (T class)) #"A. z (z es. i -> z es. j) -> T e. i -> T e. j"
			'(Lsyl (!! sxuSub z) (bi2i (!! aleqi z (imeq2i mMember)))))
		# a rule keeps its edges on larger sets: AT is its edge, a case has its names and its number of premises, `only` for 1
		# without a condition
		(define (mono at . cases)
			(let ((case (λ (c)
						(foldr (λ (x p) `(!! eximd ,x ,p))
							(case (cadr c)
								((0) '(La1i Lid))
								((only) '(anim1d (!! sxuIncl z)))
								((1) '(anim1d @ anim1d (!! sxuIncl z)))
								(else '(anim1d @ animd (!! sxuIncl z) (!! sxuIncl z))))
							(car c)))))
				`(!! ax_gen r @ !! ax_gen s @ !! iald y @ exp @ Lsyl (bi2i ,at) @ Lmpd (Lsyl (bi1i ,at) anr) @ Lsyl
					,(let ((ps (map case cases))) (fold (λ (l r) (list 'orimd l r)) (car ps) (cdr ps))) anl)))
		# of Z = <A, B>, that A is the 1st of Z, and B the 2nd
		(define (left p) `(mEqTrd (Lsyl ws_fstEq ,p) (La1i ws_fstPr)))
		(define (right p) `(mEqTrd (Lsyl ws_sndEq ,p) (La1i ws_sndPr)))

		# -- The digits: the cases of an edge, whose premises are in P, by the parts of its conclusion

		(def F local sxuStop ((I class) (dummy c k set)) wff #"~ E. c E. k (I = seq_cons c k /\ sxt_inner c)")
		(def F local sxuRunMore ((P B N I M J class) (dummy c v i set)) wff
			#"E. c E. v E. i ((ws_pr i (ws_pr (ws_pr B (pAdd (pMul B N) v)) (ws_pr M J)) e. P /\ sxt_digit B c v) /\ I = seq_cons c i)")
		(def F local sxuRunF ((P B N I M J class)) wff #"(sxuStop I /\ (M = N /\ J = I)) \/ sxuRunMore P B N I M J")
		(theorem F sxuStopAt ((bound c k set) (I class)) #"sxuStop I <-> ~ E. c E. k (I = seq_cons c k /\ sxt_inner c)" 'biid)
		(theorem F sxuStopC ((I K class)) #"I = K -> (sxuStop I <-> sxuStop K)" '(noteqd @ !! exeqd c @ !! exeqd k @ aneq1d Teqeq1))
		(theorem F sxuRunMoreAt ((bound c v i set) (P B N I M J class))
			#"sxuRunMore P B N I M J <-> E. c E. v E. i ((ws_pr i (ws_pr (ws_pr B (pAdd (pMul B N) v)) (ws_pr M J)) e. P /\ sxt_digit B c v) /\ I = seq_cons c i)"
			'biid)
		(define (run-eqs p)
			(let ((bn (left (right p))) (mj (right (right p)))) (list (left p) (left bn) (right bn) (left mj) (right mj))))
		(define (conjuncts p) (let ((bn (fst (snd p))) (mj (snd (snd p)))) (list (fst p) (fst bn) (snd bn) (fst mj) (snd mj))))
		(theorem F sxuRunAt ((bound z set) (r y set) (P B N I M J class))
			#"(A. z (z es. r -> z ec. P) /\ iterEdge r y sxt_runRule) /\ (I = ws_fst y /\ ((B = ws_fst (ws_fst (ws_snd y)) /\ N = ws_snd (ws_fst (ws_snd y))) /\ (M = ws_fst (ws_snd (ws_snd y)) /\ J = ws_snd (ws_snd (ws_snd y))))) -> sxuRunF P B N I M J"
			(let ((at-rule (λ (k)
						(lets ((e (zip tr (conjuncts (snd (up 1))) (run-eqs (snd 'anr)))))
							(k (λ (x) (cdr (assq x (zip cons '(i b n m j) e)))))))))
				(open `(Lsyl (bi1i (!! sxrRunAt b n m c v i j k)) ,(snd 'anl))
					(list '(b n i) (at-rule (λ (is)
						`(orld (iand (mpbird (Lsyl sxuStopC ,(is 'i)) (Lsyl (bi2i (!! sxuStopAt c k)) ,(fst 'anr)))
							(iand ,(to (is 'm) (is 'n)) ,(to (is 'j) (is 'i))))))))
					(list '(b n c v i m j) (at-rule (λ (is)
						`(orrd (Lsyl (bi2i (!! sxuRunMoreAt c v i)) ,(ex '(c v i) `(iand
							(iand
								(sylc xElL ,(pair* refl (pair (sym (is 'b)) `(sylc pAddEq (sylc pMulEq ,(sym (is 'b)) ,(sym (is 'n))) ,refl))
										(sym (is 'm)) (sym (is 'j)))
									(sylc (!! sxuSub z) ,(fst (fst (up 1))) ,(fst (fst 'anr))))
								(mpbird (Lsyl sxrDigitC (iand (iand ,(is 'b) ,refl) ,refl)) ,(snd (fst 'anr))))
							,(is 'i)))))))))))
		(theorem F sxuRunMono () #"sx_mono sxt_runRule" (mono '(!! sxrRunAt b n m c v i j k) '((b n i) 0) '((b n c v i m j) 1)))
		(define (run-tuple xs) `(iand ,(lref xs 0) (iand (iand ,(lref xs 1) ,(lref xs 2)) (iand ,(lref xs 3) ,(lref xs 4)))))
		(define run-all (run-tuple (list refl refl refl refl refl)))
		(theorem F sxuRunInv ((B N I M J class)) #"sxt_run B N I M J -> sxuRunF (sxuOf sxt_runRule) B N I M J"
			`(!! sxuInv x j z sxuRunMono (Lsyl (!! sxuRunAt z) (iand anl ,(run-tuple (map sym (run-eqs 'anr)))))))

		# only a sequence is behind digits if a sequence is left
		(theorem F sxuRunSeqF
			((bound v i set) (P B N I M J class)
				(h #"ws_pr i (ws_pr (ws_pr B (pAdd (pMul B N) v)) (ws_pr M J)) e. P -> sxrSeq J -> sxrSeq i"))
			#"sxuRunF P B N I M J -> sxrSeq J -> sxrSeq I"
			(let ((stop `(mpbid (Lsyl sxrSeqC ,(snd (snd (up 1)))) anr)))
				`(eori (exp ,stop)
					(Lsyl ,(el-ex '(c v i) `(exp @ mpbird (Lsyl sxrSeqC ,(snd 'anl)) @ sylc sxrSeqCons (La1i xSetS) @ sylc h ,(fst (fst 'anl)) anr))
						(bi1i (!! sxuRunMoreAt c v i))))))
		(def F local sxuRunSeqs ((dummy x set)) class #"{x | sxrSeq (ws_snd (ws_snd (ws_snd x))) -> sxrSeq (ws_fst x)}")
		(theorem F sxuRunSeqsAt ((I K M J class)) #"ws_pr I (ws_pr K (ws_pr M J)) e. sxuRunSeqs -> sxrSeq J -> sxrSeq I"
			`(!! sx_abE x v (imeqd (Lsyl sxrSeqC ,(right (right (right 'Lid)))) (Lsyl sxrSeqC ,(left 'Lid)))))
		(theorem F sxuRunSeqsIn ((y set)) #"(sxrSeq (ws_snd (ws_snd (ws_snd y))) -> sxrSeq (ws_fst y)) -> y ec. sxuRunSeqs"
			'(bi2i (ax_mp mEqId (!! indBeta x (imeqd (Lsyl sxrSeqC (Lsyl ws_sndEq (Lsyl ws_sndEq ws_sndEq))) (Lsyl sxrSeqC ws_fstEq))))))
		(theorem F sxuRunSeq ((B N I M J class)) #"sxt_run B N I M J -> sxrSeq J -> sxrSeq I"
			`(Lsyl sxuRunSeqsAt (!! sx_indInd2 r y z @ exp @ Lsyl sxuRunSeqsIn @
				Lsyl (!! sxuRunSeqF v i sxuRunSeqsAt) @ Lsyl (!! sxuRunAt z) @ iand Lid ,run-all)))

		# the number of the digits and what is left are functions of the text
		(def F local sxuRunQ ((B N I M J class) (dummy m j set)) wff
			#"(sxrSeq J -> sxrSeq I) /\ (pNat B -> pNat N -> sxrSeq J -> A. m A. j (sxrSeq j -> sxt_run B N I m j -> M = m /\ J = j))")
		(theorem F sxuRunQAt ((bound m j set) (B N I M J class))
			#"sxuRunQ B N I M J <-> (sxrSeq J -> sxrSeq I) /\ (pNat B -> pNat N -> sxrSeq J -> A. m A. j (sxrSeq j -> sxt_run B N I m j -> M = m /\ J = j))"
			'biid)
		(theorem F sxuRunQC ((B N I M J A O K L P class))
			#"I = K /\ ((B = A /\ N = O) /\ (M = L /\ J = P)) -> (sxuRunQ B N I M J <-> sxuRunQ A O K L P)"
			(lets ((e (conjuncts 'Lid)) (i (lref e 0)) (b (lref e 1)) (n (lref e 2)) (m (lref e 3)) (j (lref e 4)) (seq-j `(Lsyl sxrSeqC ,j)))
				`(aneqd (imeqd ,seq-j (Lsyl sxrSeqC ,i)) (imeqd (Lsyl bNatCong ,b) (imeqd (Lsyl bNatCong ,n) (imeqd ,seq-j
					(!! aleqd m1 @ !! aleqd j1 @ imeq2d (imeqd (Lsyl sx_indCong ,(pair* i (pair b n) refl)) (aneqd (Lsyl Teqeq1 ,m) (Lsyl Teqeq1 ,j))))))))))
		(def F local sxuRunQs ((dummy x set)) class
			#"{x | sxuRunQ (ws_fst (ws_fst (ws_snd x))) (ws_snd (ws_fst (ws_snd x))) (ws_fst x) (ws_fst (ws_snd (ws_snd x))) (ws_snd (ws_snd (ws_snd x)))}")
		(theorem F sxuRunQsAt ((B N I M J class)) #"ws_pr I (ws_pr (ws_pr B N) (ws_pr M J)) e. sxuRunQs -> sxuRunQ B N I M J"
			`(!! sx_abE x v (Lsyl sxuRunQC ,(run-tuple (run-eqs 'Lid)))))
		(theorem F sxuRunQsIn ((y set))
			#"sxuRunQ (ws_fst (ws_fst (ws_snd y))) (ws_snd (ws_fst (ws_snd y))) (ws_fst y) (ws_fst (ws_snd (ws_snd y))) (ws_snd (ws_snd (ws_snd y))) -> y ec. sxuRunQs"
			(lets ((o (λ (f g) `(Lsyl ,f ,g))) (f 'ws_fstEq) (s 'ws_sndEq))
				`(bi2i (ax_mp mEqId (!! indBeta x (Lsyl sxuRunQC ,(run-tuple
					(list f (o f (o f s)) (o s (o f s)) (o f (o s s)) (o s (o s s))))))))))
		(theorem F sxuRunQSeq ((B N I M J class)) #"ws_pr I (ws_pr (ws_pr B N) (ws_pr M J)) e. sxuRunQs -> sxrSeq J -> sxrSeq I"
			'(Lsyl anl (Lsyl (bi1i (!! sxuRunQAt m j)) sxuRunQsAt)))
		# of 2 digits in front of 2 sequences, that the values are equal, and so what is behind them
		(theorem F sxuDigitTwo ((B C D V W class))
			#"((xSet C /\ C = D) /\ (sxt_digit B C V /\ sxt_digit B D W)) -> V = W"
			`(Lsyl sxuDigitFun (iand (iand ,(fst 'anl) ,(fst 'anr)) (mpbird (Lsyl sxrDigitC (iand (iand ,refl ,(snd 'anl)) ,refl)) ,(snd 'anr)))))
		(theorem F sxuStopMore ((P B N I M J class) (Q wff)) #"sxuStop I -> sxuRunMore P B N I M J -> Q"
			`(Lcom12 (Lsyl
				,(el-ex '(c v i) (leaf `(sylc absurd (Lsyl (bi1i (!! sxuStopAt c i)) anl)
					,(ex '(c i) `(iand ,(snd 'anr) (Lsyl sxuDigitInner (iand (La1i xSetS) ,(snd (fst 'anr)))))))))
				(bi1i (!! sxuRunMoreAt c v i)))))
		(theorem F sxuRunMoreMore ((bound m j set) (B N I M J class))
			#"((pNat B /\ pNat N) /\ (sxrSeq J /\ sxrSeq j)) /\ (sxuRunMore sxuRunQs B N I M J /\ sxuRunMore (sxuOf sxt_runRule) B N I m j) -> M = m /\ J = j"
			(open `(Lsyl (bi1i (!! sxuRunMoreAt c v i)) ,(fst 'anr))
				(list '(c v i) (open `(Lsyl (bi1i (!! sxuRunMoreAt d w k)) ,(snd (snd (up 1))))
					(list '(d w k)
						(lets ((hyp (fst (up 2))) (hb (fst (fst hyp))) (hn (snd (fst hyp))) (hj (fst (snd hyp))) (hk (snd (snd hyp)))
								(a (at 2 1)) (b 'anr) (in-1 (fst (fst a))) (run-2 `(Lsyl sxuOfAt ,(fst (fst b))))
								(same `(sxuCons (sylc sxuRunQSeq ,in-1 ,hj) (sylc sxuRunSeq ,run-2 ,hk) ,(tr (sym (snd a)) (snd b))))
								(value `(Lsyl sxuDigitTwo (iand (iand (La1i xSetS) ,(fst same)) (iand ,(snd (fst a)) ,(snd (fst b))))))
								(nat-l `(sylc pAddNat (sylc pMulNat ,hb ,hn) (Lsyl sxuDigitNat (iand (La1i xSetS) ,(snd (fst a)))))))
							`(Lmpd
								(mpbird (Lsyl sx_indCong ,(pair* (snd same) (pair refl `(sylc pAddEq ,refl ,value)) refl)) ,run-2)
								(Lmpd ,hk @ Lsyl (!! eal j) @ Lsyl (!! eal m) @ Lmpd ,hj @ Lmpd ,nat-l @ Lmpd ,hb
									,(snd `(Lsyl (bi1i (!! sxuRunQAt m j)) (Lsyl sxuRunQsAt ,in-1)))))))))))
		(theorem F sxuRunStep ((B N I M J class)) #"sxuRunF sxuRunQs B N I M J -> sxuRunQ B N I M J"
			# the context: F, B and N naturals, J and j sequences, the 2nd run; and the cases of the 1st and the 2nd
			`(Lsyl (bi2i (!! sxuRunQAt m j)) (iand (!! sxuRunSeqF v i sxuRunQSeq)
				(exp @ exp @ exp @ !! iald m @ !! iald j @ exp @ exp
					,(let ((second `(Lsyl sxuRunInv ,(at 6 5))) (a (at 2 1)) (b 'anr))
						(open (up 5)
							(list '() (open second
								(list '() `(iand ,(to (fst (snd a)) (fst (snd b))) ,(to (snd (snd a)) (snd (snd b)))))
								(list '() `(sylc sxuStopMore ,(fst a) ,b))))
							(list '() (open second
								(list '() `(sylc sxuStopMore ,(fst b) ,a))
								(list '() `(Lsyl (!! sxuRunMoreMore m j) (iand
									(iand (iand ,(at 7 1) ,(at 7 2)) (iand ,(at 7 3) ,(at 7 4))) (iand ,a ,b))))))))))))
		(theorem F sxuRunFun ((bound m j set) (B N I M J class))
			#"((pNat B /\ pNat N) /\ (sxrSeq J /\ sxrSeq j)) /\ (sxt_run B N I M J /\ sxt_run B N I m j) -> M = m /\ J = j"
			(lets ((hyp 'anl)
					(all `(!! sx_indInd2 r y z @ exp @ Lsyl sxuRunQsIn @ Lsyl sxuRunStep @ Lsyl (!! sxuRunAt z) @ iand Lid ,run-all)))
				`(Lmpd ,(snd 'anr) @ Lmpd ,(snd (snd hyp)) @ Lsyl (!! eal j) @ Lsyl (!! eal m) @ Lmpd ,(fst (snd hyp)) @
					Lmpd ,(snd (fst hyp)) @ Lmpd ,(fst (fst hyp))
						,(snd `(Lsyl (bi1i (!! sxuRunQAt m j)) (Lsyl sxuRunQsAt (Lsyl ,all ,(fst 'anr))))))))

		# -- What is behind the `#` of a comment, in the same way

		(def F local sxuNoteLine ((I J class) (dummy c set)) wff #"E. c (sxt_lineEnd c /\ I = seq_cons c J)")
		(def F local sxuNoteMore ((P I J class) (dummy c i set)) wff
			#"E. c E. i ((ws_pr i J e. P /\ ~ sxt_lineEnd c) /\ I = seq_cons c i)")
		(def F local sxuNoteF ((P I J class)) wff #"(I = bytes_empty /\ J = bytes_empty) \/ sxuNoteLine I J \/ sxuNoteMore P I J")
		(theorem F sxuNoteLineAt ((bound c set) (I J class)) #"sxuNoteLine I J <-> E. c (sxt_lineEnd c /\ I = seq_cons c J)" 'biid)
		(theorem F sxuNoteMoreAt ((bound c i set) (P I J class))
			#"sxuNoteMore P I J <-> E. c E. i ((ws_pr i J e. P /\ ~ sxt_lineEnd c) /\ I = seq_cons c i)" 'biid)
		(theorem F sxuNoteAt ((bound z set) (r y set) (P I J class))
			#"(A. z (z es. r -> z ec. P) /\ iterEdge r y sxt_noteRule) /\ (I = ws_fst y /\ J = ws_snd y) -> sxuNoteF P I J"
			(lets ((is-i (tr (fst (snd (up 1))) (left (snd 'anr)))) (is-j (tr (snd (snd (up 1))) (right (snd 'anr)))))
				(open `(Lsyl (bi1i (!! sxrNoteAt c i j)) ,(snd 'anl))
					(list '() `(orld (orld (iand ,(tr (fst (snd (up 1))) (left 'anr)) ,(tr (snd (snd (up 1))) (right 'anr))))))
					(list '(c i) `(orld (orrd (Lsyl (bi2i (!! sxuNoteLineAt c)) ,(ex '(c)
						`(iand ,(fst 'anr) ,(tr is-i `(Lsyl seq_consCong ,(sym is-j)))))))))
					(list '(c i j) `(orrd (Lsyl (bi2i (!! sxuNoteMoreAt c i)) ,(ex '(c i)
						`(iand (iand (sylc xElL ,(pair refl (sym is-j)) (sylc (!! sxuSub z) ,(fst (fst (up 1))) ,(fst (fst 'anr)))) ,(snd (fst 'anr)))
							,is-i))))))))
		(theorem F sxuNoteMono () #"sx_mono sxt_noteRule" (mono '(!! sxrNoteAt c i j) '(() 0) '((c i) 0) '((c i j) 1)))
		(theorem F sxuNoteInv ((I J class)) #"sx_ind sxt_noteRule (ws_pr I J) -> sxuNoteF (sxuOf sxt_noteRule) I J"
			`(!! sxuInv x j z sxuNoteMono (Lsyl (!! sxuNoteAt z) (iand anl (iand ,(sym (left 'anr)) ,(sym (right 'anr)))))))
		(theorem F sxuNoteSeqF ((bound i set) (P I J class) (h #"ws_pr i J e. P -> sxrSeq J -> sxrSeq i"))
			#"sxuNoteF P I J -> sxrSeq J -> sxrSeq I"
			(let ((before (λ (at names seq)
						`(Lsyl ,(el-ex names `(exp @ mpbird (Lsyl sxrSeqC ,(snd 'anl)) @ sylc sxrSeqCons (La1i xSetS) ,seq)) (bi1i (!! ,@at))))))
				`(eori (eori (exp (mpbird (Lsyl sxrSeqC ,(fst 'anl)) (La1i sxrSeq0))) ,(before '(sxuNoteLineAt c) '(c) 'anr))
					,(before '(sxuNoteMoreAt c i) '(c i) `(sylc h ,(fst (fst 'anl)) anr)))))
		(def F local sxuNoteSeqs ((dummy x set)) class #"{x | sxrSeq (ws_snd x) -> sxrSeq (ws_fst x)}")
		(theorem F sxuNoteSeqsAt ((I J class)) #"ws_pr I J e. sxuNoteSeqs -> sxrSeq J -> sxrSeq I"
			`(!! sx_abE x v (imeqd (Lsyl sxrSeqC ,(right 'Lid)) (Lsyl sxrSeqC ,(left 'Lid)))))
		(theorem F sxuNoteSeqsIn ((y set)) #"(sxrSeq (ws_snd y) -> sxrSeq (ws_fst y)) -> y ec. sxuNoteSeqs"
			'(bi2i (ax_mp mEqId (!! indBeta x (imeqd (Lsyl sxrSeqC ws_sndEq) (Lsyl sxrSeqC ws_fstEq))))))
		(define note-all `(iand ,refl ,refl))
		(theorem F sxuNoteSeq ((I J class)) #"sx_ind sxt_noteRule (ws_pr I J) -> sxrSeq J -> sxrSeq I"
			`(Lsyl sxuNoteSeqsAt (!! sx_indInd2 r y z @ exp @ Lsyl sxuNoteSeqsIn @
				Lsyl (!! sxuNoteSeqF i sxuNoteSeqsAt) @ Lsyl (!! sxuNoteAt z) @ iand Lid ,note-all)))

		(def F local sxuNoteQ ((I J class) (dummy j set)) wff
			#"(sxrSeq J -> sxrSeq I) /\ (sxrSeq J -> A. j (sxrSeq j -> sx_ind sxt_noteRule (ws_pr I j) -> J = j))")
		(theorem F sxuNoteQAt ((bound j set) (I J class))
			#"sxuNoteQ I J <-> (sxrSeq J -> sxrSeq I) /\ (sxrSeq J -> A. j (sxrSeq j -> sx_ind sxt_noteRule (ws_pr I j) -> J = j))" 'biid)
		(theorem F sxuNoteQC ((I J K L class)) #"I = K /\ J = L -> (sxuNoteQ I J <-> sxuNoteQ K L)"
			`(aneqd (imeqd (Lsyl sxrSeqC anr) (Lsyl sxrSeqC anl)) (imeqd (Lsyl sxrSeqC anr)
				(!! aleqd j @ imeq2d (imeqd (Lsyl sx_indCong ,(pair 'anl refl)) (Lsyl Teqeq1 anr))))))
		(def F local sxuNoteQs ((dummy x set)) class #"{x | sxuNoteQ (ws_fst x) (ws_snd x)}")
		(theorem F sxuNoteQsAt ((I J class)) #"ws_pr I J e. sxuNoteQs -> sxuNoteQ I J"
			`(!! sx_abE x v (Lsyl sxuNoteQC (iand ,(left 'Lid) ,(right 'Lid)))))
		(theorem F sxuNoteQsIn ((y set)) #"sxuNoteQ (ws_fst y) (ws_snd y) -> y ec. sxuNoteQs"
			'(bi2i (ax_mp mEqId (!! indBeta x (Lsyl sxuNoteQC (iand ws_fstEq ws_sndEq))))))
		(theorem F sxuNoteQSeq ((I J class)) #"ws_pr I J e. sxuNoteQs -> sxrSeq J -> sxrSeq I"
			'(Lsyl anl (Lsyl (bi1i (!! sxuNoteQAt j)) sxuNoteQsAt)))
		(theorem F sxuNoteStep ((I J class)) #"sxuNoteF sxuNoteQs I J -> sxuNoteQ I J"
			# the context: F, J and j sequences, the 2nd note; and the cases A of the 1st and B of the 2nd
			(lets ((hj (at 5 1)) (hk (at 5 2)) (a (at 2 1)) (b 'anr)
					(cases (λ (p c i empty line more)
						(el p `(eori (eori ,(leaf empty) (Lsyl ,(el-ex (list c) (leaf line)) (bi1i (!! sxuNoteLineAt ,c))))
							(Lsyl ,(el-ex (list c i) (leaf more)) (bi1i (!! sxuNoteMoreAt ,c ,i)))))))
					(no (λ (more empty) `(sylc absurd (La1i (sxrConsNe xSetS)) ,(tr (sym (snd more)) (fst empty)))))
					(in-a (fst (fst a))) (run-b `(Lsyl sxuOfAt ,(fst (fst b))))
					(seq-a `(sylc sxuNoteQSeq ,in-a ,hj)) (seq-b `(sylc sxuNoteSeq ,run-b ,hk))
					(same (λ (seq-a seq-b) `(sxuCons ,seq-a ,seq-b ,(tr (sym (snd a)) (snd b)))))
					(second (λ (empty line more) (cases `(Lsyl sxuNoteInv ,(at 4 3)) 'd 'k empty line more)))
					(step (cases (up 3) 'c 'i
						(second (to (snd a) (snd b)) (no b a) (no b a))
						(second (no a b) (snd (same hj hk))
							`(sylc absurd ,(snd (fst b)) (mpbid (Lsyl sxrLineEndC ,(fst (same hj seq-b))) ,(fst a))))
						(second (no a b)
							`(sylc absurd ,(snd (fst a)) (mpbird (Lsyl sxrLineEndC ,(fst (same seq-a hk))) ,(fst b)))
							`(Lmpd (mpbird (Lsyl sx_indCong ,(pair (snd (same seq-a seq-b)) refl)) ,run-b)
								(Lmpd ,hk @ Lsyl (!! eal j) @ Lmpd ,hj ,(snd `(Lsyl (bi1i (!! sxuNoteQAt j)) (Lsyl sxuNoteQsAt ,in-a)))))))))
				`(Lsyl (bi2i (!! sxuNoteQAt j)) (iand (!! sxuNoteSeqF i sxuNoteQSeq) (exp @ !! iald j @ exp @ exp ,step)))))
		(theorem F sxuNoteOf ((bound c k set) (I J class))
			#"sxt_note I J <-> sx_ind sxt_noteRule (ws_pr I J) /\ A. c A. k (I = seq_cons c k -> c = sxt_space \/ sxt_lineEnd c)" 'biid)
		(theorem F sxuNoteInd ((I J class)) #"sxt_note I J -> sx_ind sxt_noteRule (ws_pr I J)" '(Lsyl anl (bi1i (!! sxuNoteOf c k))))
		(theorem F sxuNoteFun ((bound j set) (I J class)) #"(sxrSeq J /\ sxrSeq j) /\ (sxt_note I J /\ sxt_note I j) -> J = j"
			(lets ((all `(!! sx_indInd2 r y z @ exp @ Lsyl sxuNoteQsIn @ Lsyl sxuNoteStep @ Lsyl (!! sxuNoteAt z) @ iand Lid ,note-all)))
				`(Lmpd (Lsyl sxuNoteInd ,(snd 'anr)) @ Lmpd ,(snd 'anl) @ Lsyl (!! eal j) @ Lmpd ,(fst 'anl)
					,(snd `(Lsyl (bi1i (!! sxuNoteQAt j)) (Lsyl sxuNoteQsAt (Lsyl ,all (Lsyl sxuNoteInd ,(fst 'anr)))))))))

		# -- Names and numerals

		(theorem F sxuConsC
			((G wff) (C D K L class) (hc #"G -> xSet C") (hd #"G -> xSet D") (hk #"G -> sxrSeq K") (hl #"G -> sxrSeq L")
				(e #"G -> seq_cons C K = seq_cons D L"))
			#"G -> C = D /\ K = L"
			(gets 0 '((c hc) (d hd)) (let ((is `(sxuCons (Lsyl hk ,(up 2)) (Lsyl hl ,(up 2))
						,(to `(mEqTrd (Lsyl seq_consCongX ,(at 2 1)) (Lsyl e ,(up 2))) `(Lsyl seq_consCongX ,(at 2 2))))))
				`(iand ,(to (tr (sym (at 2 1)) (fst is)) (sym (at 2 2))) ,(snd is)))))
		(theorem F sxuNatFun ((X Y N M class)) #"((sx_isNat X /\ natv X = N) /\ (sx_isNat Y /\ natv Y = M)) /\ N = M -> X = Y"
			(let ((x (fst 'anl)) (y (snd 'anl)))
				`(sxn_syl3 natvInj ,(fst x) ,(fst y) ,(tr (snd x) (to 'anr (snd y))))))
		(theorem F sxuDigitsFun ((bound m j set) (B C V W K N J class))
			#"((xSet C /\ pNat B) /\ (sxrSeq J /\ sxrSeq j)) /\ ((sxt_digit B C V /\ sxt_run B V K N J) /\ (sxt_digit B C W /\ sxt_run B W K m j)) -> N = m /\ J = j"
			(lets ((set (fst (fst 'anl))) (a (fst 'anr)) (b (snd 'anr)) (v `(Lsyl sxuDigitFun (iand (iand ,set ,(fst a)) ,(fst b)))))
				`(Lsyl (!! sxuRunFun m j) (iand
					(iand (iand ,(snd (fst 'anl)) (Lsyl sxuDigitNat (iand ,set ,(fst a)))) ,(snd 'anl))
					(iand ,(snd a) (mpbird (Lsyl sx_indCong ,(pair* refl (pair refl v) refl)) ,(snd b)))))))
		(def F local sxuDigits ((B C K N J class) (dummy v set)) wff #"E. v (sxt_digit B C v /\ sxt_run B v K N J)")
		(theorem F sxuDigitsAt ((bound v set) (B C K N J class)) #"sxuDigits B C K N J <-> E. v (sxt_digit B C v /\ sxt_run B v K N J)" 'biid)
		(theorem F sxuDigitsC ((B C K N J D L class)) #"C = D /\ K = L -> (sxuDigits B C K N J <-> sxuDigits B D L N J)"
			`(!! exeqd v (aneqd (Lsyl sxrDigitC (iand (iand ,refl anl) ,refl)) (Lsyl sx_indCong ,(pair* 'anr refl refl refl)))))
		(theorem F sxuDigitsSeq ((B C K N J class)) #"sxuDigits B C K N J -> sxrSeq J -> sxrSeq K"
			'(Lsyl (!! eex v (Lsyl sxuRunSeq anr)) (bi1i (!! sxuDigitsAt v))))
		(theorem F sxuDigitsOne ((bound m j set) (B C K N J class))
			#"((xSet C /\ pNat B) /\ (sxrSeq J /\ sxrSeq j)) /\ (sxuDigits B C K N J /\ sxuDigits B C K m j) -> N = m /\ J = j"
			(open `(Lsyl (bi1i (!! sxuDigitsAt v)) ,(fst 'anr))
				(list '(v) (open `(Lsyl (bi1i (!! sxuDigitsAt w)) ,(snd (snd (up 1))))
					(list '(w) `(Lsyl (!! sxuDigitsFun m j) (iand ,(fst (up 2)) (iand ,(at 2 1) anr))))))))

		(def F local sxuAtomF ((I X J C K N Y class)) wff
			#"(sx_isNat Y /\ natv Y = N) /\ ((I = seq_cons C K /\ (sxt_letter C /\ (sxt_run u100 C K N J /\ X = sx_dName Y))) \/ (I = seq_cons C K /\ (sxt_decimal C /\ (sxuDigits (Tb0 (Tb1 (Tb0 u1))) C K N J /\ X = sx_dNumber Y))) \/ (I = seq_cons sxt_hash (seq_cons sxt_x (seq_cons C K)) /\ (sxuDigits u10 C K N J /\ X = sx_dNumber Y)))")
		(theorem F sxuAtomAt ((bound c k n x set) (I X J class)) #"sxt_atom I X J <-> E. c E. k E. n E. x sxuAtomF I X J c k n x" 'biid)
		(define set '(La1i xSetS))
		(define letter '(or (or (in 97 122) (in 65 90)) (= 95)))
		(define decimal '(in 48 57))
		(define (octet-set n) `(La1i ,(num-set n)))
		# the parts of a case T of an atom with the proof A: that its 1st octet is a set, that what is behind is a sequence, the equation
		# of the text, and the digits. HJ : J is a sequence
		(define (atom-parts t a hj)
			(if (eq? t 'hex)
				(lets ((run (fst (snd a))) (seq `(sylc sxuDigitsSeq ,run ,hj)))
					(values (octet-set 35) `(sylc sxrSeqCons ,(octet-set 120) (sylc sxrSeqCons ,set ,seq)) (fst a) run seq))
				(lets ((run (fst (snd (snd a)))) (seq `(sylc ,(if (eq? t 'letter) 'sxuRunSeq 'sxuDigitsSeq) ,run ,hj)))
					(values set seq (fst a) run seq))))
		(theorem F sxuAtomTwo ((bound m j set) (I X Y J class) (c k n x d l z set))
			#"(sxrSeq J /\ sxrSeq j) /\ (sxuAtomF I X J c k n x /\ sxuAtomF I Y j d l m z) -> X = Y /\ J = j"
			(lets ((hyp (up 2)) (hj (fst (fst hyp))) (hk (snd (fst hyp))) (atom-1 (fst (snd hyp))) (atom-2 (snd (snd hyp))) (a (at 2 1)) (b 'anr)
					# the end, from N = M /\ J = j, for the constructor with the congruence CON
					(end (λ (con value both)
						`(iand ,(tr (value a) (to `(Lsyl ,con (Lsyl sxuNatFun (iand (iand ,(fst atom-1) ,(fst atom-2)) ,(fst both)))) (value b)))
							,(snd both))))
					(digits-end (λ (base set-c value same run-a run-b)
						(end 'sx_dNumber_eq value
							`(Lsyl (!! sxuDigitsOne m j) (iand (iand (iand ,set-c (La1i ,(nat base))) ,(fst hyp))
								(iand ,run-a (mpbird (Lsyl sxuDigitsC ,same) ,run-b)))))))
					(case-2 (λ (t u)
						(lets ((sa ka ea ra qa (atom-parts t a hj)) (sb kb eb rb qb (atom-parts u b hk))
								(same `(sxuConsC ,sa ,sb ,ka ,kb ,(tr (sym ea) eb))) (oct (fst same))
								(is (λ (t p) (fst (snd p)))) (tree (λ (t) (if (eq? t 'letter) letter decimal)))
								(cong (λ (t) (if (eq? t 'letter) 'sxrLetterC 'sxrDecimalC))))
							(cond
								((and (eq? t 'letter) (eq? u 'letter))
									(end 'sx_dName_eq (λ (p) (snd (snd (snd p))))
										`(Lsyl (!! sxuRunFun m j) (iand (iand (iand (La1i ,(nat 256)) (sylc sxuLetterNat ,set ,(is t a))) ,(fst hyp))
											(iand ,ra (mpbird (Lsyl sx_indCong ,(pair* (snd same) (pair refl oct) refl)) ,rb))))))
								((and (eq? t 'hex) (eq? u 'hex))
									(lets ((x (octet-set 120)) (more (λ (q) `(sylc sxrSeqCons ,set ,q)))
											(tail `(sxuConsC ,x ,x ,(more qa) ,(more qb) ,(snd same))))
										(digits-end 16 set (λ (p) (snd (snd p))) `(sxuCons ,qa ,qb ,(snd tail)) ra rb)))
								((eq? t u) (digits-end 10 set (λ (p) (snd (snd (snd p)))) same ra rb))
								((eq? u 'hex) (clash (tree t) '(= 35) (is t a) oct #false))
								((eq? t 'hex) (clash (tree u) '(= 35) `(mpbird (Lsyl ,(cong u) ,oct) ,(is u b)) refl #false))
								(else (clash (tree t) (tree u) (is t a) `(mpbird (Lsyl ,(cong u) ,oct) ,(is u b))
									`(sylc ,(if (eq? t 'letter) 'sxuLetterNat 'sxuDecimalNat) ,set ,(is t a))))))))
					(shapes '(letter decimal hex)))
				(apply open (cons (snd (fst 'anr))
					(map (λ (t) (list '() (apply open (cons (snd (snd (snd (up 1)))) (map (λ (u) (list '() (case-2 t u))) shapes))))) shapes)))))
		(theorem F sxuAtomFun ((bound j set) (I X Y J class))
			#"(sxrSeq J /\ sxrSeq j) /\ (sxt_atom I X J /\ sxt_atom I Y j) -> X = Y /\ J = j"
			(open `(Lsyl (bi1i (!! sxuAtomAt c k n x)) ,(fst 'anr))
				(list '(c k n x) (open `(Lsyl (bi1i (!! sxuAtomAt d l m z)) ,(snd (snd (up 1))))
					(list '(d l m z) `(Lsyl (!! sxuAtomTwo m j) (iand ,(fst (up 2)) (iand ,(at 2 1) anr))))))))
		(theorem F sxuAtomWhole ((I X Y class)) #"sxt_atom I X bytes_empty /\ sxt_atom I Y bytes_empty -> X = Y"
			(gets 0 '((j (La1i (ax_mp sxrSeq0 sxrSeqSet))))
				(let ((seq '(La1i sxrSeq0)) (is (sym 'anr)))
					(fst `(Lsyl (!! sxuAtomFun j) (iand (iand ,seq (mpbid (Lsyl sxrSeqC ,is) ,seq))
						(iand ,(fst 'anl) (mpbid (Lsyl sxrAtomC (iand ,note-all ,is)) ,(snd 'anl)))))))))
		(theorem F sxuAtomSeq ((I X J class)) #"sxt_atom I X J -> sxrSeq J -> sxrSeq I"
			`(exp ,(open `(Lsyl (bi1i (!! sxuAtomAt c k n x)) anl)
				(list '(c k n x) (apply open (cons (snd 'anr)
					(map
						(λ (t) (list '() (lets ((c seq e run q (atom-parts t 'anr (snd (up 2)))))
							`(mpbird (Lsyl sxrSeqC ,e) (sylc sxrSeqCons ,c ,seq)))))
						'(letter decimal hex))))))))
		(theorem F sxuMarkFun ((C X Y class)) #"sxt_mark C X /\ sxt_mark C Y -> X = Y"
			(let ((marks '((39 . 44) . 96)))
				(define (cases p k)
					(cases* p (k 39 'anr 1) (cases* 'anr (k 44 'anr 2) (k 96 'anr 2))))
				(cases 'anl (λ (m a d) (cases (snd (up d)) (λ (n b e)
					(let ((a (downs e a)))
						(if (= m n) `(Lsyl sxuAtomWhole (iand ,(snd a) ,(snd b))) (not= m n (fst a) (fst b))))))))))

		# -- How a text starts: 1 a `)` or nothing, 2 white space, 3 a comment, 4 a name or a numeral, 5 a list, 6 a mark

		(def F local sxuHex ((K class) (dummy l set)) wff #"E. l K = seq_cons sxt_x l")
		(theorem F sxuHexAt ((bound l set) (K class)) #"sxuHex K <-> E. l K = seq_cons sxt_x l" 'biid)
		(def F local sxuKind ((N C K class)) wff
			#"(N = u1 /\ C = sxt_close) \/ (N = Tb0 u1 /\ (C = sxt_tab \/ (C = sxt_space \/ sxt_lineEnd C))) \/ (N = Tb1 u1 /\ (C = sxt_hash /\ ~ sxuHex K)) \/ (N = Tb0 (Tb0 u1) /\ ((sxt_letter C \/ sxt_decimal C) \/ (C = sxt_hash /\ sxuHex K))) \/ (N = Tb1 (Tb0 u1) /\ C = sxt_open) \/ (N = Tb0 (Tb1 u1) /\ (C = sxt_tick \/ (C = sxt_comma \/ C = sxt_back)))")
		(define kinds
			`((1 = 41) (2 or (= 9) (or (= 32) (or (= 10) (= 13)))) (3 fst (= 35)) (4 or (or ,letter ,decimal) (fst (= 35))) (5 = 40)
				(6 or (= 39) (or (= 44) (= 96)))))
		(theorem F sxuKindFun ((N M C K class)) #"sxuKind N C K /\ sxuKind M C K -> N = M"
			(lets ((a (at 2 1)) (b 'anr)
					(hash (λ (note atom) # both start with `#`
						(cases* (snd atom) (clash `(or ,letter ,decimal) '(= 35) 'anr (down (fst (snd note))) #false)
							`(sylc absurd ,(down (snd (snd note))) ,(snd 'anr)))))
					(pair (λ (s t)
						(let ((m (car s)) (n (car t)))
							(cond
								((= m n) (to (fst a) (fst b))) ((and (= m 3) (= n 4)) (hash a b)) ((and (= m 4) (= n 3)) (hash b a))
								(else (clash (cdr s) (cdr t) (snd a) (snd b) #false)))))))
				(apply open (cons 'anl
					(map (λ (s) (list '() (apply open (cons (snd (up 1)) (map (λ (t) (list '() (pair s t))) kinds))))) kinds)))))
		(theorem F sxuKindC ((N C K D L class)) #"C = D /\ K = L -> (sxuKind N C K <-> sxuKind N D L)"
			(let ((hex '(!! exeqd l (Lsyl Teqeq1 anr))) (c '(Lsyl Teqeq1 anl)))
				`(oreqd (oreqd (oreqd (oreqd (oreqd (aneq2d ,c) (aneq2d (Lsyl sxrBlankC anl))) (aneq2d (aneqd ,c (noteqd ,hex))))
					(aneq2d (oreqd (oreqd (Lsyl sxrLetterC anl) (Lsyl sxrDecimalC anl)) (aneqd ,c ,hex)))) (aneq2d ,c)) (aneq2d (oreqd ,c (oreqd ,c ,c))))))
		(def F local sxuStarts ((N I class) (dummy c k set)) wff
			#"(N = u1 /\ I = bytes_empty) \/ E. c E. k ((sxrSeq k /\ I = seq_cons c k) /\ sxuKind N c k)")
		(theorem F sxuStartsAt ((bound c k set) (N I class))
			#"sxuStarts N I <-> (N = u1 /\ I = bytes_empty) \/ E. c E. k ((sxrSeq k /\ I = seq_cons c k) /\ sxuKind N c k)" 'biid)
		(theorem F sxuStartsC ((N I J class)) #"I = J -> (sxuStarts N I <-> sxuStarts N J)"
			'(oreqd (aneq2d Teqeq1) (!! exeqd c (!! exeqd k (aneq1d (aneq2d Teqeq1))))))
		(theorem F sxuStartsIn
			((G wff) (N C K I class) (hc #"G -> xSet C") (hk #"G -> sxrSeq K") (e #"G -> I = seq_cons C K") (h #"G -> sxuKind N C K"))
			#"G -> sxuStarts N I"
			(gets 0 '((c hc) (k (Lsyl sxrSeqSet hk)))
				`(Lsyl (bi2i (!! sxuStartsAt c k)) (orrd ,(ex '(c k)
					`(iand (iand (mpbird (Lsyl sxrSeqC ,(at 2 2)) (Lsyl hk ,(up 2)))
							,(to `(Lsyl e ,(up 2)) `(mEqTrd (Lsyl seq_consCongX ,(at 2 1)) (Lsyl seq_consCong ,(at 2 2)))))
						(mpbird (Lsyl sxuKindC (iand ,(at 2 1) ,(at 2 2))) (Lsyl h ,(up 2)))))))))
		(theorem F sxuStartsFun ((N M I class)) #"sxuStarts N I /\ sxuStarts M I -> N = M"
			(lets ((a (at 2 1)) (b 'anr) (no (λ (more empty) `(sylc absurd (La1i (sxrConsNe xSetS)) ,(tr (sym (snd (fst more))) (snd empty))))))
				(open '(Lsyl (bi1i (!! sxuStartsAt c k)) anl)
					(list '() (open `(Lsyl (bi1i (!! sxuStartsAt d l)) ,(snd (up 1)))
						(list '() (to (fst a) (fst b)))
						(list '(d l) (no b a))))
					(list '(c k) (open `(Lsyl (bi1i (!! sxuStartsAt d l)) ,(snd (up 1)))
						(list '() (no a b))
						(list '(d l) `(Lsyl sxuKindFun (iand ,(snd a) (mpbird
							(Lsyl sxuKindC (sxuCons ,(fst (fst a)) ,(fst (fst b)) ,(tr (sym (snd (fst a))) (snd (fst b))))) ,(snd b))))))))))
		(define (kind n p) (nth-or (- n 1) 6 `(iand ,refl ,p)))
		(theorem F sxuNoteHex ((K I class)) #"sxt_note K I -> ~ sxuHex K"
			`(Lsyl inot (exp ,(open '(Lsyl (bi1i (!! sxuHexAt l)) anr)
				(list '(l) (gets 0 `((c ,(octet-set 120)))
					(clash '(= 120) '(or (= 32) (or (= 10) (= 13))) 'anr
						`(Lmpd ,(to (at 2 1) '(Lsyl seq_consCongX anr))
							(Lsyl (!! eal l) (Lsyl (!! eal c) ,(snd `(Lsyl (bi1i (!! sxuNoteOf c l)) ,(fst (up 2)))))))
						#false)))))))
		(theorem F sxuAtomStarts ((I X J class)) #"sxt_atom I X J -> sxrSeq J -> sxuStarts (Tb0 (Tb0 u1)) I"
			`(exp ,(open `(Lsyl (bi1i (!! sxuAtomAt c k n x)) anl)
				(list '(c k n x) (apply open (cons (snd 'anr)
					(map
						(λ (t) (list '() (lets ((c seq e run q (atom-parts t 'anr (snd (up 2)))))
							`(sxuStartsIn ,c ,seq ,e ,(kind 4
								(case t
									((letter) `(orld (orld ,(fst (snd 'anr)))))
									((decimal) `(orld (orrd ,(fst (snd 'anr)))))
									(else `(orrd (iand ,refl (Lsyl (bi2i (!! sxuHexAt l))
										(!! sxrPut l (sylc sxrSetCons ,set ,q) (Lsyl seq_consCong ,(sym 'anr)))))))))))))
						'(letter decimal hex))))))))
		(theorem F sxuMarkOctet ((C W class)) #"sxt_mark C W -> C = sxt_tick \/ (C = sxt_comma \/ C = sxt_back)"
			'(Lmpd Lid (orimd (La1i anl) (orimd (La1i anl) (La1i anl)))))

		# -- The datums

		(def F local sxuDatumsF ((P I D J class) (dummy c d e i k x set)) wff
			#"(sxrSeq I /\ (D = sx_dNil /\ J = I)) \/ E. c E. i ((ws_pr i (ws_pr D J) e. P /\ (c = sxt_tab \/ (c = sxt_space \/ sxt_lineEnd c))) /\ I = seq_cons c i) \/ E. k E. i ((ws_pr i (ws_pr D J) e. P /\ sxt_note k i) /\ I = seq_cons sxt_hash k) \/ E. x E. i E. d ((ws_pr i (ws_pr d J) e. P /\ sxt_atom I x i) /\ D = sx_dPair x d) \/ E. k E. e E. i E. d ((ws_pr k (ws_pr e (seq_cons sxt_close i)) e. P /\ ws_pr i (ws_pr d J) e. P) /\ (I = seq_cons sxt_open k /\ D = sx_dPair e d)) \/ E. c E. x E. i E. e E. d ((ws_pr i (ws_pr (sx_dPair e d) J) e. P /\ sxt_mark c x) /\ (I = seq_cons c i /\ D = sx_dPair (sx_dPair x (sx_dPair e sx_dNil)) d))")
		(theorem F sxuDatumsFAt ((bound c d e i k x set) (P I D J class))
			#"sxuDatumsF P I D J <-> (sxrSeq I /\ (D = sx_dNil /\ J = I)) \/ E. c E. i ((ws_pr i (ws_pr D J) e. P /\ (c = sxt_tab \/ (c = sxt_space \/ sxt_lineEnd c))) /\ I = seq_cons c i) \/ E. k E. i ((ws_pr i (ws_pr D J) e. P /\ sxt_note k i) /\ I = seq_cons sxt_hash k) \/ E. x E. i E. d ((ws_pr i (ws_pr d J) e. P /\ sxt_atom I x i) /\ D = sx_dPair x d) \/ E. k E. e E. i E. d ((ws_pr k (ws_pr e (seq_cons sxt_close i)) e. P /\ ws_pr i (ws_pr d J) e. P) /\ (I = seq_cons sxt_open k /\ D = sx_dPair e d)) \/ E. c E. x E. i E. e E. d ((ws_pr i (ws_pr (sx_dPair e d) J) e. P /\ sxt_mark c x) /\ (I = seq_cons c i /\ D = sx_dPair (sx_dPair x (sx_dPair e sx_dNil)) d))"
			'biid)
		(theorem F sxuDatumsAt ((bound z set) (r y set) (P I D J class))
			#"(A. z (z es. r -> z ec. P) /\ iterEdge r y sxt_datumsRule) /\ (I = ws_fst y /\ (D = ws_fst (ws_snd y) /\ J = ws_snd (ws_snd y))) -> sxuDatumsF P I D J"
			(lets ((parts (snd (up 1))) (eq (snd 'anr))
					(is-i (tr (fst parts) (left eq))) (is-d (tr (fst (snd parts)) (left (right eq)))) (is-j (tr (snd (snd parts)) (right (right eq))))
					(mem (λ (p d) `(sylc xElL ,(pair* refl d (sym is-j)) (sylc (!! sxuSub z) ,(fst (fst (up 1))) ,p))))
					(one (λ (d) (mem (fst (fst 'anr)) d))) (more (snd (fst 'anr)))
					(rule (λ (n names into body)
						(list names `(Lsyl (bi2i (!! sxuDatumsFAt c d e i k x)) ,(nth-or (- n 1) 6 (ex into body)))))))
				(open `(Lsyl (bi1i (!! sxrDatumsAt c d e i j k n x)) ,(snd 'anl))
					(rule 1 '(i) '() `(iand (mpbird (Lsyl sxrSeqC ,is-i) ,(fst 'anr)) (iand ,is-d ,(to is-j is-i))))
					(rule 2 '(c i d j) '(c i) `(iand (iand ,(one (sym is-d)) ,more) ,is-i))
					(rule 3 '(k i d j) '(k i) `(iand (iand ,(one (sym is-d)) ,more) ,is-i))
					(rule 4 '(k x i d j) '(x i d)
						`(iand (iand ,(one refl) (mpbird (Lsyl sxrAtomC (iand (iand ,is-i ,refl) ,refl)) ,more)) ,is-d))
					(rule 5 '(k e i d j) '(k e i d)
						`(iand (iand (sylc (!! sxuSub z) ,(fst (fst (up 1))) ,(fst (fst 'anr))) ,(mem more refl)) (iand ,is-i ,is-d)))
					(rule 6 '(c x i e d j) '(c x i e d) `(iand (iand ,(one refl) ,more) (iand ,is-i ,is-d))))))
		(theorem F sxuDatumsMono () #"sx_mono sxt_datumsRule"
			(mono '(!! sxrDatumsAt c d e i j k n x) '((i) 0) '((c i d j) 1) '((k i d j) 1) '((k x i d j) 1) '((k e i d j) 2) '((c x i e d j) 1)))
		(theorem F sxuDatumsInv ((I D J class)) #"sxt_datums I D J -> sxuDatumsF (sxuOf sxt_datumsRule) I D J"
			`(!! sxuInv x j z sxuDatumsMono (Lsyl (!! sxuDatumsAt z)
				(iand anl (iand ,(sym (left 'anr)) (iand ,(sym (left (right 'anr))) ,(sym (right (right 'anr)))))))))

		# only sequences are read and left
		(def F local sxuDatumsSeqs ((dummy x set)) class #"{x | sxrSeq (ws_fst x) /\ sxrSeq (ws_snd (ws_snd x))}")
		(theorem F sxuDatumsSeqsAt ((I D J class)) #"ws_pr I (ws_pr D J) e. sxuDatumsSeqs -> sxrSeq I /\ sxrSeq J"
			`(!! sx_abE x v (aneqd (Lsyl sxrSeqC ,(left 'Lid)) (Lsyl sxrSeqC ,(right (right 'Lid))))))
		(theorem F sxuDatumsSeqsOf ((y set)) #"y ec. sxuDatumsSeqs <-> sxrSeq (ws_fst y) /\ sxrSeq (ws_snd (ws_snd y))"
			'(ax_mp mEqId (!! indBeta x (aneqd (Lsyl sxrSeqC ws_fstEq) (Lsyl sxrSeqC (Lsyl ws_sndEq ws_sndEq))))))
		(theorem F sxuSubC ((bound z set) (P Q T class) (h #"z ec. P -> z ec. Q")) #"T e. P -> T e. Q"
			'(Lsyl (bi2i (!! df_clel z)) (Lsyl (!! eximi z (ax_mp h anim2)) (bi1i (!! df_clel z)))))
		(theorem F sxuDatumsSeqF ((bound z set) (P I D J class) (h #"z ec. P -> z ec. sxuDatumsSeqs"))
			#"sxuDatumsF P I D J -> sxrSeq I /\ sxrSeq J"
			(lets ((of (λ (p) `(Lsyl sxuDatumsSeqsAt (Lsyl (!! sxuSubC z h) ,p)))) (one (of (fst (fst 'anr)))) (two (of (snd (fst 'anr))))
					(starts (λ (e c s j) `(iand (mpbird (Lsyl sxrSeqC ,e) (sylc sxrSeqCons ,c ,s)) ,j))))
				(open '(Lsyl (bi1i (!! sxuDatumsFAt c d e i k x)) Lid)
					(list '() `(iand ,(fst 'anr) (mpbird (Lsyl sxrSeqC ,(snd (snd 'anr))) ,(fst 'anr))))
					(list '(c i) (starts (snd 'anr) set (fst one) (snd one)))
					(list '(k i) (starts (snd 'anr) (octet-set 35) `(sylc sxuNoteSeq (Lsyl sxuNoteInd ,(snd (fst 'anr))) ,(fst one)) (snd one)))
					(list '(x i d) `(iand (sylc sxuAtomSeq ,(snd (fst 'anr)) ,(fst one)) ,(snd one)))
					(list '(k e i d) (starts (fst (snd 'anr)) (octet-set 40) (fst one) (snd two)))
					(list '(c x i e d) (starts (fst (snd 'anr)) set (fst one) (snd one))))))
		(define datums-all `(iand ,refl (iand ,refl ,refl)))
		(theorem F sxuDatumsSeq ((I D J class)) #"sxt_datums I D J -> sxrSeq I /\ sxrSeq J"
			`(Lsyl sxuDatumsSeqsAt (!! sx_indInd2 r y z @ exp @ Lsyl (bi2i sxuDatumsSeqsOf) @
				Lsyl (!! sxuDatumsSeqF z Lid) @ Lsyl (!! sxuDatumsAt z) @ iand Lid ,datums-all)))

		# up to an end, the datums and what is left are functions of the text
		(def F local sxuDatumsQ ((I D J class) (dummy d j set)) wff
			#"(sxrSeq I /\ sxrSeq J) /\ (sxuStarts u1 J -> A. d A. j (sxuStarts u1 j -> sxt_datums I d j -> D = d /\ J = j))")
		(theorem F sxuDatumsQAt ((bound d j set) (I D J class))
			#"sxuDatumsQ I D J <-> (sxrSeq I /\ sxrSeq J) /\ (sxuStarts u1 J -> A. d A. j (sxuStarts u1 j -> sxt_datums I d j -> D = d /\ J = j))"
			'biid)
		(theorem F sxuDatumsQC ((I D J K E L class)) #"I = K /\ (D = E /\ J = L) -> (sxuDatumsQ I D J <-> sxuDatumsQ K E L)"
			(lets ((d (fst 'anr)) (j (snd 'anr)))
				`(aneqd (aneqd (Lsyl sxrSeqC anl) (Lsyl sxrSeqC ,j)) (imeqd (Lsyl sxuStartsC ,j)
					(!! aleqd d1 @ !! aleqd j1 @ imeq2d (imeqd (Lsyl sx_indCong ,(pair 'anl refl)) (aneqd (Lsyl Teqeq1 ,d) (Lsyl Teqeq1 ,j))))))))
		(def F local sxuDatumsQs ((dummy x set)) class #"{x | sxuDatumsQ (ws_fst x) (ws_fst (ws_snd x)) (ws_snd (ws_snd x))}")
		(theorem F sxuDatumsQsAt ((I D J class)) #"ws_pr I (ws_pr D J) e. sxuDatumsQs -> sxuDatumsQ I D J"
			`(!! sx_abE x v (Lsyl sxuDatumsQC (iand ,(left 'Lid) (iand ,(left (right 'Lid)) ,(right (right 'Lid)))))))
		(theorem F sxuDatumsQsOf ((y set)) #"y ec. sxuDatumsQs <-> sxuDatumsQ (ws_fst y) (ws_fst (ws_snd y)) (ws_snd (ws_snd y))"
			'(ax_mp mEqId (!! indBeta x (Lsyl sxuDatumsQC (iand ws_fstEq (iand (Lsyl ws_fstEq ws_sndEq) (Lsyl ws_sndEq ws_sndEq)))))))
		(theorem F sxuDatumsQSeqs ((y set)) #"y ec. sxuDatumsQs -> y ec. sxuDatumsSeqs"
			'(Lsyl (bi2i sxuDatumsSeqsOf) (Lsyl anl (Lsyl (bi1i (!! sxuDatumsQAt d j)) (bi1i sxuDatumsQsOf)))))
		(theorem F sxuDatumsQSeq ((bound z set) (I D J class)) #"ws_pr I (ws_pr D J) e. sxuDatumsQs -> sxrSeq I /\ sxrSeq J"
			'(Lsyl sxuDatumsSeqsAt (!! sxuSubC z sxuDatumsQSeqs)))
		# the hypothesis at a 2nd reading of the same text
		(theorem F sxuDatumsUse ((I D J E K class))
			#"(ws_pr I (ws_pr D J) e. sxuDatumsQs /\ (xSet E /\ xSet K)) /\ ((sxuStarts u1 J /\ sxuStarts u1 K) /\ sxt_datums I E K) -> D = E /\ J = K"
			(gets 0 `((d ,(fst (snd 'anl))) (j ,(snd (snd 'anl))))
				(lets ((hyp (up 2)) (mem (fst (fst hyp))) (st (fst (snd hyp))) (is-d (at 2 1)) (is-j (at 2 2))
						(both `(Lmpd (mpbird (Lsyl sx_indCong ,(pair* refl is-d is-j)) ,(snd (snd hyp))) @
							Lmpd (mpbird (Lsyl sxuStartsC ,is-j) ,(snd st)) @ Lsyl (!! eal j) @ Lsyl (!! eal d) @ Lmpd ,(fst st)
								,(snd `(Lsyl (bi1i (!! sxuDatumsQAt d j)) (Lsyl sxuDatumsQsAt ,mem))))))
					`(iand ,(tr (fst both) is-d) ,(tr (snd both) is-j)))))
		# how the text of the case T with the proof P starts: SEQ makes of a premise that it is about sequences, END : J is an end
		(define (starts-of t p seq end)
			(lets ((one (seq (fst (fst p)))) (more (snd (fst p))) (in (λ (c s e k) `(sxuStartsIn ,c ,s ,e ,(kind t k)))))
				(case t
					((1) `(mpbid (Lsyl sxuStartsC ,(snd (snd p))) ,end))
					((2) (in set (fst one) (snd p) more))
					((3) (in (octet-set 35) `(sylc sxuNoteSeq (Lsyl sxuNoteInd ,more) ,(fst one)) (snd p) `(iand ,refl (Lsyl sxuNoteHex ,more))))
					((4) `(sylc sxuAtomStarts ,more ,(fst one)))
					((5) (in (octet-set 40) (fst one) (fst (snd p)) refl))
					(else (in set (fst one) (fst (snd p)) `(Lsyl sxuMarkOctet ,more))))))
		(define close-set (octet-set 41))
		(define (dpair a d) `(sylc sx_dPair_eq ,a ,d))
		(theorem F sxuDatumsStep ((I D J class)) #"sxuDatumsF sxuDatumsQs I D J -> sxuDatumsQ I D J"
			# the context: F, J and j ends, the 2nd reading; and the cases A of the 1st and B of the 2nd
			(lets ((end-1 (at 5 1)) (end-2 (at 5 2)) (a (at 2 1)) (b 'anr)
					(seq-1 (λ (p) `(Lsyl (!! sxuDatumsQSeq z) ,p))) (seq-2 (λ (p) `(Lsyl sxuDatumsSeq (Lsyl sxuOfAt ,p))))
					(in-1 (fst (fst a))) (in-2 (fst (fst b))) (more-1 (snd (fst a))) (more-2 (snd (fst b)))
					(tail-1 (fst (seq-1 in-1))) (tail-2 (fst (seq-2 in-2)))
					(j-set `(Lsyl sxrSeqSet ,(snd (seq-2 in-2))))
					# the hypothesis IN at the reading PREM of the text that IS the same, with the datums a set and the rest a set and an end
					(use (λ (in prem is d-set j-set end-1 end-2)
						`(Lsyl sxuDatumsUse (iand (iand ,in (iand ,d-set ,j-set)) (iand (iand ,end-1 ,end-2)
							(mpbird (Lsyl sx_indCong ,(pair is refl)) (Lsyl sxuOfAt ,prem)))))))
					(rest (λ (is) (use in-1 in-2 is set set end-1 end-2)))
					(first (λ (c l m e f) `(sxuConsC ,c ,c ,l ,m ,(tr (sym e) f))))
					(note-seq (λ (more tail) `(sylc sxuNoteSeq (Lsyl sxuNoteInd ,more) ,tail)))
					(equal (λ (t)
						(case t
							((1) `(iand ,(to (fst (snd a)) (fst (snd b))) ,(to (snd (snd a)) (snd (snd b)))))
							((2) (rest (snd `(sxuCons ,tail-1 ,tail-2 ,(tr (sym (snd a)) (snd b))))))
							((3)
								(let ((same (snd (first (octet-set 35) (note-seq more-1 tail-1) (note-seq more-2 tail-2) (snd a) (snd b)))))
									(rest `(Lsyl (!! sxuNoteFun i2) (iand (iand ,tail-1 ,tail-2)
										(iand ,more-1 (mpbird (Lsyl sxrNoteC (iand ,same ,refl)) ,more-2)))))))
							((4)
								(lets ((atom `(Lsyl (!! sxuAtomFun i2) (iand (iand ,tail-1 ,tail-2) (iand ,more-1 ,more-2)))) (r (rest (snd atom))))
									`(iand ,(tr (snd a) (to (dpair (fst atom) (fst r)) (snd b))) ,(snd r))))
							((5)
								(lets ((inner-1 (fst (seq-1 more-1))) (inner-2 (fst (seq-2 more-2)))
										(end (λ (s) `(sxuStartsIn ,close-set ,s ,refl ,(kind 1 refl))))
										(inside (use in-1 in-2 (snd (first (octet-set 40) tail-1 tail-2 (fst (snd a)) (fst (snd b))))
											set `(sylc sxrSetCons ,close-set ,inner-2) (end inner-1) (end inner-2)))
										(r (use more-1 more-2 (snd `(sxuConsC ,close-set ,close-set ,inner-1 ,inner-2 ,(snd inside))) set set end-1 end-2)))
									`(iand ,(tr (snd (snd a)) (to (dpair (fst inside) (fst r)) (snd (snd b)))) ,(snd r))))
							(else
								(lets ((same `(sxuCons ,tail-1 ,tail-2 ,(tr (sym (fst (snd a))) (fst (snd b)))))
										(name `(Lsyl sxuMarkFun (iand ,more-1 (mpbird (Lsyl sxrMarkC (iand ,(fst same) ,refl)) ,more-2))))
										(r (use in-1 in-2 (snd same) `(sylc sx_dPair_set ,set ,set) set end-1 end-2))
										(datum `(Lsyl sx_dPair_inj1 ,(fst r))) (others `(Lsyl sx_dPair_inj2 ,(fst r))))
									`(iand ,(tr (snd (snd a)) (to (dpair (dpair name (dpair datum refl)) others) (snd (snd b)))) ,(snd r)))))))
					(pair-of (λ (t u)
						(if (= t u) (equal t)
							`(sylc absurd (La1i ,(ne t u))
								(Lsyl sxuStartsFun (iand ,(starts-of t a seq-1 end-1) ,(starts-of u b seq-2 end-2)))))))
					(cases (λ (p i k x e d c body)
						(open `(Lsyl (bi1i (!! sxuDatumsFAt ,c ,d ,e ,i ,k ,x)) ,p)
							(list '() (body 1)) (list (list c i) (body 2)) (list (list k i) (body 3)) (list (list x i d) (body 4))
							(list (list k e i d) (body 5)) (list (list c x i e d) (body 6))))))
				`(Lsyl (bi2i (!! sxuDatumsQAt d j)) (iand (!! sxuDatumsSeqF z sxuDatumsQSeqs) (exp @ !! iald d @ !! iald j @ exp @ exp
					,(cases (up 3) 'i1 'k1 'x1 'e1 'd1 'c1 (λ (t)
						(cases `(Lsyl sxuDatumsInv ,(snd (up 1))) 'i2 'k2 'x2 'e2 'd2 'c2 (λ (u) (pair-of t u))))))))))
		(theorem F pub sxt_textUnique ((I D E class)) #"xSet E -> sxt_text I D -> sxt_text I E -> D = E"
			(let ((all `(!! sx_indInd2 r y z @ exp @ Lsyl (bi2i sxuDatumsQsOf) @ Lsyl sxuDatumsStep @ Lsyl (!! sxuDatumsAt z) @ iand Lid ,datums-all))
					(end '(La1i (ax_mp tru (Lsyl (bi2i (!! sxuStartsAt c k)) (orld (iand (La1i mEqId) (La1i mEqId))))))))
				`(exp @ exp ,(fst `(Lsyl sxuDatumsUse (iand (iand (Lsyl ,all ,(at 2 1)) (iand ,(up 2) (La1i (ax_mp sxrSeq0 sxrSeqSet))))
					(iand (iand ,end ,end) anr)))))))
))
