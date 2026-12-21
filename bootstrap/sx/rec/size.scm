# `sx_size`: the size of an SX value, a natural, through the least graph of (key, size) with keys `(0, node)` and
# `(1, argument list)`: nil 0, a cons 1 + its head's size + its tail's, a node 1 + its list's, whatever its head symbol
(define-library (bootstrap sx rec size)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx rec gen) rec-fn rec-cong-table)
		(only (bootstrap sx rec sized) rec-sized)
		(prefix (only (bootstrap sx rec fn) F) bootstrap/sx/rec/fn:)
		(prefix (only (bootstrap sx enc enc) F) bootstrap/sx/enc/enc:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/size"))
		(import-unit F bootstrap/sx/rec/fn:F)
		(import-unit F bootstrap/sx/enc/enc:F)

		# --The graph
		(def F local sxz_nilY () class #"ws_pr (ws_pr (ms mz) mz) mz")
		(def F local sxz_cons ((i y p r set)) wff
			#"p es. i /\ (r es. i /\ (ws_fst p = ws_pr mz (ws_snd (ws_fst p)) /\ (ws_fst r = ws_pr (ms mz) (ws_snd (ws_fst r)) /\ (pNat (ws_snd p) /\ (pNat (ws_snd r) /\ y = ws_pr (ws_pr (ms mz) (ws_pr (ws_snd (ws_fst p)) (ws_snd (ws_fst r)))) (pAdd (ms (ws_snd p)) (ws_snd r)))))))")
		(def F local sxz_node ((i y r s set)) wff
			#"r es. i /\ (ws_fst r = ws_pr (ms mz) (ws_snd (ws_fst r)) /\ (pNat (ws_snd r) /\ y = ws_pr (ws_pr mz (ws_pr s (ws_snd (ws_fst r)))) (ms (ws_snd r))))")
		(def F sxz_R ((dummy i y p r q s set)) class
			#"relationClass i y ((y = ws_pr (ws_pr (ms mz) mz) mz \/ E. p E. r (p es. i /\ (r es. i /\ (ws_fst p = ws_pr mz (ws_snd (ws_fst p)) /\ (ws_fst r = ws_pr (ms mz) (ws_snd (ws_fst r)) /\ (pNat (ws_snd p) /\ (pNat (ws_snd r) /\ y = ws_pr (ws_pr (ms mz) (ws_pr (ws_snd (ws_fst p)) (ws_snd (ws_fst r)))) (pAdd (ms (ws_snd p)) (ws_snd r))))))))) \/ E. q E. s (q es. i /\ (ws_fst q = ws_pr (ms mz) (ws_snd (ws_fst q)) /\ (pNat (ws_snd q) /\ y = ws_pr (ws_pr mz (ws_pr s (ws_snd (ws_fst q)))) (ms (ws_snd q))))))")
		(define eqy '(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))
		(define memi '(Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl))
		(define eqi '(Lsyl (Lsyl Teqeq2 (bi2i mSetEq)) anr))
		(theorem F sxz_RAt ((i y set) (bound p r q s set))
			#"iterEdge i y sxz_R <-> (y = sxz_nilY \/ E. p E. r sxz_cons i y p r) \/ E. q E. s sxz_node i y q s"
			`(!! relationAt j k @ exp @ oreqd (oreqd ,eqy (!! exeqd p @ !! exeqd r @ aneqd ,memi @ aneqd ,memi @ aneq2d @ aneq2d @ aneq2d @ aneq2d ,eqy))
				(!! exeqd q @ !! exeqd s @ aneqd ,memi @ aneq2d @ aneq2d ,eqy)))
		(theorem F sxz_mono () #"sx_mono sxz_R"
			(lets ((inc (λ (m) `(sylc inclAt (Lsyl anl anl) ,m)))
					(bc `(!! eximd p @ !! eximd r @ exp @ iand ,(inc '(Lsyl anl anr)) (iand ,(inc '(Lsyl anl (Lsyl anr anr))) (Lsyl anr (Lsyl anr anr)))))
					(bn `(!! eximd q @ !! eximd s @ exp @ iand ,(inc '(Lsyl anl anr)) (Lsyl anr anr))))
				(with-dummies (z) `(!! ax_gen i @ !! ax_gen j @ !! iald y @ exp @ Lsyl (bi2i (!! sxz_RAt p r q s)) @
					Lmpd (Lsyl (bi1i (!! sxz_RAt p r q s)) anr) @ orimd (orimd (La1i Lid) ,bc) ,bn))))

		# proof terms: hypothesis k of n in a context of n, conjunct k of m, equations of pairs
		(define (hk1 n) (let loop ((j n) (p 'Lid)) (if (= j 1) p (loop (- j 1) (if (eq? p 'Lid) 'anl (list 'Lsyl p 'anl))))))
		(define (hk n k) (if (= k 1) (hk1 n) (let loop ((j n) (p 'anr)) (if (= j k) p (loop (- j 1) (list 'Lsyl p 'anl))))))
		(define (cj m k x) (let loop ((j 1) (p x)) (cond ((= j m) p) ((= j k) (list 'Lsyl 'anl p)) (else (loop (+ j 1) (list 'Lsyl 'anr p))))))
		(define (fst h) `(mEqTrd (Lsyl ws_fstEq ,h) (La1i ws_fstPr)))
		(define (snd h) `(mEqTrd (Lsyl ws_sndEq ,h) (La1i ws_sndPr)))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (mp* lem args) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl lem (car args)) (cdr args)))
		(define (ex v body) `(Lcom12 @ !! eex ,v @ Lcom12 @ exp ,body))
		(define (exps n p) (if (= n 0) p (list 'exp (exps (- n 1) p))))

		# --Intro: the 3 equations
		(theorem F sxz_iNil ((bound y set)) #"y = sxz_nilY -> sx_ind sxz_R y"
			'(Lsyl sx_indI0 @ !! iald i @ Lsyl (bi2i (!! sxz_RAt p r q s)) @ Lsyl orl @ Lsyl orl Lid))
		(theorem F sxz_iCons ((bound p r y set))
			#"sx_ind sxz_R p -> sx_ind sxz_R r -> ws_fst p = ws_pr mz (ws_snd (ws_fst p)) -> ws_fst r = ws_pr (ms mz) (ws_snd (ws_fst r)) -> pNat (ws_snd p) -> pNat (ws_snd r) -> y = ws_pr (ws_pr (ms mz) (ws_pr (ws_snd (ws_fst p)) (ws_snd (ws_fst r)))) (pAdd (ms (ws_snd p)) (ws_snd r)) -> sx_ind sxz_R y"
			(exps 6 `(sxn_syl3 sx_indI2 ,(hk 7 1) ,(hk 7 2) @ !! iald i @ exp @ exp @ Lsyl (bi2i (!! sxz_RAt p r q s)) @ Lsyl orl @ Lsyl orr @
				Lsyl (!! iex p) @ Lsyl (!! iex r) @ iand anlr @ iand anr @ iand (Lsyl ,(hk 7 3) anll) @ iand (Lsyl ,(hk 7 4) anll) @
				iand (Lsyl ,(hk 7 5) anll) @ iand (Lsyl ,(hk 7 6) anll) (Lsyl ,(hk 7 7) anll))))
		(theorem F sxz_iNode ((bound r y s set))
			#"sx_ind sxz_R r -> ws_fst r = ws_pr (ms mz) (ws_snd (ws_fst r)) -> pNat (ws_snd r) -> y = ws_pr (ws_pr mz (ws_pr s (ws_snd (ws_fst r)))) (ms (ws_snd r)) -> sx_ind sxz_R y"
			(exps 3 `(sylc sx_indI1 ,(hk 4 1) @ !! iald i @ exp @ Lsyl (bi2i (!! sxz_RAt p q r s)) @ Lsyl orr @
				Lsyl (!! iex r) @ Lsyl (!! iex s) @ iand anr @ iand (Lsyl ,(hk 4 2) anl) @ iand (Lsyl ,(hk 4 3) anl) (Lsyl ,(hk 4 4) anl))))

		# --Functional: 2 elements with 1 key have 1 size
		(def F local sxz_fn ((W class) (dummy r set)) wff #"A. r (sx_ind sxz_R r -> ws_fst r = ws_fst W -> ws_snd r = ws_snd W)")
		(theorem F sxz_fnCong ((W V class)) #"W = V -> (sxz_fn W <-> sxz_fn V)"
			'(!! aleqd r @ imeq2d @ imeqd (Lsyl Teqeq2 ws_fstEq) (Lsyl Teqeq2 ws_sndEq)))
		(theorem F sxz_fnPAt ((t set) (bound w set)) #"t ec. {w | sxz_fn w} <-> sxz_fn t"
			'(!! mBeta w @ Lsyl sxz_fnCong (bi2i mSetEq)))
		(theorem F sxz_fnEs ((W class) (q set)) #"sxz_fn W -> sx_ind sxz_R q -> ws_fst q = ws_fst W -> ws_snd q = ws_snd W"
			'(!! get r @ bi1d @ Lsyl (imeqd sx_indCong @ imeqd (Lsyl Teqeq1 ws_fstEq) (Lsyl Teqeq1 ws_sndEq)) (bi2i mSetEq)))
		(theorem F sxz_neNC ((A B class)) #"~ ws_pr (ms mz) (ws_pr A B) = ws_pr (ms mz) mz"
			'(con3 (Lsyl anr ws_prInj) ws_prNe))
		(theorem F sxz_ne01 ((A B class)) #"~ ws_pr mz A = ws_pr (ms mz) B"
			'(con3 (Lsyl anl ws_prInj) (con3 Teqcom (pPeano1 pZeroNat))))
		(theorem F sxz_ne10 ((A B class)) #"~ ws_pr (ms mz) A = ws_pr mz B"
			'(con3 (Lsyl anl ws_prInj) (pPeano1 pZeroNat)))
		(theorem F sxz_cc ((i y j r p q a b set))
			#"sxz_fn p -> sxz_fn q -> sxz_cons i y p q -> sx_ind sxz_R a -> sx_ind sxz_R b -> sxz_cons j r a b -> ws_fst r = ws_fst y -> ws_snd r = ws_snd y"
			(lets ((cy (hk 7 3)) (cr (hk 7 6)) (ye (cj 7 7 cy)) (re (cj 7 7 cr))
					(kk (tr (sym (fst ye)) (sym (hk 7 7)) (fst re)))
					(inner `(Lsyl anr (Lsyl ws_prInj ,kk)))
					(e1 `(Lsyl anl (Lsyl ws_prInj ,inner))) (e2 `(Lsyl anr (Lsyl ws_prInj ,inner)))
					(sa `(sxn_syl3 sxz_fnEs ,(hk 7 1) ,(hk 7 4) ,(tr (cj 7 3 cr) `(sylc ws_prEq (La1i mEqId) ,(sym e1)) (sym (cj 7 3 cy)))))
					(sb `(sxn_syl3 sxz_fnEs ,(hk 7 2) ,(hk 7 5) ,(tr (cj 7 4 cr) `(sylc ws_prEq (La1i mEqId) ,(sym e2)) (sym (cj 7 4 cy))))))
				(exps 6 (tr (snd re) `(sylc pAddEq (Lsyl Tsuceq ,sa) ,sb) (sym (snd ye))))))
		(theorem F sxz_nn ((i y j r q s b t set))
			#"sxz_fn q -> sxz_node i y q s -> sx_ind sxz_R b -> sxz_node j r b t -> ws_fst r = ws_fst y -> ws_snd r = ws_snd y"
			(lets ((cy (hk 5 2)) (cr (hk 5 4)) (ye (cj 4 4 cy)) (re (cj 4 4 cr))
					(kk (tr (sym (fst ye)) (sym (hk 5 5)) (fst re)))
					(e2 `(Lsyl anr (Lsyl ws_prInj (Lsyl anr (Lsyl ws_prInj ,kk)))))
					(sb `(sxn_syl3 sxz_fnEs ,(hk 5 1) ,(hk 5 3) ,(tr (cj 4 2 cr) `(sylc ws_prEq (La1i mEqId) ,(sym e2)) (sym (cj 4 2 cy))))))
				(exps 4 (tr (snd re) `(Lsyl Tsuceq ,sb) (sym (snd ye))))))
		(define fun-step
			(lets ((cx '(Lsyl anl (Lsyl anl anl))) (c '(Lsyl anr (Lsyl anl anl))) (aj '(Lsyl anl (Lsyl anr anl)))
					(ih `(Lsyl ,(hk 4 1) ,cx)) (e `(Lsyl ,(hk 4 4) ,cx))
					(fn-at (λ (m) `(Lsyl (bi1i (!! sxz_fnPAt w)) (sylc sx_hypAt ,ih ,m))))
					(g-at (λ (m) `(sylc sx_allAt ,aj ,m)))
					(no (λ (ne ky kr) `(Lsyl (absurd ,ne) ,(tr (sym kr) e ky))))
					(kn (λ (h) (fst h))) (kc (λ (h) (fst (cj 7 7 h)))) (kd (λ (h) (fst (cj 4 4 h))))
					# r's 3 cases in the context of y's case C
					(r-cases (λ (rn rc rd)
						`(Lmpd (sylc (!! sx_indInvS j z) (La1i sxz_mono) (Lsyl ,(hk 4 3) anl)) ,(ex 'j
							`(Lmpd (Lsyl (bi1i (!! sxz_RAt a b b1 t)) (Lsyl anr anr)) (eord (eord (exp ,rn) ,(ex 'a `(imp ,(ex 'b rc))))
								,(ex 'b1 `(imp ,(ex 't rd)))))))))
					(y-nil (r-cases (tr (snd 'anr) (sym (snd c))) (no 'sxz_neNC (kn c) (kc 'anr)) (no 'sxz_ne01 (kn c) (kd 'anr))))
					(y-cons (r-cases (no '(sxn_necom sxz_neNC) (kc c) (kn 'anr))
						(mp* 'sxz_cc (list (fn-at (cj 7 1 c)) (fn-at (cj 7 2 c)) c (g-at (cj 7 1 'anr)) (g-at (cj 7 2 'anr)) 'anr e))
						(no 'sxz_ne01 (kc c) (kd 'anr))))
					(y-node (r-cases (no 'sxz_ne10 (kd c) (kn 'anr)) (no 'sxz_ne10 (kd c) (kc 'anr))
						(mp* 'sxz_nn (list (fn-at (cj 4 1 c)) c (g-at (cj 4 1 'anr)) 'anr e)))))
				`(exp @ Lsyl (bi2i (!! sxz_fnPAt w)) @ !! iald r @ exp @ exp @ Lmpd (Lsyl (bi1i (!! sxz_RAt p q q1 s)) (Lsyl anr anll)) @
					eord (eord (exp ,y-nil) ,(ex 'p `(imp ,(ex 'q y-cons)))) ,(ex 'q1 `(imp ,(ex 's y-node))))))
		(theorem F sxz_fun ((Q class)) #"sx_ind sxz_R Q -> sxz_fn Q"
			`(Lsyl (!! eex v @ mpbid (Lsyl sxz_fnCong anl) (Lsyl (bi1i (!! sxz_fnPAt w)) anr)) @ !! sx_indInd2 i y z ,fun-step))

		# --Inversion: the shape of an element, of a node's and of a list's
		(theorem F sxz_prS ((q set) (A B class)) #"q = ws_pr A B -> q = ws_pr (ws_fst q) (ws_snd q)"
			`(mEqTrd Lid (sylc ws_prEq ,(sym (fst 'Lid)) ,(sym (snd 'Lid)))))
		# the 3 cases of the edge of an element e of the graph, from G -> E. e (e = X /\ ..)
		(define (e-cases names inv rn rc rd)
			`(Lmpd ,inv ,(ex 'e `(Lsyl (imp ,(ex 'j `(Lmpd (Lsyl (bi1i (!! sxz_RAt ,@names)) (Lsyl anr anr)) (eord (eord ,rn ,rc) ,rd))))
				(iand (iand anl (Lsyl anl anr)) (Lsyl anr anr))))))
		# a case D -> C -> goal from a proof (D /\ C') -> goal, C' the case without its existentials; or a map into
		# a goal E. a E. b ..
		(define (c-nil body) `(exp ,body))
		(define (c-ex2 a b body) (ex a `(imp ,(ex b body))))
		(define (c-map2 a b body) `(!! eximd ,a @ !! eximd ,b @ exp ,body))
		(define inv-at '(sylc (!! sx_indInv e j z) (La1i sxz_mono) Lid))
		# in a case: e = X, the rule's set j, the case
		(define ee '(Lsyl anr (Lsyl anl anl)))
		(define ej '(Lsyl anl (Lsyl anr anl)))
		(theorem F sxz_shape ((Q class)) #"sx_ind sxz_R Q -> Q = ws_pr (ws_fst Q) (ws_snd Q)"
			(lets ((at (λ (h) `(mEqTrd ,(sym ee) (mEqTrd (Lsyl sxz_prS ,h) (sylc ws_prEq (Lsyl ws_fstEq ,ee) (Lsyl ws_sndEq ,ee)))))))
				(e-cases '(p r q s) inv-at (c-nil (at 'anr)) (c-ex2 'p 'r (at (cj 7 7 'anr))) (c-ex2 'q 's (at (cj 4 4 'anr))))))
		(theorem F sxz_ninv ((X N class) (bound r s set))
			#"sx_ind sxz_R (ws_pr (ws_pr mz X) N) -> E. r E. s (sx_ind sxz_R r /\ (ws_fst r = ws_pr (ms mz) (ws_snd (ws_fst r)) /\ (pNat (ws_snd r) /\ (X = ws_pr s (ws_snd (ws_fst r)) /\ N = ms (ws_snd r)))))"
			(lets ((no (λ (h) `(Lsyl (absurd sxz_ne10) ,(tr (sym (fst h)) (fst ee)))))
					(c (cj 4 4 'anr)))
				(e-cases '(p a r s) inv-at (c-nil (no 'anr)) (c-ex2 'p 'a (no (cj 7 7 'anr)))
					(c-map2 'r 's `(iand (sylc sx_allAt ,ej ,(cj 4 1 'anr)) @ iand ,(cj 4 2 'anr) @ iand ,(cj 4 3 'anr) @
						iand (Lsyl anr (Lsyl ws_prInj ,(tr (sym (fst ee)) (fst c)))) ,(tr (sym (snd ee)) (snd c)))))))
		(theorem F sxz_linv ((L N class) (bound p r s set))
			#"sx_ind sxz_R (ws_pr (ws_pr (ms mz) L) N) -> (L = mz /\ N = mz) \/ E. p E. r (sx_ind sxz_R p /\ (sx_ind sxz_R r /\ (ws_fst p = ws_pr mz (ws_snd (ws_fst p)) /\ (ws_fst r = ws_pr (ms mz) (ws_snd (ws_fst r)) /\ (pNat (ws_snd p) /\ (pNat (ws_snd r) /\ (L = ws_pr (ws_snd (ws_fst p)) (ws_snd (ws_fst r)) /\ N = pAdd (ms (ws_snd p)) (ws_snd r))))))))"
			(lets ((c (cj 7 7 'anr)))
				(e-cases '(p r q s) inv-at
					(c-nil `(Lsyl orl @ iand (Lsyl anr (Lsyl ws_prInj ,(tr (sym (fst ee)) (fst 'anr)))) ,(tr (sym (snd ee)) (snd 'anr))))
					`(exp @ Lsyl orr @ imp ,(c-map2 'p 'r `(iand (sylc sx_allAt ,ej ,(cj 7 1 'anr)) @ iand (sylc sx_allAt ,ej ,(cj 7 2 'anr)) @
						iand ,(cj 7 3 'anr) @ iand ,(cj 7 4 'anr) @ iand ,(cj 7 5 'anr) @ iand ,(cj 7 6 'anr) @
						iand (Lsyl anr (Lsyl ws_prInj ,(tr (sym (fst ee)) (fst c)))) ,(tr (sym (snd ee)) (snd c)))))
					(c-ex2 'q 's `(Lsyl (absurd sxz_ne01) ,(tr (sym (fst (cj 4 4 'anr))) (fst ee)))))))

		# --The value at a key: the size of the element with it, else 0
		(def F sxz_val ((K class) (dummy w n set)) class #"{w | E. n (sx_ind sxz_R (ws_pr K n) /\ w es. n)}")
		(def F sx_size ((X class)) class #"sxz_val (ws_pr mz X)")
		(def F sx_lsize ((L class)) class #"sxz_val (ws_pr (ms mz) L)")
		(theorem F pub sxz_valEq ((K L class)) #"K = L -> sxz_val K = sxz_val L"
			'(!! mAbsCond w @ !! exeqd n @ aneq1d @ Lsyl sx_indCong (sylc ws_prEq Lid (La1i mEqId))))
		(theorem F pub sx_sizeEq ((X Y class)) #"X = Y -> sx_size X = sx_size Y" '(Lsyl sxz_valEq (sylc ws_prEq (La1i mEqId) Lid)))
		(theorem F pub sx_lsizeEq ((X Y class)) #"X = Y -> sx_lsize X = sx_lsize Y" '(Lsyl sxz_valEq (sylc ws_prEq (La1i mEqId) Lid)))
		(theorem F sxz_fnE ((W Q class)) #"sxz_fn W -> sx_ind sxz_R Q -> ws_fst Q = ws_fst W -> ws_snd Q = ws_snd W"
			'(exp @ !! opsUse q (Lsyl sx_indSet anr) @ Lmpd (Lsyl anr anl) @
				mpbid (Lsyl (imeqd sx_indCong @ imeqd (Lsyl Teqeq1 ws_fstEq) (Lsyl Teqeq1 ws_sndEq)) anr) (Lsyl sxz_fnEs (Lsyl anl anl))))
		(theorem F sxz_mem ((K class) (x set) (bound m set)) #"x ec. sxz_val K <-> E. m (sx_ind sxz_R (ws_pr K m) /\ x es. m)"
			'(!! mBeta w @ !! exeqd m @ aneq2d @ ibid ax_8 (Lsyl ax_8 eqcom)))
		(theorem F sxz_at ((K class) (n set)) #"sx_ind sxz_R (ws_pr K n) -> sxz_val K = n"
			(lets ((to `(Lcom12 @ !! eex m @ exp @ sylc ax_9
						(Lsyl (bi1i mSetEq) ,(tr '(La1i (ax_mp ws_sndPr Teqcom))
							'(sxn_syl3 sxz_fnE (Lsyl sxz_fun anr) (Lsyl anl anl) (La1i (mEqTr ws_fstPr (ax_mp ws_fstPr Teqcom))))
							'(La1i ws_sndPr)))
						(Lsyl anr anl)))
					(from '(exp @ !! put m @ exp @ iand (mpbird (Lsyl sx_indCong (sylc ws_prEq (La1i mEqId) (Lsyl (bi2i mSetEq) anl))) (Lsyl anl anr))
						(sylc ax_9 (Lsyl eqcom anl) (Lsyl anr anr)))))
				`(!! iald x @ bitrd (La1i (!! sxz_mem m)) @ bitr4d (ibid ,to ,from) (La1i mMember))))
		(theorem F sxz_atC ((K N class)) #"pNat N -> sx_ind sxz_R (ws_pr K N) -> sxz_val K = N"
			'(exp @ !! opsUse n (Lsyl ws_natSet anl) @
				mEqTrd (Lsyl sxz_at (mpbird (Lsyl sx_indCong (sylc ws_prEq (La1i mEqId) anr)) (Lsyl anr anl))) anr))
		(theorem F sxz_valNS ((K class) (bound n set)) #"~ E. n sx_ind sxz_R (ws_pr K n) -> sxz_val K = mz"
			'(!! mAbsCond w @ ibid (exp (sylc absurd anl (Lsyl (!! eximi n anl) anr))) (exp (sylc absurd anr (La1i eqid)))))
		(theorem F sxz_nat ((Q class)) #"sx_ind sxz_R Q -> pNat (ws_snd Q)"
			(lets ((at (λ (h p) `(mpbird (Lsyl bNatCong ,(tr (sym '(Lsyl ws_sndEq (Lsyl anr (Lsyl anl anl)))) (snd h))) ,p))))
				(e-cases '(p r q s) inv-at (c-nil (at 'anr '(La1i pZeroNat)))
					(c-ex2 'p 'r (at (cj 7 7 'anr) `(sylc pAddNat (Lsyl pSuccNat ,(cj 7 5 'anr)) ,(cj 7 6 'anr))))
					(c-ex2 'q 's (at (cj 4 4 'anr) `(Lsyl pSuccNat ,(cj 4 3 'anr)))))))
		(theorem F pub sxz_valNat ((K class)) #"pNat (sxz_val K)"
			(with-dummies (v) `(cases
				(eex @ mpbird (Lsyl bNatCong sxz_at) (mpbid (La1i (bNatCong ws_sndPr)) sxz_nat))
				(mpbird (Lsyl bNatCong sxz_valNS) (La1i pZeroNat)))))
		(theorem F sxz_atN ((K N class)) #"sx_ind sxz_R (ws_pr K N) -> sxz_val K = N"
			'(sylc sxz_atC (mpbid (La1i (bNatCong ws_sndPr)) sxz_nat) Lid))

		# --Sized values: those in the graph
		(def F sx_sized ((X class)) wff #"sx_ind sxz_R (ws_pr (ws_pr mz X) (sx_size X))")
		(def F sx_lsized ((L class)) wff #"sx_ind sxz_R (ws_pr (ws_pr (ms mz) L) (sx_lsize L))")
		(theorem F sxz_sizedI ((X N class)) #"sx_ind sxz_R (ws_pr (ws_pr mz X) N) -> sx_sized X"
			'(mpbird (Lsyl sx_indCong (sylc ws_prEq (La1i mEqId) sxz_atN)) Lid))
		(theorem F sxz_lsizedI ((L N class)) #"sx_ind sxz_R (ws_pr (ws_pr (ms mz) L) N) -> sx_lsized L"
			'(mpbird (Lsyl sx_indCong (sylc ws_prEq (La1i mEqId) sxz_atN)) Lid))
		(theorem F pub sx_sizedEq ((X Y class)) #"X = Y -> (sx_sized X <-> sx_sized Y)"
			'(Lsyl sx_indCong (sylc ws_prEq (sylc ws_prEq (La1i mEqId) Lid) (Lsyl sx_sizeEq Lid))))
		(theorem F pub sx_lsizedEq ((X Y class)) #"X = Y -> (sx_lsized X <-> sx_lsized Y)"
			'(Lsyl sx_indCong (sylc ws_prEq (sylc ws_prEq (La1i mEqId) Lid) (Lsyl sx_lsizeEq Lid))))
		(theorem F sxz_ltEq0 ((A B C D class) (bound d set)) #"A = B -> C = D -> (paLT A C <-> paLT B D)"
			'(exp @ !! exeqd d @ aneq2d @ Teqeqd (sylc pAddEq (Lsyl Tsuceq anl) (La1i mEqId)) anr))
		(theorem F sxz_ltEq ((A B C D class)) #"A = B -> C = D -> (paLT A C <-> paLT B D)" (with-dummies (d) (quote sxz_ltEq0)))

		# --Empty: mz has no projections, no size and is the empty list
		(theorem F sxz_fstZ0 ((bound t p a set)) #"ws_fst mz = mz"
			'(ax_mp (! mEqId mz) @ !! mAbsCond a @ ibid (La1i (!! eex t @ !! eex p @ Lsyl rec_mzE anr)) (La1i (sylc absurd Lid (La1i eqid)))))
		(theorem F sxz_fstZ () #"ws_fst mz = mz" (with-dummies (t p a) (quote sxz_fstZ0)))
		(theorem F sxz_sndZ0 ((bound t p a set)) #"ws_snd mz = mz"
			'(ax_mp (! mEqId mz) @ !! mAbsCond a @ ibid (La1i (!! eex t @ !! eex p @ Lsyl rec_mzE anr)) (La1i (sylc absurd Lid (La1i eqid)))))
		(theorem F sxz_sndZ () #"ws_snd mz = mz" (with-dummies (t p a) (quote sxz_sndZ0)))
		(theorem F sxz_sizeZ ((bound n r s set)) #"sx_size mz = mz"
			`(ax_mp (mt (!! eex n @ Lsyl (!! eex r @ !! eex s @ Lsyl (absurd sx_nodeNe) (Lsyl Teqcom ,(cj 5 4 'Lid))) sxz_ninv) (! sx_nodeNe mz mz))
				(!! sxz_valNS n)))
		(theorem F pub sx_sizeZ () #"sx_size mz = mz" (with-dummies (n r s) (quote sxz_sizeZ)))
		(theorem F sxz_nilI0 ((bound y set)) #"sx_ind sxz_R sxz_nilY"
			'(ax_mp (ws_prSet (ws_prSet (ws_natSet (pSuccNat pZeroNat)) sx_nilSet) sx_nilSet)
				(!! opsUse y Lid (mpbid (Lsyl sx_indCong anr) (Lsyl sxz_iNil anr)))))
		(theorem F sxz_nilI () #"sx_ind sxz_R sxz_nilY" (with-dummies (y) (quote sxz_nilI0)))
		(theorem F pub sx_lsizedZ () #"sx_lsized mz" '(ax_mp sxz_nilI sxz_lsizedI))
		(theorem F pub sx_lsizeZ () #"sx_lsize mz = mz" '(ax_mp sxz_nilI sxz_atN))

		# --Arithmetic of the decrease: `paLT A (ms B)` is A <= B
		(theorem F sxz_ltI0 ((A B D class) (bound n set)) #"pNat D -> pAdd (ms A) D = B -> paLT A B"
			'(exp @ !! opsUse n anl @ Lsyl (!! iex n) @ iand (Lsyl anl anr) @ mEqTrd (sylc pAddEq (La1i mEqId) (Lsyl anr anr)) (Lsyl anr anl)))
		(theorem F sxz_ltI ((A B D class)) #"pNat D -> pAdd (ms A) D = B -> paLT A B" (with-dummies (n) (quote sxz_ltI0)))
		(theorem F sxz_leTr0 ((A B C class) (bound d e set)) #"pNat A -> paLT A (ms B) -> paLT B (ms C) -> paLT A (ms C)"
			(lets ((na '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(nd '(Lsyl bNatCv (Lsyl anl (Lsyl anr anl)))) (ed '(Lsyl anr (Lsyl anr anl)))
					(ne '(Lsyl bNatCv (Lsyl anl anr))) (ee '(Lsyl anr anr)))
				`(exp @ exp @ !! opsUse d (Lsyl anr anl) @ !! opsUse e (Lsyl anr anl) @ sylc sxz_ltI (sylc pAddNat ,nd ,ne)
					,(tr (sym `(Daddass (Lsyl pSuccNat ,na) ,nd ,ne)) `(sylc pAddEq ,ed (La1i mEqId)) ee))))
		(theorem F sxz_leTr ((A B C class)) #"pNat A -> paLT A (ms B) -> paLT B (ms C) -> paLT A (ms C)"
			(with-dummies (d e) (quote sxz_leTr0)))
		(theorem F sxz_ltH ((A T class)) #"pNat A -> pNat T -> paLT A (ms (pAdd (ms A) T))"
			'(exp @ sylc sxz_ltI (Lsyl pSuccNat anr) (sylc pAddS (Lsyl pSuccNat anl) anr)))
		(theorem F sxz_ltT ((A T class)) #"pNat A -> pNat T -> paLT T (ms (pAdd (ms A) T))"
			(lets ((na 'anl) (nt 'anr))
				`(exp @ sylc sxz_ltI (Lsyl pSuccNat ,na)
					,(tr `(sylc pAddS (Lsyl pSuccNat ,nt) ,na) `(Lsyl Tsuceq (DaddS1 ,nt ,na)) `(Lsyl Tsuceq (Lsyl Tsuceq (Daddcom ,nt ,na)))
						(sym `(Lsyl Tsuceq (DaddS1 ,na ,nt)))))))

		# --Inversion at classes
		(theorem F sxz_nodeInv0 ((X class) (bound r s set))
			#"sx_sized X -> X = ws_pr (ws_fst X) (ws_snd X) /\ (sx_lsized (ws_snd X) /\ sx_size X = ms (sx_lsize (ws_snd X)))"
			(lets ((xe (cj 5 4 'Lid))
					(re (tr '(Lsyl sxz_shape anl) `(sylc ws_prEq ,(tr (cj 5 2 'Lid) `(sylc ws_prEq (La1i mEqId) ,(sym (snd xe)))) (La1i mEqId))))
					(ind `(mpbid (Lsyl sx_indCong ,re) anl)))
				`(Lsyl (!! eex r @ !! eex s @ iand ,(tr xe `(sylc ws_prEq ,(sym (fst xe)) ,(sym (snd xe)))) @
						iand (Lsyl sxz_lsizedI ,ind) ,(tr (cj 5 5 'Lid) `(Lsyl Tsuceq ,(sym `(Lsyl sxz_atN ,ind)))))
					sxz_ninv)))
		(theorem F sxz_nodeInv ((X class))
			#"sx_sized X -> X = ws_pr (ws_fst X) (ws_snd X) /\ (sx_lsized (ws_snd X) /\ sx_size X = ms (sx_lsize (ws_snd X)))"
			(with-dummies (r s) (quote sxz_nodeInv0)))
		(theorem F sxz_consInv0 ((A T class) (bound p r s set))
			#"sx_lsized (ws_pr A T) -> sx_sized A /\ (sx_lsized T /\ sx_lsize (ws_pr A T) = pAdd (ms (sx_size A)) (sx_lsize T))"
			(lets ((le (cj 8 7 'Lid))
					(ae (tr (sym '(La1i ws_fstPr)) (fst le))) (te (tr (sym '(La1i ws_sndPr)) (snd le)))
					(pe (tr `(Lsyl sxz_shape ,(cj 8 1 'Lid)) `(sylc ws_prEq ,(tr (cj 8 3 'Lid) `(sylc ws_prEq (La1i mEqId) ,(sym ae))) (La1i mEqId))))
					(re (tr `(Lsyl sxz_shape ,(cj 8 2 'Lid)) `(sylc ws_prEq ,(tr (cj 8 4 'Lid) `(sylc ws_prEq (La1i mEqId) ,(sym te))) (La1i mEqId))))
					(ip `(mpbid (Lsyl sx_indCong ,pe) ,(cj 8 1 'Lid))) (ir `(mpbid (Lsyl sx_indCong ,re) ,(cj 8 2 'Lid))))
				`(Lsyl (eor (Lsyl (absurd sx_nodeNe) anl)
						(!! eex p @ !! eex r @ iand (Lsyl sxz_sizedI ,ip) @ iand (Lsyl sxz_lsizedI ,ir)
							,(tr (cj 8 8 'Lid) `(sylc pAddEq (Lsyl Tsuceq ,(sym `(Lsyl sxz_atN ,ip))) ,(sym `(Lsyl sxz_atN ,ir))))))
					(!! sxz_linv p r s))))
		(theorem F sxz_consInv ((A T class))
			#"sx_lsized (ws_pr A T) -> sx_sized A /\ (sx_lsized T /\ sx_lsize (ws_pr A T) = pAdd (ms (sx_size A)) (sx_lsize T))"
			(with-dummies (p r s) (quote sxz_consInv0)))
		(theorem F sxz_lcase0 ((L class) (bound p r s set)) #"sx_lsized L -> L = mz \/ L = ws_pr (ws_fst L) (ws_snd L)"
			(lets ((le (cj 8 7 'Lid)))
				`(Lsyl (eor (Lsyl orl anl) (!! eex p @ !! eex r @ Lsyl orr ,(tr le `(sylc ws_prEq ,(sym (fst le)) ,(sym (snd le))))))
					(!! sxz_linv p r s))))
		(theorem F sxz_lcase ((L class)) #"sx_lsized L -> L = mz \/ L = ws_pr (ws_fst L) (ws_snd L)" (with-dummies (p r s) (quote sxz_lcase0)))

		# --A list's head and tail are at most its size
		(define c-inv '(Lsyl sxz_consInv Lid))
		(define v-nat '(La1i sxz_valNat))
		(theorem F sxz_headC ((A T class)) #"sx_lsized (ws_pr A T) -> paLT (sx_size (ws_fst (ws_pr A T))) (ms (sx_lsize (ws_pr A T)))"
			`(mpbird (sylc sxz_ltEq (La1i (ax_mp ws_fstPr sx_sizeEq)) (Lsyl Tsuceq (Lsyl anr (Lsyl anr ,c-inv)))) (sylc sxz_ltH ,v-nat ,v-nat)))
		(theorem F sxz_tailC ((A T class))
			#"sx_lsized (ws_pr A T) -> sx_lsized (ws_snd (ws_pr A T)) /\ paLT (sx_lsize (ws_snd (ws_pr A T))) (ms (sx_lsize (ws_pr A T)))"
			`(iand (mpbird (La1i (ax_mp ws_sndPr sx_lsizedEq)) (Lsyl anl (Lsyl anr ,c-inv)))
				(mpbird (sylc sxz_ltEq (La1i (ax_mp ws_sndPr sx_lsizeEq)) (Lsyl Tsuceq (Lsyl anr (Lsyl anr ,c-inv)))) (sylc sxz_ltT ,v-nat ,v-nat))))
		(define (l-cases tp at-nil at-cons)
			`(Lmpd sxz_lcase (eord (exp (mpbird ,tp ,at-nil)) (exp (mpbird ,tp (Lsyl ,at-cons (mpbid (Lsyl sx_lsizedEq anr) anl)))))))
		(define le-z `(La1i (ax_mp pZeroNat ordLtSuccSelf)))
		(theorem F sxz_head ((L class)) #"sx_lsized L -> paLT (sx_size (ws_fst L)) (ms (sx_lsize L))"
			(l-cases '(sylc sxz_ltEq (Lsyl sx_sizeEq (Lsyl ws_fstEq anr)) (Lsyl Tsuceq (Lsyl sx_lsizeEq anr)))
				`(mpbird (sylc sxz_ltEq ,(tr '(La1i (ax_mp sxz_fstZ sx_sizeEq)) '(La1i sx_sizeZ)) (La1i (ax_mp sx_lsizeZ Tsuceq))) ,le-z)
				'sxz_headC))
		(theorem F sxz_tail ((L class)) #"sx_lsized L -> sx_lsized (ws_snd L) /\ paLT (sx_lsize (ws_snd L)) (ms (sx_lsize L))"
			(l-cases '(aneqd (Lsyl sx_lsizedEq (Lsyl ws_sndEq anr)) (sylc sxz_ltEq (Lsyl sx_lsizeEq (Lsyl ws_sndEq anr)) (Lsyl Tsuceq (Lsyl sx_lsizeEq anr))))
				`(iand (mpbird (La1i (ax_mp sxz_sndZ sx_lsizedEq)) (La1i sx_lsizedZ))
					(mpbird (sylc sxz_ltEq ,(tr '(La1i (ax_mp sxz_sndZ sx_lsizeEq)) '(La1i sx_lsizeZ)) (La1i (ax_mp sx_lsizeZ Tsuceq))) ,le-z))
				'sxz_tailC))

		# --The decrease: argument K of a sized value is smaller, junk arguments past its list too
		(define (dec-proof k)
			(lets ((ni '(Lsyl sxz_nodeInv anl))
					(lsd (let loop ((i 0) (p `(Lsyl anl (Lsyl anr ,ni))) (acc '()))
						(if (= i k) (reverse acc) (loop (+ i 1) `(Lsyl anl (Lsyl sxz_tail ,p)) (cons p acc)))))
					(le (λ (i) `(Lsyl anr (Lsyl sxz_tail ,(list-ref lsd (- i 1))))))
					(acc (let loop ((i (- k 1)) (acc `(Lsyl sxz_head ,(list-ref lsd (- k 1)))))
						(if (= i 0) acc (loop (- i 1) (mp* 'sxz_leTr (list v-nat acc (le i)))))))
					(lt `(mpbird (Lsyl ordLtCongR (Lsyl anr (Lsyl anr ,ni))) ,acc)))
				`(exp @ iand ,v-nat @ mpbird (sylc sxz_ltEq (Lsyl sx_sizeEq anr) (La1i mEqId)) ,lt)))
		(define (dec-stmt k)
			(string-append "sx_sized X -> Z = sx_arg" (number->string k) " X -> pNat (sx_size Z) /\\ paLT (sx_size Z) (sx_size X)"))
		(theorem F pub sx_sizeArg1 ((X Z class)) (dec-stmt 1) (dec-proof 1))
		(theorem F pub sx_sizeArg2 ((X Z class)) (dec-stmt 2) (dec-proof 2))
		(theorem F pub sx_sizeArg3 ((X Z class)) (dec-stmt 3) (dec-proof 3))
		(theorem F pub sx_sizeArg4 ((X Z class)) (dec-stmt 4) (dec-proof 4))
		(theorem F pub sx_sizeArg5 ((X Z class)) (dec-stmt 5) (dec-proof 5))
		(theorem F pub sx_sizeArg6 ((X Z class)) (dec-stmt 6) (dec-proof 6))
		(theorem F pub sx_sizeArg7 ((X Z class)) (dec-stmt 7) (dec-proof 7))
		(theorem F pub sx_sizeArg8 ((X Z class)) (dec-stmt 8) (dec-proof 8))

		# --Chains: argument K of a sized value is sized or mz
		(theorem F sxz_lfst ((L class)) #"sx_lsized L -> sx_sized (ws_fst L) \/ ws_fst L = mz"
			'(Lmpd sxz_lcase (eord (exp (Lsyl orr (mEqTrd (Lsyl ws_fstEq anr) (La1i sxz_fstZ))))
				(exp (Lsyl orl (Lsyl anl (Lsyl sxz_consInv (mpbid (Lsyl sx_lsizedEq anr) anl))))))))
		(define (sized-arg k)
			(let loop ((i 1) (p '(Lsyl anl (Lsyl anr sxz_nodeInv))))
				(if (= i k) `(Lsyl sxz_lfst ,p) (loop (+ i 1) `(Lsyl anl (Lsyl sxz_tail ,p))))))
		(define (num k) (number->string k))
		(define (sized-stmt k) (string-append "sx_sized X -> sx_sized (sx_arg" (num k) " X) \\/ sx_arg" (num k) " X = mz"))
		(theorem F pub sx_sizedArg1 ((X class)) (sized-stmt 1) (sized-arg 1))
		(theorem F pub sx_sizedArg2 ((X class)) (sized-stmt 2) (sized-arg 2))
		(theorem F pub sx_sizedArg3 ((X class)) (sized-stmt 3) (sized-arg 3))
		(theorem F pub sx_sizedArg4 ((X class)) (sized-stmt 4) (sized-arg 4))
		(theorem F pub sx_sizedArg5 ((X class)) (sized-stmt 5) (sized-arg 5))
		(theorem F pub sx_sizedArg6 ((X class)) (sized-stmt 6) (sized-arg 6))
		(theorem F pub sx_sizedArg7 ((X class)) (sized-stmt 7) (sized-arg 7))
		(theorem F pub sx_sizedArg8 ((X class)) (sized-stmt 8) (sized-arg 8))
		# G -> sx_argJ A = sx_argJ B from G -> A = B, and sx_argJ mz = mz
		(define (arg-cong j h) (let loop ((i 0) (p h)) (if (= i j) `(Lsyl ws_fstEq ,p) (loop (+ i 1) `(Lsyl ws_sndEq ,p)))))
		(define (arg-z j)
			(let loop ((i 1) (e 'sxz_sndZ)) (if (= i j) `(Teqtr (ax_mp ,e ws_fstEq) sxz_fstZ) (loop (+ i 1) `(Teqtr (ax_mp ,e ws_sndEq) sxz_sndZ)))))
		(define (lem s k) (string->symbol (string-append s (num k))))
		# S(X, Y): Y sized or mz and smaller than X; it holds at argument K of X and stays along any chain of arguments
		(theorem F sxz_SEq ((X Y Z class))
			#"Y = Z -> ((sx_sized Y \/ Y = mz) /\ (pNat (sx_size Y) /\ paLT (sx_size Y) (sx_size X)) <-> (sx_sized Z \/ Z = mz) /\ (pNat (sx_size Z) /\ paLT (sx_size Z) (sx_size X)))"
			'(aneqd (oreqd (Lsyl sx_sizedEq Lid) (Lsyl Teqeq1 Lid)) (aneqd (Lsyl bNatCong (Lsyl sx_sizeEq Lid)) (sylc sxz_ltEq (Lsyl sx_sizeEq Lid) (La1i mEqId)))))
		(define (s-of y) (string-append "(sx_sized " y " \\/ " y " = mz) /\\ (pNat (sx_size " y ") /\\ paLT (sx_size " y ") (sx_size X))"))
		(define (base-proof k)
			`(exp (mpbird (Lsyl sxz_SEq anr) (iand (Lsyl ,(lem "sx_sizedArg" k) anl) (sylc ,(lem "sx_sizeArg" k) anl (La1i mEqId))))))
		(define (step-proof k)
			(lets ((s1 '(Lsyl anr (Lsyl anl anl))) (a `(sylc ,(lem "sx_sizeArg" k) anr (La1i mEqId))))
				`(exp @ exp @ mpbird (Lsyl sxz_SEq anr) @ Lmpd (Lsyl anl (Lsyl anr anl)) @ eord
					(exp @ iand (Lsyl ,(lem "sx_sizedArg" k) anr)
						(iand (Lsyl anl ,a) ,(mp* 'ordTrans (list `(Lsyl anl ,a) `(Lsyl anr ,a) `(Lsyl anr (Lsyl anr ,s1))))))
					(exp @ mpbird (Lsyl sxz_SEq ,(tr (arg-cong k 'anr) `(La1i ,(arg-z k)) (sym 'anr))) ,s1))))
		(define (base-stmt k) (string-append "sx_sized X -> Z = sx_arg" (num k) " X -> " (s-of "Z")))
		(define (step-stmt k) (string-append "sx_sized X -> " (s-of "Y") " -> Z = sx_arg" (num k) " Y -> " (s-of "Z")))
		(theorem F pub sx_sizeBase1 ((X Z class)) (base-stmt 1) (base-proof 1))
		(theorem F pub sx_sizeBase2 ((X Z class)) (base-stmt 2) (base-proof 2))
		(theorem F pub sx_sizeBase3 ((X Z class)) (base-stmt 3) (base-proof 3))
		(theorem F pub sx_sizeBase4 ((X Z class)) (base-stmt 4) (base-proof 4))
		(theorem F pub sx_sizeBase5 ((X Z class)) (base-stmt 5) (base-proof 5))
		(theorem F pub sx_sizeBase6 ((X Z class)) (base-stmt 6) (base-proof 6))
		(theorem F pub sx_sizeBase7 ((X Z class)) (base-stmt 7) (base-proof 7))
		(theorem F pub sx_sizeBase8 ((X Z class)) (base-stmt 8) (base-proof 8))
		(theorem F pub sx_sizeStep1 ((X Y Z class)) (step-stmt 1) (step-proof 1))
		(theorem F pub sx_sizeStep2 ((X Y Z class)) (step-stmt 2) (step-proof 2))
		(theorem F pub sx_sizeStep3 ((X Y Z class)) (step-stmt 3) (step-proof 3))
		(theorem F pub sx_sizeStep4 ((X Y Z class)) (step-stmt 4) (step-proof 4))
		(theorem F pub sx_sizeStep5 ((X Y Z class)) (step-stmt 5) (step-proof 5))
		(theorem F pub sx_sizeStep6 ((X Y Z class)) (step-stmt 6) (step-proof 6))
		(theorem F pub sx_sizeStep7 ((X Y Z class)) (step-stmt 7) (step-proof 7))
		(theorem F pub sx_sizeStep8 ((X Y Z class)) (step-stmt 8) (step-proof 8))

		# --Intro at classes: a node and a cons of sized parts are sized
		(theorem F sxz_nodeI0 ((S L class) (bound r y s set))
			#"ws_isSet S -> ws_isSet L -> sx_lsized L -> sx_ind sxz_R (ws_pr (ws_pr mz (ws_pr S L)) (ms (sx_lsize L)))"
			(lets ((g '(Lsyl anl (Lsyl anl anl))) (er '(Lsyl anr (Lsyl anl anl))) (es '(Lsyl anr anl)) (ey 'anr)
					(fr (fst er)) (sfr (snd fr)) (sr (snd er))
					(ss '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (sl '(Lsyl anr (Lsyl anl (Lsyl anl anl)))))
				`(exp @ exp @ !! opsUse r (Lsyl sx_indSet anr) @ !! opsUse s (Lsyl anl (Lsyl anl anl)) @
					!! opsUse y (sylc ws_prSet (sylc ws_prSet (La1i sx_nilSet) (sylc ws_prSet ,ss ,sl)) (La1i (ws_natSet (pSuccNat sxz_valNat)))) @
					mpbid (Lsyl sx_indCong ,ey)
						,(mp* 'sxz_iNode (list `(mpbird (Lsyl sx_indCong ,er) (Lsyl anr ,g))
							(tr fr `(sylc ws_prEq (La1i mEqId) ,(sym sfr)))
							`(mpbird (Lsyl bNatCong ,sr) (La1i sxz_valNat))
							(tr ey `(sylc ws_prEq (sylc ws_prEq (La1i mEqId) (sylc ws_prEq ,(sym es) ,(sym sfr))) (Lsyl Tsuceq ,(sym sr)))))))))
		(theorem F sxz_nodeI ((S L class))
			#"ws_isSet S -> ws_isSet L -> sx_lsized L -> sx_ind sxz_R (ws_pr (ws_pr mz (ws_pr S L)) (ms (sx_lsize L)))"
			(with-dummies (r y s) (quote sxz_nodeI0)))
		(theorem F pub sx_sizedNode ((S L class))
			#"ws_isSet S -> ws_isSet L -> sx_lsized L -> sx_sized (sx_node S L) /\ sx_size (sx_node S L) = ms (sx_lsize L)"
			(lets ((n (mp* 'sxz_nodeI '((Lsyl anl anl) (Lsyl anr anl) anr))))
				`(exp @ exp @ iand (Lsyl sxz_sizedI ,n) (Lsyl sxz_atN ,n))))
		(theorem F sxz_consI0 ((A T class) (bound p r y set))
			#"ws_isSet A -> ws_isSet T -> sx_sized A -> sx_lsized T -> sx_ind sxz_R (ws_pr (ws_pr (ms mz) (ws_pr A T)) (pAdd (ms (sx_size A)) (sx_lsize T)))"
			(lets ((g '(Lsyl anl (Lsyl anl anl))) (ep '(Lsyl anr (Lsyl anl anl))) (er '(Lsyl anr anl)) (ey 'anr)
					(fp (fst ep)) (sfp (snd fp)) (sp (snd ep)) (fr (fst er)) (sfr (snd fr)) (sr (snd er))
					(sa '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl))))) (st '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl))))))
				`(exp @ exp @ exp @ !! opsUse p (Lsyl sx_indSet (Lsyl anr anl)) @ !! opsUse r (Lsyl sx_indSet (Lsyl anr anl)) @
					!! opsUse y (sylc ws_prSet (sylc ws_prSet (La1i (ws_natSet (pSuccNat pZeroNat))) (sylc ws_prSet ,sa ,st))
						(La1i (ws_natSet (pAddNat (pSuccNat sxz_valNat) sxz_valNat)))) @
					mpbid (Lsyl sx_indCong ,ey)
						,(mp* 'sxz_iCons (list `(mpbird (Lsyl sx_indCong ,ep) (Lsyl anr (Lsyl anl ,g))) `(mpbird (Lsyl sx_indCong ,er) (Lsyl anr ,g))
							(tr fp `(sylc ws_prEq (La1i mEqId) ,(sym sfp))) (tr fr `(sylc ws_prEq (La1i mEqId) ,(sym sfr)))
							`(mpbird (Lsyl bNatCong ,sp) (La1i sxz_valNat)) `(mpbird (Lsyl bNatCong ,sr) (La1i sxz_valNat))
							(tr ey `(sylc ws_prEq (sylc ws_prEq (La1i mEqId) (sylc ws_prEq ,(sym sfp) ,(sym sfr)))
								(sylc pAddEq (Lsyl Tsuceq ,(sym sp)) ,(sym sr)))))))))
		(theorem F sxz_consI ((A T class))
			#"ws_isSet A -> ws_isSet T -> sx_sized A -> sx_lsized T -> sx_ind sxz_R (ws_pr (ws_pr (ms mz) (ws_pr A T)) (pAdd (ms (sx_size A)) (sx_lsize T)))"
			(with-dummies (p r y) (quote sxz_consI0)))
		(theorem F pub sx_lsizedCons ((A T class))
			#"ws_isSet A -> ws_isSet T -> sx_sized A -> sx_lsized T -> sx_lsized (ws_pr A T) /\ sx_lsize (ws_pr A T) = pAdd (ms (sx_size A)) (sx_lsize T)"
			(lets ((n (mp* 'sxz_consI '((Lsyl anl (Lsyl anl anl)) (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl) anr))))
				`(exp @ exp @ exp @ iand (Lsyl sxz_lsizedI ,n) (Lsyl sxz_atN ,n))))

		# --Types are sized, by their induction; Nat as the pattern
		(define (bit-in sym ctx sx)
			`(sylc (sx_abI sx_sizedEq) (La1i (ax_mp ws_setSet ,(string->symbol (string-append "sx_" sym "_set"))))
				(Lsyl anl ,(mp* 'sx_sizedNode (list `(La1i (ws_natSet ,(string->symbol (string-append "sym_" sym "_nat"))))
					'(La1i (ws_prSet ws_setSet sx_nilSet))
					`(Lsyl anl ,(mp* 'sx_lsizedCons (list '(La1i ws_setSet) '(La1i sx_nilSet) `(Lsyl (bi1i (mBeta (Lsyl sx_sizedEq (bi2i mSetEq)))) ,sx)
						'(La1i sx_lsizedZ)))))))))
		(theorem F pub sx_natSized ((X class)) #"sx_isNat X -> sx_sized X"
			(with-dummies (v1 v2 v3 v4 y x) `(Lsyl (sx_abE sx_sizedEq) @ sx_isNatInd
				(sx_abI sx_sizedEq sx_Z_set (ax_mp (sx_sizedNode (ws_natSet sym_Z_nat) sx_nilSet sx_lsizedZ) anl))
				(exp @ exp ,(bit-in "B0" 3 '(Lsyl anr anl)))
				(exp ,(bit-in "B1" 2 'anr)))))

		# --The decrease at a call site `z = sx_argK x` under a sized `x`, for (bootstrap sx rec gen)'s DECS
		(theorem F pub rec_sizeDec1 ((x z set)) #"sx_sized x -> z = sx_arg1 x -> pNat (sx_size z) /\ paLT (sx_size z) (sx_size x)" 'sx_sizeArg1)
		(theorem F pub rec_sizeDec2 ((x z set)) #"sx_sized x -> z = sx_arg2 x -> pNat (sx_size z) /\ paLT (sx_size z) (sx_size x)" 'sx_sizeArg2)
		(theorem F pub rec_sizeDec3 ((x z set)) #"sx_sized x -> z = sx_arg3 x -> pNat (sx_size z) /\ paLT (sx_size z) (sx_size x)" 'sx_sizeArg3)
		(theorem F pub rec_sizeDec4 ((x z set)) #"sx_sized x -> z = sx_arg4 x -> pNat (sx_size z) /\ paLT (sx_size z) (sx_size x)" 'sx_sizeArg4)
		(theorem F pub rec_sizeDec5 ((x z set)) #"sx_sized x -> z = sx_arg5 x -> pNat (sx_size z) /\ paLT (sx_size z) (sx_size x)" 'sx_sizeArg5)
		(theorem F pub rec_sizeDec6 ((x z set)) #"sx_sized x -> z = sx_arg6 x -> pNat (sx_size z) /\ paLT (sx_size z) (sx_size x)" 'sx_sizeArg6)
		(theorem F pub rec_sizeDec7 ((x z set)) #"sx_sized x -> z = sx_arg7 x -> pNat (sx_size z) /\ paLT (sx_size z) (sx_size x)" 'sx_sizeArg7)
		(theorem F pub rec_sizeDec8 ((x z set)) #"sx_sized x -> z = sx_arg8 x -> pNat (sx_size z) /\ paLT (sx_size z) (sx_size x)" 'sx_sizeArg8)

		# --Demo: the depth of the first-argument chain of any sized value
		(generate F
			(λ (env m)
				(rec-fn env rec-cong-table 'sdep
					'(ws_if (sx_sized X) (ws_if (wceq (sx_head X) (sym_Z)) (mz) (ms (rec_app R (sx_arg1 X)))) (mz))
					'(sx_size X)
					'auto)))
		(theorem F pub sdep_Z () #"sdep sx_Z = mz"
			'(Teqtr (sdep_eq sx_Z_set (sdep_stepSet sx_Z_set)) (Teqtr (ws_ifT (sx_natSized sx_isNat_Z)) (ws_ifT sx_headNode))))
		# 3 arguments packed by ws_pr, measured on the second
		(generate F
			(λ (env m)
				(rec-fn env rec-cong-table 'sdep3
					'(ws_if (sx_sized (ws_fst (ws_snd X)))
						(ws_if (wceq (sx_head (ws_fst (ws_snd X))) (sym_Z)) (ws_fst X)
							(ms (rec_app R (ws_pr (ws_fst X) (ws_pr (sx_arg1 (ws_fst (ws_snd X))) (ws_snd (ws_snd X)))))))
						(mz))
					'(sx_size (ws_fst (ws_snd X)))
					'auto)))
		# a call 2 arguments deep, like code-size's on (sx_arg2 (sx_arg1 c))
		(generate F
			(λ (env m)
				(rec-fn env rec-cong-table 'cdep
					'(ws_if (sx_sized X) (ws_if (wceq (sx_head X) (sym_Z)) (mz) (ms (rec_app R (sx_arg2 (sx_arg1 X))))) (mz))
					'(sx_size X)
					'auto)))
		# 3 deep, packed: measured on the second component
		(generate F
			(λ (env m)
				(rec-fn env rec-cong-table 'c3dep
					'(ws_if (sx_sized (ws_snd X)) (ws_if (wceq (sx_head (ws_snd X)) (sym_Z)) (ws_fst X)
						(rec_app R (ws_pr (ws_fst X) (sx_arg8 (sx_arg1 (sx_arg3 (ws_snd X))))))) (mz))
					'(sx_size (ws_snd X))
					'auto)))

		# --Every value of a type rule is sized, by (bootstrap sx rec sized)
		(theorem F sxz_inT ((a set) (T class) (bound x set)) #"A. x (x ec. T -> sx_sized x) -> a ec. T -> sx_sized a"
			'(!! get x @ exp @ exp @ mpbid (Lsyl sx_sizedEq (Lsyl (bi2i mSetEq) (Lsyl anl anl))) (Lmpd (sylc ax_8b (Lsyl eqcom (Lsyl anl anl)) anr) (Lsyl anr anl))))
		(generate F
			(λ (env m)
				(append (rec-sized env 'rec_sizedNat 'sxr_NatAt '()) (rec-sized env 'rec_sizedBool 'sxr_BoolAt '())
					(rec-sized env 'rec_sizedOption 'sxr_OptionAt '()) (rec-sized env 'rec_sizedList 'sxr_ListAt '()))))

		# --Lists: the tail of a non-empty list and a node's argument list are smaller
		(theorem F sxz_ltT2 ((A T class)) #"pNat A -> pNat T -> paLT T (pAdd (ms A) T)"
			'(exp @ sylc sxz_ltI anl (mEqTrd (DaddSass anr anl) (Daddcom anr (Lsyl pSuccNat anl)))))
		(theorem F pub rec_lsizeTail ((x z set)) #"sx_lsized x /\ ~ x = mz -> z = ws_snd x -> pNat (sx_lsize z) /\ paLT (sx_lsize z) (sx_lsize x)"
			(lets ((e '(Lmpd (Lsyl sxz_lcase (Lsyl anl anl)) (eord (exp (sylc absurd (Lsyl anr (Lsyl anl anl)) anr)) (exp anr))))
					(ci `(Lsyl sxz_consInv (mpbid (Lsyl sx_lsizedEq ,e) (Lsyl anl anl)))))
				`(exp @ iand (La1i sxz_valNat) @ mpbird (sylc sxz_ltEq (Lsyl sx_lsizeEq anr) ,(tr `(Lsyl sx_lsizeEq ,e) `(Lsyl anr (Lsyl anr ,ci))))
					(sylc sxz_ltT2 (La1i sxz_valNat) (La1i sxz_valNat)))))
		(theorem F pub rec_sizeArgs ((x z set)) #"sx_sized x -> z = sx_args x -> pNat (sx_lsize z) /\ paLT (sx_lsize z) (sx_size x)"
			'(exp @ iand (La1i sxz_valNat) @ mpbird (sylc sxz_ltEq (Lsyl sx_lsizeEq anr) (Lsyl anr (Lsyl anr (Lsyl sxz_nodeInv anl))))
				(La1i (ax_mp sxz_valNat ordLtSuccSelf))))

		# --Demo: the length of an argument list, by its tails
		(generate F
			(λ (env m)
				(rec-fn env rec-cong-table 'llen
					'(ws_if (sx_lsized X) (ws_if (wceq X (mz)) (mz) (ms (rec_app R (ws_snd X)))) (mz))
					'(sx_lsize X)
					'auto)))
		(theorem F pub llen_nil () #"llen mz = mz"
			'(Teqtr (llen_eq sx_nilSet (llen_stepSet sx_nilSet)) (Teqtr (ws_ifT sx_lsizedZ) (ws_ifT mEqId))))))
