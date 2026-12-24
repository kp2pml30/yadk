# How the output meets an op of the program that may have several outcomes
(define-library (backend object proof calls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim ms2-set)
		(prefix (only (backend object proof ends) F) backend/object/proof/ends:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/calls"))
		(import-unit F backend/object/proof/ends:F)
		(define str string-append)
		(define tr 'sxd_trSet)
		(define ms2-nat (ms2-set nat))
		(define word (pS (num 0) (num 64)))

		(def F obl_callDoes ((P D Q L F O class) (t m g h n v p q set) (dummy w u n3 n4 e set)) wff
			#"E. w E. n3 E. e yb_op P D F t m (pr (yb_bv u40) w) n3 e /\ A. u A. n3 A. e (yb_op P D F t m u n3 e -> E. w E. n4 ((u = pr (yb_bv u40) w /\ yb_bits u40 w) /\ (yo_op Q O h n g (pr (yb_bv u40) w) h n4 e /\ obl_store n3 n4 h L v p q)))")
		(def F obl_doDoes ((P D Q L F O class) (t m g h n v p q set) (dummy u n3 n4 e set)) wff
			#"E. n3 yb_op P D F t m mz n3 mz /\ A. u A. n3 A. e (yb_op P D F t m u n3 e -> E. n4 (e = mz /\ (yo_op Q O h n g mz h n4 mz /\ obl_store n3 n4 h L v p q)))")
		(define does "obl_callDoes P D Q L F O t m g h n v p q")
		(define do-does "obl_doDoes P D Q L F O t m g h n v p q")
		(theorem F obl_callCan ((P D Q L F O class) (t m g h n v p q set) (bound w n3 e set)) (str does " -> E. w E. n3 E. e yb_op P D F t m (pr (yb_bv u40) w) n3 e")
			(named 'anl))
		(theorem F obl_callEach ((P D Q L F O class) (t m g h n v p q set) (bound w u n3 n4 e set))
			(str does " -> yb_op P D F t m u n3 e -> E. w E. n4 ((u = pr (yb_bv u40) w /\\ yb_bits u40 w) /\\ (yo_op Q O h n g (pr (yb_bv u40) w) h n4 e /\\ obl_store n3 n4 h L v p q))")
			(named '(Lsyl (!! eal e) (Lsyl (!! eal n3) (Lsyl (!! eal u) anr)))))
		(theorem F obl_doCan ((P D Q L F O class) (t m g h n v p q set) (bound n3 set)) (str do-does " -> E. n3 yb_op P D F t m mz n3 mz") (named 'anl))
		(theorem F obl_doEach ((P D Q L F O class) (t m g h n v p q set) (bound u n3 n4 e set))
			(str do-does " -> yb_op P D F t m u n3 e -> E. n4 (e = mz /\\ (yo_op Q O h n g mz h n4 mz /\\ obl_store n3 n4 h L v p q))")
			(named '(Lsyl (!! eal e) (Lsyl (!! eal n3) (Lsyl (!! eal u) anr)))))

		# --Steps of the output from a let and a do of a class
		(theorem F obl_stepLetC ((P D X F J V class) (m t n e set) (bound m1 t1 x1 f1 j1 v1 n1 e1 set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hV #"xSet V"))
			#"yb_op P D F t m V n e /\ ~ V = mz -> pr (yb_state m t (yb_let X F J)) (pr e (yb_state n (yb_set t X V) J)) e. yb_step P D"
			(of-names `((m1 ,V) (t1 ,V) (x1 hX) (f1 hF) (j1 hJ) (v1 hV) (n1 ,V) (e1 ,V))
				'(imp (and (yb_op P D f1 t1 m1 v1 n1 e1) (not (= v1 mz))) (wcel (pr (yb_state m1 t1 (yb_let x1 f1 j1)) (pr e1 (yb_state n1 (yb_set t1 x1 v1) j1))) (yb_step P D)))
				'(!! abp_ybLet m1 t1 x1 f1 j1 v1 n1 e1)))
		(theorem F obl_stepDoC ((P D F J class) (m t n set) (bound m1 t1 f1 j1 v1 n1 e1 set) (hF #"xSet F") (hJ #"xSet J"))
			#"yb_op P D F t m mz n mz -> pr (yb_state m t (yb_do F J)) (pr mz (yb_state n t J)) e. yb_step P D"
			`(Lsyl ,(of-names `((m1 ,V) (t1 ,V) (f1 hF) (j1 hJ) (v1 ,(num 0)) (n1 ,V) (e1 ,(num 0)))
				'(imp (and (yb_op P D f1 t1 m1 v1 n1 e1) (= v1 mz)) (wcel (pr (yb_state m1 t1 (yb_do f1 j1)) (pr e1 (yb_state n1 t1 j1))) (yb_step P D)))
				'(!! abp_ybDo m1 t1 f1 j1 v1 n1 e1)) (iand Lid ,same)))
		(theorem F obl_letOutcome ((P D X F J class) (m t e r set) (bound k1 x1 f1 j1 r1 e2 r2 v n set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J"))
			#"T. -> pr (yb_state m t (yb_let X F J)) (pr e r) e. yb_step P D -> E. e2 E. r2 (pr e r = pr e2 r2 /\ E. v E. n (yb_op P D F t m v n e2 /\ (~ v = mz /\ r2 = yb_state n (yb_set t X v) J)))"
			`(La1i (ax_mp mEqId ,(of-names `((x1 hX) (f1 hF) (j1 hJ) (k1 ,(pS (num 5) 'hX 'hF 'hJ)) (r1 ,(pS V V)))
				'(imp (= k1 (yb_let x1 f1 j1)) (imp (wcel (pr (yb_state m t k1) r1) S)
					(ex e2 (ex r2 (and (= r1 (pr e2 r2)) (ex v (ex n (and (yb_op P D f1 t m v n e2) (and NONZERO (= r2 (yb_state n (yb_set t x1 v) j1)))))))))))
				'(!! abp_ybLetE e2 r2 v n)))))
		(theorem F obl_doOutcome ((P D F J class) (m t e r set) (bound k1 f1 j1 r1 e2 r2 v n set) (hF #"xSet F") (hJ #"xSet J"))
			#"T. -> pr (yb_state m t (yb_do F J)) (pr e r) e. yb_step P D -> E. e2 E. r2 (pr e r = pr e2 r2 /\ E. v E. n (yb_op P D F t m v n e2 /\ (v = mz /\ r2 = yb_state n t J)))"
			`(La1i (ax_mp mEqId ,(of-names `((f1 hF) (j1 hJ) (k1 ,(pS (num 6) 'hF 'hJ)) (r1 ,(pS V V)))
				'(imp (= k1 (yb_do f1 j1)) (imp (wcel (pr (yb_state m t k1) r1) S)
					(ex e2 (ex r2 (and (= r1 (pr e2 r2)) (ex v (ex n (and (yb_op P D f1 t m v n e2) (and ZERO (= r2 (yb_state n t j1)))))))))))
				'(!! abp_ybDoE e2 r2 v n)))))
		(theorem F obl_wordNz ((w set)) #"~ pr (yb_bv u40) w = mz" `(xPairNe ,word))
		(theorem F obl_envSetC ((L A G P Q X V U Y class) (t t2 set) (hX #"xSet X") (hV #"xSet V") (hU #"xSet U") (hY #"xSet Y") (hP #"xSet P") (hQ #"xSet Q"))
			#"obl_env L A G t P Q /\ ~ X = mz -> t2 = yb_set t (ms (ms X)) (pr U Y) /\ (pNat Y /\ obl_val L A V (pr U Y)) -> obl_env L A (yb_set G X V) t2 P Q"
			(of-names '((x1 hX))
				'(imp (and ENV (not (= x1 mz))) (imp (and (= t2 (yb_set t (ms (ms x1)) (pr U Y))) VAL) (obl_env L A (yb_set G x1 V) t2 P Q)))
				'(obl_envSet hV hU hY hP hQ)))
		# from A in the context, B left as a premise: B may bind names that are taken after it
		(theorem F obl_leftIn ((G A B Q wff) (h #"G /\ A -> B -> Q")) #"G -> A /\ B -> Q" '(exp (Lmpd anrr (Lsyl h (iand anl anrl)))))

		# In the context are the states and the text, the state of the program, the op, what F does: 4 levels, then D facts more
		(define (hyp d i) (if (= i 1) (up (+ d 3)) (at (+ d 4) i)))
		(define (states d . path) (apply pth (cons (hyp d 1) (cons 'anl path))))
		(define (inbody d) (states d 'anr 'anl))
		(define (store d) (states d 'anr 'anr 'anl))
		(define (env d) (states d 'anr 'anr 'anr))
		(define (a-is d) (pth (hyp d 1) 'anr))
		(define (meets can each) (named `(exp (exp (exp (iand ,can (!! iald e1 (!! iald c1 (exp ,each)))))))))
		(define (can p step) `(Lsyl (!! obl_canStep p1) ,(put-names '() `((p1 ,p)) (λ (lf eq) (lf '(wcel (pr a p1) S) step)))))
		# the outcome of the output at depth 1, by INV: E1 and C1 are e2 and r2 at depth 2, and v2 and n2 are of the op at depth 3
		(define (outcome inv rest)
			`(Lmpd ,(mps inv '(La1i tru) `(sylc xElL (Lsyl xEq1 ,(a-is 1)) anr)) (!! opsElim e2 (!! opsElim r2 (obl_leftIn ,(elim '(v2 n2) rest))))))
		(define (ends d) `(xInjD ,V ,V ,V ,V ,(at d 2)))

		(define (call-stmt J met)
			(str "(yb_layout P D /\\ (obl_inBody (sx_oLet x f k) e g /\\ (obl_store m n h L v p q /\\ obl_env L v g t p q))) /\\ a = yb_state m t (yb_let (ms (ms (natv x))) F (sxd_term " J ")) -> "
				"b = yo_state h n g (yod_term (sx_oLet x f k)) -> yod_op f = O /\\ ol_result f = sx_kOther -> " does " -> " met))
		(define (do-stmt J met)
			(str "(yb_layout P D /\\ (obl_inBody (sx_oDo f k) e g /\\ (obl_store m n h L v p q /\\ obl_env L v g t p q))) /\\ a = yb_state m t (yb_do F (sxd_term " J ")) -> "
				"b = yo_state h n g (yod_term (sx_oDo f k)) -> yod_op f = O -> " do-does " -> " met))
		# at the lowered body, by the theorem with any text
		(define (at-lowered by rel) `(exp (exp (exp (Lmpd ,(mps by (up 3) (at 3 1) (at 3 2) 'anr) (Lsyl (,rel ,V ,V ,V) ,(pth (up 3) 'anl 'anr 'anl)))))))
		(theorem F obl_callMeetsAt ((P D Q L F O f J class) (a b e m t h n g v p q x k set) (hF #"xSet F") (hO #"xSet O"))
			(call-stmt "J" "obl_metBy P D Q (obl_after L v p q (sx_Cons (sx_kBind x (ol_result f)) e) J k) a b")
			(let* ((form (λ (d) `(Lsyl obl_formLet ,(pth (inbody d) 'anl 'anl)))) (val (pS word V)) (fact (at 4 4)) (stored (pth fact 'anr 'anr))
					(v-is (pth fact 'anl 'anl)) (bits (pth fact 'anl 'anr)) (g2 `(abp_setSet ,V (xSetP ,nat ,val))) (t2 `(abp_setSet ,V (xSetP ,ms2-nat ,val))))
				(define can-step
					`(Lmpd (Lsyl (!! obl_callCan w3 n3 e3) anr) ,(elim '(w3 n3 e3) (can (pS V V t2 tr)
						`(sylc xElL (Lsyl xEq1 (opsSym ,(a-is 1))) (Lsyl (obl_stepLetC ,ms2-nat hF ,tr ,val) (iand anr (La1i obl_wordNz))))))))
				(define b-is
					`(mEqTrd ,(hyp 4 2) ,(congr 'congr_yo_state same same same
						`(mEqTrd ,(mps 'yod_termLet (fst (form 4)) (pth (form 4) 'anr 'anl) (pth (form 4) 'anr 'anr)) (sylc xPairEq ,same (sylc xPairEq ,same (sylc xPairEq ,(fst (hyp 4 3)) ,same)))))))
				(define source
					`(sylc xElL (Lsyl xEq1 (opsSym ,b-is)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst (ends 4)))))
						(Lsyl (obp_let hO ,V ,V ,V ,val ,V ,V ,V ,nat ,tr) (iand ,(pth fact 'anr 'anl) (La1i obl_wordNz))))))
				(define good
					(mps `(obl_letGoodAt ,word ,V ,V ,V) `(iand ,(inbody 5)
						(iand (sylc obl_knownOther ,(snd (hyp 5 3)) (La1i (obl_bvNotAny ,(num 64)))) (Lsyl (obl_fitsBits ,(num 64) ,V) (Lsyl ,bits anl)))) 'anr))
				(define env-up
					(mps `(obl_envSetC ,nat ,val ,word ,V ,V ,V) `(iand ,(env 6) ,(fst `(Lsyl obl_fitsLet ,(pth (inbody 6) 'anl))))
						`(iand anr (iand (Lsyl anl (Lsyl anr (Lsyl ,bits ,(up 2)))) (La1i (obl_valWordI ,(num 64) ,V))))))
				(define next `(!! opsUse t2 (La1i ,t2) (sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same 'anr same))
					,(mps 'obl_nextAt `(Lsyl ,(mps 'obl_goodNext good `(Lsyl ,stored anl)) anl) env-up))))
				(meets can-step (outcome `(!! obl_letOutcome k1 x1 f1 j1 r1 e2 r2 v2 n2 ,ms2-nat hF ,tr)
					`(Lmpd ,(mps '(!! obl_callEach w3 v2 n2 n4 e2) (hyp 3 4) 'anrl) ,(elim '(w3 n4)
						(put-names '() `((d1 ,(pS V V g2 tr))) (λ (lf eq)
							`(iand ,(lf '(wcel (pr b (pr e1 d1)) (yo_step Q)) source)
								(sylc xElL (Lsyl xEq1 (opsSym (Lsyl (mEqTrd ,(snd (ends 4)) (mEqTrd ,(pth (at 4 3) 'anr 'anr)
									,(congr 'congr_yb_state same (congr 'congr_yb_set same same v-is) same))) anl))) ,next))))))))))

		(theorem F pub obl_callMeets ((P D Q L F O f class) (a b e m t h n g v p q x k set) (hF #"xSet F") (hO #"xSet O"))
			(call-stmt "(ol_term k (sx_Cons (sx_kBind x (ol_result f)) e))" "obl_meets P D Q L a b") (at-lowered '(obl_callMeetsAt hF hO) 'obl_metLetRel))

		(theorem F obl_doMeetsAt ((P D Q L F O f J class) (a b e m t h n g v p q k set) (hF #"xSet F") (hO #"xSet O"))
			(do-stmt "J" "obl_metBy P D Q (obl_after L v p q e J k) a b")
			(let* ((form (λ (d) `(Lsyl obl_formDo ,(pth (inbody d) 'anl 'anl)))) (fact (at 4 4)))
				(define can-step
					`(Lmpd (Lsyl (!! obl_doCan n3) anr) ,(elim '(n3) (can (pS (num 0) V V tr)
						`(sylc xElL (Lsyl xEq1 (opsSym ,(a-is 1))) (Lsyl (obl_stepDoC hF ,tr) anr))))))
				(define b-is
					`(mEqTrd ,(hyp 4 2) ,(congr 'congr_yo_state same same same
						`(mEqTrd ,(mps 'yod_termDo (fst (form 4)) (snd (form 4))) (sylc xPairEq ,same (sylc xPairEq ,(hyp 4 3) ,same))))))
				(define source
					`(sylc xElL (Lsyl xEq1 (opsSym ,b-is)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym (mEqTrd ,(fst (ends 4)) ,(fst fact)))))
						(Lsyl (obp_do hO ,V ,V ,V ,V ,V ,(num 0) ,tr) ,(pth fact 'anr 'anl)))))
				(define next
					(mps 'obl_nextAt (mps 'obl_goodNext `(Lsyl (obl_afterGood ,V ,V ,V) (iand (Lsyl anr (Lsyl obl_inDo ,(inbody 5))) anr)) `(Lsyl ,(pth fact 'anr 'anr) anl)) (env 5)))
				(meets can-step (outcome `(!! obl_doOutcome k1 f1 j1 r1 e2 r2 v2 n2 hF ,tr)
					`(Lmpd ,(mps '(!! obl_doEach v2 n2 n4 e2) (hyp 3 4) 'anrl) ,(elim '(n4)
						(put-names '() `((d1 ,(pS V V V tr))) (λ (lf eq)
							`(iand ,(lf '(wcel (pr b (pr e1 d1)) (yo_step Q)) source)
								(sylc xElL (Lsyl xEq1 (opsSym (Lsyl (mEqTrd ,(snd (ends 4)) ,(pth (at 4 3) 'anr 'anr)) anl))) ,next))))))))))
		(theorem F pub obl_doMeets ((P D Q L F O f class) (a b e m t h n g v p q k set) (hF #"xSet F") (hO #"xSet O"))
			(do-stmt "(ol_term k e)" "obl_meets P D Q L a b") (at-lowered '(obl_doMeetsAt hF hO) 'obl_metDoRel))

		(theorem F pub obl_memDown ((P D Q F H M G V H2 M2 E X class)) #"F = pr u2 X -> yo_op Q F H M G V H2 M2 E -> yb_op P D F G M V M2 E /\ E = mz"
			(named `(exp (Lmpd ,(mps 'obp_opMemE 'anl 'anr) (exp (iand (orld (orrd (iand anrl (Lsyl anrr anr)))) (Lsyl anrr anr)))))))
		(theorem F pub obl_sysDown ((P D Q F H M G V H2 M2 E X class)) #"F = pr u4 X -> yo_op Q F H M G V H2 M2 E -> yb_op P D F G M V M2 E"
			(named `(exp (orrd (orld ,(fst (mps 'obp_opSysE 'anl 'anr)))))))
		(theorem F pub obl_fdDown ((P D Q F H M G V H2 M2 E X class)) #"F = pr u10 X -> yo_op Q F H M G V H2 M2 E -> yb_op P D F G M V M2 E"
			(named `(exp (orrd (orrd ,(fst (mps 'obp_opFdE 'anl 'anr)))))))
		))
