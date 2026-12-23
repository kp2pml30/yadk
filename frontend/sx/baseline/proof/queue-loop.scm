# The run of `sk_loop`: what a state of it leaves of the queue and of the result
(define-library (frontend sx baseline proof queue-loop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(prefix (only (frontend sx baseline proof queue-lists) F) frontend/sx/baseline/proof/queue-lists:))
	(export F by facts part part-set at-part set-of clash-nodes rev-ty len-ty len-nat nil-ty sized-nil loop-facts)
	(begin
		(define F (unit "frontend/sx/baseline/proof/queue-loop"))
		(import-unit F frontend/sx/baseline/proof/queue-lists:F)

		(define any '(La1i xSetS))
		(define nil-set '(La1i sx_Nil_set))
		(define (set-of p) (list 'Lsyl 'sx_indSet p))
		(define (head-of p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		# anything, from P and Q: G -> sx_head A = the symbol S, T
		(define (clash-heads s t p q) `(sylc absurd (La1i ,(sx-sym-ne s t)) ,(tr2 p q)))
		# from P: G -> S .. = T ..
		(define (clash-nodes s t p) (clash-heads s t (head-of (sym p)) '(La1i sx_headNode)))
		# G -> Q by THM: P -> P' -> .. -> Q, from its premises; P /\ P' /\ .. from its parts
		(define (by thm p . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,thm ,p) ps))
		(define (facts p . ps) (fold (λ (l r) `(iand ,l ,r)) p ps))
		# the induction for a statement about X, CONG that it is of equal classes
		(define (by-type cong ind) `(Lsyl (!! sx_abE q v ,cong) ,ind))
		(define (in-type cong set p) `(sylc (!! sx_abI q v ,cong) ,set ,p))

		# -- The cases of a typed value

		(theorem F skqDoC ((A B class)) #"A = B -> (sx_isSDo A <-> sx_isSDo B)" (proof (by congr)))
		(theorem F skqTermC ((A B class)) #"A = B -> (sx_isOTerm A <-> sx_isOTerm B)" (proof (by congr)))
		(theorem F skqListC ((T A B class)) #"A = B -> (sx_isList T A <-> sx_isList T B)" (proof (by congr)))
		(theorem F skqOfC ((T A B class)) #"A = B -> (A e. T <-> B e. T)" (proof (by congr)))
		(theorem F skqPair ((bound a b set) (C B class) (P (wff a b)) (q (wff b)) (r wff) (h #"a = C -> (P <-> q)") (k #"b = B -> (q <-> r)"))
			#"(xSet C /\ xSet B) /\ r -> E. a E. b P"
			'(Lsyl (!! skqWith a (!! exeqd b h)) (iand (Lsyl anl anl) (Lsyl (!! skqWith b k) (iand (Lsyl anr anl) anr)))))
		(define (list-cases x) (str x " = sx_Nil \\/ E. a E. l ((a e. T /\\ sx_isList T l) /\\ " x " = sx_Cons a l)"))
		(theorem F skqListsC ((bound a l set) (T X Y class)) (str "X = Y -> ((" (list-cases "X") ") <-> (" (list-cases "Y") "))") (proof (by congr)))
		(define (two a b eq-a eq-b node) `(!! skqPair ,a ,b (aneqd (aneq1d ,eq-a) (Teqeqd ,refl (sylc ,node Lid ,refl)))
			(aneqd (aneq2d ,eq-b) (Teqeqd ,refl (sylc ,node ,refl Lid)))))
		(theorem F skqLists ((bound a l c d set) (T X class)) (str "sx_isList T X -> (" (list-cases "X") ")")
			(let ((k '(!! skqListsC a l)))
				(by-type k `(!! sx_isListInd c d (ax_mp tru ,(in-type k nil-set `(orld ,refl)))
					(exp (exp ,(in-type k '(La1i (ax_mp xSetS (ax_mp xSetS sx_Cons_set)))
						`(orrd (Lsyl ,(two 'a 'l 'skqOfC 'skqListC 'sx_Cons_eq)
							(iand (iand ,any ,any) (iand (iand (Lsyl sx_elOf (Lsyl anl anl)) (Lsyl anr anl)) ,refl)))))))))))
		(define (move-cases x)
			(str "(" x " = sx_mBad \\/ E. a E. b ((sx_isSDo a /\\ sx_isList sxt_SDo b) /\\ " x " = sx_mGo a b)) \\/ E. a E. b ((sx_isOTerm a /\\ sx_isList sxt_SDo b) /\\ " x " = sx_mEnd a b)"))
		(theorem F skqMovesC ((bound a b set) (X Y class)) (str "X = Y -> ((" (move-cases "X") ") <-> (" (move-cases "Y") "))") (proof (by congr)))
		(theorem F skqMoves ((bound a b c d set) (X class)) (str "sx_isSMove X -> (" (move-cases "X") ")")
			(let ((k '(!! skqMovesC a b)) (both (λ (cong node) `(Lsyl ,(two 'a 'b cong 'skqListC node) (iand (iand ,any ,any) (iand Lid ,refl))))))
				(by-type k `(!! sx_isSMoveInd c d (ax_mp tru ,(in-type k '(La1i sx_mBad_set) `(orld (orld ,refl))))
					(exp ,(in-type k '(La1i (ax_mp xSetS (ax_mp xSetS sx_mGo_set))) `(orld (orrd ,(both 'skqDoC 'sx_mGo_eq)))))
					(exp ,(in-type k '(La1i (ax_mp xSetS (ax_mp xSetS sx_mEnd_set))) `(orrd ,(both 'skqTermC 'sx_mEnd_eq))))))))
		# the types of the parts of a move that is given
		(define (move-parts head types)
			(let ((is '(La1i sx_headNode)) (part (λ (t cong node p) `(mpbid (La1i (ax_mp ,node ,cong)) ,p))))
				`(Lmpd (Lsyl sx_isSMoveInv Lid) (eord (eord (exp ,(clash-heads 'mBad head '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)) is))
						(exp ,(if (eq? head 'mGo) types (clash-heads 'mGo head '(Lsyl anl anr) is))))
					(exp ,(if (eq? head 'mEnd) types (clash-heads 'mEnd head '(Lsyl anl anr) is)))))))
		(define (parts cong) `(iand (mpbid (La1i (ax_mp sx_arg1Node ,cong)) (Lsyl anl (Lsyl anr anr))) (mpbid (La1i (ax_mp sx_arg2Node skqListC)) (Lsyl anr (Lsyl anr anr)))))
		(theorem F skqGoTy ((C I class)) #"sx_isSMove (sx_mGo C I) -> sx_isSDo C /\ sx_isList sxt_SDo I" (move-parts 'mGo (parts 'skqDoC)))
		(theorem F skqEndTy ((T J class)) #"sx_isSMove (sx_mEnd T J) -> sx_isOTerm T /\ sx_isList sxt_SDo J" (move-parts 'mEnd (parts 'skqTermC)))

		# -- A state of the run

		(def F local skqAt ((F Q A N D L X Y O R class)) wff
			#"((sx_isSDo D /\ (sx_isNat L /\ sx_isList sxt_Nat A)) /\ (sx_isNat F /\ ((sx_isList sxt_SDo X /\ sx_isList sxt_SDo Y) /\ sx_isList sxt_OBlock O))) /\ ((sk_loop F D L A X Y O = sx_Some R /\ Q = list_append sk_io R) /\ (N = pAdd (natv sk_first) (natv (list_len O)) /\ natv L = pAdd (ms N) (pAdd (natv (list_len X)) (natv (list_len Y)))))")
		# a part of a state, P its proof
		(define (at-part name p)
			(let ((path (case name
						((d) '(l l l)) ((l) '(l l r l)) ((a) '(l l r r)) ((f) '(l r l)) ((x) '(l r r l l)) ((y) '(l r r l r)) ((o) '(l r r r))
						((types) '(l)) ((run) '(r l l)) ((q) '(r l r)) ((n) '(r r l)) ((sum) '(r r r)))))
				(fold (λ (p s) (if (eq? s 'l) (fst p) (snd p))) `(Lsyl Lid ,p) path)))
		(define (part name d) (at-part name (up d)))
		(define (part-set name d) (set-of (part name d)))
		(theorem F skqMoveTy ((F Q A N D L X Y O R class)) #"skqAt F Q A N D L X Y O R -> sx_isSMove (sk_step D L A)"
			`(sxn_syl3 sk_stepTy ,(part 'd 0) ,(part 'l 0) ,(part 'a 0)))
		(theorem F skqOptionC ((T A B class)) #"A = B -> (sx_isOption T A <-> sx_isOption T B)" (proof (by congr)))
		(theorem F skqFuel ((F Q A N D L X Y O R class)) #"skqAt F Q A N D L X Y O R -> ~F = sx_Z"
			`(mtd (La1i ,(sx-sym-ne 'Some 'None)) (exp ,(tr2 '(La1i sx_headNode) (head-of (tr (sym (part 'run 1))
				(tr (by 'sk_loopEq 'anr refl refl refl refl refl refl)
					`(Lsyl skqLoopZ ,(facts '(La1i sx_isNat_Z) (part-set 'd 1) (part-set 'l 1) (part-set 'a 1) (part-set 'x 1) (part-set 'y 1) (part-set 'o 1))))))))))
		(theorem F skqHeadZ ((F class)) #"sx_isNat F /\ ~F = sx_Z -> ~sx_head F = sym_Z"
			(let ((digit (λ (s) `(exp (mtbird (Lsyl Teqeq1 (Lsyl anl anr)) (La1i ,(sx-sym-ne s 'Z)))))))
				`(Lmpd (Lsyl sx_isNatInv anl) (eord (eord (exp (sylc absurd (Lsyl anr anl) anr)) ,(digit 'B0)) ,(digit 'B1)))))
		(theorem F skqResult ((F Q A N D L X Y O R class)) #"skqAt F Q A N D L X Y O R -> sx_isList sxt_OBlock R"
			`(Lmpd (Lsyl sx_isOptionInv (mpbid (Lsyl skqOptionC ,(part 'run 0)) ,(apply by (cons 'sk_loopTy (map (λ (x) (part x 0)) '(f d l a x y o))))))
				(eord (exp ,(clash-nodes 'Some 'None 'anr)) (exp (Lsyl sx_isList_elE (sylc xElL (La1i sx_arg1Node) (Lsyl anr anr)))))))

		# -- The queue as 1 list, `list_append X (sk_rev Y sx_Nil)`

		(define (sized t) (if (eq? t 'do) 'sxt_SDoSized 'sxt_OBlockSized))
		(define (len p) `(Lsyl natvEq (Lsyl list_lenEq ,p)))
		(define (len-nat t p) `(Lsyl natvNat (sylc list_lenTy ,p (La1i ,(sized t)))))
		(define (app-ty x y) `(sxn_syl3 list_appendTy ,x ,y (La1i sxt_SDoSized)))
		(define (rev-ty x y) `(sxn_syl3 sk_revTy ,x ,y (La1i sxt_SDoSized)))
		(define nil-ty '(La1i sx_isList_Nil))
		(define sized-nil '(La1i (ax_mp sx_isList_Nil (ax_mp sxt_SDoSized sx_isListSized))))
		(define three #"(sx_isList sxt_SDo X /\ sx_isList sxt_SDo Y) /\ sx_isList sxt_SDo J")
		(theorem F skqRevOf ((T J Y class) (zT #"sxx_allSized T"))
			#"sx_isList T J /\ sx_isList T Y -> sk_rev (sk_rev J Y) sx_Nil = sk_rev Y J"
			`(Lmpd anr (sylc (!! skqSpec y (imeqd sx_indCong (Teqeqd (sylc sk_revEq (sylc sk_revEq (La1i mEqId) Lid) (La1i mEqId)) (sylc sk_revEq Lid (La1i mEqId)))))
				,(set-of 'anr) (Lsyl (!! skqRevRev y u zT) anl))))
		(theorem F skqRevLen ((T J Y class) (zT #"sxx_allSized T"))
			#"sx_isList T J /\ sx_isList T Y -> natv (list_len (sk_rev J Y)) = pAdd (natv (list_len J)) (natv (list_len Y))"
			`(Lmpd anr (sylc (!! skqSpec y (imeqd sx_indCong (Teqeqd ,(len '(sylc sk_revEq (La1i mEqId) Lid)) (sylc pAddEq (La1i mEqId) ,(len 'Lid)))))
				,(set-of 'anr) (Lsyl (!! skqLenRev y u zT) anl))))
		# what is queued goes behind it
		(theorem F skqQueued ((X Y J class))
			(str three " -> list_append X (sk_rev (sk_rev J Y) sx_Nil) = list_append (list_append X (sk_rev Y sx_Nil)) J")
			(lets ((x '(Lsyl anl anl)) (y '(Lsyl anr anl)))
				(tr `(sylc list_appendEq ,refl ,(tr `(Lsyl (skqRevOf sxt_SDoSized) (iand anr ,y)) `(Lsyl (skqRevOnto sxt_SDoSized) (iand ,y anr))))
					(sym `(Lmpd (iand ,(rev-ty y nil-ty) ,(set-of 'anr)) (Lsyl (skqAppApp sxt_SDoSized) ,x))))))

		# -- The next state

		(theorem F skqSumGo ((M B C D class)) #"pNat M -> pNat B -> pNat C -> pNat D -> pAdd (pAdd M (pAdd B C)) D = pAdd M (pAdd B (pAdd D C))"
			(proof (by lia)))
		(theorem F skqFirstNat ((O class)) #"sx_isList sxt_OBlock O -> pNat (pAdd (natv sk_first) (natv (list_len O)))"
			`(sylc pAddNat (La1i (ax_mp sk_firstTy natvNat)) ,(len-nat 'block 'Lid)))
		(theorem F skqNumber ((F Q A N D L X Y O R class)) #"skqAt F Q A N D L X Y O R -> pNat N"
			`(mpbird (Lsyl bNatCong ,(part 'n 0)) (Lsyl skqFirstNat ,(part 'o 0))))
		(theorem F skqMoveC ((X Y class)) #"X = Y -> (sx_isSMove X <-> sx_isSMove Y)" (proof (by congr)))
		(define (len-ty t p) `(sylc list_lenTy ,p (La1i ,(sized t))))
		# what the equations of the loop with fuel need of the state, D facts behind it, and STEP
		(define (loop-facts d step . more)
			(apply facts (append (list (part 'f d) `(Lsyl skqHeadZ (iand ,(part 'f d) (Lsyl skqFuel ,(up d)))) step)
				(map (λ (x) (part-set x d)) '(d l a o x y)) more)))
		(theorem F skqGo ((F Q A N D L X Y O R C I class))
			#"skqAt F Q A N D L X Y O R /\ sk_step D L A = sx_mGo C I -> skqAt (nat_pred F) Q A N C (nat_add L (list_len I)) X (sk_rev I Y) O R"
			(note '(Lsyl skqGoTy (mpbid (Lsyl skqMoveC anr) (Lsyl skqMoveTy anl)))
				(let ((p (λ (x) (part x 2))) (i '(Lsyl anr anr)))
					`(iand (iand (iand (Lsyl anl anr) (iand (sylc nat_addTy ,(p 'l) ,(len-ty 'do i)) ,(p 'a)))
							(iand (Lsyl nat_predTy ,(p 'f)) (iand (iand ,(p 'x) ,(rev-ty i (p 'y))) ,(p 'o))))
						(iand (iand ,(tr2 `(Lsyl skqLoopGo ,(down (loop-facts 1 'anr))) (p 'run)) ,(p 'q))
							(iand ,(p 'n) ,(tr `(sylc sxa_addV ,(p 'l) ,(len-ty 'do i))
								(tr `(sylc pAddEq ,(p 'sum) ,refl)
									(to (by 'skqSumGo `(Lsyl pSuccNat (Lsyl skqNumber ,(up 2))) (len-nat 'do (p 'x)) (len-nat 'do (p 'y)) (len-nat 'do i))
										`(sylc pAddEq ,refl (sylc pAddEq ,refl (Lsyl (skqRevLen sxt_SDoSized) (iand ,i ,(p 'y))))))))))))))
		(define done "(sx_Cons (sx_oBlock sk_state T) O)")
		(define more "(nat_add L (list_len J))")
		(theorem F skqSumEnd ((M B C E class)) #"pNat M -> pNat B -> pNat C -> pNat E -> pAdd B C = ms E -> pAdd (pAdd M B) C = pAdd (ms M) E"
			(proof (by lia :cert ((0 1)))))
		# the state after a block, which begins with C, the first of the queue, and leaves the others in V and W
		(theorem F skqAfter ((F Q A N D L X Y O R T J C V W class))
			(str "(skqAt F Q A N D L X Y O R /\\ (sx_isOTerm T /\\ sx_isList sxt_SDo J)) /\\ (((sx_isSDo C /\\ (sx_isList sxt_SDo V /\\ sx_isList sxt_SDo W)) /\\ sk_loop (nat_pred F) C " more " A V W " done
				" = sx_Some R) /\\ pAdd (pAdd (natv (list_len X)) (natv (list_len Y))) (natv (list_len J)) = ms (pAdd (natv (list_len V)) (natv (list_len W)))) -> skqAt (nat_pred F) Q A (ms N) C " more " V W " done " R")
			(let* ((p (λ (x) (part x 2))) (j '(Lsyl anr (Lsyl anr anl))) (new '(Lsyl anl (Lsyl anl anr))) (v (fst (snd new))) (w (snd (snd new)))
					(sum (λ (a b) `(sylc pAddNat ,(len-nat 'do a) ,(len-nat 'do b))))
					(block '(sylc sx_isOBlock_oBlock (La1i sk_stateTy) (Lsyl anl (Lsyl anr anl)))))
				`(iand (iand (iand ,(fst new) (iand (sylc nat_addTy ,(p 'l) ,(len-ty 'do j)) ,(p 'a)))
						(iand (Lsyl nat_predTy ,(p 'f)) (iand ,(snd new) (sylc sx_isList_Cons (Lsyl sx_isOBlock_el ,block) ,(p 'o)))))
					(iand (iand (Lsyl anr (Lsyl anl anr)) ,(p 'q))
						(iand ,(tr `(Lsyl Tsuceq ,(p 'n)) (tr2 `(sylc pAddS (La1i (ax_mp sk_firstTy natvNat)) ,(len-nat 'block (p 'o)))
								`(sylc pAddEq ,refl (opsSym (Lsyl (skqLenCons sxt_OBlockSized) (iand (Lsyl sx_isOBlock_el ,block) ,(p 'o)))))))
							,(tr `(sylc sxa_addV ,(p 'l) ,(len-ty 'do j)) (tr `(sylc pAddEq ,(p 'sum) ,refl)
								(by 'skqSumEnd `(Lsyl pSuccNat (Lsyl skqNumber ,(up 2))) (sum (p 'x) (p 'y)) (len-nat 'do j) (sum v w) '(Lsyl anr anr)))))))))
		(define rest "list_append (list_append X (sk_rev Y sx_Nil)) J")
		# C is the first of the queue Z, and the rest of it is in X and Y
		(def F local skqFirsts ((F Q A N L O R Z C X Y class)) wff #"Z = sx_Cons C (list_append X (sk_rev Y sx_Nil)) /\ skqAt F Q A N C L X Y O R")
		(theorem F skqFirstsC ((F Q A N L O R Z C X Y D V W class))
			#"(C = D /\ X = V) /\ Y = W -> (skqFirsts F Q A N L O R Z C X Y <-> skqFirsts F Q A N L O R Z D V W)" (proof (by congr)))
		(theorem F skqFirstsI ((bound a b c set) (F Q A N L O R Z C X Y class))
			#"((xSet C /\ xSet X) /\ xSet Y) /\ skqFirsts F Q A N L O R Z C X Y -> E. a E. b E. c skqFirsts F Q A N L O R Z a b c"
			`(Lsyl (!! skqPair a b (!! exeqd c (Lsyl skqFirstsC ,(facts 'Lid refl refl))) (!! exeqd c (Lsyl skqFirstsC ,(facts refl 'Lid refl))))
				(iand (Lsyl anl anl) (Lsyl (!! skqWith c (Lsyl skqFirstsC ,(facts refl refl 'Lid))) (iand (Lsyl anr anl) anr)))))
		(theorem F skqSumBack ((X Y J G H V class))
			#"pNat Y -> pNat J -> pNat V -> X = mz -> G = pAdd J Y -> H = pAdd G mz -> H = ms V -> pAdd (pAdd X Y) J = ms (pAdd V mz)" (proof (by lia :cert ((3 1) (1 -1) (0 1) (2 -1)))))
		(theorem F skqSumFront ((X Y J G V class)) #"pNat Y -> pNat J -> pNat V -> X = ms V -> G = pAdd J Y -> pAdd (pAdd X Y) J = ms (pAdd V G)"
			(proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F skqEnd ((bound a b c d l u v set) (F Q A N D L X Y O R T J class))
			(str "skqAt F Q A N D L X Y O R /\\ sk_step D L A = sx_mEnd T J -> (" rest " = sx_Nil /\\ R = sk_rev " done
				" sx_Nil) \\/ E. a E. b E. c skqFirsts (nat_pred F) Q A (ms N) " more " " done " R (" rest ") a b c")
			(let* ((j (λ (d) (downs (- d 2) '(Lsyl anr anr)))) (y (λ (d) (part 'y d))) (jy (λ (d) (rev-ty (j d) (y d))))
					(lens (λ (a b) `(Lsyl (skqRevLen sxt_SDoSized) (iand ,a ,b)))) (append-eq (λ (a b) `(sylc list_appendEq ,a ,b)))
					(queue (λ (d) `(opsSym (Lsyl skqQueued ,(facts (part 'x d) (y d) (j d))))))
					# the equation THM of the loop, with the facts MORE of the case, and what is known of its result
					(run (λ (d thm . more) (tr2 `(Lsyl ,thm ,(apply loop-facts (append (list d (downs (- d 1) 'anr)) more))) (part 'run d))))
					(next (λ (d v w loop sum) `(Lsyl skqAfter (iand (iand ,(up d) ,(downs (- d 2) 'anr))
							(iand (iand (iand (Lsyl sx_isSDo_elE ,(fst (fst 'anr))) (iand ,v ,w)) ,loop) ,sum))))))
				(note '(Lsyl skqEndTy (mpbid (Lsyl skqMoveC anr) (Lsyl skqMoveTy anl)))
					(open `(Lsyl (!! skqLists d l u v) ,(part 'x 2))
						(list '()
							(open `(Lsyl (!! skqLists d l u v) ,(rev-ty (jy 3) nil-ty))
								(list '() `(orld (iand
									,(tr (queue 4) (tr (append-eq refl 'anr) (tr `(Lsyl (skqAppNil sxt_SDoSized) ,(part 'x 4)) '(Lsyl anr anl))))
									(Lsyl sx_Some_inj1 (opsSym ,(run 4 'skqLoopLast '(Lsyl anr anl) 'anr))))))
								(list '(d l)
									(let ((l '(Lsyl anr (Lsyl anl anr))) (nil '(Lsyl anr anl)))
										`(orrd (Lsyl (!! skqFirstsI a b c) (iand (iand (iand ,any ,any) ,nil-set) (iand
											,(tr (queue 4) (tr (append-eq nil refl) (tr `(Lsyl skqAppN (iand ,sized-nil ,(set-of (rev-ty (jy 4) nil-ty))))
												(tr '(Lsyl anr anr) `(sylc sx_Cons_eq ,refl (opsSym ,(tr (append-eq refl `(Lsyl skqRevN (iand ,sized-nil ,nil-set))) `(Lsyl (skqAppNil sxt_SDoSized) ,l))))))))
											,(next 4 l nil-ty (run 4 'skqLoopBack nil '(Lsyl anr anr))
												(tr (by 'skqSumBack (len-nat 'do (y 4)) (len-nat 'do (j 4)) (len-nat 'do l) (tr (len nil) '(La1i skqLenNil))
														(lens (j 4) (y 4)) (tr (lens (jy 4) nil-ty) `(sylc pAddEq ,refl (La1i skqLenNil)))
														(tr (len '(Lsyl anr anr)) `(Lsyl (skqLenCons sxt_SDoSized) (Lsyl anl anr))))
													`(Lsyl Tsuceq (sylc pAddEq ,refl (opsSym (La1i skqLenNil))))))))))))))
						(list '(d l)
							(let ((l '(Lsyl anr (Lsyl anl anr))) (x '(Lsyl anr anr)))
								`(orrd (Lsyl (!! skqFirstsI a b c) (iand (iand (iand ,any ,any) ,(set-of (jy 3))) (iand
									,(tr (queue 3) (tr (append-eq x refl) `(Lsyl skqAppC ,(facts `(Lsyl (ax_mp sxt_SDoSized sx_isListSized) (sylc sx_isList_Cons (Lsyl anl (Lsyl anl anr)) ,l))
											any any (set-of (rev-ty (jy 3) nil-ty))))))
									,(next 3 l (jy 3) (run 3 'skqLoopFront x)
										(by 'skqSumFront (len-nat 'do (y 3)) (len-nat 'do (j 3)) (len-nat 'do l)
											(tr (len x) `(Lsyl (skqLenCons sxt_SDoSized) (Lsyl anl anr))) (lens (j 3) (y 3))))))))))))))))
