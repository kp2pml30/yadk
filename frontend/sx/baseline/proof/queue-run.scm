# What the run of `sk_loop` comes to: each queued item is compiled for the number it was queued at, each block stays where it is
(define-library (frontend sx baseline proof queue-run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(frontend sx baseline proof queue-calls)
		(only (frontend sx baseline proof queue-loop) by facts part part-set at-part set-of clash-nodes rev-ty len-ty len-nat nil-ty sized-nil loop-facts)
		(prefix (only (frontend sx baseline proof queue-loop) F) frontend/sx/baseline/proof/queue-loop:))
	(export F exists)
	(begin
		(define F (unit "frontend/sx/baseline/proof/queue-run"))
		(import-unit F frontend/sx/baseline/proof/queue-loop:F)
		(define any '(La1i xSetS))
		(def F skq_placed ((Q A N D L class) (dummy f x y o q set)) wff
			(str "E. f E. x E. y E. o E. q ("
				#"((sx_isSDo D /\ (sx_isNat L /\ sx_isList sxt_Nat A)) /\ (sx_isNat f /\ ((sx_isList sxt_SDo x /\ sx_isList sxt_SDo y) /\ sx_isList sxt_OBlock o))) /\ "
				#"((sk_loop f D L A x y o = sx_Some q /\ Q = list_append sk_io q) /\ (N = pAdd (natv sk_first) (natv (list_len o)) /\ "
				"natv L = pAdd (ms N) (pAdd (natv (list_len x)) (natv (list_len y))))))"))
		# G -> E. NAMES P from BODY: G -> P at the classes of the proofs SETS, CONG that P is of equal ones
		(define (exists names cong sets body)
			(let ((n (length names)))
				(let loop ((k 0) (names names) (sets sets))
					(if (null? names) body
						`(Lsyl (!! skqWith ,(car names)
								,(all (cdr names) `(Lsyl ,cong ,(apply facts (map (λ (i) (if (= i k) 'Lid refl)) (iota 0 1 n))))))
							(iand ,(car sets) ,(loop (+ k 1) (cdr names) (cdr sets))))))))

		# -- Placed, from a state

		(theorem F skqAtC ((F X Y O R G V W P S Q A N D L class))
			#"(((F = G /\ X = V) /\ Y = W) /\ O = P) /\ R = S -> (skqAt F Q A N D L X Y O R <-> skqAt G Q A N D L V W P S)" (proof (by congr)))
		(theorem F skqPlacedI ((F X Y O R Q A N D L class)) #"skqAt F Q A N D L X Y O R -> skq_placed Q A N D L"
			(exists '(f x y o q) 'skqAtC (append (map (λ (x) (part-set x 0)) '(f x y o)) (list '(Lsyl sx_indSet skqResult))) 'Lid))
		(theorem F skqPlacedC ((Q A N D L M C K class))
			#"(N = M /\ D = C) /\ L = K -> (skq_placed Q A N D L <-> skq_placed Q A M C K)" (proof (by congr)))
		(theorem F skqNever ((F Q A N D L X Y O R class) (P wff)) #"skqAt F Q A N D L X Y O R /\ sk_step D L A = sx_mBad -> P"
			(clash-nodes 'Some 'None (tr2 (part 'run 1) `(Lsyl skqLoopBad ,(loop-facts 1 'anr)))))
		(theorem F skqPred ((F Q A N D L X Y O R class)) #"skqAt F Q A N D L X Y O R -> ms (natv (nat_pred F)) = natv F"
			`(sylc sxa_predV ,(part 'f 0) skqFuel))
		(theorem F skqPredN ((F N class)) #"(sx_isNat F /\ pNat N) /\ (ms (natv (nat_pred F)) = natv F /\ natv F = ms N) -> natv (nat_pred F) = N"
			`(mpbid (sylc pPeano2 (Lsyl natvNat (Lsyl nat_predTy (Lsyl anl anl))) (Lsyl anr anl)) ,(tr '(Lsyl anl anr) '(Lsyl anr anr))))

		# -- Elements of the queue

		(define dos 'sxt_SDoSized)
		(define left-cong '(imeqd skqPosC skqPosC))
		(theorem F skqLeftAt ((T X B class) (i e set) (zT #"sxx_allSized T"))
			#"(sx_isList T X /\ sx_isList T B) /\ pr i e e. sxd_elems X -> pr i e e. sxd_elems (list_append X B)"
			`(Lmpd anr (sylc (!! skqSpec y ,left-cong) ,any (Lmpd (Lsyl anr anl) (Lsyl (!! skqLeft y u zT) (Lsyl anl anl))))))
		(theorem F skqRightAt ((T X B I class) (e set) (zT #"sxx_allSized T"))
			#"((sx_isList T X /\ sx_isList T B) /\ pNat I) /\ pr I e e. sxd_elems B -> pr (pAdd (natv (list_len X)) I) e e. sxd_elems (list_append X B)"
			`(Lmpd (iand (iand (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl)) anr) (Lsyl (skqRight zT) (Lsyl anl (Lsyl anl anl)))))
		(theorem F skqElemsC ((A B C class)) #"A = B -> (C e. sxd_elems A <-> C e. sxd_elems B)" '(Lsyl skqIn sxb_spEq))

		# -- The item with the number P is E

		(define queue "list_append X (sk_rev Y sx_Nil)")
		(def F local skqSeek ((N Q A P E F M D L X Y O R J class)) wff
			(str "(natv F = N /\\ skqAt F Q A M D L X Y O R) /\\ (P = pAdd M J /\\ pr J E e. sxd_cons D (sxd_elems (" queue ")))"))
		(theorem F skqSeekC ((N Q A P E F M D L X Y O R J G B C K V W S T I class))
			#"(((((((F = G /\ M = B) /\ D = C) /\ L = K) /\ X = V) /\ Y = W) /\ O = S) /\ R = T) /\ J = I -> (skqSeek N Q A P E F M D L X Y O R J <-> skqSeek N Q A P E G B C K V W S T I)"
			(proof (by congr)))
		(def F local skqReach ((N Q A P E class) (dummy f m d l x y o r j set)) wff
			#"E. f E. m E. d E. l E. x E. y E. o E. r E. j skqSeek N Q A P E f m d l x y o r j")
		(theorem F skqReachI ((N Q A P E F M D L X Y O R J class))
			#"xSet J /\ skqSeek N Q A P E F M D L X Y O R J -> skqReach N Q A P E"
			(let* ((at '(Lsyl anr (Lsyl anl (Lsyl Lid anr)))) (p (λ (x) (set-of (at-part x at)))))
				(exists '(f m d l x y o r j) 'skqSeekC
					(list (p 'f) `(Lsyl ws_natSet (Lsyl skqNumber ,at)) (p 'd) (p 'l) (p 'x) (p 'y) (p 'o) `(Lsyl sx_indSet (Lsyl skqResult ,at)) 'anl)
					'anr)))
		(theorem F skqReachC ((Q A P E N M class)) #"N = M -> (skqReach N Q A P E <-> skqReach M Q A P E)" (proof (by congr)))
		(define names '(f m d l x y o r j))
		(define placed #"E. k skq_placed Q A P e k")
		(define (seek d) (downs d '(Lsyl Lid anr)))
		(define (seek-at d) (snd (fst (seek d))))
		(define (p-at x d) (at-part x (seek-at d)))
		(theorem F skqReachZ ((bound k set) (Q A P class) (e set)) (str "skqReach mz Q A P e -> " placed)
			(open '(Lsyl Lid Lid) (list names
				`(sylc absurd (Lsyl pPeano1 (Lsyl natvNat (Lsyl nat_predTy ,(p-at 'f 0)))) ,(tr `(Lsyl skqPred ,(seek-at 0)) (fst (fst (seek 0))))))))
		(theorem F skqReachS ((bound k set) (N Q A P class) (e set))
			(str "pNat N /\\ skqReach (ms N) Q A P e -> " placed " \\/ skqReach N Q A P e")
			(let* ((z-ty (λ (d) `(sxn_syl3 list_appendTy ,(p-at 'x d) ,(rev-ty (p-at 'y d) nil-ty) (La1i ,dos))))
					(step '(Lsyl anr anr)) (b '(Lsyl anr (Lsyl anl anr))) (t-at (λ (d) (downs d '(Lsyl anr anr)))) (j-is (λ (d) (downs d '(Lsyl anl anr))))
					(t-nat (λ (d) `(Lsyl anl (Lsyl skqPlace (iand ,(z-ty (+ d 1)) ,(t-at d))))))
					(p-is (λ (d) (fst (snd (seek d)))))
					(pred (λ (d) `(Lsyl skqPredN (iand (iand ,(p-at 'f d) ,(downs (+ d 1) 'anl)) (iand (Lsyl skqPred ,(seek-at d)) ,(fst (fst (seek d))))))))
					(m-nat (λ (d) `(Lsyl skqNumber ,(seek-at d))))
					# E is behind the first, so it is still in the queue with what the move of it adds
					(stays (λ (d) `(Lsyl (skqLeftAt ,dos) (iand (iand ,(z-ty d) ,(downs (- d 2) b)) ,(t-at (- d 1))))))
					(absent (λ (d) `(Lsyl xNone (iand ,(tr '(Lsyl sxb_spEq (Lsyl anl anr)) '(La1i sxd_elemsNil)) ,(stays d))))))
				(open '(Lsyl Lid anr) (list names
					(open `(Lsyl (bi1i (!! sxd_consAt t)) ,(snd (snd (seek 0))))
						(list '() `(orld (Lsyl (!! skqWith k (Lsyl skqPlacedC ,(facts refl refl 'Lid))) (iand ,any
							(mpbird (Lsyl skqPlacedC ,(facts (tr (p-is 1) (tr `(sylc pAddEq ,refl (Lsyl anl anr)) `(Lsyl pAdd0 ,(m-nat 1)))) '(Lsyl anr anr) refl))
								(Lsyl skqPlacedI ,(seek-at 1)))))))
						(list '(t) `(orrd ,(open `(Lsyl (!! skqMoves a b u v) (Lsyl skqMoveTy ,(seek-at 1)))
							(list '() `(Lsyl skqNever (iand ,(seek-at 2) anr)))
							(list '(a b) (note `(Lsyl skqGo (iand ,(seek-at 2) ,step))
								`(Lsyl skqReachI (iand ,any (iand (iand ,(pred 3) anr) (iand ,(p-is 3)
									(mpbird (Lsyl skqPosC ,(j-is 2)) (Lsyl skqNext (iand (iand ,(t-nat 2) ,any)
										(mpbird (Lsyl skqElemsC (Lsyl skqQueued ,(facts (p-at 'x 3) (p-at 'y 3) (down b))))
											,(stays 3)))))))))))
							(list '(a b) (open `(Lsyl (!! skqEnd g h i c s u v) (iand ,(seek-at 2) ,step))
								(list '() (absent 3))
								(list '(g h i) (let* ((at '(Lsyl anr (Lsyl Lid anr))) (next (λ (x) (at-part x at))))
									`(Lsyl skqReachI (iand ,any (iand (iand ,(pred 3) ,at) (iand
										,(tr (p-is 3) (tr `(sylc pAddEq ,refl ,(j-is 2)) `(sylc skqAddM ,(m-nat 3) ,(t-nat 2))))
										(mpbid (Lsyl skqIn ,(tr '(Lsyl sxb_spEq (Lsyl anl (Lsyl Lid anr)))
												`(Lsyl skqElemsCons (iand (Lsyl sx_isSDo_el ,(next 'd)) (sxn_syl3 list_appendTy ,(next 'x) ,(rev-ty (next 'y) nil-ty) (La1i ,dos))))))
											,(stays 3))))))))))))))))))
		(theorem F skqReachN ((bound k set) (Q A P N class) (e set))
			(str "pNat N -> skqReach N Q A P e -> " placed)
			(let ((c '(imeqd skqReachC biidd)))
				`(ax_mp tru (!! interpIndD q w ,c ,c ,c ,c (La1i (!! skqReachZ k))
					(exp (exp (Lmpd (Lsyl (!! skqReachS k) (iand (Lsyl anr (Lsyl anl anl)) anr))
						(eord (exp anr) (Lsyl anr anl)))))))))
		(theorem F skqFound ((bound k set) (F Q A N D L X Y O R P J class) (e set))
			(str "(skqAt F Q A N D L X Y O R /\\ pNat J) /\\ (P = pAdd N J /\\ pr J e e. sxd_cons D (sxd_elems (" queue "))) -> " placed)
			`(Lmpd (Lsyl skqReachI (iand (Lsyl ws_natSet (Lsyl anr anl)) (iand (iand ,refl (Lsyl anl anl)) anr)))
				(Lsyl (!! skqReachN k) (Lsyl natvNat ,(at-part 'f '(Lsyl anl anl))))))

		# -- The block with the number P is E

		(define out "sk_rev O sx_Nil")
		(def F local skqHold ((N Q A P E R F M D L X Y O class)) wff
			(str "(natv F = N /\\ skqAt F Q A M D L X Y O R) /\\ pr P E e. sxd_elems (" out ")"))
		(theorem F skqHoldC ((N Q A P E R F M D L X Y O G B C K V W S class))
			#"(((((F = G /\ M = B) /\ D = C) /\ L = K) /\ X = V) /\ Y = W) /\ O = S -> (skqHold N Q A P E R F M D L X Y O <-> skqHold N Q A P E R G B C K V W S)"
			(proof (by congr)))
		(def F local skqBuilt ((N Q A P E R class) (dummy f m d l x y o set)) wff
			#"E. f E. m E. d E. l E. x E. y E. o skqHold N Q A P E R f m d l x y o")
		(define parts '(f m d l x y o))
		(theorem F skqBuiltI ((N Q A P E R F M D L X Y O class)) #"skqHold N Q A P E R F M D L X Y O -> skqBuilt N Q A P E R"
			(let ((p (λ (x) (set-of (at-part x '(Lsyl anr (Lsyl anl (Lsyl Lid Lid))))))))
				(exists parts 'skqHoldC (list (p 'f) '(Lsyl ws_natSet (Lsyl skqNumber (Lsyl anr (Lsyl anl (Lsyl Lid Lid))))) (p 'd) (p 'l) (p 'x) (p 'y) (p 'o)) 'Lid)))
		(theorem F skqBuiltC ((Q A P E R N M class)) #"N = M -> (skqBuilt N Q A P E R <-> skqBuilt M Q A P E R)" (proof (by congr)))
		(define blocks 'sxt_OBlockSized)
		(define nil-ok '(La1i sx_Nil_set))
		# a block to come goes behind those that are there
		(theorem F skqOutCons ((B O class)) #"B e. sxt_OBlock /\ sx_isList sxt_OBlock O -> sk_rev (sx_Cons B O) sx_Nil = list_append (sk_rev O sx_Nil) (sx_Cons B sx_Nil)"
			(let ((one `(sylc sx_isList_Cons anl ,nil-ty)))
				(tr `(Lsyl skqRevC ,(facts `(Lsyl (ax_mp ,blocks sx_isListSized) (sylc sx_isList_Cons anl anr)) '(Lsyl sxx_elSet anl) (set-of 'anr) nil-ok))
					`(Lsyl (skqRevOnto ,blocks) (iand anr ,one)))))
		(theorem F skqOutMore ((B O class) (p e set))
			#"(B e. sxt_OBlock /\ sx_isList sxt_OBlock O) /\ pr p e e. sxd_elems (sk_rev O sx_Nil) -> pr p e e. sxd_elems (sk_rev (sx_Cons B O) sx_Nil)"
			`(mpbird (Lsyl skqElemsC (Lsyl skqOutCons anl)) (Lsyl (skqLeftAt ,blocks)
				(iand (iand (sxn_syl3 sk_revTy (Lsyl anr anl) ,nil-ty (La1i ,blocks)) (sylc sx_isList_Cons (Lsyl anl anl) ,nil-ty)) anr))))
		(theorem F skqBuiltZ ((Q A R class) (p e set)) #"skqBuilt mz Q A p e R -> pr p e e. sxd_elems R"
			(open '(Lsyl Lid Lid) (list parts
				`(sylc absurd (Lsyl pPeano1 (Lsyl natvNat (Lsyl nat_predTy ,(p-at 'f 0)))) ,(tr `(Lsyl skqPred ,(seek-at 0)) (fst (fst (seek 0))))))))
		(theorem F skqBuiltS ((N Q A R class) (p e set))
			#"pNat N /\ skqBuilt (ms N) Q A p e R -> pr p e e. sxd_elems R \/ skqBuilt N Q A p e R"
			(let* ((step '(Lsyl anr anr)) (there (λ (d) (snd (seek d))))
					(pred (λ (d) `(Lsyl skqPredN (iand (iand ,(p-at 'f d) ,(downs (+ d 1) 'anl)) (iand (Lsyl skqPred ,(seek-at d)) ,(fst (fst (seek d))))))))
					(more `(Lsyl skqOutMore (iand (iand (Lsyl sx_isOBlock_el (sylc sx_isOBlock_oBlock (La1i sk_stateTy) (Lsyl anl (Lsyl anl (Lsyl anr anl))))) ,(p-at 'o 2)) ,(there 2)))))
				(open '(Lsyl Lid anr) (list parts
					(open `(Lsyl (!! skqMoves a b u v) (Lsyl skqMoveTy ,(seek-at 0)))
						(list '() `(Lsyl skqNever (iand ,(seek-at 1) anr)))
						(list '(a b) `(orrd (Lsyl skqBuiltI (iand (iand ,(pred 1) (Lsyl skqGo (iand ,(seek-at 1) ,step))) ,(there 1)))))
						(list '(a b) (open `(Lsyl (!! skqEnd g h i c s u v) (iand ,(seek-at 1) ,step))
							(list '() `(orld (mpbird (Lsyl skqElemsC (Lsyl anr anr)) ,more)))
							(list '(g h i) `(orrd (Lsyl skqBuiltI (iand (iand ,(pred 2) (Lsyl anr (Lsyl Lid anr))) ,more)))))))))))
		(theorem F skqBuiltN ((Q A R N class) (p e set)) #"pNat N -> skqBuilt N Q A p e R -> pr p e e. sxd_elems R"
			(let ((c '(imeqd skqBuiltC biidd)))
				`(ax_mp tru (!! interpIndD q w ,c ,c ,c ,c (La1i skqBuiltZ)
					(exp (exp (Lmpd (Lsyl skqBuiltS (iand (Lsyl anr (Lsyl anl anl)) anr))
						(eord (exp anr) (Lsyl anr anl)))))))))
		(theorem F skqKept ((F Q A N D L X Y O R P class) (e set))
			(str "(skqAt F Q A N D L X Y O R /\\ pNat P) /\\ pr P e e. sxd_elems (" out ") -> pr P e e. sxd_elems R")
			(gets 0 '((p (Lsyl ws_natSet (Lsyl anr anl))))
				`(mpbid (Lsyl skqPosC anr) (Lmpd (Lsyl skqBuiltI (iand (iand ,refl (Lsyl anl (Lsyl anl anl))) (mpbird (Lsyl skqPosC anr) (Lsyl anr anl))))
					(Lsyl skqBuiltN (Lsyl natvNat ,(at-part 'f '(Lsyl anl (Lsyl anl anl)))))))))))
