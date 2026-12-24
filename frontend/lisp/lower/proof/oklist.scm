# The block `got-list`: `('Ok a)` from a new pair, which gets `a`, and another one
(define-library (frontend lisp lower proof oklist)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY look put-word run-let enter word-of)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof bound) OBJ any lit do-tag do-slot run-consts in-order)
		(only (frontend lisp lower proof failed) NIL pair-set symbol-set)
		(prefix (only (frontend lisp lower proof failed) F) frontend/lisp/lower/proof/failed:)
		(prefix (only (frontend lisp lower proof bound) F) frontend/lisp/lower/proof/bound:)
		(prefix (only (frontend lisp lower proof pairs) F) frontend/lisp/lower/proof/pairs:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/oklist"))
		(import-unit F frontend/lisp/lower/proof/failed:F)
		(import-unit F frontend/lisp/lower/proof/bound:F)
		(import-unit F frontend/lisp/lower/proof/pairs:F)
		(define V 'xSetS)
		(define PAIR (+ 1 (expt 2 31)))
		(define OK (symbol-set "Ok"))
		(define LIST (pair-set V NIL))

		(theorem F lzPairNat () #"pNat lz_isPair /\ paLT lz_isPair word_mod64" (proof (by lia)))
		(theorem F lzOkOf ((a set)) #"lz_isTwo lz_isPair (lp_ok a) ln_ok (lm_one a)" '(ax_mp (iani mEqId mEqId) orl))
		(theorem F lzListOf ((a set)) #"lz_isTwo lz_isPair (lm_one a) a lm_nil" '(ax_mp (iani mEqId mEqId) orl))
		(theorem F lzPairWordC ((D class)) #"mem_raw_loadRel D mz u8 (Tb1 u40000000) -> mem_raw_loadRel D mz u8 lz_isPair" '(mpbid (La1i (ax_mp lzPairNum lzLoadV)) Lid))
		(theorem F lzNameV ((G X N M class)) #"N = M -> (skv_is G X (pr (yb_bv u40) N) <-> skv_is G X (pr (yb_bv u40) M))" (proof (by congr)))
		(theorem F lzPairNameC ((G X class)) #"skv_is G X (pr (yb_bv u40) (Tb1 u40000000)) -> skv_is G X (pr (yb_bv u40) lz_isPair)" '(mpbid (La1i (ax_mp lzPairNum lzNameV)) Lid))

		# the let K of the slot I of `rt`: its object NAME is from the constants of the WORLD of a store that GROWS to this one, where
		# ORDER holds. The new fact D + 1 is of the slot and the value in the old store
		(define (kept-let k d name i set world in st order grows env go)
			(let ((f (caddr k)) (d1 (+ d 1)))
				(uses (list name) `(Lsyl (!! lzInPart ,name) (Lsyl (lzConstantAt ,(num i) ,set) (iand ,(world d) ,(in d))))
					(run-let k ANY
						`(Lsyl (lz_opSlot ,(num (cadr f)) ,(num (caddr f)) ,(num i))
							(iand (iand ,(st d1) (Lsyl anl (Lsyl lzWorldE ,(order d1))))
								(iand (iand ,(look env (cadr f)) ,(look env (caddr f))) (Lmpd ,(fst 'anr) (Lsyl lzSlotKeep ,(grows d1))))))
						(go (cons (list (cadr k) `(La1i ,(pS ANY V)) #true) env) (cadddr k) d1)))))

		# `two` for classes
		(define (two y a b)
			(str "(lz_hasRuntime P /\\ lz_stops U I T P Y C L (lm_rt (lm_one R) c)) /\\ ((((lz_world U Y C L H M z /\\ lz_cont Y C H k c) /\\ (lz_isTwo N R " a " " b " /\\ (lz_rep Y C H x " a " /\\ lz_rep Y C H "
				y " " b "))) /\\ (pNat N /\\ paLT N word_mod64)) /\\ (((skv_is G u1 (pr (yb_bv u40) N) /\\ skv_is G u2 (pr yo_any x)) /\\ skv_is G (Tb1 u1) (pr yo_any " y
				")) /\\ (skv_is G u4 (pr yo_any k) /\\ skv_is G (Tb1 u2) (pr yo_any z)))) -> lz_goes U I T P Y C L H M G lzb_17 (lm_rt (lm_one R) c)"))
		(theorem F lzTwoOfC ((U I T P Y C L H M G N R X A B class) (x y a b k z c set)) (str "y = X /\\ (a = A /\\ b = B) -> ((" (two "y" "a" "b") ") <-> (" (two "X" "A" "B") "))") (proof (by congr)))
		(theorem F lzTwoOf ((U I T P Y C L H M G N R X A B class) (x k z c set) (bound y a b set) (hN #"xSet N") (hR #"xSet R") (hX #"xSet X") (hA #"xSet A") (hB #"xSet B")) (two "X" "A" "B")
			`(ax_mp tru (!! opsUse y (La1i hX) (!! opsUse a (La1i hA) (!! opsUse b (La1i hB)
				(mpbid (Lsyl lzTwoOfC (iand ,(at 3 1) (iand ,(at 3 2) anr))) (La1i (lz_makesTwo hN hR))))))))
		(define given #"((lz_hasRuntime P /\ lz_linked Y C L) /\ lz_stops U I T P Y C L (lm_rt (lm_one (lp_ok a)) c)) /\ ((lz_world U Y C L K M z /\ yo_makes K u2 u8 l j) /\ (lz_cont Y C K k c /\ lz_rep Y C K x a)) -> lz_goes U I T P Y C L j M (lz_anys4 (yo_ofObj l) x k z) lzb_48 (lm_rt (lm_one (lp_ok a)) c)")
		(theorem F lzOkList ((U I T P Y C L K M class) (j l x k z a c set) (bound g h1 h2 h3 d d1 e n o y1 a1 b1 set)) given
			(let*
				((q (λ path (λ (d) (apply pth (cons (up d) path))))) (rt (q 'anl 'anl 'anl)) (slots (q 'anl 'anl 'anr 'anr 'anr)) (stops (q 'anl 'anr))
					(world (q 'anr 'anl 'anl)) (cont (q 'anr 'anr 'anl)) (value (q 'anr 'anr 'anr))
					(st (λ (d) `(iand (La1i ,V) ,(snd (at d 1)))))
					(env (enter (list (cons ANY `(La1i ,OBJ)) any any any)))
					(empty (λ (d) (fst (fst (at d 2))))) (octets (λ (d) (snd (at d 2)))) (load (λ (d) (snd (fst (at d 2)))))
					(here (λ (i) `(La1i (ax_mp (iani ,(num i) ,V) skv_here)))))
				`(!! iald g (skr_sets ,(run-consts (list 0 1 PAIR) (body-of 48) env 'anr (λ (env k)
					(do-tag k env 1 5 7 PAIR `(Lsyl lzMakingNew (iand ,((q 'anr 'anl 'anr) 1) ,(lit 2))) (λ (k)
						(note (in-order 2 '() (world 2) (empty 2) (octets 2))
							(kept-let k 3 'n 1 NIL world (λ (d) (snd (fst (slots d)))) st (λ (d) (fst (at d 3))) (λ (d) (snd (at d 3))) env (λ (env k d)
								(do-slot 'h2 k env 1 5 0 2 2 V (empty 4) (λ (k)
									(do-slot 'h3 k env 1 6 1 2 8 V (at 5 5) (λ (k)
										(note (in-order 2 (list (cons 0 V) (cons 1 V)) (world 6) (at 6 6) (octets 6))
											(kept-let k 7 'o 0 OK world (λ (d) (fst (fst (slots d)))) st (λ (d) (fst (at d 7))) (λ (d) (snd (at d 7))) env (λ (env k d)
												(let*
													((made (at d 6)) (grows (snd (at d 7))) (keep (λ (rep) `(Lmpd ,rep (Lsyl lz_repKeep ,grows))))
														(slot (λ (i is rep) `(Lsyl (!! lzTwoSlot e) (iand (Lsyl lz_objectSlot (iand (Lsyl anr ,made) (iand (La1i ,(bkM-lt i 2)) ,is))) ,(keep rep)))))
														(list-rep `(Lsyl (lzTwoIs ,OBJ ,V ,NIL) (iand (La1i lzListOf) (iand
															(Lsyl lz_objectWord (iand (Lsyl anr ,made) (Lsyl lzPairWordC ,(load d))))
															(iand ,(slot 0 `(Lsyl skv_there (iand (La1i ,(ne 0 1)) ,(here 0))) (value d)) ,(slot 1 (here 1) (snd (at d 4)))))))))
													(note list-rep
														(run-to 17 (map num '(7 9 1 3 4))
															(cons `(Lsyl lzPairNameC ,(look env 7)) (map (λ (x) (look env x)) '(9 1 3 4)))
															(list (word-of `(La1i (ax_mp lzPairNat anl))) any (cons ANY `(La1i ,OBJ)) any any) (rt (+ d 1))
															(all-of '(g) (let ((d (+ d 1)) (env (enter (list (word-of `(La1i (ax_mp lzPairNat anl))) any (cons ANY `(La1i ,OBJ)) any any))))
																`(Lsyl (!! lzTwoOf y1 a1 b1 (ax_mp (ax_mp lzPairNat anl) abpD_natSet) ,(pair-set OK LIST) ,OBJ ,OK ,LIST)
																	(iand (iand ,(rt d) ,(stops d)) (iand
																		(iand
																			(iand (iand ,(fst (at d 7)) (Lmpd ,(cont d) (Lsyl lz_contKeep ,(snd (at d 7)))))
																				(iand (La1i lzOkOf) (iand (Lmpd ,(snd (at d 8)) (Lsyl lz_repKeep ,(snd (at d 7)))) ,(at d 9))))
																			(La1i lzPairNat))
																		(iand (iand (iand ,(look env 1) ,(look env 2)) ,(look env 3)) (iand ,(look env 4) ,(look env 5)))))))))))))))))))))))))))))
		(theorem F pub lz_okList ((U I T P Y C L K M class) (j l x k z a c set)) given (named '(!! lzOkList q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12)))
))
