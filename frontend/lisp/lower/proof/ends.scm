# A body that ends in a branch, and one that goes to `return` of the runtime
(define-library (frontend lisp lower proof ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) from1 types-are)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof within) by-form step-of)
		(prefix (only (frontend lisp lower proof within) F) frontend/lisp/lower/proof/within:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/ends"))
		(import-unit F frontend/lisp/lower/proof/within:F)
		(define V 'xSetS)
		(define ANY (pS (num 2) (num 0)))
		(define anyV (pS ANY V))

		# -- The relation
		(define at-both #"(lz_atReturn U P Y C L A S \/ lz_atApply U P Y C L A S)")
		(def F local lzSimIs ((U P Y C L X class) (dummy a s g set)) wff
			#"E. a E. s E. g (X = pr a (pr s (pr g g)) /\ (lz_atReturn U P Y C L a s \/ lz_atApply U P Y C L a s))")
		(theorem F lzSimIsC ((U P Y C L X Z class)) #"X = Z -> (lzSimIs U P Y C L X <-> lzSimIs U P Y C L Z)" (proof (by congr)))
		(theorem F lzBothC ((U P Y C L A S class) (a s set)) (str "a = A /\\ s = S -> ((lz_atReturn U P Y C L a s \\/ lz_atApply U P Y C L a s) <-> " at-both ")") (proof (by congr)))
		(theorem F lzSimIsAt ((U P Y C L A S class) (g set) (hA #"xSet A") (hS #"xSet S")) (str at-both " -> lzSimIs U P Y C L (pr A (pr S (pr g g)))")
			(put-as 'a 'hA (put-as 's 'hS (put-as 'g1 V
				`(iand (opsSym ,(cong2 (at 3 1) (cong2 (at 3 2) (cong2 'anr 'anr)))) (mpbird ,(at-all 3 'lzBothC 1 2) ,(up 3)))))))
		(theorem F lzSimSet ((U P Y C L X class) (bound p set)) #"X e. {p | lzSimIs U P Y C L p} -> X e. lz_sim U P Y C L" 'Lid)
		(theorem F lzSimOf ((U P Y C L X class) (bound p set) (hX #"xSet X")) #"lzSimIs U P Y C L X -> X e. lz_sim U P Y C L"
			`(Lsyl (!! lzSimSet p) (!! opsUse q (La1i hX) (Lsyl (!! iex q) (iand anr (mpbird (Lsyl (!! indBeta p lzSimIsC) anr) anl))))))
		(theorem F pub lz_simAt ((U P Y C L A S class) (g set) (hA #"xSet A") (hS #"xSet S")) (str at-both " -> pr A (pr S (pr g g)) e. lz_sim U P Y C L")
			`(Lsyl (!! lzSimOf p ,(pS 'hA 'hS V V)) (lzSimIsAt hA hS)))

		# -- The branch
		(define F (fold (over-classes '(A O W)) F
			(list
				(list 'lz_branchStep '(s e t d c j k) (step-of "yb_branch c j k" "lz_branchTo t d c j k"))
				(list 'lz_returnStep '(s e t d c x) (step-of "ll_return c x" "lz_returnTo t d c x")))))
		(define (on-bit rule bit runs)
			`(mpbird (Lsyl lzRunC (Lsyl lzMidC ,(snd 'anr)))
				(,rule ldrAddSet hJ hF
					(Lsyl (lz_bitAt hX ,(num bit)) (iand (Lsyl ,(pth 'anr 'anr 'anl) ,(up 4)) ,(fst 'anr)))
					(Lmpd (Lsyl anr ,(up 4)) (Lsyl (lzRunsAt ,V ,V ,V ,V ,V ,V) (Lsyl ,runs ,(up 4)))))))
		(theorem F pub lz_branchRuns ((U I T A O W P R Y C L N S X K E J F class)
				(hN #"xSet N") (hX #"xSet X") (hK #"xSet K") (hE #"xSet E") (hJ #"xSet J") (hF #"xSet F"))
			(flat #"lz_follows I T (ll_step A O W) /\ (lz_runs U I T P R Y C L N S K J /\ lz_runs U I T P R Y C L N S E F) ->
				lz_runs U I T P R Y C L N S (yb_branch X K E) (yb_branch (lz_free X) J F)")
			(by-form (pS (num 7) 'hX 'hK 'hE) 'anl `(lz_branchStepAt ,V ,V ,V ,V hX hK hE)
				(split (snd 'anr) (on-bit 'skr_branch1 1 (pth 'anl 'anr 'anl)) (on-bit 'skr_branch0 0 (pth 'anl 'anr 'anr)))))

		# -- The return
		(def F lz_types3 () class #"sxd_from1 (sxd_cons yo_any (sxd_cons yo_any (sxd_cons yo_any mz)))")
		(theorem F lzTypesC ((P B S G J K class)) #"S = yb_types G /\ J = K -> (pr B (pr S J) e. P <-> pr B (pr (yb_types G) K) e. P)" (proof (by congr)))
		(def F local lzEnterAt ((P B G H M A K class)) wff #"yo_enters P B G K /\ A = yo_state H M G K")
		(theorem F lzEnterAtC ((P B G H M A K J class)) #"K = J -> (lzEnterAt P B G H M A K <-> lzEnterAt P B G H M A J)" (proof (by congr)))
		(theorem F lzEntersI ((P B G H M A class) (bound k1 set)) #"E. k1 lzEnterAt P B G H M A k1 -> lz_enters P B G H M A" 'Lid)
		(theorem F lzEntersAt ((P B S G H M J class) (hJ #"xSet J")) #"skv_is P B (pr S J) /\ yb_types G = S -> lz_enters P B G H M (yo_state H M G J)"
			`(Lsyl (!! lzEntersI k1) ,(put-as 'k1 'hJ
				`(mpbird (Lsyl lzEnterAtC anr) (iand (mpbid (Lsyl lzTypesC (iand (opsSym ,(snd 'anl)) ,refl)) (Lsyl skv_val ,(fst 'anl))) ,refl)))))
		(define (ret h m z x k v c)
			(str "(lz_world U Y C L " h " " m " " z " /\\ (lz_rep Y C " h " " x " " v " /\\ lz_cont Y C " h " " k " " c ")) /\\ "
				"(S = lm_rt (lm_one " v ") " c " /\\ lz_enters P lz_returnBlock (lz_anys3 " x " " k " " z ") " h " " m " A)"))
		(theorem F lzRetC ((U P Y C L A S class) (h m z x k v c h1 m1 z1 x1 k1 v1 c1 set))
			(str "h1 = h /\\ (m1 = m /\\ (z1 = z /\\ (x1 = x /\\ (k1 = k /\\ (v1 = v /\\ c1 = c))))) -> (("
				(ret "h1" "m1" "z1" "x1" "k1" "v1" "c1") ") <-> (" (ret "h" "m" "z" "x" "k" "v" "c") "))") (proof (by congr)))
		(theorem F lzRetI ((U P Y C L A S class) (bound h1 m1 z1 x1 k1 v1 c1 set))
			(str "E. h1 E. m1 E. z1 E. x1 E. k1 E. v1 E. c1 (" (ret "h1" "m1" "z1" "x1" "k1" "v1" "c1") ") -> lz_atReturn U P Y C L A S") 'Lid)
		(theorem F lzAtReturn ((U P Y C L A S class) (h m z x k v c set)) (str "(" (ret "h" "m" "z" "x" "k" "v" "c") ") -> lz_atReturn U P Y C L A S")
			`(Lsyl (!! lzRetI h1 m1 z1 x1 k1 v1 c1)
				,(foldr (λ (x p) (put-as x V p)) `(mpbird ,(at-all 7 'lzRetC 1 2 3 4 5 6 7) ,(up 7)) '(h1 m1 z1 x1 k1 v1 c1))))
		(define (three a b c) `(skxFromSet (skxConsSet ,a (skxConsSet ,b (skxConsSet ,c ,(num 0))))))
		(define types3 (three ANY ANY ANY))
		(define anys3 (three anyV anyV anyV))
		(define vals3 (map (λ (_) (cons ANY `(La1i ,V))) '(1 2 3)))
		(theorem F lzAnysTypes ((A B C set)) #"T. -> yb_types (lz_anys3 A B C) = lz_types3" (from1 'skv_typesFrom (types-are vals3)))
		(theorem F lzReturnToE ((T D C X class) (bound k v set))
			#"lz_returnTo T D C X -> E. k E. v ((yb_at D C ll_cont k /\ yb_at D X ll_value v) /\ T = lm_rt (lm_one v) k)" 'Lid)
		(theorem F pub lz_returnRuns ((U I T A O W P Y C L N S K X J class) (hK #"xSet K") (hX #"xSet X") (hJ #"xSet J"))
			(flat #"(lz_follows I T (ll_step A O W) /\ pNat N) /\ skv_is P lz_returnBlock (pr lz_types3 J) ->
				lz_runs U I T P (lz_sim U P Y C L) Y C L N S (ll_return K X)
					(yb_jump lz_returnBlock (sxd_from1 (sxd_cons (lz_free X) (sxd_cons (lz_free K) (sxd_cons u2 mz)))))")
			(let* ((base (λ (d p) `(Lsyl ,p ,(up d)))) (world (λ (d) (base d (pth 'anr 'anl)))) (named (λ (d) (base d (pth 'anr 'anr 'anl))))
					(block (λ (d) (base d (pth 'anl 'anr)))) (types '(Lsyl lzAnysTypes (La1i tru)))
					(state (pS V V anys3 'hJ)) (after (tset '(1 (2 v1 0 . 0) . k1)))
					(is (list (fst (at 2 1)) (fst 'anr) (base 6 (pth 'anr 'anr 'anr 'anl)))))
				(by-form (pS (num 13) 'hK 'hX) (pth 'anl 'anl) `(lz_returnStepAt ,V ,V ,V ,V hK hX)
					(uses '(k1 v1) `(Lsyl (!! lzReturnToE k1 v1) ,(snd 'anr))
						(uses '(z1) `(Lsyl (!! lz_valueAt z1 hX ,V) (iand ,(named 4) ,(snd (fst 'anr))))
							(uses '(z2) `(Lsyl (!! lz_contAt z2 hK ,V) (iand ,(named 5) ,(fst (fst (at 2 1)))))
								`(mpbird (Lsyl lzRunC (Lsyl lzMidC ,(snd (at 3 1))))
									(skr_jump ,(num 26) ,(three 'ldrAddSet 'ldrAddSet (num 2)) ,types3 hJ
										(Lsyl skv_okFrom ,(foldr (λ (x r) `(Lsyl skv_okCons (iand ,x ,r))) '(La1i skv_okNil) is))
										,(from1 'skv_argsFrom (foldr (λ (x r) `(mEqTrd (Lsyl skv_argsCons ,x) (sylc sxd_consEq ,refl ,r))) '(La1i skv_argsNil) is))
										,types ,(block 6)
										(exp (Lsyl (skr_in ,state ,(pS after V V)) (Lsyl (lz_simAt ,state ,after) (orld
											(Lsyl lzAtReturn
												(iand (iand ,(world 7) (iand ,(snd (at 4 2)) ,(snd (at 4 3))))
													(iand ,refl (Lsyl (lzEntersAt hJ) (iand ,(block 7) ,types)))))))))))))))))
		))
