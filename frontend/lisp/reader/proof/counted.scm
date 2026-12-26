# What the loop `count-names` has found of the parameters, without the memory: the names behind this place, how many there are, and that none was there before
(define-library (frontend lisp reader proof counted)
	(import (owl toplevel)
		(core file)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (backend object proof tac) named)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof lifts) lifted)
		(prefix (only (frontend lisp push intro) F) frontend/lisp/push/intro:)
		(prefix (only (frontend lisp reader proof binds) F) frontend/lisp/reader/proof/binds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/counted"))
		(import-unit F frontend/lisp/push/intro:F)
		(import-unit F frontend/lisp/reader/proof/binds:F)
		(define same '(La1i mEqId))

		# -- How `lrl_binds` is made
		(theorem F lrlPutsC ((G H N M V W class)) #"G = H /\ (N = M /\ V = W) -> yb_set G N V = yb_set H M W" (proof (by congr)))
		(define by-rule '(:steps (by decide lt_free (sets lpqMsSet) (same lwqFreeC lnAddC lrlPutsC))))
		(define none "lrl_bound lm_nil j lm_qEnd (ll_count mz mz) lm_qEnd mz mz")
		(define last "lrl_bound x j (lm_qRest x) (ll_count u1 mz) (lm_qArg x lm_qEnd) (lt_add mz x) (yb_set mz x j)")
		(define more "lrl_bound (lm_pair x d) j (lm_qArg x q) (ll_count o (ms n)) (lm_qArg x r) (lt_add t x) (yb_set w x j)")
		(define more-side #"((pNat j /\ pNat n) /\ (lt_free x /\ ~ x e. t))")
		(define (put-set s) `(smSetSet ,s (xSetP xSetS xSetS)))
		(theorem F lrlBindsNoneStep ((j y i set)) (string-append #"pNat j /\ y = " none " -> lrlBoundEdge i y") by-rule)
		(theorem F lrl_bindsNone ((j set)) "pNat j -> lrl_binds lm_nil j lm_qEnd (ll_count mz mz) lm_qEnd mz mz"
			(close-0 'lrlBoundAt 'lrlBindsNoneStep '(((0 . 0) . j) ((0 . 0) (0 . 0) 0 . 0) 0 . 0)))
		(theorem F lrlBindsLastStep ((x j y i set)) (string-append #"(pNat j /\ lt_free x) /\ y = " last " -> lrlBoundEdge i y") by-rule)
		(theorem F lrl_bindsLast ((x j set)) #"pNat j /\ lt_free x -> lrl_binds x j (lm_qRest x) (ll_count u1 mz) (lm_qArg x lm_qEnd) (lt_add mz x) (yb_set mz x j)"
			(close-0 'lrlBoundAt 'lrlBindsLastStep
				`((x . j) ((1 . x) (1 . 0) 2 x 0 . 0) (the t (lnAddSet ,(tset 0) xSetS)) . (the w ,(put-set (tset 0))))))
		(theorem F lrlBindsMoreStep ((x j d q o n r t w a z y i set))
			(string-append "((((" more-side #" /\ a = lrl_bound d (ms j) q (ll_count o n) r t w) /\ z = lrl_bound d (ms j) q (ll_count o n) r t w) /\ y = " more #") /\ a es. i) /\ z es. i -> lrlBoundEdge i y")
			by-rule)
		(theorem F lrl_bindsMore ((x j d q o n r t w set))
			(string-append #"lrl_binds d (ms j) q (ll_count o n) r t w /\ " more-side " -> lrl_binds (lm_pair x d) j (lm_qArg x q) (ll_count o (ms n)) (lm_qArg x r) (lt_add t x) (yb_set w x j)")
			(close-1 'lrlBoundAt 'lrlBindsMoreStep
				`(((2 x . d) . j) ((2 x . q) (o . (the m smMsSet)) 2 x . r) (the t (lnAddSet xSetS xSetS)) . (the w ,(put-set 'xSetS))) 'anr 'anl))

		# -- With K names before there are V in all
		(def F local lrlCountOf ((K C V R N class)) wff #"C = ll_count R N /\ ((pNat N /\ (R = mz \/ R = u1)) /\ V = pAdd (pMul u2 (pAdd K N)) R)")
		(def F local lrlCountIs ((K C V class) (dummy r n set)) wff "E. r E. n lrlCountOf K C V r n")
		(theorem F lrlCountOfC ((K C V R N I J class)) #"R = I /\ N = J -> (lrlCountOf K C V R N <-> lrlCountOf K C V I J)" (proof (by congr)))
		(theorem F lrlCountPut ((K C V R N class) (hR "xSet R") (hN "xSet N")) "lrlCountOf K C V R N -> lrlCountIs K C V"
			(named `(!! xPut r1 hR (!! xPut n1 hN (mpbird (Lsyl lrlCountOfC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lrlCountNoneLia ((K class)) "pNat K -> pAdd mz (pMul u2 K) = pAdd (pMul u2 (pAdd K mz)) mz" (proof (by lia)))
		(theorem F lrlCountNone ((K class)) "pNat K -> lrlCountIs K (ll_count mz mz) (pAdd mz (pMul u2 K))"
			(named `(Lsyl (lrlCountPut ,(tset 0) ,(tset 0)) (iand ,refl (iand (La1i (iani pZeroNat (ax_mp mEqId orl))) lrlCountNoneLia)))))
		(theorem F lrlCountLastLia ((K class)) "pNat K -> pAdd (pMul u2 K) u1 = pAdd (pMul u2 (pAdd K mz)) u1" (proof (by lia)))
		(theorem F lrlCountLast ((K class)) "pNat K -> lrlCountIs K (ll_count u1 mz) (pAdd (pMul u2 K) u1)"
			(named `(Lsyl (lrlCountPut ,(tset 1) ,(tset 0)) (iand ,refl (iand (La1i (iani pZeroNat (ax_mp mEqId orr))) lrlCountLastLia)))))
		(theorem F lrlCountNextLia ((K N class)) #"pNat K /\ pNat N -> pAdd (ms K) N = pAdd K (ms N)" (proof (by lia)))
		(theorem F lrlCountMoreLia ((K N R V class)) #"(pNat K /\ (pNat N /\ (R = mz \/ R = u1))) /\ V = pAdd (pMul u2 (pAdd (ms K) N)) R -> V = pAdd (pMul u2 (pAdd K (ms N))) R"
			`(mEqTrd anr (Lsyl Taddeq1 (Lsyl Tmuleq2 (Lsyl lrlCountNextLia (iand ,(fst 'anl) ,(fst (snd 'anl))))))))
		(theorem F lrlCountMore ((K V class) (o n set)) #"pNat K /\ lrlCountOf (ms K) (ll_count o n) V o n -> lrlCountIs K (ll_count o (ms n)) V"
			(named `(Lsyl (lrlCountPut xSetS smMsSet) (iand ,refl (iand (iand (Lsyl pSuccNat ,(fst (fst (snd 'anr)))) ,(snd (fst (snd 'anr))))
				(Lsyl lrlCountMoreLia (iand (iand anl ,(fst (snd 'anr))) ,(snd (snd 'anr)))))))))

		# -- None of the names T is one of G
		(def F local lrlOffAll ((T G class) (dummy x set)) wff "A. x (x e. T -> ~ x e. G)")
		(def F local lrlOffOne ((T G X class)) wff "X e. T -> ~ X e. G")
		(theorem F lrlOffOneC ((T G X Z class)) "X = Z -> (lrlOffOne T G X <-> lrlOffOne T G Z)" (proof (by congr)))
		(theorem F lrlOffUse ((T G class) (x set)) "lrlOffAll T G -> lrlOffOne T G x" (use-all '(x1) '(x) 'lrlOffOneC))
		(theorem F lrlOffNone ((G class)) "lrlOffAll mz G" (named '(!! ax_gen x1 (sylc absurd (La1i lnNot0) Lid))))
		(define out-names '(bi1i (lnAddAt xSetS))) (define in-names '(bi2i (lnAddAt xSetS)))
		(theorem F lrlNameInC ((X Z G class)) "X = Z -> (X e. G <-> Z e. G)" (proof (by congr)))
		(theorem F lrlOffAdd ((T G class) (x set)) #"lrlOffAll T G /\ ~ x e. G -> lrlOffAll (lt_add T x) G"
			(named `(!! iald y1 (exp ,(cases* `(Lsyl ,out-names anr) `(Lmpd anr (Lsyl lrlOffUse ,(downs 2 'anl))) `(mtand ,(downs 2 'anr) (mpbid (Lsyl lrlNameInC (Lsyl anr anl)) anr)))))))
		(theorem F lrlOffLess ((T G class) (x set)) #"lrlOffAll T (lt_add G x) -> lrlOffAll T G /\ ~ x e. T"
			(named `(iand (!! iald y1 (exp (mtand (Lmpd anr (Lsyl lrlOffUse anl)) (Lsyl ,in-names (orld anr)))))
				(mtand (La1i ,(ne 0 1)) (sylc absurd (Lmpd anr (Lsyl lrlOffUse anl)) (La1i (ax_mp (ax_mp mEqId orr) ,in-names)))))))

		# -- All of it
		(def F local lrlCountedAt ((D K G V Q C R T W class)) wff #"(lrl_binds D K Q C R T W /\ lrlCountIs K C V) /\ lrlOffAll T G")
		(def F local lrl_counted ((D K G V class) (dummy q c r t w set)) wff "E. q E. c E. r E. t E. w lrlCountedAt D K G V q c r t w")
		(theorem F lrlCountedAtC ((D K G V Q C R T W H I J U X class))
			#"Q = H /\ (C = I /\ (R = J /\ (T = U /\ W = X))) -> (lrlCountedAt D K G V Q C R T W <-> lrlCountedAt D K G V H I J U X)" (proof (by congr)))
		(theorem F lrlCountedPut ((D K G V Q C R T W class) (hQ "xSet Q") (hC "xSet C") (hR "xSet R") (hT "xSet T") (hW "xSet W")) "lrlCountedAt D K G V Q C R T W -> lrl_counted D K G V"
			(named `(!! xPut q1 hQ (!! xPut c1 hC (!! xPut r1 hR (!! xPut t1 hT (!! xPut w1 hW
				(mpbird (Lsyl lrlCountedAtC (iand ,(at 5 1) (iand ,(at 5 2) (iand ,(at 5 3) (iand ,(at 5 4) ,(at 5 5)))))) ,(up 5)))))))))
		(theorem F lrl_countedNone ((G class) (k set)) "pNat k -> lrl_counted lm_nil k G (pAdd mz (pMul u2 k))"
			(named `(Lsyl (lrlCountedPut ,@(map tset '((0 . 0) (0 . 0) (0 . 0) 0 0))) (iand (iand lrl_bindsNone lrlCountNone) (La1i lrlOffNone)))))
		(theorem F lrl_countedLast ((G class) (x k set)) #"pNat k /\ (lt_free x /\ ~ x e. G) -> lrl_counted x k G (pAdd (pMul u2 k) u1)"
			(named `(Lsyl (lrlCountedPut ,@(map tset '((1 . x) (1 . 0) (2 x 0 . 0))) (lnAddSet ,(tset 0) xSetS) ,(put-set (tset 0)))
				(iand (iand (Lsyl lrl_bindsLast (iand anl ,(fst 'anr))) (Lsyl lrlCountLast anl)) (Lsyl lrlOffAdd (iand (La1i lrlOffNone) ,(snd 'anr)))))))
		(theorem F lrlCountedStep ((G V class) (x d k q r t w o n set))
			#"((pNat k /\ (lt_free x /\ ~ x e. G)) /\ ((lrl_binds d (ms k) q (ll_count o n) r t w /\ lrlCountOf (ms k) (ll_count o n) V o n) /\ lrlOffAll t (lt_add G x))) -> lrl_counted (lm_pair x d) k G V"
			(let ((off '(Lsyl lrlOffLess (Lsyl anr anr))))
				(named `(Lsyl (lrlCountedPut ,(tset '(2 x . q)) ,(tset '(o . (the m smMsSet))) ,(tset '(2 x . r)) (lnAddSet xSetS xSetS) ,(put-set 'xSetS))
					(iand (iand (Lsyl lrl_bindsMore (iand ,(fst (fst 'anr)) (iand (iand ,(fst 'anl) ,(fst (fst (snd (snd (fst 'anr)))))) (iand ,(fst (snd 'anl)) ,(snd off)))))
						(Lsyl lrlCountMore (iand ,(fst 'anl) ,(snd (fst 'anr))))) (Lsyl lrlOffAdd (iand ,(fst off) ,(snd (snd 'anl)))))))))
		(theorem F lrlBindsCountC ((D J Q C K R T W class)) "C = K -> (lrl_binds D J Q C R T W <-> lrl_binds D J Q K R T W)" (proof (by congr)))
		(theorem F lrlCountFirstC ((K C I V R N class)) "C = I -> (lrlCountOf K C V R N <-> lrlCountOf K I V R N)" (proof (by congr)))
		(theorem F lrl_countedMore ((G V class) (x d k set)) #"(pNat k /\ (lt_free x /\ ~ x e. G)) /\ lrl_counted d (ms k) (lt_add G x) V -> lrl_counted (lm_pair x d) k G V"
			(named (open 'anr (list '(q1 c1 r1 t1 w1) (open (snd (fst 'anr)) (list '(o1 n1)
				(let ((is (fst 'anr)) (old (λ (p) (down p))))
					`(Lsyl lrlCountedStep (iand (Lsyl anl (Lsyl anl anl)) (iand
						(iand (mpbid (Lsyl lrlBindsCountC ,is) ,(old (fst (fst 'anr)))) (mpbid (Lsyl lrlCountFirstC ,is) anr)) ,(old (snd 'anr))))))))))))
))
