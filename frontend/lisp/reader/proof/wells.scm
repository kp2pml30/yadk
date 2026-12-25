# What holds for a state of the second loop, if the blocks and the lambdas at the end are P and B, holds for the one before it
(define-library (frontend lisp reader proof wells)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ops) use-all)
		(only (frontend sx source tac) tset the meet at-of)
		(only (frontend lisp reader proof tasks) form)
		(prefix (only (frontend lisp reader proof ways) F) frontend/lisp/reader/proof/ways:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/wells"))
		(import-unit F frontend/lisp/reader/proof/ways:F)
		(define (sets n) (map (λ (i) 'xSetS) (iota 0 1 n)))

		# -- The blocks Z and the lambdas C so far
		(def F local lraPartAt ((Z P K W class)) wff #"pr K W e. Z -> pr K W e. P")
		(theorem F lraPartAtC ((Z P K W L V class)) #"K = L /\ W = V -> (lraPartAt Z P K W <-> lraPartAt Z P L V)" (proof (by congr)))
		(def F local lraPart ((Z P class) (dummy k w set)) wff #"A. k A. w lraPartAt Z P k w")
		(theorem F lraPartOf ((Z P class) (k w set)) #"lraPart Z P -> lraPartAt Z P k w" (use-all '(k1 w1) '(k w) 'lraPartAtC))
		(def F local lraKeyed ((Z K class) (dummy x set)) wff #"E. x pr K x e. Z")
		(define at-set '(smSetAt xSetS xSetS))
		(theorem F lraPutPart ((Z V class) (b set)) #"~ lraKeyed Z b -> lraPart Z (yb_set Z b V)"
			`(!! iald k1 (!! iald w1 (exp (Lsyl (bi2i ,at-set) (orrd (iand
				(Lsyl inot (exp (sylc absurd ,(up 2) (!! xPut x1 xSetS (sylc xElL (sylc xPairEq ,(down 'anr) ,(sym 'anr)) ,(down '(Lsyl anr anl))))))) anr)))))))
		(theorem F lraFunsSet ((B class) (k x y set)) #"lraFuns B -> lraFunAt B k x y" (use-all '(k1 x1 y1) '(k x y) 'lraFunC))
		(theorem F lraPutFuns ((Z V class) (b set)) #"lraFuns Z -> lraFuns (yb_set Z b V)"
			`(!! iald k1 (!! iald x1 (!! iald y1 (exp
				,(cases* `(Lsyl (bi1i ,at-set) ,(fst 'anr))
					(cases* `(Lsyl (bi1i ,at-set) ,(down (snd 'anr)))
						(tr (down (snd 'anr)) (sym (snd 'anr)))
						`(sylc absurd ,(fst 'anr) ,(down (fst 'anr))))
					(cases* `(Lsyl (bi1i ,at-set) ,(down (snd 'anr)))
						`(sylc absurd ,(down (fst 'anr)) ,(fst 'anr))
						`(Lmpd (iand ,(down (snd 'anr)) ,(snd 'anr)) (Lsyl lraFunsSet ,(up 3))))))))))
		(theorem F lraPartPut ((Z P V class) (b set) (h #"xSet V")) #"lraPart (yb_set Z b V) P -> pr b V e. P"
			`(!! opsUse w1 (La1i h) (sylc xElL (sylc xPairEq ,refl anr)
				(Lmpd (Lsyl (bi2i ,at-set) (orld (iand ,refl anr))) (Lsyl lraPartOf anl)))))
		(theorem F lraPartIn ((Z P Q class)) #"lraPart Z Q /\ lraPart Q P -> lraPart Z P"
			`(!! iald k1 (!! iald w1 (exp (Lmpd (Lmpd anr (Lsyl lraPartOf ,(down 'anl))) (Lsyl lraPartOf ,(down 'anr)))))))
		(def F local lraGoodRead ((P B K W class) (dummy c q r d n s set)) wff
			#"E. c E. q E. r E. d E. n E. s (W = lra_read c q d n s /\ lraBody P B K c q r d n s)")
		(def F local lraGoodAt ((P B C K W class)) wff #"pr K W e. B -> pr K W e. C \/ lraGoodRead P B K W")
		(theorem F lraGoodAtC ((P B C K W L V class)) #"K = L /\ W = V -> (lraGoodAt P B C K W <-> lraGoodAt P B C L V)" (proof (by congr)))
		(def F local lraGoods ((P B C class) (dummy k w set)) wff #"A. k A. w lraGoodAt P B C k w")
		(theorem F lraGoodOf ((P B C class) (k w set)) #"lraGoods P B C -> lraGoodAt P B C k w" (use-all '(k1 w1) '(k w) 'lraGoodAtC))
		(def F local lraHeld ((P B Z C class)) wff
			#"((lraPart Z P /\ lraPart C B) /\ ((lraFuns Z -> lraFuns P) /\ (lraFuns C -> lraFuns B))) /\ lraGoods P B C")
		(theorem F lraHeldBlock ((P B Z C T class) (b set) (h #"xSet T")) #"~ lraKeyed Z b /\ lraHeld P B (yb_set Z b T) C -> pr b T e. P /\ lraHeld P B Z C"
			(let ((h1 (fst 'anr)))
				`(iand (Lsyl (lraPartPut h) ,(fst (fst h1)))
					(iand (iand (iand (Lsyl lraPartIn (iand (Lsyl lraPutPart anl) ,(fst (fst h1)))) ,(snd (fst h1)))
						(iand (exp (Lmpd (Lsyl lraPutFuns anr) ,(down (fst (snd h1))))) ,(snd (snd h1)))) ,(snd 'anr)))))
		(theorem F lraHeldRead ((P B Z C T class) (b set) (h #"xSet T")) #"lraHeld P B Z (yb_set C b T) -> pr b T e. B" `(Lsyl (lraPartPut h) ,(snd (fst 'anl))))
		(theorem F lraGoodReadC ((P B K W L V class)) #"K = L /\ W = V -> (lraGoodRead P B K W <-> lraGoodRead P B L V)" (proof (by congr)))
		(theorem F lraHeldLambda ((P B Z C T class) (b set)) #"(~ lraKeyed C b /\ lraGoodRead P B b T) /\ lraHeld P B Z (yb_set C b T) -> lraHeld P B Z C"
			(let ((h1 (fst 'anr)))
				`(iand (iand (iand ,(fst (fst h1)) (Lsyl lraPartIn (iand (Lsyl lraPutPart ,(fst 'anl)) ,(snd (fst h1)))))
						(iand ,(fst (snd h1)) (exp (Lmpd (Lsyl lraPutFuns anr) ,(down (snd (snd h1)))))))
					(!! iald k1 (!! iald w1 (exp
						,(cases* `(Lmpd anr (Lsyl lraGoodOf ,(down (snd 'anr))))
							(cases* `(Lsyl (bi1i ,at-set) anr)
								`(orrd (mpbird (Lsyl lraGoodReadC anr) ,(downs 3 (snd 'anl))))
								`(orld ,(snd 'anr)))
							'(orrd anr))))))))

		# -- The state
		(def F local lraWell ((P B Y class) (dummy i o n s z b set)) wff
			(flat #"E. i E. o E. n E. s E. z E. b (Y = lra_st i o n s z b /\ (lraSays P B (lraAt i o n s) /\ lraHeld P B z b))"))
		(theorem F lraHeldC ((P B Z C W D class)) #"Z = W /\ C = D -> (lraHeld P B Z C <-> lraHeld P B W D)" (proof (by congr)))
		(theorem F lraWellC ((P B Y X class)) #"Y = X -> (lraWell P B Y <-> lraWell P B X)" (proof (by congr)))
		(define out-goes "lraWell P B (lra_st i o n s z b) -> lraSays P B (lraAt i o n s) /\\ lraHeld P B z b")
		(define state '((i . o) (n . s) z . b))
		(theorem F lraWellOut ((P B class) (i o n s z b set)) out-goes
			(open 'Lid (list '(i1 o1 n1 s1 z1 b1)
				(let ((is (at-of (meet state '((i1 . o1) (n1 . s1) z1 . b1) (fst 'anr)))))
					`(iand (mpbird (Lsyl lraSaysC (sylc xPairEq (sylc xPairEq ,(is 'i) ,(is 'o)) (sylc xPairEq ,(is 'n) ,(is 's)))) ,(fst (snd 'anr)))
						(mpbird (Lsyl lraHeldC (iand ,(is 'z) ,(is 'b))) ,(snd (snd 'anr))))))))
		(define in-goes "lraSays P B (lraAt i o n s) /\\ lraHeld P B z b -> lraWell P B (lra_st i o n s z b)")
		(theorem F lraWellIn ((P B class) (i o n s z b set)) in-goes
			(let ((is (λ (i) (at 6 i))))
				(foldr (λ (x p) `(!! xPut ,x xSetS ,p))
					`(iand ,(sym `(sylc xPairEq (sylc xPairEq ,(is 1) ,(is 2)) (sylc xPairEq (sylc xPairEq ,(is 3) ,(is 4)) (sylc xPairEq ,(is 5) ,(is 6)))))
						(iand (mpbird (Lsyl lraSaysC (sylc xPairEq (sylc xPairEq ,(is 1) ,(is 2)) (sylc xPairEq ,(is 3) ,(is 4)))) ,(downs 6 'anl))
							(mpbird (Lsyl lraHeldC (iand ,(is 5) ,(is 6))) ,(downs 6 'anr))))
					'(i1 o1 n1 s1 z1 b1))))
		(define F (fold (over-classes '(P B)) F (list (list 'lraWellOut '(i o n s z b) out-goes) (list 'lraWellIn '(i o n s z b) in-goes))))
	))
