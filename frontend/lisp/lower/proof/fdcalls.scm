# The calls of WASIp1 for the events of the language
(define-library (frontend lisp lower proof fdcalls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof calls) F) frontend/lisp/lower/proof/calls:)
		(prefix (only (frontend lisp source wasip1) F) frontend/lisp/source/wasip1:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/fdcalls"))
		(import-unit F frontend/lisp/lower/proof/calls:F)
		(import-unit F frontend/lisp/source/wasip1:F)
		(define V 'xSetS)
		(define (exs names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))

		# -- A class of triples
		(define P3 (pS V V V))
		(theorem F lzwTriplesIn ((bound x e g h set) (y set) (P (wff e g h)))
			#"y ec. {x | E. e E. g E. h (x = pr e (pr g h) /\ P)} <-> E. e E. g E. h (y = pr e (pr g h) /\ P)"
			`(!! mBeta x ,(exs '(e g h) '(aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))
		(theorem F lzwRowTo ((bound e g h set) (a b c y set) (P (wff e g h)) (Q wff) (is #"e = a /\ (g = b /\ h = c) -> (P <-> Q)"))
			#"y = pr a (pr b c) /\ E. e E. g E. h (y = pr e (pr g h) /\ P) -> Q"
			`(imp ,(case-ex '(e g h)
				(note `(xInjD ,V ,(pS V V) ,V ,(pS V V) (mEqTrd (opsSym ,(fst 'anr)) anl))
					`(mpbid (Lsyl is (iand ,(fst 'anr) (xInjD ,V ,V ,V ,V ,(snd 'anr)))) ,(snd (at 2 1)))))))
		(theorem F lzwRowFrom ((bound e g h set) (a b c y set) (P (wff e g h)) (Q wff) (is #"e = a /\ (g = b /\ h = c) -> (P <-> Q)"))
			#"Q /\ y = pr a (pr b c) -> E. e E. g E. h (y = pr e (pr g h) /\ P)"
			(put-as 'e V (put-as 'g V (put-as 'h V
				`(iand (mEqTrd ,(snd (up 3)) (opsSym ,(cong2 (at 3 1) (cong2 (at 3 2) (at 3 3)))))
					(mpbird (Lsyl is (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(fst (up 3))))))))
		(theorem F lz_triplesAt ((bound x e g h y set) (a b c set) (P (wff e g h)) (Q wff) (is #"e = a /\ (g = b /\ h = c) -> (P <-> Q)"))
			#"pr a (pr b c) e. {x | E. e E. g E. h (x = pr e (pr g h) /\ P)} <-> Q"
			`(ibii
				(Lsyl (!! eex y (Lsyl (!! lzwRowTo e g h is) (iand anl (Lsyl (bi1i (!! lzwTriplesIn x e g h)) anr)))) (bi1i (!! df_clel y)))
				(!! opsUse y (La1i ,P3) (Lsyl (bi2i (!! df_clel y)) (Lsyl (!! iex y) (iand anr (Lsyl (bi2i (!! lzwTriplesIn x e g h)) (!! lzwRowFrom e g h is))))))))

		# -- The calls
		(def F lz_wasip1Calls ((dummy x e g h set)) class #"{x | E. e E. g E. h (x = pr e (pr g h) /\ lw_event e g h)}")
		(theorem F lzwEventC ((e g h a b c set)) #"e = a /\ (g = b /\ h = c) -> (lw_event e g h <-> lw_event a b c)" (proof (by congr)))
		(theorem F lzwCallsAt ((e g h set) (bound x e1 g1 h1 y set)) #"pr e (pr g h) e. lz_wasip1Calls <-> lw_event e g h" '(!! lz_triplesAt x e1 g1 h1 y lzwEventC))
		(theorem F pub lz_wasip1CallsAt ((e g h set)) #"pr e (pr g h) e. lz_wasip1Calls <-> lw_event e g h" '(!! lzwCallsAt x e1 g1 h1 y))
		(theorem F lzwStep () #"lz_eventStep lz_wasip1Calls = lw_step"
			`(!! lzRelCong x y (ax_mp tru ,(exs '(h g e k) '(aneq2d (La1i lz_wasip1CallsAt))))))
		(theorem F pub lz_wasip1Is ((H class)) #"lz_callsOf lz_wasip1Calls H = lm_wasip1 H"
			`(ax_mp tru (!! mAbsCond g ,(exs '(x y h k) '(aneq1d (aneq2d (aneq2d (La1i (ax_mp lzwStep lzChainR)))))))))
))
