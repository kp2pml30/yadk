# Bodies op by op, on environments that are known by what they have
(define-library (backend collector proof holds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof casts) F) backend/collector/proof/casts:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/holds"))
		(import-unit F backend/collector/proof/casts:F)
		(def F cgr_named ((G N A V class) (dummy b v set)) wff #"pr A V e. N /\ A. b A. v (~ b = A /\ pr b v e. G -> pr b v e. N)")
		(theorem F pub cgr_namedAt ((G N A V B W class) (bound b v set) (hB #"xSet B") (hW #"xSet W")) #"cgr_named G N A V -> ~ B = A /\ pr B W e. G -> pr B W e. N"
			(of-names '((b hB) (v hW)) '(imp (cgr_named G N A V) (imp (and (not (= b A)) (wcel (pr b v) G)) (wcel (pr b v) N))) `(Lsyl ,(inst '(b v)) anr)))
		# what is so for all is so for the set A
		(theorem F cgr_all ((bound x a set) (A class) (p (wff x)) (q wff) (hA #"xSet A") (h #"x = A -> p -> q")) #"A. x p -> q"
			'(Lmpd (La1i hA) (!! opsElim a (exp (Lmpd anr (Lsyl (!! get x (exp (exp (Lmpd anlr (Lsyl h (mEqTrd (Lsyl (bi2i mSetEq) anll) anr)))))) anl))))))
		(theorem F cgr_namedSet ((g n set) (X V class) (bound b v set) (hX #"xSet X") (hV #"xSet V")) #"n = yb_set g X V -> cgr_named g n X V"
			`(iand (obl_setHere hX hV) ,(all '(b v) `(exp (mpbird ,(mps `(obl_setThere hX hV ,V ,V) 'anl 'anrl) anrr)))))
		(theorem F pub cgr_letAt ((P L R X F J U Y class) (m g c set) (bound n b v a set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hY #"xSet Y"))
			#"yb_layout P L /\ obl_does P L F g m U Y -> A. n (cgr_named g n X (pr U Y) -> cgr_goes P L R m n J c) -> cgr_goes P L R m g (yb_let X F J) c"
			`(exp ,(mps `(cgr_let ,V ,V hX hF hJ hU hY) 'anl
				`(Lsyl (!! cgr_all n a (abp_setSet ,V (xSetP hX (xSetP hU hY))) (exp (mpbid ,(congr 'congr_cgr_goes same same same same 'anl same same)
					(Lmpd (Lsyl (!! cgr_namedSet b v hX (xSetP hU hY)) anl) anr)))) anr))))
		(theorem F cgr_ltC ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)" (proof (by congr)))
		(theorem F pub cgr_neLt((A B class)) #"pNat B /\ (paLT A B \/ paLT B A) -> ~ A = B"
			`(mtd (Lsyl ordIrrefl anl) (exp (Lmpd anlr (eord (exp (mpbid (Lsyl cgr_ltC anlr) anr)) (exp (mpbid (Lsyl ordLtCongR anlr) anr)))))))))
