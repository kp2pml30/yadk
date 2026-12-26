# The types of a block that goes on are a set
(define-library (frontend lisp reader proof rests)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (logic nat peano logic ind) F) logic/nat/peano/logic/ind:)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend lisp reader proof lams) F) frontend/lisp/reader/proof/lams:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/rests"))
		(import-unit F frontend/lisp/reader/proof/lams:F)
		(import-unit F logic/nat/peano/logic/ind:F)
		(import-unit F logic/word/lia:F)
		(theorem F lraPartSet ((G wff) (R S class) (bound s t u set) (hs #"xSet S") (h #"G /\ t ec. R -> t ec. S")) #"G -> xSet R"
			`(!! opsUse u (La1i hs) (Lsyl (!! bsSep s t) (!! iald t (exp (Lsyl (bi1i mMember) (mpbird (Lsyl bCEval ,(at 2 1)) (Lsyl h (iand ,(up 2) anr)))))))))
		(def F local lraType ((N I T class)) wff
			#"((I = mz /\ T = ll_value) \/ (I = u1 /\ T = ll_env)) \/ ((I = u2 /\ T = ll_cont) \/ ((pNat I /\ (paLT u2 I /\ paLT I N)) /\ T = ll_value))")
		(theorem F lraTypeC ((N I T J S class)) #"I = J /\ T = S -> (lraType N I T <-> lraType N J S)" (proof (by congr)))
		(theorem F lraTypeAt ((N class) (i t set)) #"pr i t e. lpg_rest N <-> lraType N i t"
			`(bitr (ax_mp xEdge bicom) (!! relationAt i1 t1 (exp (Lsyl lraTypeC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(def F local lraTyped ((N Z class) (dummy a v set)) wff #"E. a E. v (Z = pr a v /\ lraType N a v)")
		(theorem F lraTypedOf ((N class) (t set)) #"t ec. lpg_rest N -> lraTyped N t"
			`(Lsyl (!! eximi a1 (!! eximi v1 (anim1 (bi1i xOp)))) (bi1i (!! relationBit a1 v1))))
		(define (cased p) (open '(Lsyl lraTypedOf anr) (list '(a1 v1) p)))
		(define (put p) `(Lsyl sx_elAt (Lsyl (bi2i (lnAddAt xSetS)) ,p)))
		(define (within p) `(orld (Lsyl (bi2i (lnAddAt xSetS)) ,p)))

		# -- Up to a number that nothing is below, it's the first 3
		(define (is d) `(orrd ,(tr (fst (at (+ d 1) 1)) `(sylc xPairEq ,(fst 'anr) ,(snd 'anr)))))
		(define firsts "lt_add (lt_add (lt_add mz (pr mz ll_value)) (pr u1 ll_env)) (pr u2 ll_cont)")
		(define firsts-set `(lnAddSet (lnAddSet (lnAddSet ,(num-set 0) ,(tset '(0 3 . 0))) ,(tset '(1 4 . 0))) ,(tset '(2 5 . 0))))
		(theorem F lraFew ((G wff) (N class) (bound a t v set) (h #"G /\ (pNat a /\ paLT a N) -> mz = u1")) #"G -> xSet (lpg_rest N)"
			`(!! lraPartSet s t u ,firsts-set
				,(open '(Lsyl (!! lraTypedOf) anr) (list '(a v)
					(put (cases* (snd 'anr)
						(cases* 'anr (within (within (is 2))) (within (is 2)))
						(cases* 'anr (is 2)
							`(sylc absurd (La1i ,(ne 0 1)) (Lsyl h (iand ,(up 4) (iand ,(fst (fst 'anr)) ,(snd (snd (fst 'anr))))))))))))))

		# -- And 1 more for the next number
		(theorem F lraBelowOne ((I N class)) #"(pNat I /\ pNat N) /\ paLT I (ms N) -> I = N \/ paLT I N" (proof (by lia :cert ((0 1)))))
		(theorem F lraTypeLess ((N I T class)) #"pNat N /\ lraType (ms N) I T -> lraType N I T \/ (I = N /\ T = ll_value)"
			(let ((least (fst 'anr)))
				(cases* 'anr '(orld (orld anr)) (cases* 'anr '(orld (orrd (orld anr)))
					(cases* `(Lsyl lraBelowOne (iand (iand ,(fst least) ,(up 3)) ,(snd (snd least))))
						`(orrd (iand anr ,(down (snd 'anr))))
						`(orld (orrd (orrd (iand (iand ,(down (fst least)) (iand ,(down (fst (snd least))) anr)) ,(down (snd 'anr)))))))))))
		(theorem F lraRestNext ((n set)) #"pNat n /\ xSet (lpg_rest n) -> xSet (lpg_rest (ms n))"
			`(!! opsUse r1 anr (!! lraPartSet s t u (lnAddSet xSetS ,(tset '(n 3 . 0)))
				,(cased (put (cases* `(Lsyl lraTypeLess (iand ,(fst (fst (up 2))) ,(snd 'anr)))
					`(orld (sylc xElL ,(sym (fst (at 2 1))) (sylc xElR ,(sym (at 4 1)) (Lsyl (bi2i lraTypeAt) anr))))
					(is 1)))))))
		(theorem F lraRestSetC ((N M class)) #"N = M -> (xSet (lpg_rest N) <-> xSet (lpg_rest M))" (proof (by congr)))
		(theorem F lraLowNone ((I class)) #"pNat I -> ~ paLT I mz" (proof (by lia)))
		(theorem F lraLowNat ((I N class)) #"pNat I /\ paLT I N -> pNat N"
			(open 'anr (list '(d1) `(mpbid (Lsyl lgNatC ,(snd 'anr)) (sylc pAddNat (Lsyl pSuccNat ,(fst 'anl)) (Lsyl indNatCv ,(fst 'anr)))))))
		(theorem F lraRestNat ((N class)) #"pNat N -> xSet (lpg_rest N)"
			`(!! interpInd x y lraRestSetC lraRestSetC lraRestSetC lraRestSetC
				(ax_mp tru (!! lraFew a t v (sylc absurd (Lsyl lraLowNone ,(fst 'anr)) ,(snd 'anr))))
				(exp lraRestNext)))
		(theorem F lraRestSet ((N class)) #"xSet (lpg_rest N)"
			`(ax_mp em (eori lraRestNat (!! lraFew a t v (sylc absurd anl (Lsyl lraLowNat anr))))))
	))
