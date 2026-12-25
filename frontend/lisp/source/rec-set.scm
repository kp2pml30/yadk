# The environment of a group is a set, for any definitions, as in push/recs.scm, whose units cannot be in 1 proof with one-run.scm
(define-library (frontend lisp source rec-set)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet at-of)
		(prefix (only (frontend lisp source names) F) frontend/lisp/source/names:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/rec-set"))
		(import-unit F frontend/lisp/source/names:F)
		# the lambda Z of the definition Y
		(def F local lrsOf ((r g y z set) (dummy c q b set)) wff #"E. c E. q E. b (y = pr c (pr q b) /\ z = pr c (lm_clo q b r g))")
		(def F local lrsDef ((y set) (dummy c q b set)) wff #"E. c E. q E. b y = pr c (pr q b)")
		(theorem F lrsSame ((r g y z c q b set) (X class)) #"(y = pr c (pr q b) /\ X = pr c (lm_clo q b r g)) /\ lrsOf r g y z -> z = X"
			(open 'anr
				(list '(c1 q1 b1)
					(let ((is (at-of (meet '(c1 q1 . b1) '(c q . b) (tr (sym (fst 'anr)) (fst (fst (up 1))))))))
						(tr (snd 'anr) (tr `(sylc xPairEq ,(is 'c1) (sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(is 'q1) ,(is 'b1)) ,refl))) (sym (snd (fst (up 1))))))))))
		(theorem F lrsNone ((r g y z set)) #"lrsOf r g y z -> lrsDef y"
			(el-ex '(c1 q1 b1) (list 'Lsyl '(!! iex c1) (list 'Lsyl '(!! iex q1) (list 'Lsyl '(!! iex b1) 'anl)))))
		(theorem F lrsFun ((r g set) (bound x y z set)) #"A. y E. x A. z (lrsOf r g y z -> z =s x)"
			`(!! ax_gen y (cases
				,(el-ex '(c2 q2 b2)
					`(!! xPut x ,(tset '(c2 3 (q2 . b2) r . g))
						(!! iald z (exp (Lsyl (bi1i mSetEq) (Lsyl lrsSame (iand ,(up 1) anr)))))))
				(!! xPut x (! xSetS y) (!! iald z (exp (sylc absurd ,(fst (up 1)) (Lsyl lrsNone anr))))))))
		(theorem F lrsOfC ((r g y z w set)) #"z = w -> (lrsOf r g y z <-> lrsOf r g y w)" (proof (by congr)))
		(theorem F lrsInC ((r g x z w set) (bound y set)) #"z = w -> ((z ec. x <-> E. y (y es. r /\ lrsOf r g y z)) <-> (w ec. x <-> E. y (y es. r /\ lrsOf r g y w)))"
			'(bieqd (Lsyl xClel (bi1i mSetEq)) (!! exeqd y (aneq2d lrsOfC))))
		(def F local lrsImage ((r g x set) (dummy y z set)) wff #"A. z (z es. x <-> E. y (y es. r /\ lrsOf r g y z))")
		(theorem F lrsIn ((r g x w set) (bound y set)) #"lrsImage r g x -> E. y (y es. r /\ lrsOf r g y w) -> w ec. x"
			'(Lsyl bi2 (Lsyl (!! get z (exp (mpbid (Lsyl lrsInC (Lsyl (bi2i mSetEq) anl)) (bitrd (La1i mMember) anr)))) Lid)))
		(define both-at '(!! mBeta y (oreqd xClel xClel)))
		(def F local lrsPart ((r g a v set) (dummy q b p set)) wff
			#"E. q E. b (pr a (pr q b) e. r /\ v = lm_clo q b r g) \/ ~ E. p pr a p e. r /\ pr a v e. g")
		(theorem F lrsEdge ((r g t set) (bound a v set)) #"t ec. lm_recEnv r g -> E. a E. v (zOp a v t /\ lrsPart r g a v)"
			(with-dummies (d1 d2 d3) '(bi1i (!! relationBit a v))))
		(theorem F lrsBelow ((r g x t set)) #"lrsImage r g x /\ t ec. lm_recEnv r g -> t ec. lt_both x g"
			(with-dummies (p1) (open '(Lsyl (!! lrsEdge a1 v1) anr)
				(list '(a1 v1)
					(let ((is '(Lsyl (bi1i xOp) (Lsyl anl anr))))
						(open (snd 'anr)
							(list '(q1 b1)
								(open (fst 'anr)
									(list '(y1)
										(let ((of
													`(!! xPut c xSetS (!! xPut q xSetS (!! xPut b xSetS (iand
														,(tr (at 4 1) (tr (fst (at 5 1)) `(sylc xPairEq ,(sym (at 3 1)) (sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3))))))
														,(tr (downs 6 is) `(sylc xPairEq ,(sym (at 3 1)) ,(tr (snd (at 6 1)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3))) ,refl)))))))))))
											`(Lsyl (bi2i ,both-at) (orld (Lmpd
												(!! xPut y xSetS (iand (Lsyl (bi1i mMember) (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(snd (at 2 1)))) ,of))
												(Lsyl (!! lrsIn y) ,(fst (up 3))))))))))
							(list '()
								`(Lsyl (bi2i ,both-at) (orrd (Lsyl sx_elAt (sylc xElL ,(sym (downs 1 is)) ,(snd 'anr))))))))))))
		(theorem F lrsSet ((r g set)) #"xSet (lm_recEnv r g)"
			`(ax_mp (ax_mp (!! lrsFun x y z) (! ax_rep x y z r _)) (!! eex x
				(!! opsUse u (La1i (lnBothSet xSetS xSetS)) (Lsyl (!! bsSep s t) (!! iald t (exp
					(Lsyl (bi1i mMember) (mpbird (Lsyl bCEval ,(at 2 1)) (Lsyl lrsBelow (iand ,(up 2) anr)))))))))))))
