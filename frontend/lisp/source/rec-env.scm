# The environment of recursive definitions is a set: 1 definition after the other
(define-library (frontend lisp source rec-env)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp source steps) F) frontend/lisp/source/steps:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/rec-env"))
		(import-unit F frontend/lisp/source/steps:F)
		(define (the x h) (list 'the x h))
		(define (closed p) `(ax_mp tru ,p))
		(theorem F lmSetEq ((A B class) (h #"A = B") (hb #"xSet B")) #"xSet A"
			`(ax_mp tru (!! opsUse x (La1i hb) (!! xPut y xSetS ,(tr 'anr (tr (snd (up 1)) '(La1i (ax_mp h Teqcom))))))))
		(theorem F lmRecNil () #"lm_recEnv mz mz = mz"
			(with-dummies (d1) `(ax_mp
				(!! ax_gen t (ax_mp tru (binthd
					(La1i (mt (bi1i (!! relationBit x v)) (!! nexi x (!! nexi v
						(mt (Lsyl (eori (!! eex q (!! eex b (Lsyl xNone (iand ,refl anl)))) (Lsyl xNone (iand ,refl anr))) anr) ,(ne 0 1))))))
					(La1i mNoBits))))
				(bi2i (!! df_cleq t)))))
		# `lm_recEnv R G`, S being the definitions that are looked at yet
		(def F local lmrPartP ((S R G class) (x v set) (dummy q b p set)) wff
			#"E. q E. b (pr x (pr q b) e. S /\ v = lm_clo q b R G) \/ ~ E. p pr x p e. S /\ pr x v e. G")
		(def F local lmrPart ((S R G class) (dummy x v set)) class #"relationClass x v (lmrPartP S R G x v)")
		(theorem F lmrPartC ((S R G class) (x v y w set)) #"x = y /\ v = w -> (lmrPartP S R G x v <-> lmrPartP S R G y w)" (proof (by congr)))
		(theorem F lmrPartAt ((S R G class) (x v set)) #"pr x v e. lmrPart S R G <-> lmrPartP S R G x v"
			(let ((edge `(!! relationAt a b (exp (Lsyl lmrPartC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
				`(ibii (Lsyl (bi1i ,edge) (bi2i xEdge)) (Lsyl (bi1i xEdge) (bi2i ,edge)))))
		(theorem F lmrPart0 ((R G class) (hg #"xSet G")) #"xSet (lmrPart mz R G)"
			(with-dummies (d1) (closed
				`(!! opsUse g (La1i hg) (Lsyl (!! bsSep s t) (!! iald t (exp (Lsyl (bi1i mMember)
					,(el '(Lsyl (bi1i (!! relationBit x v)) anr)
						(el-ex '(x v) (leaf
							`(Lsyl sx_elAt (mpbird (Lsyl smElC ,(at 3 1)) (mpbird (Lsyl lmInC (Lsyl (bi1i xOp) ,(fst 'anr)))
								,(open (snd 'anr) (list '(q b) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl xNone (iand ,refl ,(fst 'anr))))) (list '() (snd 'anr)))))))))))))))))
		(theorem F lmrOff ((X W S A class) (x set) (ha #"xSet A")) #"~ x = X -> (pr x A e. yb_set S X W <-> pr x A e. S)"
			`(ibid (exp ,(cases* '(Lsyl (bi1i (smSetAt xSetS ha)) anr) `(sylc absurd ,(up 2) ,(fst 'anr)) (snd 'anr)))
				(exp (Lsyl (bi2i (smSetAt xSetS ha)) (orrd Lid)))))
		(theorem F lmrHas ((bound p set) (x set) (S X Q B class) (hq #"xSet Q") (hb #"xSet B")) #"x = X -> E. p pr x p e. yb_set S X (pr Q B)"
			'(!! xPut p (xSetP hq hb) (Lsyl (bi2i (smSetAt xSetS xSetS)) (orld Lid))))
		(theorem F lmrPartSet ((S X Q B R G class) (hq #"xSet Q") (hb #"xSet B"))
			#"lmrPart (yb_set S X (pr Q B)) R G = yb_set (lmrPart S R G) X (lm_clo Q B R G)"
			(lets ((at-pair '(smSetAt xSetS (xSetP xSetS xSetS)))
					(miss
						`(bitrd
							(oreqd (!! exeqd q (!! exeqd b (aneq1d (Lsyl (lmrOff (xSetP xSetS xSetS)) anr)))) (aneq1d (noteqd (!! exeqd p (Lsyl (lmrOff xSetS) anr)))))
							(ibid (exp (orrd (iand ,(at 2 1) (Lsyl (bi2i lmrPartAt) anr))))
								(exp ,(cases* 'anr `(sylc absurd ,(at 3 1) ,(fst 'anr)) '(Lsyl (bi1i lmrPartAt) (Lsyl anr anr)))))))
					(hit
						`(ibid
							(exp ,(open 'anr
								(list '(q b)
									(cases* `(Lsyl (bi1i ,at-pair) ,(fst 'anr))
										(let ((i `(xInjD xSetS xSetS hq hb ,(snd 'anr))))
											`(orld (iand ,(fst 'anr) ,(tr (snd (at 4 3)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(fst i) ,(snd i)) ,refl))))))
										`(sylc absurd ,(fst 'anr) ,(at 4 1))))
								(list '() `(sylc absurd ,(fst 'anr) (Lsyl (!! lmrHas p hq hb) ,(at 3 1))))))
							(exp ,(cases* 'anr
								`(orld (!! xPut q hq (!! xPut b hb
									(iand (Lsyl (bi2i ,at-pair) (orld (iand ,(fst (at 5 3)) (sylc xPairEq ,(at 2 1) ,(at 2 2)))))
										,(tr (snd (at 5 3)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,refl)))))))
								`(sylc absurd ,(fst 'anr) ,(at 3 1)))))))
				(with-dummies (d1) `(ax_mp tru @ !! mAbsCond p1 @ !! exeqd x @ !! exeqd v @ aneq2d
					,(cases* '(La1i em) hit miss)))))
		(theorem F lmrPartS ((S X Q B R G class) (hx #"xSet X") (hq #"xSet Q") (hb #"xSet B") (hr #"xSet R") (hg #"xSet G") (hs #"xSet (lmrPart S R G)"))
			#"xSet (lmrPart (yb_set S X (pr Q B)) R G)"
			`(lmSetEq (lmrPartSet hq hb) (smSetSet hs ,(tset `(,(the 'X 'hx) 3 (,(the 'Q 'hq) . ,(the 'B 'hb)) ,(the 'R 'hr) . ,(the 'G 'hg))))))
		(theorem F lmrRecSet ((R G class) (h #"xSet (lmrPart R R G)")) #"xSet (lm_recEnv R G)" 'h)))
