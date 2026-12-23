# Maps from positions to values, as the decoders make them of lists
(define-library (backend object proof maps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof dec) F) backend/object/proof/dec:)
		(prefix (only (backend object proof run) F) backend/object/proof/run:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/maps"))
		(import-unit F backend/object/proof/dec:F)
		(import-unit F backend/object/proof/run:F)
		(define V 'xSetS)
		(define Z '(xSetN pZeroNat))

		(theorem F pub obl_msInj ((i j set)) #"ms i = ms j <-> i = j"
			`(ax_mp tru @ !! opsUse u (La1i successorExists) @ !! opsUse v (La1i successorExists) @ opsInj ,same ,same anlr anr))
		(theorem F pub obl_msNe ((i set)) #"~ ms i = mz"
			`(ax_mp tru @ !! opsUse u (La1i successorExists) @ !! opsUse z (La1i emptySet) @ opsNonzero ,same anlr anr))
		(theorem F pub obl_msSet ((i set)) #"xSet (ms i)" '(!! eximi y mSuccBridge successorExists))
		# the entry at the position I + 1 is that at I, and no such position is 0
		(theorem F obl_shift ((M class) (i w y set) (bound j set)) #"y = ms i -> (E. j (y = ms j /\ pr j w e. M) <-> pr i w e. M)"
			`(ibid
				(!! opsElim j (exp @ sylc xElL (Lsyl xEq1 (Lsyl (bi1i obl_msInj) (mEqTrd (opsSym anrl) anl))) anrr))
				(exp @ !! xPut j xSetS (iand (mEqTrd anll (Lsyl Tsuceq (opsSym anr))) (sylc xElL (Lsyl xEq1 (opsSym anr)) anlr)))))
		(define no-succ '(!! opsElim j (exp @ sylc absurd (La1i obl_msNe) (mEqTrd (opsSym anrl) anl))))
		(theorem F pub obl_fromUp ((M class) (i w y set)) #"y = ms i -> (pr y w e. sxd_from1 M <-> pr i w e. M)"
			'(bitrd (La1i (!! sxd_from1At j)) (!! obl_shift j)))
		(theorem F pub obl_fromZero ((M class) (w y set)) #"y = mz -> ~ pr y w e. sxd_from1 M"
			`(mtd (La1i (! obl_msNe y)) (syl5 (bi1i (!! sxd_from1At j)) ,no-succ)))
		(theorem F pub obl_consUp ((V M class) (i w y set)) #"y = ms i -> (pr y w e. sxd_cons V M <-> pr i w e. M)"
			'(bitrd (La1i (!! sxd_consAt j)) @ bitrd
				(ibid (eord (exp @ sylc absurd (La1i obl_msNe) (mEqTrd (opsSym anl) anrl)) (La1i Lid)) (La1i orr)) (!! obl_shift j)))
		(theorem F pub obl_consZero ((V M class) (w y set)) #"y = mz -> (pr y w e. sxd_cons V M <-> w = V)"
			`(bitrd (La1i (!! sxd_consAt j)) @ ibid (eord (La1i anr) ,no-succ) (exp @ orld Lid)))

		(def F obl_same ((M N class) (dummy i w set)) wff #"A. i A. w (pr i w e. M <-> pr i w e. N)")
		(theorem F pub obl_sameEq ((M N class)) #"M = N -> obl_same M N" '(!! iald i @ !! iald w obl_elR))
		(theorem F pub obl_sameAt ((M N I W class) (hI #"xSet I") (hW #"xSet W")) #"obl_same M N -> (pr I W e. M <-> pr I W e. N)"
			(of-names '((i hI) (w hW)) '(imp (obl_same M N) (iff (wcel (pr i w) M) (wcel (pr i w) N))) '(Lsyl (!! eal w) (!! eal i))))
		# maps the same at the positions I + 1 are of maps that are the same at I
		(define (down up)
			`(!! iald i @ !! iald w @ !! opsUse y (La1i obl_msSet) @ bitrd (bicomd (Lsyl ,up anr)) @ bitrd (Lsyl (obl_sameAt ,V ,V) anl) (Lsyl ,up anr)))
		(theorem F pub obl_sameFrom ((M N class)) #"obl_same (sxd_from1 M) (sxd_from1 N) -> obl_same M N" (down 'obl_fromUp))
		(define at-zero (λ (p) `(,p (Lsyl obl_consZero ,(at 2 1)))))
		(theorem F pub obl_sameCons ((V M W N class) (hV #"xSet V") (hW #"xSet W")) #"obl_same (sxd_cons V M) (sxd_cons W N) -> V = W /\ obl_same M N"
			`(iand
				,(with-names `((y ,Z) (v hV))
					(λ (lf eq)
						`(mEqTrd (opsSym ,(at 2 2)) (mpbid (Lsyl obl_consZero ,(at 2 1)) (mpbid (Lsyl (obl_sameAt ,V ,V) ,(up 2))
							(mpbird (Lsyl obl_consZero ,(at 2 1)) ,(at 2 2)))))))
				,(down 'obl_consUp)))
		(theorem F pub obl_sameNil ((V M class) (hV #"xSet V")) #"~ obl_same (sxd_cons V M) mz"
			`(mt
				,(with-names `((y ,Z) (v hV))
					(λ (lf eq)
						`(Lsyl xNone (iand ,same (mpbid (Lsyl (obl_sameAt ,V ,V) ,(up 2)) (mpbird (Lsyl obl_consZero ,(at 2 1)) ,(at 2 2)))))))
				(ax_mp pZeroNat pPeano1)))

		# A relation that has the pairs of N is in it
		(theorem F obl_relPair ((bound a b p q x set) (P (wff a b))) #"x ec. relationClass a b P -> E. p E. q x = pr p q"
			`(Lsyl (!! eex a @ !! eex b @ !! xPut p ,V @ !! xPut q ,V @ mEqTrd (Lsyl (bi1i xOp) ,(pth 'anl 'anl 'anl))
				(sylc xPairEq (opsSym anlr) (opsSym anr))) (bi1i relationBit)))
		(theorem F obl_relIn ((M N class) (bound a b x set))
			#"E. a E. b x = pr a b -> obl_same M N /\ x ec. M -> x ec. N"
			`(!! eex a @ !! eex b @ exp
				,(let ((is 'anl))
					`(!! opsUse y
						(Lsyl (bi1i (!! df_clel y)) (mpbid (Lsyl (obl_sameAt ,V ,V) anrl) (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand ,is anrr)))))
						(mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) (mEqTrd anrl (opsSym (Lsyl ,is anl))))) anrr)))))
		(theorem F obl_relSub ((bound a b x set) (P (wff a b)) (N class)) #"obl_same (relationClass a b P) N -> x ec. relationClass a b P -> x ec. N"
			'(exp @ Lmpd Lid @ Lsyl (Lsyl (!! obl_relIn p q x) (!! obl_relPair a b p q x)) anr))
		(theorem F obl_sameSym ((M N class)) #"obl_same M N -> obl_same N M" '(!! iald i @ !! iald w @ bicomd (Lsyl (!! eal w) (!! eal i))))
		(theorem F pub obl_relEq ((bound a b c d set) (P (wff a b)) (Q (wff c d)))
			#"obl_same (relationClass a b P) (relationClass c d Q) -> relationClass a b P = relationClass c d Q"
			'(Lsyl (bi2i (!! df_cleq x)) @ !! iald x @ ibid (!! obl_relSub a b x) (Lsyl (!! obl_relSub c d x) obl_sameSym)))))
