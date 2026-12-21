# A summand of a nonzero natural is a natural: of a successor, of `zPlus` and of `pAdd`
(define-library (logic nat peano ops summand)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat peano ops ops) F) logic/nat/peano/ops/ops:))
	(export F)
	(begin
		(define F (unit "logic/nat/peano/ops/summand"))
		(import-unit F logic/nat/peano/ops/ops:F)
		# the conjunct I of a context of D conjuncts after G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(def F local predDom ((dummy b a set)) class #"{b | finiteNat b /\ A. a (zSucc a b -> finiteNat a)}")
		(theorem F predAt ((t set) (bound a set)) #"t ec. predDom <-> finiteNat t /\ A. a (zSucc a t -> finiteNat a)"
			'(!! foldBeta b @ aneqd opsFiniteEq @ !! aleqd a @ imeq1d suR))
		(theorem F predInd () #"zIndC predDom"
			`(ax_mp tru @ iand
				(La1i @ !! ax_gen z @ Lsyl (bi2i predAt) @ iand finiteZero @ !! iald a @ exp @
					sylc absurd (Lsyl succNonzero anr) anl)
				(!! iald a @ !! iald b @ exp @ exp @ Lsyl (bi2i predAt) @ iand
					(sylc finiteStep (Lsyl anl @ Lsyl (bi1i (!! predAt e)) ,(at 2 1)) ,(at 2 2))
					(!! iald c @ exp @ mpbird (Lsyl opsFiniteEq @ sylc succInjective ,(at 3 3) ,(at 3 2))
						(Lsyl anl @ Lsyl (bi1i (!! predAt e)) ,(at 3 1))))))
		(theorem F pub finitePred ((bound a b set)) #"zSucc a b -> finiteNat b -> finiteNat a"
			'(exp @ Lmpd anl @ Lsyl (!! eal a) @ Lsyl anr @ Lsyl (bi1i predAt) @ Lsyl (ax_mp predInd finiteInduction) anr))
		(def F local summandDom ((a set) (dummy b c set)) class
			#"{b | A. c (zPlus a b c -> finiteNat c -> finiteNat a)}")
		(theorem F summandAt ((a t set) (bound c set))
			#"t ec. summandDom a <-> A. c (zPlus a t c -> finiteNat c -> finiteNat a)"
			'(!! foldBeta b @ !! aleqd c @ imeq1d foldL))
		(theorem F summandInd ((a set)) #"zIndC (summandDom a)"
			`(ax_mp tru @ iand
				(La1i @ !! ax_gen z @ Lsyl (bi2i summandAt) @ !! iald c @ exp @ exp @ mpbid
					(Lsyl opsFiniteEq @ mpbid (Lsyl plusZero ,(up 2)) ,(at 2 1)) ,(at 2 2))
				(!! iald b @ !! iald d @ exp @ exp @ Lsyl (bi2i summandAt) @ !! iald r @ exp @ exp @
					Lmpd (mpbid (Lsyl (!! plusSucc b d r c) ,(at 4 2)) ,(at 4 3)) @ !! opsElim c @ exp @
					Lmpd (sylc finitePred (Lsyl anr ,(at 5 5)) (Lsyl ,(at 4 4) anl)) @
					Lmpd (Lsyl anl ,(at 5 5)) @ Lsyl (!! eal c) @ Lsyl (bi1i summandAt) @ Lsyl ,(at 4 1) anl)))
		(theorem F pub finiteSummand ((a set) (bound b c set)) #"finiteNat b -> zPlus a b c -> finiteNat c -> finiteNat a"
			'(Lsyl (!! eal c) @ Lsyl (bi1i summandAt) @ ax_mp (! summandInd a) finiteInduction))
		(theorem F noBits ((X class) (bound i set)) #"A. i ~ i ec. X -> X = mz"
			'(!! alimi i @ ibid (exp @ sylc absurd anl anr) (exp @ sylc absurd (La1i mNoBits) anr)))
		(theorem F someBit ((X class) (bound i set)) #"~ X = mz -> E. i i ec. X"
			'(Lsyl (bi2i df_ex) (ax_mp noBits con3)))
		(theorem F natSet ((B class) (x set) (bound n set)) #"pNat B -> x = B -> finiteNat x"
			'(exp @ Lmpd anl @ !! opsElim n @ exp @ mpbid (Lsyl opsFiniteEq @ opsSame anrr anlr (La1i (! mEqId B))) anrl))
		(theorem F pub pAddNatL ((A B class) (bound i a b c set)) #"~ pAdd A B = mz -> pNat B -> pNat (pAdd A B) -> pNat A"
			(let* ((h '(Lsyl anl anr)) (pa `(Lsyl anl @ Lsyl anl ,h)) (pb `(Lsyl anr @ Lsyl anl ,h))
					(pz `(Lsyl anr ,h)) (ctx '(Lsyl anl anl)) (fb `(sylc (!! natSet n) (Lsyl anlr ,ctx) ,pb))
					(fc `(sylc (!! natSet n) (Lsyl anr ,ctx) (!! opsAddPick a b c ,pa ,pb ,fb ,pz))))
				`(exp @ exp @ Lmpd (Lsyl (!! someBit i) anll) @ !! opsElim i @ exp @ Lmpd (Lsyl (bi1i opsBit) anr) @
					!! opsElim a @ !! opsElim b @ !! opsElim c @ exp @ !! opsNatI a (Lmpd ,fc @ Lmpd ,pz @ Lsyl finiteSummand ,fb) ,pa)))))
