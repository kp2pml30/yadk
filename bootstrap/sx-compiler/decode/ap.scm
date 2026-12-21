# Class functions as graphs: `sxb_fn y E` is `y |-> E`, `sxb_fn2 y b E` is `(y, b) |-> E`, `sxb_ap F X` the value
# of graph `F` at `X` (the union of the `w` with `(X, w)` in `F`), so congruence needs no substitution lemma
(define-library (bootstrap sx-compiler decode ap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx enc enc) F) bootstrap/sx/enc/enc:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/ap"))
		(import-unit F bootstrap/sx/enc/enc:F)
		(def F sxb_fn ((bound y set) (E (class y)) (dummy p set)) class #"{p | E. y p = ws_pr y E}")
		(def F sxb_fn2 ((bound y b set) (E (class y b)) (dummy p set)) class #"{p | E. y E. b p = ws_pr (ws_pr y b) E}")
		(def F sxb_ap ((F X class) (dummy z w p set)) class #"{z | E. w E. p (p = ws_pr X w /\ (p ec. F /\ z es. w))}")
		(theorem F pub sxb_apEq ((F G X Y class)) #"F = G -> X = Y -> sxb_ap F X = sxb_ap G Y"
			'(exp @ !! mAbsCond z @ !! exeqd w @ !! exeqd p @
				aneqd (Lsyl Teqeq2 (sylc ws_prEq anr (La1i mEqId))) (aneq1d (Lsyl bCEval anl))))
		(theorem F sxb_apAt ((F X class) (t set) (bound w p set))
			#"t ec. sxb_ap F X <-> E. w E. p (p = ws_pr X w /\ (p ec. F /\ t es. w))"
			'(!! mBeta z @ !! exeqd w @ !! exeqd p @ aneq2d @ aneq2d @ ibid ax_8 (Lsyl ax_8 eqcom)))
		(theorem F sxb_fnAt ((bound y set) (E (class y)) (t set)) #"t ec. sxb_fn y E <-> E. y t = ws_pr y E"
			'(!! mBeta p @ !! exeqd y @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F sxb_fn2At ((bound y b set) (E (class y b)) (t set))
			#"t ec. sxb_fn2 y b E <-> E. y E. b t = ws_pr (ws_pr y b) E"
			'(!! mBeta p @ !! exeqd y @ !! exeqd b @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F pub sxb_apFn ((bound y set) (E (class y)) (Y EY class) (h #"y = Y -> E = EY"))
			#"ws_isSet Y -> ws_isSet EY -> sxb_ap (sxb_fn y E) Y = EY"
			(lets ((inj '(Lsyl ws_prInj (sylc Teqtr (Lsyl Teqcom anll) anr)))
					(weq `(mEqTrd (Lsyl anr ,inj) (Lsyl h (Lsyl Teqcom (Lsyl anl ,inj)))))
					(to `(Lsyl (!! eex w @ !! eex p @ Lsyl (imp @ Lcom12 @ !! eex y @ Lcom12 @ exp @
							mpbid (Lsyl bCEval ,weq) (Lsyl (bi2i mMember) (Lsyl anr anl)))
								(iand (iand anl anrr) (Lsyl (bi1i sxb_fnAt) anrl)))
						(bi1i (!! sxb_apAt w p))))
					(pe '(exp @ mEqTrd (Lsyl anr anl) (sylc ws_prEq (mEqTrd (Lsyl anlr anl) (Lsyl Teqcom anr))
						(mEqTrd (Lsyl anr (Lsyl anll anl)) (Lsyl Teqcom (Lsyl h anr))))))
					(from `(exp @ exp @ !! opsUse w anlr @ !! opsUse u an3l @ !! opsUse p (La1i (! ws_prSetS u w p)) @
						Lsyl (bi2i (!! sxb_apAt w p)) @ Lsyl (!! iex w) @ Lsyl (!! iex p) @
						iand (mEqTrd anr (sylc ws_prEq anlr (La1i mEqId))) @
						iand (Lsyl (bi2i sxb_fnAt) (Lmpd (Lsyl anl an4l) (!! eximd y ,pe)))
							(Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (Lsyl anr anll)) (Lsyl anr an3l))))))
				`(exp @ Lsyl (bi2i (!! df_cleq z)) @ !! iald z @ ibid (La1i ,to) (imp ,from))))
		(theorem F pub sxb_apFn2 ((bound y b set) (E (class y b)) (Y B EYB class) (h #"y = Y -> b = B -> E = EYB"))
			#"ws_isSet Y -> ws_isSet B -> ws_isSet EYB -> sxb_ap (sxb_fn2 y b E) (ws_pr Y B) = EYB"
			(lets ((inj1 '(Lsyl ws_prInj (sylc Teqtr (Lsyl Teqcom anll) anr)))
					(inj2 `(Lsyl ws_prInj (Lsyl anl ,inj1)))
					(weq `(mEqTrd (Lsyl anr ,inj1) (sylc h (Lsyl Teqcom (Lsyl anl ,inj2)) (Lsyl Teqcom (Lsyl anr ,inj2)))))
					(to `(Lsyl (!! eex w @ !! eex p @ Lsyl (imp @ Lcom12 @ !! eex y @ Lcom12 @ Lcom12 @ !! eex b @ Lcom12 @ exp @
							mpbid (Lsyl bCEval ,weq) (Lsyl (bi2i mMember) (Lsyl anr anl)))
								(iand (iand anl anrr) (Lsyl (bi1i sxb_fn2At) anrl)))
						(bi1i (!! sxb_apAt w p))))
					(g '(Lsyl anl anl))
					(body `(mEqTrd (Lsyl anr ,g) (sylc ws_prEq
						(mEqTrd (Lsyl anlr ,g) (sylc ws_prEq (mEqTrd (Lsyl an3lr ,g) (Lsyl Teqcom anlr)) (mEqTrd (Lsyl anllr ,g) (Lsyl Teqcom anr))))
						(mEqTrd (Lsyl an4lr ,g) (Lsyl Teqcom (sylc h anlr anr))))))
					(from `(exp @ !! opsUse w anlr @ !! opsUse u an4l @ !! opsUse v an4lr @ !! opsUse q (La1i (! ws_prSetS u v q)) @
						!! opsUse p (La1i (! ws_prSetS q w p)) @
						Lsyl (bi2i (!! sxb_apAt w p)) @ Lsyl (!! iex w) @ Lsyl (!! iex p) @
						iand (mEqTrd anr (sylc ws_prEq (mEqTrd anlr (sylc ws_prEq an3lr anllr)) (La1i mEqId))) @
						iand (Lsyl (bi2i sxb_fn2At) (Lmpd (Lsyl an3l an5l)
							(!! eximd y @ exp @ Lmpd (Lsyl anllr (Lsyl an5l anl)) (!! eximd b @ exp ,body))))
							(Lsyl (bi1i mMember) (mpbird (Lsyl bCEval an4lr) an5lr)))))
				`(exp @ exp @ Lsyl (bi2i (!! df_cleq z)) @ !! iald z @ ibid (La1i ,to) ,from)))))