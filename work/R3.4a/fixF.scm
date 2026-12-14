# Transpiled once from R3.4a/fixF.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixF)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixH) F) R3.4a/fixH:))
	(export F)
	(begin
		(define F (unit "R3.4a/fixF"))
		(import-unit F R3.4a/fixH:F)
		(def F r34f_reach ((M U class) (dummy n s z set)) wff
			#"E. z E. n E. s ((z = r34_z0 /\ foldVal z (r34_R M) n s) /\ s = U)")
		(theorem F r34f_init ((M class)) #"r34f_reach M r34_z0"
			(fresh
				'(ax_mp tru @ !! opsUse z (La1i r34h_z0S) @ !! opsUse e (La1i emptySet) @ Lsyl (!! iex z) @
					Lsyl (!! iex e) @ !! put v @ exp @ iand
					(iand (Lsyl anlr anr) (mpbird (Lsyl foldZeroEq (Lsyl anr anr)) anl))
					(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr anr)))))
		(theorem F r34f_advance
			((M U V class) (q #"r34f_reach M U") (v #"ir_isSet V") (e #"r34_next M U = V"))
			#"r34f_reach M V"
			(fresh
				'(ax_mp q @ !! eex z @ !! eex n @ !! eex s @ !! opsUseSucc m @ !! opsUse t (La1i v) @ Lsyl
					(!! iex z) @ Lsyl (!! iex m) @ Lsyl (!! iex t) @ iand
					(iand (Lsyl anll anll)
						(Lmpd
							(Lsyl (bi2i r34_RAt)
								(mEqTrd anr (opsSym (mEqTrd (Lsyl r34t_nextEq (Lsyl anr anll)) (La1i e)))))
							(Lmpd anlr (Lsyl xi_foldSuccR (Lsyl anlr anll))))) anr)))
		(theorem F r34f_stop ((M U class) (q #"r34f_reach M U") (d #"r34_done M U")) #"r34_fin M = U"
			(fresh
				'(ax_mp q @ !! eex z @ !! eex n @ !! eex s @ mEqTrd
					(Lmpd (mpbird (Lsyl r34t_doneCong anr) (La1i d)) (sylc r34t_fin anll anlr)) anr)))))
