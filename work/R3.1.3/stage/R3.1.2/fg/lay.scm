# Transpiled once from R3.1.3/stage/R3.1.2/fg/lay.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg lay)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fg layB) F) R3.1.3/stage/R3.1.2/fg/layB:)
		(prefix (only (R3.1.3 stage R3.1.2 fg layS) F) R3.1.3/stage/R3.1.2/fg/layS:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/lay"))
		(import-unit F R3.1.3/stage/R3.1.2/fg/layB:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/layS:F)
		# Corrected frozen statements (natural bases, typed results)
		(theorem F pub fg_segAgr ((w e set) (A K Bs class))
			#"fg_seg w A K Bs -> pNat Bs -> fg_agr w e Bs (pAdd Bs (ws_len K)) mz mz -> fg_seg e A K Bs"
			'fgl_nSegAgr)
		(theorem F pub fg_locsAgr ((w e set) (L V Fp class))
			#"fg_locs w L V Fp -> pNat Fp -> fg_agr w e Fp (pAdd Fp (ws_len V)) mz mz -> fg_locs e L V Fp"
			'fgl_nLocsAgr)
		(theorem F pub fg_lctxNum ((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt class))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> pNat Cpb -> pNat B0 -> ws_tys (ws_results Fn) -> pNat Cp /\ pNat Bt /\ ws_le Cpb Cp /\ ws_le B0 Bt /\ fg_isSeq G /\ ws_tys Z /\ pAdd Cp (ms mz) = pAdd Cpb (ws_len G) /\ (~ Ls = mz -> ws_le Cp Cm)"
			'fgl_lctxNumT)
		(theorem F pub fg_lctxAgr ((M D Fn Tb Cm class) (w e set) (Cpb B0 Ls G Z Cp Bt class))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> fg_agr w e B0 Bt Cpb Cp -> pNat Cpb -> pNat B0 -> fg_lctx M D Fn Tb Cm e Cpb B0 Ls G Z Cp Bt"
			'fgl_lctxIn)))
