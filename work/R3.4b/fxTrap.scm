# Transpiled once from R3.4b/fxTrap.mm1 at d09142bf0df9; this is the source
(define-library (R3.4b fxTrap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b r34bTerm) F) R3.4b/r34bTerm:)
		(prefix (only (R3.4a fixL) F) R3.4a/fixL:)
		(only (R3.2.3 x xsLib) xs-pf))
	(export F)
	(begin
		(define F (unit "R3.4b/fxTrap"))
		(import-unit F R3.4b/r34bTerm:F)
		(import-unit F R3.4a/fixL:F)
		# R3.4a's fixture invocation (active data out of bounds, budget 0, exponent 0) is an input of the revised image
		(theorem F pub r34x_trapInput () #"r34b_input r34f_mod bytes_empty mz mz"
			'(iani (iani (iani (iani (iani r34f_valid r34f_noMem) r34f_depthRoom) r34f_args) r34f_exponent)
				r34f_layout))
		(theorem F r34x_pw0 () #"a64_pow2 mz = u1"
			'(xs_pwV tu1 xs_pwZ))
		(theorem F r34x_lt01 () #"paLT mz (a64_pow2 mz)"
			(mm1-proof (xs-pf '(mpbir (ordLtCongR r34x_pw0) (CLT (mz) 1)))))
		(theorem F pub r34x_trapCap () #"r34b_cap r34f_mod mz mz"
			'(iani r34x_lt01
				(mpbir (word_ltCongL (Tmul02 (pSuccNat (ax_mp (ax_mp r34f_valid r34_deep) anl)))) r34x_lt01)))
		(theorem F r34x_trapG ((p r bit set))
			#"p = x_entry /\ r = mz /\ bit = u1 -> bkB_nativeExit (r34b_y r34f_mod bytes_empty mz mz) p r bit"
			(with-dummies (aux1)
				'(mpbid
					(sylc (ax_mp r34x_trapCap (ax_mp r34x_trapInput r34b_terminates))
						(iand (La1i (ax_mp r34f_accept anrl)) anll)
						(mpbird (sylc bkR_stateCong anll anlr) (La1i r34f_state)))
					(Lsyl orr (iand anr (La1i r34f_trap))))))
		# Fixture 2 (entry bounds trap): from the loaded start the revised image exits with status 1 and no event
		(theorem F pub r34x_trap ((bound p r bit set))
			#"E. p E. r E. bit ((p = x_entry /\ r = mz /\ bit = u1) /\ bkB_nativeExit (r34b_y r34f_mod bytes_empty mz mz) p r bit)"
			'(ax_mp (xi_natSet bkI_entryNat) @ !! eximi p @ mpi fev_mzS @ !! eximd r @ exp @ mpi
				(xi_natSet tu1) @ !! eximd bit @ exp @ iand Lid r34x_trapG))))
