# Transpiled once from R3.4a/fixE.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixE)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixA) F) R3.4a/fixA:))
	(export F)
	(begin
		(define F (unit "R3.4a/fixE"))
		(import-unit F R3.4a/fixA:F)
		(theorem F pub r34f_trap () #"fe_wTrap r34f_mod mz bytes_empty"
			'(fgo_trapBoot r34f_boot))
		(theorem F pub r34f_refinesIf
			((p r tr bit set) (bound c0 w c o set) (layout #"r34f_fits") (hp #"p = x_entry") (hr #"r = mz")
				(hb #"bit = u1"))
			#"a64_run r34f_image p r tr bit -> zEmpty tr /\ E. c0 E. w ((bk_init r34f_blocks r34f_data c0 w /\ fe_entry r34f_mod bytes_empty c0 w) /\ (ySafeAt (ir_machine word_V (fe_prog r34f_mod)) (ir_dom (fe_prog r34f_mod)) c0 /\ E. c E. o ((yReach (ir_machine word_V (fe_prog r34f_mod)) c0 c /\ yRun (ir_machine word_V (fe_prog r34f_mod)) c o /\ yExit word_V o bit) /\ (bit = u1 /\ fe_wTrap r34f_mod mz bytes_empty))))"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"a64_start r34f_image p")
								(lambda (%v1) (mm1-have 'start %v1 '(iani (ax_mp (r34f_acceptIf layout) anrl) hp))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"x_state r34f_image p r") (lambda (%v2) (mm1-have 'state %v2 '(mpbir (bkR_stateCong hp hr) (r34f_stateIf layout))))) mm1-refine-value)
								(lambda (%_) (tac-bind (refine '(Lsyl (anim2 (!! eximi c0 (!! eximi w (anim2 (anim2 (!! eximi c (!! eximi o (anim2 (La1i (iani hb r34f_trap)))))))))) (ax_mp state (ax_mp start (ax_mp layout (ax_mp r34f_exponent (ax_mp r34f_args (ax_mp r34f_depthRoom (ax_mp r34f_noMem (ax_mp r34f_valid (!! r34_refines _ _ _ _ aux1))))))))))) mm1-refine-value))))))))))
