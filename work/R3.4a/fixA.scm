# Transpiled once from R3.4a/fixA.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixH) F) R3.4a/fixH:)
		(prefix (only (R3.4a fixS) F) R3.4a/fixS:)
		(prefix (only (R3.4a r34) F) R3.4a/r34:)
		(only (R3.2.3 x xsLib) xs-pf))
	(export F)
	(begin
		(define F (unit "R3.4a/fixA"))
		(import-unit F R3.4a/fixH:F)
		(import-unit F R3.4a/fixS:F)
		(import-unit F R3.4a/r34:F)
		(def F r34f_blocks () class #"r34_blocks r34f_mod")
		(def F r34f_data () class #"r34_data r34f_mod bytes_empty mz mz")
		(def F r34f_image () class #"bk_image r34f_blocks r34f_data")
		(def F r34f_fits () wff #"paLT (bk_ca r34f_blocks (bk_ncells r34f_data)) u80000000")
		(theorem F pub r34f_depthRoom () #"fg_room r34f_mod mz (r34_depth r34f_mod)"
			'(r34f_room (ax_mp (ax_mp r34f_valid r34_deep) anl)))
		(theorem F pub r34f_exponent () #"paLT mz u20"
			(mm1-proof (xs-pf '(CLT (mz) 32))))
		(theorem F pub r34f_acceptIf ()
			#"r34f_fits -> bk_compile r34f_blocks r34f_data = bk_okv r34f_image /\ (a64_elf r34f_image /\ a64_start r34f_image x_entry)"
			'(ax_mp r34f_exponent @ ax_mp r34f_args @ ax_mp r34f_depthRoom @ ax_mp r34f_valid r34_acceptR))
		(theorem F pub r34f_stateIf () #"r34f_fits -> x_state r34f_image x_entry mz"
			'(Lsyl r34f_entryState (Lsyl anrr r34f_acceptIf)))))
