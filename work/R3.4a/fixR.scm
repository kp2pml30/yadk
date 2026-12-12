# Transpiled once from R3.4a/fixR.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixR)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixRTrace) F) R3.4a/fixRTrace:)
		(only (R0.2b library logic) foldl foldl%m)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 x xsLib) xs-cnat xs-range)
		(only (R3.4a fixRTrace) fr-bank fr-p))
	(export F fr-bankS fr-silent)
	(begin
		(define F (unit "R3.4a/fixR"))
		(import-unit F R3.4a/fixRTrace:F)
		(define (fr-bankS e)
			(mm1-lazy
				(if (mm1-equal? (car e) 'mz) (tac-return 'fev_mzS)
					(tac-bind (sem-unfold (car e) '())
						(lambda (b)
							(tac-bind (fr-bankS (nth 1 b))
								(lambda (%v8) (tac-bind (tac-bind (xs-cnat (nth 2 b)) (lambda (%v6) (tac-return (list 'xi_natSet %v6)))) (lambda (%v9) (tac-bind (tac-bind (xs-cnat (nth 3 b)) (lambda (%v7) (tac-return (list 'xi_natSet %v7)))) (lambda (%v10) (tac-return (list 'a64f_bankSet %v8 %v9 %v10)))))))))))))
		(define (fr-silent)
			(mm1-lazy
				(foldl%m (xs-range 0 9) '(a64f_startG r34fr_imS)
					(mm1-efn
						(lambda (acc k)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (xs-cnat (fr-p (+ k 1))) (lambda (%v15) (tac-return (list 'xi_natSet %v15)))) (lambda (%v16) (tac-bind (fr-bankS (fr-bank (+ k 1))) (lambda (%v17) (tac-return (list 'a64f_advance %v16 %v17 (if (< k 2) 'r34fr_imS 'r34fr_memS) (string->symbol (string-append "r34fr_e" (mm1-string k))))))))) (lambda (%v18) (tac-return (list 'Lsyl %v18 acc))))))))))
		(theorem F r34fr_reached ((p r set) (bound tr set))
			#"(p = x_entry /\ r = mz) -> a64f_seen r34f_image p r tr (r34fr_pc (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) r34fr_r3 r34fr_mem"
			(mm1-proof (tac-bind (fr-silent) (lambda (%v19) (fresh %v19)))))
		(theorem F pub r34fr_runAt
			((p r bit set) (bound tr set) (hp #"p = x_entry") (hr #"r = mz") (z #"zEmpty tr") (b #"bit = u1"))
			#"a64_run r34f_image p r tr bit"
			'(a64f_finish (ax_mp (iani hp hr) r34fr_reached) z b r34fr_sys))
		(theorem F r34fr_runI ((p r set) (bound tr bit set) (hp #"p = x_entry") (hr #"r = mz"))
			#"zEmpty tr -> bit = u1 -> a64_run r34f_image p r tr bit"
			(fresh '(exp @ ax_mp (ax_mp (iani hp hr) r34fr_reached) (a64f_endG r34fr_sys))))
		(theorem F pub r34fr_run ((p r set) (bound tr bit set) (hp #"p = x_entry") (hr #"r = mz"))
			#"E. tr E. bit (zEmpty tr /\ bit = u1 /\ a64_run r34f_image p r tr bit)"
			(fresh
				'(ax_mp (!! emptySet tr) @ !! eximi tr @ mpi (xi_natSet tu1) @ !! eximd bit @ exp @ iand Lid
					(Lmpd anr (Lsyl (r34fr_runI hp hr) anl)))))
		(def F r34fr_trap ((bit set) (dummy c c0 o w set)) wff
			#"E. c0 E. w ((bk_init r34f_blocks r34f_data c0 w /\ fe_entry r34f_mod bytes_empty c0 w) /\ (ySafeAt (ir_machine word_V (fe_prog r34f_mod)) (ir_dom (fe_prog r34f_mod)) c0 /\ E. c E. o ((yReach (ir_machine word_V (fe_prog r34f_mod)) c0 c /\ yRun (ir_machine word_V (fe_prog r34f_mod)) c o /\ yExit word_V o bit) /\ (bit = u1 /\ fe_wTrap r34f_mod mz bytes_empty))))")
		(theorem F pub r34fr_headAt
			((p r bit set) (bound tr set) (hp #"p = x_entry") (hr #"r = mz") (z #"zEmpty tr") (b #"bit = u1"))
			#"zEmpty tr /\ r34fr_trap bit"
			(fresh '(ax_mp (r34fr_runAt hp hr z b) (r34f_headline hp hr b))))
		(theorem F r34fr_atG ((p r set) (bound tr bit set))
			#"(p = x_entry /\ r = mz) -> (zEmpty tr /\ bit = u1) -> ((zEmpty tr /\ bit = u1 /\ a64_run r34f_image p r tr bit) /\ r34fr_trap bit)"
			(mm1-proof
				(let*
					((run '(Lmpd anr (Lsyl (a64f_endG r34fr_sys) (Lsyl r34fr_reached anl))))
						(state '(mpbird (sylc bkR_stateCong anll anlr) (La1i r34f_state)))
						(start '(iand (La1i (ax_mp r34f_accept anrl)) anll)))
					(let
						((rev
								(list 'Lmpd run (list 'Lmpd state (list 'Lsyl '(ax_mp r34f_layout (ax_mp r34f_exponent (ax_mp r34f_args (ax_mp r34f_depthRoom (ax_mp r34f_noMem (ax_mp r34f_valid r34_refines)))))) start)))))
						(fresh
							(list 'exp
								(list 'iand (list 'iand 'anr run) (list 'Lmpd (list 'Lsyl 'anr rev) '(!! eximd c0 (!! eximd w (anim2d (anim2d (!! eximd c (!! eximd o (anim2d (exp (iand (Lsyl anrr anl) (La1i r34f_trap))))))))))))))))))
		(theorem F pub r34fr_trapsAt ((p r set) (bound tr bit set) (hp #"p = x_entry") (hr #"r = mz"))
			#"E. tr E. bit ((zEmpty tr /\ bit = u1 /\ a64_run r34f_image p r tr bit) /\ r34fr_trap bit)"
			(fresh
				'(ax_mp (!! emptySet tr) @ !! eximi tr @ mpi (xi_natSet tu1) @ !! eximd bit @ exp @ ax_mp
					(iani hp hr) r34fr_atG)))
		(theorem F pub r34fr_closed ((bound p r tr bit set))
			#"E. p E. r E. tr E. bit ((p = x_entry /\ r = mz) /\ ((zEmpty tr /\ bit = u1 /\ a64_run r34f_image p r tr bit) /\ r34fr_trap bit))"
			(fresh
				'(ax_mp (xi_natSet bkI_entryNat) @ !! eximi p @ mpi fev_mzS @ !! eximd r @ exp @ mpi
					(!! emptySet tr) @ !! eximd tr @ exp @ mpi (xi_natSet tu1) @ !! eximd bit @ exp @ iand
					anll (sylc r34fr_atG anll (iand anlr anr)))))))
