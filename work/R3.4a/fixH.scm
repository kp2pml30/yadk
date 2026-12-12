# Transpiled once from R3.4a/fixH.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixH)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixW) F) R3.4a/fixW:)
		(prefix (only (R3.4a main) F) R3.4a/main:)
		(prefix (only (R3.1.2 fg xreC) F) R3.1.2/fg/xreC:)
		(prefix (only (R3.2.3 x xsLib) F) R3.2.3/x/xsLib:)
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xset)
		(only (R3.1.2 fe xblocks) fex-inj)
		(only (R3.1.2 fe xcompile) fex-codes fex-noMem fex-or)
		(only (R3.2.3 x xsLib) xs-pf))
	(export F)
	(begin
		(define F (unit "R3.4a/fixH"))
		(import-unit F R3.4a/fixW:F)
		(import-unit F R3.4a/main:F)
		(import-unit F R3.1.2/fg/xreC:F)
		(import-unit F R3.2.3/x/xsLib:F)
		(theorem F r34f_fnS () #"ws_isSet r34f_fn"
			(mm1-proof (ws-xset 'r34f_fn)))
		(theorem F r34f_f0 () #"fe_fn r34f_mod mz = r34f_fn"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) (ws_atCons0 r34f_fnS (! seq_emptySeq seq_univ))))
		(theorem F pub r34f_args () #"fg_stk (ws_params (fe_fn r34f_mod mz)) bytes_empty"
			'(mpbir (fgx_stkA (mEqTr (ws_fstEq r34f_f0) ws_getParams)) fg_stkEmpty))
		(theorem F r34f_fsSeq () #"seq_of (ws_funcs r34f_mod) (ms mz) seq_univ"
			'(mpbir (seq_ofCong ws_getFuncs) (ws_xOneSeq r34f_fnS)))
		(theorem F r34f_one ((i f set)) #"bytes_at (ws_funcs r34f_mod) i f -> f = r34f_fn"
			(mm1-proof
				(let* ((sq '(ws_xOneSeq r34f_fnS)) (at '(mpbid (La1i (ax_mp ws_getFuncs seq_edgeCong)) Lid)))
					(fresh
						(list 'mpbid
							(list 'Lsyl (list 'ax_mp '(! seq_emptySeq seq_univ) 'seq_consHead)
								(list 'sylc 'fgc_lt1 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl (list 'seq_bound sq) at)))) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl (list 'seq_bound sq) at)))))
							at)))))
		(theorem F r34f_cost () #"ws_cost r34f_fn = ms (ms mz)"
			'(mEqTr ws_costFunc @ mEqTr
				(pAddEq
					(mEqTr (pAddEq (mEqTr (pAddEq ws_lenEmpty ws_lenEmpty) (Tadd02 pZeroNat)) mEqId)
						(Tadd02 pZeroNat)) mEqId) (Tadd01 (pSuccNat (pSuccNat pZeroNat)))))
		(theorem F pub r34f_room ((H class) (h #"pNat H")) #"fg_room r34f_mod mz H"
			# xs-pf refines the goal itself
			(mm1-proof
				(xs-pf
					'(iani
						(iani (iani pZeroNat h)
							(mpbir (fes_ltCongL (Tmul02 (pSuccNat h))) (CLT (mz) 18446744073709551616)))
						(!! ax_gen i
							(!! ax_gen f (mpbird (Lsyl fes_ltCongL (Taddeq2d (mEqTrd (Lsyl ws_costEq r34f_one) (La1i r34f_cost)))) (La1i (mpbir (fes_ltCongL (Tadd01 (pSuccNat (pSuccNat pZeroNat)))) (CLT (ms (ms mz)) 18446744073709551616))))))))))
		# Every function body in this module is empty, including the out-of-range default
		(theorem F r34f_atI ((S I J class)) #"I = J -> ws_at S I = ws_at S J"
			'(ws_atEq mEqId))
		(theorem F r34f_low ((i set)) #"word_below (ws_len (ws_funcs r34f_mod)) i -> i = mz"
			'(Lsyl lit_zeroIndex (mpbid (La1i (aneq2i (ordLtCongR (ws_lenOf r34f_fsSeq)))) Lid)))
		(theorem F r34f_body ((i set)) #"fe_set (ws_body (fe_fn r34f_mod i)) = mz"
			(fresh
				'(cases
					(mEqTrd (Lsyl r34t_setBodyEq (mEqTrd r34f_atI (La1i r34f_f0)))
						(La1i (fex_set ws_getBody fex_sMz))) (Lsyl (r34t_rootI r34f_valid) (con3 r34f_low)))))
		(theorem F r34f_rootK ((d set)) #"fe_root r34f_mod d -> fex_isK d"
			(fresh
				`(eori (eori (eori ,(fex-inj 1 10) ,(fex-inj 2 10)) ,(fex-inj 3 10)) @ !! eex i @ Lsyl
					,(fex-inj 2 10) (mEqTrd Lid (La1i r34f_body)))))
		(theorem F r34f_closed ((s set)) #"s = fex_KC -> fe_closed r34f_mod s"
			(fresh
				'(iand (!! iald d @ exp @ mpbird (Lsyl fex_memS anl) (Lsyl r34f_rootK anr))
					(!! iald c @ !! iald d @ exp @ exp @ mpbird (Lsyl fex_memS anll)
						(sylc fex_succK (mpbid (Lsyl fex_memS anll) anlr) anr)))))
		(theorem F r34f_subK ((t set) (bound x set)) #"A. x (fe_closed r34f_mod x -> t es. x) -> fex_isK t"
			(fresh
				'(ax_mp fex_kcSet
					(!! eex s @ exp @ mpbid (Lsyl fex_memS anl)
						(Lmpd (Lsyl r34f_closed anl) (Lsyl fex_inst anr))))))
		(theorem F pub r34f_noMem () #"fe_noMem r34f_mod"
			(fresh
				(list '!! 'ax_gen 'c
					(list 'Lsyl (fex-or (map fex-noMem fex-codes)) '(Lsyl r34f_subK (bi1i fev_subAt))))))))
