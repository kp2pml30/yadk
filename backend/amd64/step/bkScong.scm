(define-library (backend amd64 step bkScong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step bkLcong) F) backend/amd64/step/bkLcong:)
		(prefix (only (backend amd64 step sNode) F) backend/amd64/step/sNode:)
		(prefix (only (backend amd64 block bkScong) F) backend/amd64/block/bkScong:)
		(only (model yair irSem) sem-lemma sem-tab sem-with)
		(prefix (only (backend amd64 block bkScong) bkSc-tab) old:)
		(only (backend amd64 block bkScong) bkSc-lemma bkSc-cong))
	(export F bkSc-tab)
	(begin
		(define F (unit "backend/amd64/step/bkScong"))
		(import-unit F backend/amd64/step/bkLcong:F)
		(import-unit F backend/amd64/step/sNode:F)
		(import-unit F backend/amd64/block/bkScong:F)
		(define bkSc-tab old:bkSc-tab)
		(define bkSc-sem sem-tab)
		(define (bkSc-cong1 tab x v) (receive (sem-with tab) (lambda (cong ccong cong1) (cong1 x v))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_size mm1-undef 'p4cLc_k_size_1 'p4cLc_k_size_2 'p4cLc_k_size_3))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_szG mm1-undef 'p4cLc_k_szG_1 'p4cLc_k_szG_2))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_ns mm1-undef 'p4cLc_k_ns_1 'p4cLc_k_ns_2 'p4cLc_k_ns_3))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_glen mm1-undef 'bkSc_k_bk_glen_1 'bkSc_k_bk_glen_2 'bkSc_k_bk_glen_3))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_gl mm1-undef 'bkSc_k_bk_gl_1 'bkSc_k_bk_gl_2))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_gsz mm1-undef 'p4cLc_k_gsz_1 'p4cLc_k_gsz_2))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_gszG mm1-undef 'p4cLc_k_gszG_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_chain mm1-undef 'bkSc_k_bk_chain_1 'bkSc_k_bk_chain_2))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_n mm1-undef 'bkSc_k_bk_n_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_gs mm1-undef 'p4cLc_k_gs_1 'p4cLc_k_gs_2))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_sopG mm1-undef 'bkSc_k_bk_sopG_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_topG mm1-undef 'bkSc_k_bk_topG_1 'bkSc_k_bk_topG_2))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_en mm1-undef 'bkSc_k_bk_en_1 'bkSc_k_bk_en_2 'bkSc_k_bk_en_3))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_bsz mm1-undef 'p4cLc_k_bsz_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_bs mm1-undef 'p4cLc_k_bs_1))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'p4c_idx mm1-undef 'p4cLc_k_idx_1 'p4cLc_k_idx_2 'p4cLc_k_idx_3 'p4cLc_k_idx_4))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_ca mm1-undef 'p4cLc_k_ca_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_xa mm1-undef 'p4cLc_k_xa_1 'p4cLc_k_xa_2))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_addr 'bkSc_k_bk_addr_0))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_eLd 'bkSc_k_bk_eLd_0 'bkSc_k_bk_eLd_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_eSt 'bkSc_k_bk_eSt_0 'bkSc_k_bk_eSt_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_eMovI 'bkSc_k_bk_eMovI_0 'bkSc_k_bk_eMovI_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_eShr 'bkSc_k_bk_eShr_0))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_cv mm1-undef 'p4cLc_k_cv_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_tix mm1-undef 'bkSc_k_bk_tix_1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_ta mm1-undef mm1-undef 'p4cLc_k_ta_2))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'p4c_mcode mm1-undef mm1-undef 'p4cLc_k_mcode_2 mm1-undef mm1-undef
				'p4cLc_k_mcode_5 mm1-undef))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'p4c_jcode mm1-undef 'p4cLc_k_jcode_1 mm1-undef 'p4cLc_k_jcode_3 mm1-undef))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'p4c_ins mm1-undef mm1-undef 'p4cLc_k_ins_2 'p4cLc_k_ins_3 'p4cLc_k_ins_4
				'p4cLc_k_ins_5 mm1-undef))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'a64_rd mm1-undef 'bkSc_k_a64_rd_1 mm1-undef))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_ty mm1-undef 'p4cLc_k_ty_1 mm1-undef mm1-undef mm1-undef mm1-undef))
		(theorem F p4cSc_k_resTy_1 ((X Xc Yc class)) #"Xc = Yc -> (p4c_resTy X Xc <-> p4c_resTy X Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkSc-cong bkSc-tab 'p4c_resTy 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'p4c_resTy mm1-undef 'p4cSc_k_resTy_1))
		(theorem F p4cSc_k_ty_5 ((L J M T N Xc Yc class))
			#"Xc = Yc -> (p4c_ty L J M T N Xc <-> p4c_ty L J M T N Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'p4c_ty 5))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'p4c_ty mm1-undef 'p4cLc_k_ty_1 mm1-undef mm1-undef mm1-undef 'p4cSc_k_ty_5))
		(theorem F p4cSc_k_arg_5 ((L J M T X Xc Yc class))
			#"Xc = Yc -> (p4c_arg L J M T X Xc <-> p4c_arg L J M T X Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkSc-cong bkSc-tab 'p4c_arg 5))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'p4c_arg mm1-undef 'p4cLc_k_arg_1 mm1-undef mm1-undef mm1-undef 'p4cSc_k_arg_5))
		(theorem F p4cSc_k_frame_2 ((L D M T Xc Yc class) (g m set))
			#"Xc = Yc -> (p4c_frame L D Xc M T g m <-> p4c_frame L D Yc M T g m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkSc-cong bkSc-tab 'p4c_frame 2))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'p4c_frame mm1-undef mm1-undef 'p4cSc_k_frame_2 mm1-undef mm1-undef mm1-undef
				mm1-undef))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_srcAt mm1-undef mm1-undef 'bkSc_k_bk_srcAt_2 'bkSc_k_bk_srcAt_3 mm1-undef
				mm1-undef mm1-undef))
		(theorem F p4cSc_k_here_3 ((L D M T Xc Yc class) (c0 g w s m set))
			#"Xc = Yc -> (p4c_here L D c0 Xc M T g w s m <-> p4c_here L D c0 Yc M T g w s m)"
			(mm1-proof (bkSc-cong bkSc-tab 'p4c_here 3)))
		(define bkSc-sem (sem-lemma bkSc-sem 'bk_nth 'bkSc_nthCg))
		(define bkSc-sem (sem-lemma bkSc-sem 'ir_out mm1-undef mm1-undef 'bkS_soutCong mm1-undef))
		(define bkSc-sem (sem-lemma bkSc-sem 'state_table 'bkSc_tabCs))
		(define bkSc-sem (sem-lemma bkSc-sem 'table_cell 'bkSc_cellCs))
		(theorem F p4cSc_frameCg ((L D J M T class) (g m g2 set))
			#"g =s g2 -> (p4c_frame L D J M T g m <-> p4c_frame L D J M T g2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong1 bkSc-sem 'p4c_frame 'g))))
		(theorem F p4cSc_worldCw ((L D class) (w m w2 set))
			#"w =s w2 -> (p4c_world L D w m <-> p4c_world L D w2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17) (bkSc-cong1 bkSc-sem 'p4c_world 'w))))
		(define bkSc-sem
			(sem-lemma bkSc-sem 'bk_srcAt mm1-undef mm1-undef mm1-undef mm1-undef 'bkSc_srcCg 'bkSc_srcCw 'bkSc_srcCs))
		(define bkSc-sem
			(sem-lemma bkSc-sem 'p4c_frame mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef 'p4cSc_frameCg mm1-undef))
		(define bkSc-sem (sem-lemma bkSc-sem 'p4c_world mm1-undef mm1-undef 'p4cSc_worldCw mm1-undef))
		(define bkSc-sem (sem-lemma bkSc-sem 'a64_rd 'bkSc_rdCm mm1-undef mm1-undef))
		(theorem F p4cSc_k_dcell_2 ((L D V Xc Yc class))
			#"Xc = Yc -> (p4c_dcell L D Xc V <-> p4c_dcell L D Yc V)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
					(bkSc-cong bkSc-tab 'p4c_dcell 2))))
		(theorem F p4cSc_k_dcell_3 ((L D C Xc Yc class))
			#"Xc = Yc -> (p4c_dcell L D C Xc <-> p4c_dcell L D C Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'p4c_dcell 3))))
		(theorem F p4cSc_frameCm ((L D J M T class) (g m m2 set))
			#"m =s m2 -> (p4c_frame L D J M T g m <-> p4c_frame L D J M T g m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong1 bkSc-sem 'p4c_frame 'm))))
		(theorem F p4cSc_hereCg ((L D J M T class) (c0 g w s m g2 set))
			#"g =s g2 -> (p4c_here L D c0 J M T g w s m <-> p4c_here L D c0 J M T g2 w s m)"
			(mm1-proof (bkSc-cong1 bkSc-sem 'p4c_here 'g)))
		(theorem F p4cSc_hereCw ((L D J M T class) (c0 g w s m w2 set))
			#"w =s w2 -> (p4c_here L D c0 J M T g w s m <-> p4c_here L D c0 J M T g w2 s m)"
			(mm1-proof (bkSc-cong1 bkSc-sem 'p4c_here 'w)))
		(theorem F p4cSc_hereCs ((L D J M T class) (c0 g w s m s2 set))
			#"s =s s2 -> (p4c_here L D c0 J M T g w s m <-> p4c_here L D c0 J M T g w s2 m)"
			(mm1-proof (bkSc-cong1 bkSc-sem 'p4c_here 's)))))
