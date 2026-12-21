(define-library (backend amd64 step bkLcong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step sNode) F) backend/amd64/step/sNode:)
		(prefix (only (backend amd64 block bkLcong) F) backend/amd64/block/bkLcong:)
		(prefix (only (backend amd64 block bkLcong) bkLc-tab) old:)
		(only (backend amd64 block bkLcong) bkLc-lemma bkLc-cong))
	(export F bkLc-tab)
	(begin
		(define F (unit "backend/amd64/step/bkLcong"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/sNode:F)
		(import-unit F backend/amd64/block/bkLcong:F)
		(define bkLc-tab old:bkLc-tab)
		(def F local p4c_gsz ((L J M class)) class #"p4c_ns L J M (bk_gl L J M)")
		(def F local p4c_bsz ((L J class)) class #"p4c_gs L J (ms (bk_n L J))")
		(theorem F p4cLc_k_size_1 ((L M T Xc Yc class)) #"Xc = Yc -> p4c_size L Xc M T = p4c_size L Yc M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_size 1))))
		(theorem F p4cLc_k_size_2 ((L J T Xc Yc class)) #"Xc = Yc -> p4c_size L J Xc T = p4c_size L J Yc T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_size 2))))
		(theorem F p4cLc_k_size_3 ((L J M Xc Yc class)) #"Xc = Yc -> p4c_size L J M Xc = p4c_size L J M Yc"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_size 3))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_size mm1-undef 'p4cLc_k_size_1 'p4cLc_k_size_2 'p4cLc_k_size_3))
		(theorem F p4cLc_k_szG_1 ((L M Xc Yc class)) #"Xc = Yc -> p4c_szG L Xc M = p4c_szG L Yc M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkLc-cong bkLc-tab 'p4c_szG 1))))
		(theorem F p4cLc_k_szG_2 ((L J Xc Yc class)) #"Xc = Yc -> p4c_szG L J Xc = p4c_szG L J Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkLc-cong bkLc-tab 'p4c_szG 2))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_szG mm1-undef 'p4cLc_k_szG_1 'p4cLc_k_szG_2))
		(theorem F p4cLc_k_ns_1 ((L M T Xc Yc class)) #"Xc = Yc -> p4c_ns L Xc M T = p4c_ns L Yc M T"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_ns 1)))
		(theorem F p4cLc_k_ns_2 ((L J T Xc Yc class)) #"Xc = Yc -> p4c_ns L J Xc T = p4c_ns L J Yc T"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_ns 2)))
		(theorem F p4cLc_k_ns_3 ((L J M Xc Yc class)) #"Xc = Yc -> p4c_ns L J M Xc = p4c_ns L J M Yc"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_ns 3)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_ns mm1-undef 'p4cLc_k_ns_1 'p4cLc_k_ns_2 'p4cLc_k_ns_3))
		(theorem F p4cLc_k_gsz_1 ((L M Xc Yc class)) #"Xc = Yc -> p4c_gsz L Xc M = p4c_gsz L Yc M"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_gsz 1)))
		(theorem F p4cLc_k_gsz_2 ((L J Xc Yc class)) #"Xc = Yc -> p4c_gsz L J Xc = p4c_gsz L J Yc"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_gsz 2)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_gsz mm1-undef 'p4cLc_k_gsz_1 'p4cLc_k_gsz_2))
		(theorem F p4cLc_k_gszG_1 ((L Xc Yc class)) #"Xc = Yc -> p4c_gszG L Xc = p4c_gszG L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkLc-cong bkLc-tab 'p4c_gszG 1))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_gszG mm1-undef 'p4cLc_k_gszG_1))
		(theorem F p4cLc_k_gs_1 ((L M Xc Yc class)) #"Xc = Yc -> p4c_gs L Xc M = p4c_gs L Yc M"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_gs 1)))
		(theorem F p4cLc_k_gs_2 ((L J Xc Yc class)) #"Xc = Yc -> p4c_gs L J Xc = p4c_gs L J Yc"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_gs 2)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_gs mm1-undef 'p4cLc_k_gs_1 'p4cLc_k_gs_2))
		(theorem F p4cLc_k_bsz_1 ((L Xc Yc class)) #"Xc = Yc -> p4c_bsz L Xc = p4c_bsz L Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_bsz 1))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_bsz mm1-undef 'p4cLc_k_bsz_1))
		(theorem F p4cLc_k_bs_1 ((L Xc Yc class)) #"Xc = Yc -> p4c_bs L Xc = p4c_bs L Yc" '(Taddeq2d xi_sCong))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_bs mm1-undef 'p4cLc_k_bs_1))
		(theorem F p4cLc_k_idx_1 ((L M T Q Xc Yc class)) #"Xc = Yc -> p4c_idx L Xc M T Q = p4c_idx L Yc M T Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkLc-cong bkLc-tab 'p4c_idx 1))))
		(theorem F p4cLc_k_idx_2 ((L J T Q Xc Yc class)) #"Xc = Yc -> p4c_idx L J Xc T Q = p4c_idx L J Yc T Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkLc-cong bkLc-tab 'p4c_idx 2))))
		(theorem F p4cLc_k_idx_3 ((L J M Q Xc Yc class)) #"Xc = Yc -> p4c_idx L J M Xc Q = p4c_idx L J M Yc Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkLc-cong bkLc-tab 'p4c_idx 3))))
		(theorem F p4cLc_k_idx_4 ((L J M T Xc Yc class)) #"Xc = Yc -> p4c_idx L J M T Xc = p4c_idx L J M T Yc"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkLc-cong bkLc-tab 'p4c_idx 4))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_idx mm1-undef 'p4cLc_k_idx_1 'p4cLc_k_idx_2 'p4cLc_k_idx_3 'p4cLc_k_idx_4))
		(theorem F p4cLc_k_ca_1 ((L Xc Yc class)) #"Xc = Yc -> p4c_ca L Xc = p4c_ca L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4c_ca 1))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_ca mm1-undef 'p4cLc_k_ca_1))
		(theorem F p4cLc_k_xa_1 ((L X Xc Yc class)) #"Xc = Yc -> p4c_xa L Xc X = p4c_xa L Yc X"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'p4c_xa 1))))
		(theorem F p4cLc_k_xa_2 ((L N Xc Yc class)) #"Xc = Yc -> p4c_xa L N Xc = p4c_xa L N Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'p4c_xa 2))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_xa mm1-undef 'p4cLc_k_xa_1 'p4cLc_k_xa_2))
		(theorem F p4cLc_k_cv_1 ((L Xc Yc class)) #"Xc = Yc -> p4c_cv L Xc = p4c_cv L Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_cv 1))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_cv mm1-undef 'p4cLc_k_cv_1))
		(theorem F p4cLc_k_ta_2 ((L D Xc Yc class)) #"Xc = Yc -> p4c_ta L D Xc = p4c_ta L D Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4c_ta 2))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_ta mm1-undef mm1-undef 'p4cLc_k_ta_2))
		(theorem F p4cLc_k_mcode_2 ((L D X Y Q E Xc Yc class))
			#"Xc = Yc -> (p4c_mcode L D Xc X Y Q E <-> p4c_mcode L D Yc X Y Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_mcode 2)))
		(theorem F p4cLc_k_mcode_5 ((L D N X Y E Xc Yc class))
			#"Xc = Yc -> (p4c_mcode L D N X Y Xc E <-> p4c_mcode L D N X Y Yc E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_mcode 5)))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_mcode mm1-undef mm1-undef 'p4cLc_k_mcode_2 mm1-undef mm1-undef
				'p4cLc_k_mcode_5 mm1-undef))
		(theorem F p4cLc_k_jcode_1 ((L A Q E Xc Yc class))
			#"Xc = Yc -> (p4c_jcode L Xc A Q E <-> p4c_jcode L Yc A Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_jcode 1))))
		(theorem F p4cLc_k_jcode_3 ((L N A E Xc Yc class))
			#"Xc = Yc -> (p4c_jcode L N A Xc E <-> p4c_jcode L N A Yc E)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_jcode 3))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_jcode mm1-undef 'p4cLc_k_jcode_1 mm1-undef 'p4cLc_k_jcode_3 mm1-undef))
		(theorem F p4cLc_k_extraTy_0 ((Y Xc Yc class))
			#"Xc = Yc -> (p4c_extraTy Xc Y <-> p4c_extraTy Yc Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'p4c_extraTy 0))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_extraTy 'p4cLc_k_extraTy_0 mm1-undef))
		(theorem F p4cLc_k_defAt_1 ((L M T X O Xc Yc class))
			#"Xc = Yc -> (p4c_defAt L Xc M T X O <-> p4c_defAt L Yc M T X O)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19) (bkLc-cong bkLc-tab 'p4c_defAt 1))))
		(theorem F p4cLc_k_defAt_2 ((L J T X O Xc Yc class))
			#"Xc = Yc -> (p4c_defAt L J Xc T X O <-> p4c_defAt L J Yc T X O)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (bkLc-cong bkLc-tab 'p4c_defAt 2))))
		(theorem F p4cLc_k_defAt_3 ((L J M X O Xc Yc class))
			#"Xc = Yc -> (p4c_defAt L J M Xc X O <-> p4c_defAt L J M Yc X O)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'p4c_defAt 3))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_defAt mm1-undef 'p4cLc_k_defAt_1 'p4cLc_k_defAt_2 'p4cLc_k_defAt_3 mm1-undef mm1-undef))
		(theorem F p4cLc_k_direct_2 ((L D M T X Xc Yc class) (R set))
			#"Xc = Yc -> (p4c_direct L D Xc M T X R <-> p4c_direct L D Yc M T X R)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'p4c_direct 2))))
		(theorem F p4cLc_k_direct_3 ((L D J T X Xc Yc class) (R set))
			#"Xc = Yc -> (p4c_direct L D J Xc T X R <-> p4c_direct L D J Yc T X R)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'p4c_direct 3))))
		(theorem F p4cLc_k_direct_4 ((L D J M X Xc Yc class) (R set))
			#"Xc = Yc -> (p4c_direct L D J M Xc X R <-> p4c_direct L D J M Yc X R)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'p4c_direct 4))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_direct mm1-undef mm1-undef 'p4cLc_k_direct_2 'p4cLc_k_direct_3 'p4cLc_k_direct_4 mm1-undef mm1-undef))
		(theorem F p4cLc_k_ins0_2 ((L D M T Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins0 L D Xc M T Q E <-> p4c_ins0 L D Yc M T Q E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_ins0 2))))
		(theorem F p4cLc_k_ins0_3 ((L D J T Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins0 L D J Xc T Q E <-> p4c_ins0 L D J Yc T Q E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (bkLc-cong bkLc-tab 'p4c_ins0 3))))
		(theorem F p4cLc_k_ins0_4 ((L D J M Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins0 L D J M Xc Q E <-> p4c_ins0 L D J M Yc Q E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_ins0 4))))
		(theorem F p4cLc_k_ins0_5 ((L D J M T E Xc Yc class))
			#"Xc = Yc -> (p4c_ins0 L D J M T Xc E <-> p4c_ins0 L D J M T Yc E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_ins0 5))))
		(theorem F p4cLc_k_ins0_6 ((L D J M T Q Xc Yc class))
			#"Xc = Yc -> (p4c_ins0 L D J M T Q Xc <-> p4c_ins0 L D J M T Q Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (bkLc-cong bkLc-tab 'p4c_ins0 6))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_ins0 mm1-undef mm1-undef 'p4cLc_k_ins0_2 'p4cLc_k_ins0_3 'p4cLc_k_ins0_4 'p4cLc_k_ins0_5 'p4cLc_k_ins0_6))
		(theorem F p4cLc_k_ins1_2 ((L D M T Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins1 L D Xc M T Q E <-> p4c_ins1 L D Yc M T Q E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4c_ins1 2))))
		(theorem F p4cLc_k_ins1_3 ((L D J T Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins1 L D J Xc T Q E <-> p4c_ins1 L D J Yc T Q E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4c_ins1 3))))
		(theorem F p4cLc_k_ins1_4 ((L D J M Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins1 L D J M Xc Q E <-> p4c_ins1 L D J M Yc Q E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4c_ins1 4))))
		(theorem F p4cLc_k_ins1_5 ((L D J M T E Xc Yc class))
			#"Xc = Yc -> (p4c_ins1 L D J M T Xc E <-> p4c_ins1 L D J M T Yc E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4c_ins1 5))))
		(theorem F p4cLc_k_ins1_6 ((L D J M T Q Xc Yc class))
			#"Xc = Yc -> (p4c_ins1 L D J M T Q Xc <-> p4c_ins1 L D J M T Q Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4c_ins1 6))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_ins1 mm1-undef mm1-undef 'p4cLc_k_ins1_2 'p4cLc_k_ins1_3 'p4cLc_k_ins1_4 'p4cLc_k_ins1_5 'p4cLc_k_ins1_6))
		(theorem F p4cLc_k_ins_2 ((L D M T Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins L D Xc M T Q E <-> p4c_ins L D Yc M T Q E)"
			(mm1-proof (mm1-with-dummies () (bkLc-cong bkLc-tab 'p4c_ins 2))))
		(theorem F p4cLc_k_ins_3 ((L D J T Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins L D J Xc T Q E <-> p4c_ins L D J Yc T Q E)"
			(mm1-proof (mm1-with-dummies () (bkLc-cong bkLc-tab 'p4c_ins 3))))
		(theorem F p4cLc_k_ins_4 ((L D J M Q E Xc Yc class))
			#"Xc = Yc -> (p4c_ins L D J M Xc Q E <-> p4c_ins L D J M Yc Q E)"
			(mm1-proof (mm1-with-dummies () (bkLc-cong bkLc-tab 'p4c_ins 4))))
		(theorem F p4cLc_k_ins_5 ((L D J M T E Xc Yc class))
			#"Xc = Yc -> (p4c_ins L D J M T Xc E <-> p4c_ins L D J M T Yc E)"
			(mm1-proof (mm1-with-dummies () (bkLc-cong bkLc-tab 'p4c_ins 5))))
		(theorem F p4cLc_k_ins_6 ((L D J M T Q Xc Yc class))
			#"Xc = Yc -> (p4c_ins L D J M T Q Xc <-> p4c_ins L D J M T Q Yc)"
			(mm1-proof (mm1-with-dummies () (bkLc-cong bkLc-tab 'p4c_ins 6))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_ins mm1-undef mm1-undef 'p4cLc_k_ins_2 'p4cLc_k_ins_3 'p4cLc_k_ins_4 'p4cLc_k_ins_5 'p4cLc_k_ins_6))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_resTy 'p4cS_nresCong mm1-undef))
		(theorem F p4cLc_k_ty_1 ((L M T N Y Xc Yc class))
			#"Xc = Yc -> (p4c_ty L Xc M T N Y <-> p4c_ty L Yc M T N Y)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28)
					(bkLc-cong bkLc-tab 'p4c_ty 1))))
		(theorem F p4cLc_k_ty_2 ((L J T N Y Xc Yc class))
			#"Xc = Yc -> (p4c_ty L J Xc T N Y <-> p4c_ty L J Yc T N Y)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16)
					(bkLc-cong bkLc-tab 'p4c_ty 2))))
		(theorem F p4cLc_k_ty_3 ((L J M N Y Xc Yc class))
			#"Xc = Yc -> (p4c_ty L J M Xc N Y <-> p4c_ty L J M Yc N Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4c_ty 3))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_ty mm1-undef 'p4cLc_k_ty_1 'p4cLc_k_ty_2 'p4cLc_k_ty_3 mm1-undef mm1-undef))
		(theorem F p4cLc_k_arg_1 ((L M T X Y Xc Yc class))
			#"Xc = Yc -> (p4c_arg L Xc M T X Y <-> p4c_arg L Yc M T X Y)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_arg 1))))
		(theorem F p4cLc_k_arg_2 ((L J T X Y Xc Yc class))
			#"Xc = Yc -> (p4c_arg L J Xc T X Y <-> p4c_arg L J Yc T X Y)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_arg 2))))
		(theorem F p4cLc_k_arg_3 ((L J M X Y Xc Yc class))
			#"Xc = Yc -> (p4c_arg L J M Xc X Y <-> p4c_arg L J M Yc X Y)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_arg 3))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_arg mm1-undef 'p4cLc_k_arg_1 'p4cLc_k_arg_2 'p4cLc_k_arg_3 mm1-undef
				mm1-undef))
		(theorem F p4cLc_k_op0_2 ((L D M T Xc Yc class))
			#"Xc = Yc -> (p4c_op0 L D Xc M T <-> p4c_op0 L D Yc M T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19) (bkLc-cong bkLc-tab 'p4c_op0 2))))
		(theorem F p4cLc_k_op0_3 ((L D J T Xc Yc class))
			#"Xc = Yc -> (p4c_op0 L D J Xc T <-> p4c_op0 L D J Yc T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19) (bkLc-cong bkLc-tab 'p4c_op0 3))))
		(theorem F p4cLc_k_op0_4 ((L D J M Xc Yc class))
			#"Xc = Yc -> (p4c_op0 L D J M Xc <-> p4c_op0 L D J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19) (bkLc-cong bkLc-tab 'p4c_op0 4))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_op0 mm1-undef mm1-undef 'p4cLc_k_op0_2 'p4cLc_k_op0_3 'p4cLc_k_op0_4))
		(theorem F p4cLc_k_eff0_1 ((L M T Xc Yc class))
			#"Xc = Yc -> (p4c_eff0 L Xc M T <-> p4c_eff0 L Yc M T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_eff0 1))))
		(theorem F p4cLc_k_eff0_2 ((L J T Xc Yc class))
			#"Xc = Yc -> (p4c_eff0 L J Xc T <-> p4c_eff0 L J Yc T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_eff0 2))))
		(theorem F p4cLc_k_eff0_3 ((L J M Xc Yc class))
			#"Xc = Yc -> (p4c_eff0 L J M Xc <-> p4c_eff0 L J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_eff0 3))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_eff0 mm1-undef 'p4cLc_k_eff0_1 'p4cLc_k_eff0_2 'p4cLc_k_eff0_3))
		(theorem F p4cLc_k_op1_2 ((L D M T Xc Yc class))
			#"Xc = Yc -> (p4c_op1 L D Xc M T <-> p4c_op1 L D Yc M T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_op1 2))))
		(theorem F p4cLc_k_op1_3 ((L D J T Xc Yc class))
			#"Xc = Yc -> (p4c_op1 L D J Xc T <-> p4c_op1 L D J Yc T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_op1 3))))
		(theorem F p4cLc_k_op1_4 ((L D J M Xc Yc class))
			#"Xc = Yc -> (p4c_op1 L D J M Xc <-> p4c_op1 L D J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_op1 4))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_op1 mm1-undef mm1-undef 'p4cLc_k_op1_2 'p4cLc_k_op1_3 'p4cLc_k_op1_4))
		(theorem F p4cLc_k_eff1_2 ((L D M T Xc Yc class))
			#"Xc = Yc -> (p4c_eff1 L D Xc M T <-> p4c_eff1 L D Yc M T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_eff1 2))))
		(theorem F p4cLc_k_eff1_3 ((L D J T Xc Yc class))
			#"Xc = Yc -> (p4c_eff1 L D J Xc T <-> p4c_eff1 L D J Yc T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_eff1 3))))
		(theorem F p4cLc_k_eff1_4 ((L D J M Xc Yc class))
			#"Xc = Yc -> (p4c_eff1 L D J M Xc <-> p4c_eff1 L D J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_eff1 4))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_eff1 mm1-undef mm1-undef 'p4cLc_k_eff1_2 'p4cLc_k_eff1_3 'p4cLc_k_eff1_4))
		(theorem F p4cLc_k_midOk_2 ((L D M T Xc Yc class))
			#"Xc = Yc -> (p4c_midOk L D Xc M T <-> p4c_midOk L D Yc M T)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_midOk 2)))
		(theorem F p4cLc_k_midOk_3 ((L D J T Xc Yc class))
			#"Xc = Yc -> (p4c_midOk L D J Xc T <-> p4c_midOk L D J Yc T)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_midOk 3)))
		(theorem F p4cLc_k_midOk_4 ((L D J M Xc Yc class))
			#"Xc = Yc -> (p4c_midOk L D J M Xc <-> p4c_midOk L D J M Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_midOk 4)))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_midOk mm1-undef mm1-undef 'p4cLc_k_midOk_2 'p4cLc_k_midOk_3
				'p4cLc_k_midOk_4))
		(theorem F p4cLc_k_endOk_1 ((L M T Xc Yc class))
			#"Xc = Yc -> (p4c_endOk L Xc M T <-> p4c_endOk L Yc M T)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkLc-cong bkLc-tab 'p4c_endOk 1))))
		(theorem F p4cLc_k_endOk_2 ((L J T Xc Yc class))
			#"Xc = Yc -> (p4c_endOk L J Xc T <-> p4c_endOk L J Yc T)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkLc-cong bkLc-tab 'p4c_endOk 2))))
		(theorem F p4cLc_k_endOk_3 ((L J M Xc Yc class))
			#"Xc = Yc -> (p4c_endOk L J M Xc <-> p4c_endOk L J M Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkLc-cong bkLc-tab 'p4c_endOk 3))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_endOk mm1-undef 'p4cLc_k_endOk_1 'p4cLc_k_endOk_2 'p4cLc_k_endOk_3))
		(theorem F p4cLc_k_grpOk_2 ((L D M Xc Yc class))
			#"Xc = Yc -> (p4c_grpOk L D Xc M <-> p4c_grpOk L D Yc M)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkLc-cong bkLc-tab 'p4c_grpOk 2))))
		(theorem F p4cLc_k_grpOk_3 ((L D J Xc Yc class))
			#"Xc = Yc -> (p4c_grpOk L D J Xc <-> p4c_grpOk L D J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkLc-cong bkLc-tab 'p4c_grpOk 3))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_grpOk mm1-undef mm1-undef 'p4cLc_k_grpOk_2 'p4cLc_k_grpOk_3))
		(theorem F p4cLc_k_blockOk_2 ((L D Xc Yc class))
			#"Xc = Yc -> (p4c_blockOk L D Xc <-> p4c_blockOk L D Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'p4c_blockOk 2))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_blockOk mm1-undef mm1-undef 'p4cLc_k_blockOk_2))))
