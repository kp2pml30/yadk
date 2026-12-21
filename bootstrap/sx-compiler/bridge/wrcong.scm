# `wr_image`'s congruences by R3.1.3's generator, 1 definition after another so that no proof unfolds the writer
# whole (past mm0-c's 55 dummies), and the SX constants of `bk_image`'s writer call turned into the old ones
(define-library (bootstrap sx-compiler bridge wrcong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (backend amd64 block bkLcong) bkLc-tab bkLc-lemma bkLc-cong)
		(prefix (only (bootstrap sx-compiler bridge wrw) F) bootstrap/sx-compiler/bridge/wrw:))
	(export F sxc-wr-tab)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/wrcong"))
		(import-unit F bootstrap/sx-compiler/bridge/wrw:F)
		(define t0 (bkLc-lemma bkLc-tab 'pAdd 'Taddeq1 'Taddeq2))
		(define t0 (bkLc-lemma t0 'pMul 'Tmuleq1 'Tmuleq2))
		(theorem F sxc_cg_x_at_0 ((K Xc Yc class)) #"Xc = Yc -> x_at Xc K = x_at Yc K"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong t0 'x_at 0))))
		(define t0 (bkLc-lemma t0 'x_at 'sxc_cg_x_at_0 'x_atCong))
		(theorem F sxc_cg_wr_sys_0 ((K Xc Yc class)) #"Xc = Yc -> (wr_sys Xc K <-> wr_sys Yc K)"
			(mm1-proof (bkLc-cong t0 'wr_sys 0)))
		(define t0 (bkLc-lemma t0 'wr_sys 'sxc_cg_wr_sys_0 mm1-undef))
		(theorem F sxc_cg_wr_ite_0 ((A B class) (P Q wff)) #"(P <-> Q) -> wr_ite P A B = wr_ite Q A B"
			'(!! mAbsCond x1 (oreqd (aneqd Lid (La1i Lbiid)) (aneqd (noteqd Lid) (La1i Lbiid)))))
		(define t0 (bkLc-lemma t0 'wr_ite 'sxc_cg_wr_ite_0 mm1-undef mm1-undef))
		(theorem F sxc_cg_wr_insLen_0 ((K Xc Yc class)) #"Xc = Yc -> wr_insLen Xc K = wr_insLen Yc K"
			(mm1-proof (bkLc-cong t0 'wr_insLen 0)))
		(define t0 (bkLc-lemma t0 'wr_insLen 'sxc_cg_wr_insLen_0 mm1-undef))
		(theorem F sxc_cg_wr_offStep_0 ((Xc Yc class)) #"Xc = Yc -> wr_offStep Xc = wr_offStep Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong t0 'wr_offStep 0))))
		(define t0 (bkLc-lemma t0 'wr_offStep 'sxc_cg_wr_offStep_0))
		(theorem F sxc_cg_wr_off_0 ((K Xc Yc class)) #"Xc = Yc -> wr_off Xc K = wr_off Yc K"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkLc-cong t0 'wr_off 0))))
		(theorem F sxc_cg_wr_off_1 ((T Xc Yc class)) #"Xc = Yc -> wr_off T Xc = wr_off T Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkLc-cong t0 'wr_off 1))))
		(define t0 (bkLc-lemma t0 'wr_off 'sxc_cg_wr_off_0 'sxc_cg_wr_off_1))
		(theorem F sxc_cg_wr_rip_0 ((K Xc Yc class)) #"Xc = Yc -> wr_rip Xc K = wr_rip Yc K" (mm1-proof (bkLc-cong t0 'wr_rip 0)))
		(theorem F sxc_cg_wr_rip_1 ((T Xc Yc class)) #"Xc = Yc -> wr_rip T Xc = wr_rip T Yc" (mm1-proof (bkLc-cong t0 'wr_rip 1)))
		(define t0 (bkLc-lemma t0 'wr_rip 'sxc_cg_wr_rip_0 'sxc_cg_wr_rip_1))
		(theorem F sxc_cg_wr_imm_0 ((V F N K Xc Yc class)) #"Xc = Yc -> wr_imm Xc V F N K = wr_imm Yc V F N K"
			(mm1-proof (bkLc-cong t0 'wr_imm 0)))
		(theorem F sxc_cg_wr_imm_1 ((T F N K Xc Yc class)) #"Xc = Yc -> wr_imm T Xc F N K = wr_imm T Yc F N K"
			(mm1-proof (bkLc-cong t0 'wr_imm 1)))
		(theorem F sxc_cg_wr_imm_2 ((T V N K Xc Yc class)) #"Xc = Yc -> wr_imm T V Xc N K = wr_imm T V Yc N K"
			(mm1-proof (bkLc-cong t0 'wr_imm 2)))
		(theorem F sxc_cg_wr_imm_3 ((T V F K Xc Yc class)) #"Xc = Yc -> wr_imm T V F Xc K = wr_imm T V F Yc K"
			(mm1-proof (bkLc-cong t0 'wr_imm 3)))
		(define t0 (bkLc-lemma t0 'wr_imm 'sxc_cg_wr_imm_0 'sxc_cg_wr_imm_1 'sxc_cg_wr_imm_2 'sxc_cg_wr_imm_3 mm1-undef))
		(theorem F sxc_cg_wr_encMov_0 ((X Xc Yc class)) #"Xc = Yc -> wr_encMov Xc X = wr_encMov Yc X"
			(mm1-proof (bkLc-cong t0 'wr_encMov 0)))
		(theorem F sxc_cg_wr_encMov_1 ((I Xc Yc class)) #"Xc = Yc -> wr_encMov I Xc = wr_encMov I Yc"
			(mm1-proof (bkLc-cong t0 'wr_encMov 1)))
		(define t0 (bkLc-lemma t0 'wr_encMov 'sxc_cg_wr_encMov_0 'sxc_cg_wr_encMov_1))
		(theorem F sxc_cg_wr_enc_0 ((V F N K Xc Yc class)) #"Xc = Yc -> wr_enc Xc V F N K = wr_enc Yc V F N K"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong t0 'wr_enc 0))))
		(theorem F sxc_cg_wr_enc_1 ((T F N K Xc Yc class)) #"Xc = Yc -> wr_enc T Xc F N K = wr_enc T Yc F N K"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong t0 'wr_enc 1))))
		(theorem F sxc_cg_wr_enc_2 ((T V N K Xc Yc class)) #"Xc = Yc -> wr_enc T V Xc N K = wr_enc T V Yc N K"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong t0 'wr_enc 2))))
		(theorem F sxc_cg_wr_enc_3 ((T V F K Xc Yc class)) #"Xc = Yc -> wr_enc T V F Xc K = wr_enc T V F Yc K"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong t0 'wr_enc 3))))
		(define t0 (bkLc-lemma t0 'wr_enc 'sxc_cg_wr_enc_0 'sxc_cg_wr_enc_1 'sxc_cg_wr_enc_2 'sxc_cg_wr_enc_3 mm1-undef))
		(theorem F sxc_cg_bytes_at_0 ((Xc Yc class) (i b set)) #"Xc = Yc -> (bytes_at Xc i b <-> bytes_at Yc i b)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong t0 'bytes_at 0))))
		(define t0 (bkLc-lemma t0 'bytes_at 'sxc_cg_bytes_at_0 mm1-undef mm1-undef))
		(theorem F sxc_cg_word_below_0 ((Xc Yc class) (x set)) #"Xc = Yc -> (word_below Xc x <-> word_below Yc x)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong t0 'word_below 0))))
		(define t0 (bkLc-lemma t0 'word_below 'sxc_cg_word_below_0 mm1-undef))
		(theorem F sxc_cg_wr_code_0 ((V F N M Xc Yc class)) #"Xc = Yc -> wr_code Xc V F N M = wr_code Yc V F N M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong t0 'wr_code 0))))
		(theorem F sxc_cg_wr_code_1 ((T F N M Xc Yc class)) #"Xc = Yc -> wr_code T Xc F N M = wr_code T Yc F N M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong t0 'wr_code 1))))
		(theorem F sxc_cg_wr_code_2 ((T V N M Xc Yc class)) #"Xc = Yc -> wr_code T V Xc N M = wr_code T V Yc N M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong t0 'wr_code 2))))
		(theorem F sxc_cg_wr_code_3 ((T V F M Xc Yc class)) #"Xc = Yc -> wr_code T V F Xc M = wr_code T V F Yc M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong t0 'wr_code 3))))
		(theorem F sxc_cg_wr_code_4 ((T V F N Xc Yc class)) #"Xc = Yc -> wr_code T V F N Xc = wr_code T V F N Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong t0 'wr_code 4))))
		(define t0 (bkLc-lemma t0 'wr_code 'sxc_cg_wr_code_0 'sxc_cg_wr_code_1 'sxc_cg_wr_code_2 'sxc_cg_wr_code_3 'sxc_cg_wr_code_4))
		(theorem F sxc_cg_wr_size_0 ((N D Xc Yc class)) #"Xc = Yc -> wr_size Xc N D = wr_size Yc N D"
			(mm1-proof (bkLc-cong t0 'wr_size 0)))
		(theorem F sxc_cg_wr_size_1 ((T D Xc Yc class)) #"Xc = Yc -> wr_size T Xc D = wr_size T Yc D"
			(mm1-proof (bkLc-cong t0 'wr_size 1)))
		(theorem F sxc_cg_wr_size_2 ((T N Xc Yc class)) #"Xc = Yc -> wr_size T N Xc = wr_size T N Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong t0 'wr_size 2))))
		(define t0 (bkLc-lemma t0 'wr_size 'sxc_cg_wr_size_0 'sxc_cg_wr_size_1 'sxc_cg_wr_size_2))
		(theorem F sxc_cg_wr_header_0 ((Xc Yc class)) #"Xc = Yc -> wr_header Xc = wr_header Yc"
			(mm1-proof (bkLc-cong t0 'wr_header 0)))
		(define t0 (bkLc-lemma t0 'wr_header 'sxc_cg_wr_header_0))
		(theorem F pub sxc_wrImgT ((B C N X Xc Yc class)) #"Xc = Yc -> wr_image Xc B C N X = wr_image Yc B C N X"
			(mm1-proof (bkLc-cong t0 'wr_image 0)))
		(theorem F pub sxc_wrImgV ((A C N X Xc Yc class)) #"Xc = Yc -> wr_image A Xc C N X = wr_image A Yc C N X"
			(mm1-proof (bkLc-cong t0 'wr_image 1)))
		(theorem F pub sxc_wrImgF ((A B N X Xc Yc class)) #"Xc = Yc -> wr_image A B Xc N X = wr_image A B Yc N X"
			(mm1-proof (bkLc-cong t0 'wr_image 2)))
		(theorem F pub sxc_wrImgN ((A B C X Xc Yc class)) #"Xc = Yc -> wr_image A B C Xc X = wr_image A B C Yc X"
			(mm1-proof (bkLc-cong t0 'wr_image 3)))
		(theorem F pub sxc_wrImgD ((A B C N Xc Yc class)) #"Xc = Yc -> wr_image A B C N Xc = wr_image A B C N Yc"
			(mm1-proof (bkLc-cong t0 'wr_image 4)))
		(theorem F pub sxc_patchEq ((A B class)) #"A = B -> bk_patch A = bk_patch B" '(:steps (by cong)))
		# R3.1.3's table with the writer's congruences, for the generator downstream
		(define sxc-wr-tab
			(bkLc-lemma (bkLc-lemma t0 'wr_image 'sxc_wrImgT 'sxc_wrImgV 'sxc_wrImgF 'sxc_wrImgN 'sxc_wrImgD) 'bk_patch 'sxc_patchEq))
		(theorem F sxc_natv1 () #"natv (sx_B1 sx_Z) = u1" '(mEqTr (ax_mp sx_isNat_Z natv_B1) (ax_mp natv_Z Tb1eq)))
		(define ix '(!! sxb_bytesIx i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1 k1))
		(theorem F sxc_T0b () #"sxb_bytes c_bk_T0 = bk_T0" `(mEqTr (ax_mp c_bk_T0Ty ,ix) sxc_bk_T0))
		(theorem F sxc_Z0b () #"sxb_bytes c_bk_Z0 = bk_Z0" `(mEqTr (ax_mp c_bk_Z0Ty ,ix) sxc_bk_Z0))
		(theorem F pub sxc_wrImgBk ((X Y class))
			#"X = Y -> wr_image (sxb_bytes c_bk_T0) (sxb_bytes c_bk_Z0) (sxb_bytes c_bk_Z0) (natv (sx_B1 sx_Z)) X = wr_image bk_T0 bk_Z0 bk_Z0 u1 Y"
			(tr '(La1i (ax_mp sxc_T0b sxc_wrImgT)) '(La1i (ax_mp sxc_Z0b sxc_wrImgV)) '(La1i (ax_mp sxc_Z0b sxc_wrImgF))
				'(La1i (ax_mp sxc_natv1 sxc_wrImgN)) 'sxc_wrImgD))))
