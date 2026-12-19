# Wave 4c: `p4c_image` at E's `cv-eq` instance from the image bridge of `c_p4_image`, and `p4c_compile` from it with
# sx-bytes' `sxc_p4_image`/`sxc_p4_imageC`, G's `sxa_p4cTotal` and sx-blob's `sxpb_blobNh`, their premises left
(define-library (SX bridge cc pimage)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(SX bridge nat tac)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-lemma bkLc-cong)
		(prefix (only (SX bridge cc image) F) SX/bridge/cc/image:)
		(prefix (only (SX bridge cc wrcong) F sxc-wr-tab) SX/bridge/cc/wrcong:)
		(prefix (only (SX bridge cc p4img) F) SX/bridge/cc/p4img:)
		(prefix (only (SX bridge nat p4c) F) SX/bridge/nat/p4c:)
		(prefix (only (SX bridge cc walk) F) SX/bridge/cc/walk:)
		(prefix (only (SX bridge cc blob) F) SX/bridge/cc/blob:)
		(prefix (only (SX bridge cc p4imgc) F) SX/bridge/cc/p4imgc:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/pimage"))
		(import-unit F SX/bridge/cc/image:F)
		(import-unit F SX/bridge/cc/wrcong:F)
		(import-unit F SX/bridge/cc/p4img:F)
		(import-unit F SX/bridge/nat/p4c:F)
		(import-unit F SX/bridge/cc/walk:F)
		(import-unit F SX/bridge/cc/blob:F)
		(import-unit F SX/bridge/cc/p4imgc:F)
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		(define t0 SX/bridge/cc/wrcong:sxc-wr-tab)
		# `p4_image`'s congruence in the slot count
		(theorem F sxc_cg_xg_pre_1 ((E Xc Yc class)) #"Xc = Yc -> xg_pre E Xc = xg_pre E Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong t0 'xg_pre 1))))
		(define t0 (bkLc-lemma t0 'xg_pre mm1-undef 'sxc_cg_xg_pre_1))
		(theorem F sxc_cg_p4_slotsLen_0 ((Xc Yc class)) #"Xc = Yc -> p4_slotsLen Xc = p4_slotsLen Yc"
			(mm1-proof (bkLc-cong t0 'p4_slotsLen 0)))
		(define t0 (bkLc-lemma t0 'p4_slotsLen 'sxc_cg_p4_slotsLen_0))
		(theorem F sxc_cg_p4_oldLen_0 ((D Xc Yc class)) #"Xc = Yc -> p4_oldLen Xc D = p4_oldLen Yc D"
			(mm1-proof (bkLc-cong t0 'p4_oldLen 0)))
		(define t0 (bkLc-lemma t0 'p4_oldLen 'sxc_cg_p4_oldLen_0 mm1-undef))
		(theorem F sxc_cg_p4_oldBody_1 ((E V D Xc Yc class)) #"Xc = Yc -> p4_oldBody E Xc V D = p4_oldBody E Yc V D"
			(mm1-proof (bkLc-cong t0 'p4_oldBody 1)))
		(define t0 (bkLc-lemma t0 'p4_oldBody mm1-undef 'sxc_cg_p4_oldBody_1 mm1-undef mm1-undef))
		(theorem F sxc_cg_p4_body_1 ((E V D Xc Yc class)) #"Xc = Yc -> p4_body E Xc V D = p4_body E Yc V D"
			(mm1-proof (bkLc-cong t0 'p4_body 1)))
		(define t0 (bkLc-lemma t0 'p4_body mm1-undef 'sxc_cg_p4_body_1 mm1-undef mm1-undef))
		(theorem F pub sxc_cg_p4_image_1 ((E V D Xc Yc class)) #"Xc = Yc -> p4_image E Xc V D = p4_image E Yc V D"
			(mm1-proof (bkLc-cong t0 'p4_image 1)))
		(theorem F pub sxc_p4c_imageCv ((G L Ld D class))
			#"natv (c_p4c_total L) = p4c_total Ld -> sxb_bytes (c_p4_image (c_p4c_E__at_cv_eq L D) (c_p4c_total L) (c_p4c_DV__at_cv_eq L D) D) = p4_image (p4c_E Ld (sxb_data G D)) (natv (c_p4c_total L)) (p4c_DV Ld (sxb_data G D)) (sxb_data G D) -> sxb_bytes (c_p4c_image__at_cv_eq L D) = p4c_image Ld (sxb_data G D)"
			(curried 2 (λ (h) (tr (h 1) `(Lsyl sxc_cg_p4_image_1 ,(h 0))))))
		(theorem F pub sxc_p4c_compileImg ((G L Ld D class))
			#"sx_isc_Data sxt_c_CodeVal D -> sx_isNat (c_p4c_total L) -> natv (c_p4c_total L) = p4c_total Ld -> sxb_bytes (c_p4_image (c_p4c_E__at_cv_eq L D) (c_p4c_total L) (c_p4c_DV__at_cv_eq L D) D) = p4_image (p4c_E Ld (sxb_data G D)) (natv (c_p4c_total L)) (p4c_DV Ld (sxb_data G D)) (sxb_data G D) -> p4c_src Ld (sxb_data G D) -> sxc_out (c_p4c_compile__at_cv_eq L D) = p4c_compile Ld (sxb_data G D)"
			(curried 5 (λ (h)
				(mp* 'sxc_p4c_compileCv (h 0) (h 1) (h 2) `(Lsyl ax_1 ,(mp* 'sxc_p4c_imageCv (h 2) (h 3))) (h 4)))))
		# with sx-bytes' `sxc_p4_image` and G's `sxa_p4cTotal` at E's instance
		(theorem F pub sxc_p4c_compileFull ((G L Ld D class) (bound k set))
			#"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) L -> sx_isc_Data sxt_c_CodeVal D -> natv (c_bk_nb L) = bk_nb Ld -> A. k (sx_isNat k -> paLT (natv k) (natv (c_irl_len L)) -> p4c_gs Ld (natv k) (ms (bk_n Ld (natv k))) = natv (c_p4c_bsz (c_irl_nth_or L k sx_Z))) -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len (c_p4c_E__at_cv_eq L D))) -> x_at (p4c_E Ld (sxb_data G D)) (natv k) = sxb_bytes (c_bk_slot (list_nth_or (c_p4c_E__at_cv_eq L D) k sx_Nil))) -> paLT (natv (c_p4c_total L)) (ms (natv (list_len (c_p4c_E__at_cv_eq L D)))) -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len (c_p4c_DV__at_cv_eq L D))) -> x_at (p4c_DV Ld (sxb_data G D)) (natv k) = natv (list_nth_or (c_p4c_DV__at_cv_eq L D) k sx_Z)) -> paLT (natv (c_bk_ncells (c_p4_old D))) (ms (natv (list_len (c_p4c_DV__at_cv_eq L D)))) -> sxb_bytes (c_p4_blob D (c_p4_nh D)) = p4_blob (sxb_data G D) (p4_nh (sxb_data G D)) -> p4_parts (p4c_E Ld (sxb_data G D)) (natv (c_p4c_total L)) (p4c_DV Ld (sxb_data G D)) (sxb_data G D) -> p4c_src Ld (sxb_data G D) -> sxc_out (c_p4c_compile__at_cv_eq L D) = p4c_compile Ld (sxb_data G D)"
			(curried 11 (λ (h)
				(lets ((sz '(La1i sxt_c_CodeValSized))
						(nT `(sylc c_p4c_totalTy ,(h 0) ,sz))
						(tot (mp* 'sxa_p4cTotal `(sylc sxa_p4cBsI ,(h 0) ,sz) (h 2) (h 3)))
						(img (mp* 'sxc_p4_image '(La1i sxc_hypCv) `(sylc c_p4c_E__at_cv_eqTy ,(h 0) ,(h 1)) nT
							`(sylc c_p4c_DV__at_cv_eqTy ,(h 0) ,(h 1)) (h 1) sz (h 4) (h 5) (h 6) (h 7) (h 8) (h 9))))
					(mp* 'sxc_p4c_compileImg (h 1) nT tot img (h 10))))))
		# the block count at the decoded blocks `sxb_gl (sxb_blkG K) L`
		(theorem F sxc_blkEl ((K class) (a set)) #"a ec. sxt_c_Block sxt_c_CodeVal -> ws_isSet (sxb_ap (sxb_blkG K) a)"
			(let ((bs '(Lsyl sxb_blkSet (Lsyl sx_isc_Block_elE sx_elOf))))
				`(sylc sxb_setEq (Lsyl Teqcom (sylc sxb_blkGAt (La1i ws_setSet) ,bs)) ,bs)))
		(theorem F sxc_blkAll ((a set)) #"a ec. sxt_c_Block sxt_c_CodeVal -> sx_sized a"
			(with-dummies (x1) '(ax_mp (ax_mp sxt_c_CodeValSized sxt_c_BlockSized) sxx_inT)))
		(theorem F pub sxc_bk_nb ((K L class)) #"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) L -> natv (c_bk_nb L) = bk_nb (sxb_gl (sxb_blkG K) L)"
			(with-dummies (a1 b1 w1 v1) '(Lsyl anr (sxc_irlLen sxc_blkEl sxc_blkAll))))
		# at the decoded blocks, with the block count and sx-blob's blob bridge
		(theorem F pub sxc_p4c_compileK ((G K L D class) (bound k set))
			#"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) L -> sx_isc_Data sxt_c_CodeVal D -> A. k (sx_isNat k -> paLT (natv k) (natv (c_irl_len L)) -> p4c_gs (sxb_gl (sxb_blkG K) L) (natv k) (ms (bk_n (sxb_gl (sxb_blkG K) L) (natv k))) = natv (c_p4c_bsz (c_irl_nth_or L k sx_Z))) -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len (c_p4c_E__at_cv_eq L D))) -> x_at (p4c_E (sxb_gl (sxb_blkG K) L) (sxb_data G D)) (natv k) = sxb_bytes (c_bk_slot (list_nth_or (c_p4c_E__at_cv_eq L D) k sx_Nil))) -> paLT (natv (c_p4c_total L)) (ms (natv (list_len (c_p4c_E__at_cv_eq L D)))) -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len (c_p4c_DV__at_cv_eq L D))) -> x_at (p4c_DV (sxb_gl (sxb_blkG K) L) (sxb_data G D)) (natv k) = natv (list_nth_or (c_p4c_DV__at_cv_eq L D) k sx_Z)) -> paLT (natv (c_bk_ncells (c_p4_old D))) (ms (natv (list_len (c_p4c_DV__at_cv_eq L D)))) -> sxpb_hOk D -> p4_parts (p4c_E (sxb_gl (sxb_blkG K) L) (sxb_data G D)) (natv (c_p4c_total L)) (p4c_DV (sxb_gl (sxb_blkG K) L) (sxb_data G D)) (sxb_data G D) -> p4c_src (sxb_gl (sxb_blkG K) L) (sxb_data G D) -> sxc_out (c_p4c_compile__at_cv_eq L D) = p4c_compile (sxb_gl (sxb_blkG K) L) (sxb_data G D)"
			(curried 10 (λ (h)
				(mp* 'sxc_p4c_compileFull (h 0) (h 1) `(Lsyl sxc_bk_nb ,(h 0)) (h 2) (h 3) (h 4) (h 5) (h 6)
					`(sylc sxpb_blobNh ,(h 1) ,(h 7)) (h 8) (h 9)))))
		# with sx-bytes' `sxc_p4_imageC` under `p4c_ok`: the slot and cell facts in wave 2's shapes
		(theorem F pub sxc_p4c_compileC ((G K L D Ed class) (bound k a c set)
				(hE #"a ec. sxt_List sxt_Nat -> ws_isSet (sxb_ap Ed a)"))
			#"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) L -> sx_isc_Data sxt_c_CodeVal D -> A. k (sx_isNat k -> paLT (natv k) (natv (c_irl_len L)) -> p4c_gs (sxb_gl (sxb_blkG K) L) (natv k) (ms (bk_n (sxb_gl (sxb_blkG K) L) (natv k))) = natv (c_p4c_bsz (c_irl_nth_or L k sx_Z))) -> natv (list_len (c_p4c_E__at_cv_eq L D)) = p4c_total (sxb_gl (sxb_blkG K) L) -> A. a (a ec. sxt_List sxt_Nat -> sxb_ap Ed a = sxb_bytes a) -> A. k (word_below (p4c_total (sxb_gl (sxb_blkG K) L)) k -> x_at (p4c_E (sxb_gl (sxb_blkG K) L) (sxb_data G D)) k = bk_at (sxb_irl Ed (c_p4c_E__at_cv_eq L D)) k) -> natv (list_len (c_p4c_DV__at_cv_eq L D)) = bk_ncells (p4_old (sxb_data G D)) -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len (c_p4c_DV__at_cv_eq L D))) -> A. c (p4c_dcell (sxb_gl (sxb_blkG K) L) (sxb_data G D) (natv k) c <-> c = natv (list_nth_or (c_p4c_DV__at_cv_eq L D) k sx_Z))) -> sxpb_hOk D -> p4c_src (sxb_gl (sxb_blkG K) L) (sxb_data G D) -> sxc_out (c_p4c_compile__at_cv_eq L D) = p4c_compile (sxb_gl (sxb_blkG K) L) (sxb_data G D)"
			(curried 10 (λ (h)
				(lets ((sz '(La1i sxt_c_CodeValSized))
						(nT `(sylc c_p4c_totalTy ,(h 0) ,sz))
						(tot (mp* 'sxa_p4cTotal `(sylc sxa_p4cBsI ,(h 0) ,sz) `(Lsyl sxc_bk_nb ,(h 0)) (h 2)))
						(w (λ (p) `(Lsyl ,p anl)))
						(img (mp* '(sxc_p4_imageC hE) (w '(La1i sxc_hypCv)) (w `(sylc c_p4c_E__at_cv_eqTy ,(h 0) ,(h 1))) (w nT)
							(w `(sylc c_p4c_DV__at_cv_eqTy ,(h 0) ,(h 1))) (w (h 1)) (w sz) (w tot) (w (h 3)) (w (h 4)) (w (h 5))
							(w (h 6)) (w (h 7)) (w `(sylc sxpb_blobNh ,(h 1) ,(h 8))) 'anr))
						(ic `(exp ,(mp* 'sxc_p4c_imageCv (w tot) img))))
					(mp* 'sxc_p4c_compileCv (h 1) nT tot ic (h 9))))))))
