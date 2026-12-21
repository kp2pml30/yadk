# Wave 4c: `p4c_image` at E's `cv-eq` instance from the image bridge of `c_p4_image`, and `p4c_compile` from it with
# sx-bytes' `sxc_p4_image`/`sxc_p4_imageB`, the totals (`sxa_p4cTotal`, `sxz_p4cTotal`) and sx-blob's `sxpb_blobNh`
(define-library (bootstrap sx-compiler bridge pimage)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (backend amd64 block bkLcong) bkLc-lemma bkLc-cong)
		(prefix (only (bootstrap sx-compiler bridge image) F) bootstrap/sx-compiler/bridge/image:)
		(prefix (only (bootstrap sx-compiler bridge wrcong) F sxc-wr-tab) bootstrap/sx-compiler/bridge/wrcong:)
		(prefix (only (bootstrap sx-compiler bridge p4img) F) bootstrap/sx-compiler/bridge/p4img:)
		(prefix (only (bootstrap sx-compiler decode nat p4c) F) bootstrap/sx-compiler/decode/nat/p4c:)
		(prefix (only (bootstrap sx-compiler bridge walk) F) bootstrap/sx-compiler/bridge/walk:)
		(prefix (only (bootstrap sx-compiler bridge blob) F) bootstrap/sx-compiler/bridge/blob:)
		(prefix (only (bootstrap sx-compiler bridge p4imgc) F) bootstrap/sx-compiler/bridge/p4imgc:)
		(prefix (only (bootstrap sx-compiler bridge bsz) F) bootstrap/sx-compiler/bridge/bsz:)
		(prefix (only (bootstrap sx-compiler bridge pe) F) bootstrap/sx-compiler/bridge/pe:)
		(prefix (only (bootstrap sx-compiler bridge encd) F) bootstrap/sx-compiler/bridge/encd:)
		(prefix (only (backend amd64 step dcell) F) backend/amd64/step/dcell:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/pimage"))
		(import-unit F bootstrap/sx-compiler/bridge/image:F)
		(import-unit F bootstrap/sx-compiler/bridge/wrcong:F)
		(import-unit F bootstrap/sx-compiler/bridge/p4img:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/p4c:F)
		(import-unit F bootstrap/sx-compiler/bridge/walk:F)
		(import-unit F bootstrap/sx-compiler/bridge/blob:F)
		(import-unit F bootstrap/sx-compiler/bridge/p4imgc:F)
		(import-unit F bootstrap/sx-compiler/bridge/bsz:F)
		(import-unit F bootstrap/sx-compiler/bridge/pe:F)
		(import-unit F bootstrap/sx-compiler/bridge/encd:F)
		(import-unit F backend/amd64/step/dcell:F)
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		(define t0 bootstrap/sx-compiler/bridge/wrcong:sxc-wr-tab)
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
		# with sx-bytes' `sxc_p4_imageB` under `p4c_ok`: the slot and cell facts in wave 2's shapes
		(theorem F pub sxc_p4c_compileC ((G K L D class) (bound k a c set))
			#"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) L -> sx_isc_Data sxt_c_CodeVal D -> A. k (word_below (p4c_total (sxb_gl (sxb_blkG K) L)) k -> x_at (p4c_E (sxb_gl (sxb_blkG K) L) (sxb_data G D)) k = bk_at (sxb_irl sxb_bytesG (c_p4c_E__at_cv_eq L D)) k) -> natv (list_len (c_p4c_DV__at_cv_eq L D)) = bk_ncells (p4_old (sxb_data G D)) -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len (c_p4c_DV__at_cv_eq L D))) -> A. c (p4c_dcell (sxb_gl (sxb_blkG K) L) (sxb_data G D) (natv k) c <-> c = natv (list_nth_or (c_p4c_DV__at_cv_eq L D) k sx_Z))) -> sxpb_hOk D -> p4c_src (sxb_gl (sxb_blkG K) L) (sxb_data G D) -> sxc_out (c_p4c_compile__at_cv_eq L D) = p4c_compile (sxb_gl (sxb_blkG K) L) (sxb_data G D)"
			(curried 7 (λ (h)
				(lets ((sz '(La1i sxt_c_CodeValSized))
						(nT `(sylc c_p4c_totalTy ,(h 0) ,sz))
						(tot (mp* '(!! sxz_p4cTotal a sxt_c_CodeValSized (La1i sxw_cvSet)) (h 0) `(Lsyl sxc_bk_nb ,(h 0))))
						(len (tr `(sylc sxbt_ELenV ,(h 0) ,(h 1)) tot))
						(w (λ (p) `(Lsyl ,p anl)))
						(img (mp* '(!! sxc_p4_imageB k a c) (w '(La1i sxc_hypCv)) (w `(sylc c_p4c_E__at_cv_eqTy ,(h 0) ,(h 1))) (w nT)
							(w `(sylc c_p4c_DV__at_cv_eqTy ,(h 0) ,(h 1))) (w (h 1)) (w sz) (w tot) (w len) (w (h 2)) (w (h 3))
							(w (h 4)) (w `(sylc sxpb_blobNh ,(h 1) ,(h 5))) 'anr))
						(ic `(exp ,(mp* 'sxc_p4c_imageCv (w tot) img))))
					(mp* 'sxc_p4c_compileCv (h 1) nT tot ic (h 6))))))
		# the cell relation is functional under `p4c_src` (`p4cS_dcFun`): one cell is the only one
		(theorem F sxc_dcU ((L D C V class) (bound c set))
			#"p4c_src L D -> pNat C -> ws_isSet V -> p4c_dcell L D C V -> A. c (p4c_dcell L D C c <-> c = V)"
			(curried 4 (λ (h)
				(lets ((u2 (λ (p) `(Lsyl ,p (Lsyl anl anl))))
						(U `(!! iald v (!! iald w (exp (exp ,(mp* 'p4cS_dcFun (u2 (h 0)) (u2 (h 1)) '(Lsyl anr anl) 'anr))))))
						(e '(bi2i mSetEq)) (b '(La1i biid)) (q '(La1i mEqId))
						(g1 `(!! get v (bi1d (!! aleqd w (imeqd (Lsyl sxbd_dcCong ,e) (imeqd ,b (Teqeqd ,e ,q)))))))
						(g2 `(!! get w (bi1d (imeqd ,b (imeqd (Lsyl sxbd_dcCong ,e) (Teqeqd ,q ,e))))))
						(inst `(Lsyl ,g2 (Lsyl ,g1 ,(u2 U))))
						(to `(exp (!! opsUse a (Lsyl ,(h 2) anl)
							,(tr `(Lmpd (mpbird (Lsyl sxbd_dcCong anr) ,(u2 (h 3))) (Lmpd (Lsyl anr anl) ,inst)) 'anr))))
						(fro `(exp (mpbird (Lsyl sxbd_dcCong anr) (Lsyl ,(h 3) anl)))))
					`(!! iald c (ibid ,to ,fro))))))
		# at the invocation: wave 2's `sxbv_dvCellTop` and bsz's `sxz_blk` give the cells, `c_r34_blocks` the block typing
		(define Lo "(sxb_gl (sxb_blkG sxb_codeG) X1)")
		(define Do "(sxb_data (sxb_cvG sxb_codeG) X2)")
		(define r34-hs "sx_isc_Module M -> sx_isc_Seq sxt_Nat A -> sx_isNat B -> sx_isNat K -> X2 = c_r34_data M A B K -> c_r34_blocks M = sx_Some X1 -> ")
		(define (r34-blk h) (mp* 'sxbv_blkTy (h 0) (h 5)))
		(define (r34-dat h) `(mpbird (Lsyl sx_indCong ,(h 4)) ,(mp* 'c_r34_dataTy (h 0) (h 1) (h 2) (h 3))))
		(theorem F sxc_cellsTop ((M A B K X2 X1 class) (bound k a c set))
			(string-append r34-hs "p4c_src " Lo " " Do " -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len (c_p4c_DV__at_cv_eq X1 X2))) -> "
				"A. c (p4c_dcell " Lo " " Do " (natv k) c <-> c = natv (list_nth_or (c_p4c_DV__at_cv_eq X1 X2) k sx_Z)))")
			(with-dummies (z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19) (curried 7 (λ (h)
				(lets ((w2 (λ (p) `(Lsyl ,p (Lsyl anl anl))))
						(blk (w2 (r34-blk h)))
						(nK '(Lsyl anr anl))
						(bs `(!! iald a (exp (exp ,(mp* '(!! sxz_blk c sxt_c_CodeValSized (La1i sxw_cvSet)) (w2 (r34-blk h)) nK 'anr)))))
						(nth `(Lsyl sx_isNat_elE ,(mp* 'list_nth_orTy (mp* 'c_p4c_DV__at_cv_eqTy blk (w2 (r34-dat h))) nK
							'(La1i (ax_mp sx_isNat_Z sx_isNat_el)) '(La1i sxt_NatSized))))
						(cell (mp* 'sxbv_dvCellTop (w2 (h 0)) (w2 (h 1)) (w2 (h 2)) (w2 (h 3)) (w2 (h 4)) (w2 (h 5)) (w2 bs) nK 'anr)))
					`(!! iald k (exp (exp ,(mp* 'sxc_dcU (w2 (h 6)) `(Lsyl natvNat ,nK) `(Lsyl ws_natSet (Lsyl natvNat ,nth)) cell)))))))))
		(theorem F pub sxc_p4c_compileTop ((M A B K X2 X1 class) (bound k a c set))
			(string-append r34-hs "A. k (word_below (p4c_total " Lo ") k -> x_at (p4c_E " Lo " " Do ") k = "
				"bk_at (sxb_irl sxb_bytesG (c_p4c_E__at_cv_eq X1 X2)) k) -> sxpb_hOk X2 -> p4c_src " Lo " " Do
				" -> sxc_out (c_p4c_compile__at_cv_eq X1 X2) = p4c_compile " Lo " " Do)
			(with-dummies (z1 z2 z3 z4 z5) (curried 9 (λ (h)
				(lets ((blk (r34-blk h)) (dat (r34-dat h))
						(cells (mp* '(!! sxc_cellsTop k a c) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 8)))
						(len (mp* 'sxbd_dvLen blk dat `(Lsyl sxbv_nt ,dat) `(Lsyl sxbv_nc ,dat))))
					(mp* '(!! sxc_p4c_compileC k a c) blk dat (h 6) len cells (h 7) (h 8)))))))))
