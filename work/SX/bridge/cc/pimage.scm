# Wave 4c: `p4c_image` at E's `cv-eq` instance from the image bridge of `c_p4_image` (sx-bytes' `sxc_p4_image`, a
# premise here), and `p4c_compile` from it
(define-library (SX bridge cc pimage)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(SX bridge nat tac)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-lemma bkLc-cong)
		(prefix (only (SX bridge cc image) F) SX/bridge/cc/image:)
		(prefix (only (SX bridge cc wrcong) F sxc-wr-tab) SX/bridge/cc/wrcong:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/pimage"))
		(import-unit F SX/bridge/cc/image:F)
		(import-unit F SX/bridge/cc/wrcong:F)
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
				(mp* 'sxc_p4c_compileCv (h 0) (h 1) (h 2) `(Lsyl ax_1 ,(mp* 'sxc_p4c_imageCv (h 2) (h 3))) (h 4)))))))
