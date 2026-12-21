# Bridge of the packed image: `c_p4_image` is `p4_image`, the patched writer image of the body, by the writer's congruences
(define-library (bootstrap sx-compiler bridge p4img)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode bridge) sxb-natv)
		(only (bootstrap sx-compiler decode bytes) sxb-proj sxb-exps)
		(prefix (only (bootstrap sx-compiler bridge patchimg) F) bootstrap/sx-compiler/bridge/patchimg:)
		(prefix (only (bootstrap sx-compiler bridge p4byte) F) bootstrap/sx-compiler/bridge/p4byte:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/p4img"))
		(import-unit F bootstrap/sx-compiler/bridge/patchimg:F)
		(import-unit F bootstrap/sx-compiler/bridge/p4byte:F)
		(define refl '(La1i mEqId))
		(define (appl th ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'sylc th (car ps) (cadr ps)) (cddr ps)))
		# the writer's defs are congruent in every argument
		(theorem F sxpi_atM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ aneq2d sxwp_atCong))
		(theorem F sxpi_atD ((G wff) (A B I J class) (h #"G -> A = B") (k #"G -> I = J")) #"G -> x_at A I = x_at B J"
			'(mEqTrd (Lsyl sxpi_atM h) (Lsyl x_atCong k)))
		(theorem F sxpi_sysD ((G wff) (A B I J class) (h #"G -> A = B") (k #"G -> I = J")) #"G -> (wr_sys A I <-> wr_sys B J)"
			'(Teqeqd (sxpi_atD h k) (La1i mEqId)))
		(theorem F sxpi_insLenD ((G wff) (A B I J class) (h #"G -> A = B") (k #"G -> I = J")) #"G -> wr_insLen A I = wr_insLen B J"
			'(wrCode_iteCong (sxpi_sysD h k) (La1i mEqId) (La1i mEqId)))
		(theorem F sxpi_stepM ((A B class)) #"A = B -> wr_offStep A = wr_offStep B"
			'(!! wrCode_relCong s t @ !! exeqd j @ !! exeqd o @ !! exeqd m @ !! exeqd p @ aneq2d @ aneq2d @ Teqeqd (La1i mEqId)
				@ sylc pAddEq (La1i mEqId) @ sxpi_insLenD Lid (La1i mEqId)))
		(theorem F sxpi_edge ((R S class) (a b set)) #"R = S -> (iterEdge a b R <-> iterEdge a b S)" '(!! exeqd p @ aneq2d bCEval))
		(theorem F sxpi_foldM ((R S class) (z n v set)) #"R = S -> (foldVal z R n v <-> foldVal z S n v)"
			(with-dummies (aux1)
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq2d @ !! aleqd n1 @ !! aleqd m1 @ !! aleqd v1
					@ !! aleqd w1 @ imeq2d @ imeq2d @ imeq1d sxpi_edge)))
		(theorem F sxpi_offM ((A B K class)) #"A = B -> wr_off A K = wr_off B K"
			'(!! mAbsCond i @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @ aneq2d @ aneq2d
				@ Lsyl sxpi_foldM sxpi_stepM))
		(theorem F sxpi_offD ((G wff) (A B I J class) (h #"G -> A = B") (k #"G -> I = J")) #"G -> wr_off A I = wr_off B J"
			'(mEqTrd (Lsyl sxpi_offM h) (Lsyl wrCode_offCong k)))
		(theorem F sxpi_ripD ((G wff) (A B I J class) (h #"G -> A = B") (k #"G -> I = J")) #"G -> wr_rip A I = wr_rip B J"
			'(sylc pAddEq (La1i mEqId) (sylc pAddEq (La1i mEqId) (sxpi_offD h k))))
		(theorem F sxpi_immD ((G wff) (T T2 V V2 F F2 N N2 K K2 class)
				(hT #"G -> T = T2") (hV #"G -> V = V2") (hF #"G -> F = F2") (hN #"G -> N = N2") (hK #"G -> K = K2"))
			#"G -> wr_imm T V F N K = wr_imm T2 V2 F2 N2 K2"
			'(sylc pAddEq (sxpi_atD hV hK) (sylc pMulEq (sxpi_atD hF hK) (sxpi_ripD hT hN))))
		(theorem F sxpi_encD ((G wff) (T T2 V V2 F F2 N N2 K K2 class)
				(hT #"G -> T = T2") (hV #"G -> V = V2") (hF #"G -> F = F2") (hN #"G -> N = N2") (hK #"G -> K = K2"))
			#"G -> wr_enc T V F N K = wr_enc T2 V2 F2 N2 K2"
			'(wrCode_iteCong (sxpi_sysD hT hK) (La1i mEqId) (wrCode_movCong (sxpi_atD hT hK) (sxpi_immD hT hV hF hN hK))))
		(theorem F sxpi_codeD ((G wff) (T T2 V V2 F F2 N N2 M M2 class)
				(hT #"G -> T = T2") (hV #"G -> V = V2") (hF #"G -> F = F2") (hN #"G -> N = N2") (hM #"G -> M = M2"))
			#"G -> wr_code T V F N M = wr_code T2 V2 F2 N2 M2"
			'(!! wrCode_relCong i b @ !! exeqd k @ aneqd (aneq2d (Lsyl ordLtCongR hM)) @ !! exeqd j
				@ aneqd (Teqeqd (sylc pAddEq (sxpi_offD hT (La1i mEqId)) (La1i mEqId)) (La1i mEqId))
				@ Lsyl sxwp_atCong @ sxpi_encD hT hV hF hN (La1i mEqId)))
		(theorem F sxpi_lenM ((A B class)) #"A = B -> x_len A = x_len B"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d wrCode_seqCongL))
		(theorem F sxpi_sizeD ((G wff) (T T2 N N2 D D2 class) (hT #"G -> T = T2") (hN #"G -> N = N2") (hD #"G -> D = D2"))
			#"G -> wr_size T N D = wr_size T2 N2 D2"
			'(sylc pAddEq (La1i mEqId) (sylc pAddEq (sxpi_offD hT hN) (Lsyl sxpi_lenM hD))))
		(theorem F sxpi_headerD ((G wff) (S S2 class) (h #"G -> S = S2")) #"G -> wr_header S = wr_header S2"
			'(wrCode_catCong (wrCode_catCong (La1i mEqId) (Lsyl wrCode_le64Cong h)) (wrCode_catCong (Lsyl wrCode_le64Cong h) (La1i mEqId))))
		(theorem F sxpi_imageD ((G wff) (T T2 V V2 F F2 N N2 D D2 class)
				(hT #"G -> T = T2") (hV #"G -> V = V2") (hF #"G -> F = F2") (hN #"G -> N = N2") (hD #"G -> D = D2"))
			#"G -> wr_image T V F N D = wr_image T2 V2 F2 N2 D2"
			'(sxn_syl3 ws_catEq (sxpi_headerD (sxpi_sizeD hT hN hD)) (La1i mEqId)
				(sxn_syl3 ws_catEq (sxpi_codeD hT hV hF hN hN) (sxpi_offD hT hN) hD)))
		(define (ix-eq ty br) `(La1i (mEqTr (ax_mp ,ty (!! sxb_bytesIx i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1 k1)) ,br)))
		(theorem F pub sxc_p4_image ((G T E V X1 X2 X3 X4 class) (bound k set))
			(string-append "sxc_hyp G T -> sx_isList (sxt_List sxt_Nat) X1 -> sx_isNat X2 -> sx_isList sxt_Nat X3 -> sx_isc_Data T X4 -> sxx_allSized T -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len X1)) -> x_at E (natv k) = sxb_bytes (c_bk_slot (list_nth_or X1 k sx_Nil))) -> "
				"paLT (natv X2) (ms (natv (list_len X1))) -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len X3)) -> x_at V (natv k) = natv (list_nth_or X3 k sx_Z)) -> "
				"paLT (natv (c_bk_ncells (c_p4_old X4))) (ms (natv (list_len X3))) -> "
				"sxb_bytes (c_p4_blob X4 (c_p4_nh X4)) = p4_blob (sxb_data G X4) (p4_nh (sxb_data G X4)) -> "
				"p4_parts E (natv X2) V (sxb_data G X4) -> sxb_bytes (c_p4_image X1 X2 X3 X4) = p4_image E (natv X2) V (sxb_data G X4)")
			(lets ((p (λ (k) (sxb-proj k 12)))
					(byte (appl 'sxc_p4_bodyByte (map p '(1 2 3 4 5 6 7 8 9 10 11 12))))
					(body (appl 'sxc_p4_body (map p '(1 2 3 4 5 6 7 8 9 10 11))))
					(t0 (ix-eq 'c_bk_T0Ty 'sxc_bk_T0)) (z0 (ix-eq 'c_bk_Z0Ty 'sxc_bk_Z0))
					(one `(La1i (ax_mp sx_isNat_Z ,(sxb-natv 1)))))
				(sxb-exps 11 (tr (appl 'sxc_bk_patchImage (list '(La1i c_bk_T0Ty) '(La1i c_bk_Z0Ty) '(La1i c_bk_Z0Ty) '(La1i (ax_mp sx_isNat_Z sx_isNat_B1)) byte))
					`(sylc sxwp_patEq (sxpi_imageD ,t0 ,z0 ,z0 ,one ,body) ,refl)))))))
