# Transpiled once from R3.1.3/backend/packedWriter.mm1 at 53d8059; this is the source
(define-library (R3.1.3 backend packedWriter)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 backend packed) F) R3.1.3/backend/packed:)
		(only (R3.1.3 stagebe R3.2.3 bk image) iElfPf)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat))
	(export F p4_patchPf)
	(begin
		(define F (unit "R3.1.3/backend/packedWriter"))
		(import-unit F R3.1.3/backend/packed:F)
		(theorem F pub p4_blobSeq ((D class))
			#"p4_heapOk D -> bytes_seq (p4_blob D (p4_nh D)) (p4_prefix D (p4_nh D))"
			(mm1-proof
				(let*
					((CONG
							'(imeqd (oreqd word_ltCongL Teqeq1)
								(bitrd (Lsyl wrW_seqCongM p4_blobCong) (Lsyl xSqCong p4_prefixCong))))
						(Gp '(Lsyl anl anll)) (ny '(Lsyl anr anll)))
					(let*
						((YLT
								(list 'Lmpd 'anr (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (list 'Lsyl ny 'anl) (list 'Lsyl 'ordLtSuccSelf (list 'Lsyl ny 'anl)) 'anr)) (list 'exp (list 'mpbid '(Lsyl ordLtCongR anr) (list 'Lsyl 'ordLtSuccSelf (list 'Lsyl ny 'anl))))))))
						(let*
							((IH (list 'Lmpd (list 'orld YLT) 'anlr))
								(SY (list 'Lmpd (list 'iand (list 'Lsyl 'bkS_Tfin ny) YLT) (list 'Lsyl '(!! eal y9) (list 'Lsyl 'anr Gp)))))
							(let*
								((W (list 'mEqTrd (list 'Lsyl 'xi_sumSucc ny) (list 'Taddeq2d (list 'p4_lenAtD (list 'Lsyl 'bytes_nat SY))))) (BASE '(La1i (La1i (mpbir (wrW_seqCongM p4_blobZero) (mpbir (xSqCong p4_prefixZero) bytes_emptySeq))))))
								(let* ((BODY (list 'mpbird (list 'Lsyl 'wrW_seqCongM (list 'p4_blobSucc ny SY)) (list 'mpbird (list 'Lsyl 'xSqCong W) (list 'sylc 'bytes_catSeq IH SY))))) (refine (list 'Lmpd '(orrd (La1i mEqId)) (list 'Lmpd '(La1i bkL_lenNat) (list '!! 'interpIndD 'x9 'y9 CONG CONG CONG CONG BASE (list 'exp (list 'exp BODY)))))))))))))
		(def F p4_slotsLen ((T class)) class #"pMul bk_ten T")
		(def F p4_cellsLen ((D class)) class #"pMul u8 (bk_ncells (p4_old D))")
		(def F p4_oldLen ((T D class)) class #"pAdd (p4_slotsLen T) (p4_cellsLen D)")
		(def F p4_oldBody ((E T V D class)) class
			#"bytes_cat (xg_pre E T) (p4_slotsLen T) (xg_dpre V (bk_ncells (p4_old D)))")
		(def F p4_body ((E T V D class)) class
			#"bytes_cat (p4_oldBody E T V D) (p4_oldLen T D) (p4_blob D (p4_nh D))")
		(def F p4_bodyLen ((T D class)) class #"pAdd (p4_oldLen T D) (p4_prefix D (p4_nh D))")
		(def F p4_entryEnd () class #"pAdd x_elf78 x_lenMov")
		(def F p4_hstart ((T D R class)) class #"pAdd p4_entryEnd (pAdd (p4_oldLen T D) (p4_prefix D R))")
		(def F p4_extent ((T D class)) class #"p4_hstart T D (p4_nh D)")
		(def F p4_image ((E T V D class)) class #"bk_patch (wr_image bk_T0 bk_Z0 bk_Z0 u1 (p4_body E T V D))")
		(def F p4_parts ((E T V D class)) wff
			#"(pNat T /\ r34w_slotsOk E T) /\ (r34w_cellsW V (bk_ncells (p4_old D)) /\ p4_heapOk D)")
		(def F p4_layout ((E T V D class)) wff #"p4_parts E T V D /\ paLT (x_addr (p4_extent T D)) u80000000")
		(theorem F p4_oldCountNat ((D class)) #"pNat (bk_ncells (p4_old D))"
			(with-dummies (aux1 aux2 aux3) '(pAddNat tu40 (pMulNat bkL_lenNat pTheNat))))
		(theorem F p4_slotsSeq ((E T V D class)) #"p4_parts E T V D -> bytes_seq (xg_pre E T) (p4_slotsLen T)"
			'(r34w_preSeq anlr anll))
		(theorem F p4_cellsSeq ((E T V D class))
			#"p4_parts E T V D -> bytes_seq (xg_dpre V (bk_ncells (p4_old D))) (p4_cellsLen D)"
			'(r34w_dpreSeq
				(!! iald y9 @ exp @ Lmpd (Lmpd anr (Lsyl (!! eal y9) (Lsyl anrl anl)))
					(exp @ sylc wr_le64Seq (Lsyl anl anr) (Lsyl anr anr))) (La1i p4_oldCountNat)))
		(theorem F p4_oldSeq ((E T V D class))
			#"p4_parts E T V D -> bytes_seq (p4_oldBody E T V D) (p4_oldLen T D)"
			'(sylc bytes_catSeq p4_slotsSeq p4_cellsSeq))
		(theorem F pub p4_bodySeq ((E T V D class))
			#"p4_parts E T V D -> bytes_seq (p4_body E T V D) (p4_bodyLen T D)"
			'(sylc bytes_catSeq p4_oldSeq (Lsyl p4_blobSeq anrr)))
		(theorem F p4_off1 () #"wr_off bk_T0 u1 = x_lenMov"
			'(Teqtr (wrW_offCong Tb10)
				(Teqtr (wr_offSucc pZeroNat)
					(Teqtr (pAddEq wr_offZero (wr_insLenMov bkI_notSys)) (Tadd01 bkL_tenNat)))))
		(theorem F p4_hdrNat () #"pNat p4_entryEnd"
			'(pAddNat x_elf78Nat bkL_tenNat))
		(theorem F p4_extentNat ((E T V D class)) #"p4_parts E T V D -> pNat (p4_extent T D)"
			'(sylc pAddNat (La1i p4_hdrNat) (Lsyl bytes_nat p4_bodySeq)))
		(theorem F pub p4_size ((E T V D class))
			#"p4_parts E T V D -> wr_size bk_T0 u1 (p4_body E T V D) = p4_extent T D"
			'(mEqTrd (Taddeq2d (Taddeqd (La1i p4_off1) (Lsyl x_seqLength p4_bodySeq)))
				(opsSym (Daddass (La1i x_elf78Nat) (La1i bkL_tenNat) (Lsyl bytes_nat p4_bodySeq)))))
		(theorem F pub p4_writerOk ((E T V D class))
			#"p4_layout E T V D -> wr_ok bk_T0 bk_Z0 bk_Z0 u1 (p4_body E T V D)"
			(let* ((ns '(Lsyl p4_extentNat anl)))
				(let*
					((LE
							(list 'mpbid
								(list 'oreqd (list 'Lsyl 'ordLtCongR (list 'Daddcom ns '(La1i tu400000))) (list 'Lsyl 'Teqeq2 (list 'Daddcom ns '(La1i tu400000))))
								(list 'sylc 'bkL_addLe ns '(La1i tu400000)))))
					(list 'iand '(La1i (iani r34w_list (mt Teqcom bkM_ne01)))
						(list 'iand '(Lsyl x_seqView (Lsyl p4_bodySeq anl))
							(list 'mpbird '(Lsyl word_ltCongL (Lsyl p4_size anl))
								(list 'bkS_Tsyl3 'ordTrans ns (list 'bkS_Tsyl3 'bkL_leLt ns LE 'anr) '(La1i (ax_mp tu80000000 ordLtSuccSelf)))))))))
		(theorem F p4_raw68 ((P class))
			#"wr_ok bk_T0 bk_Z0 bk_Z0 u1 P -> paLT (Tb0 (Tb0 (Tb1 u8))) (wr_size bk_T0 u1 P)"
			(list 'Lmpd (list 'La1i (bkM-lt 68 120))
				(list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68)) '(sylc pAddNat wrW_offNNat wrW_lenNat))))
		(theorem F p4_rawSeq ((P class))
			#"wr_ok bk_T0 bk_Z0 bk_Z0 u1 P -> bytes_seq (bk_patch (wr_image bk_T0 bk_Z0 bk_Z0 u1 P)) (wr_size bk_T0 u1 P)"
			'(sylc bkI_pSeq wr_imageSeq p4_raw68))
		(theorem F p4_rawLen ((P class))
			#"wr_ok bk_T0 bk_Z0 bk_Z0 u1 P -> x_len (bk_patch (wr_image bk_T0 bk_Z0 bk_Z0 u1 P)) = wr_size bk_T0 u1 P"
			'(Lsyl x_seqLength p4_rawSeq))
		# The segment patch proof only uses writer acceptance, sequence and length; its ELF field offsets do not depend on P
		(define (p4_patchPf e)
			(if (mm1-pair? e) (map p4_patchPf e)
				(if (mm1-equal? e 'bkI_wok) 'Lid
					(if (mm1-equal? e 'bkI_len) 'p4_rawLen (if (mm1-equal? e 'bkI_seq) 'p4_rawSeq e)))))
		(theorem F p4_rawElf ((P class))
			#"wr_ok bk_T0 bk_Z0 bk_Z0 u1 P -> a64_elf (bk_patch (wr_image bk_T0 bk_Z0 bk_Z0 u1 P))"
			(mm1-proof (tac-bind (iElfPf) (lambda (%v1) (tac-return (p4_patchPf %v1))))))
		(theorem F pub p4_imageElf ((E T V D class)) #"p4_layout E T V D -> a64_elf (p4_image E T V D)"
			'(Lsyl p4_rawElf p4_writerOk))
		(theorem F pub p4_exact ((E T V D class))
			#"p4_layout E T V D -> bytes_seq (p4_image E T V D) (p4_extent T D)"
			'(mpbid (Lsyl xSqCong (Lsyl p4_size anl)) (Lsyl p4_rawSeq p4_writerOk)))
		(theorem F pub p4_imageLen ((E T V D class))
			#"p4_layout E T V D -> x_len (p4_image E T V D) = p4_extent T D"
			'(Lsyl x_seqLength p4_exact))))
