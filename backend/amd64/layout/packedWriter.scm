# Transpiled once from R3.1.3/backend/packedWriter.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout packedWriter)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout packed) F) backend/amd64/layout/packed:)
		(prefix (only (backend amd64 layout sys) F) backend/amd64/layout/sys:)
		(only (backend amd64 block image) iElfPf)
		(only (model amd64 mem sem) bkM-lt bkM-nat))
	(export F p4_patchPf)
	(begin
		(define F (unit "backend/amd64/layout/packedWriter"))
		(import-unit F backend/amd64/layout/packed:F)
		(import-unit F backend/amd64/layout/sys:F)
		(theorem F p4_dlenCong ((D Xc Yc class)) #"Xc = Yc -> p4_dlen D Xc = p4_dlen D Yc" '(Lsyl bkR_len p4_hbytesCong))
		(theorem F p4_dlenAt ((D class) (i set)) #"x_at (p4_dlens D) i = p4_dlen D i"
			'(xi_xatSet (!! eximi e anr p4_dlenNat) @ !! ax_gen c @ !! relationAt r s @ exp @ Teqeqd
				(Lsyl (bi2i mSetEq) anr) (Lsyl p4_dlenCong (Lsyl (bi2i mSetEq) anl))))
		(theorem F p4_cases ((D class)) #"p4_heapOk D -> p4_nh D = mz \/ p4_nh D = u1"
			(with-dummies (aux1)
				'(Lmpd (bkS_Tsyl3 xi_ltSuccOr (La1i bkL_lenNat) (La1i tu1) (mpbird (La1i (ordLtCongR wrW_s1)) anrl)) @ eord
					(exp @ Lsyl orr anr) (exp @ Lsyl orl @ sylc bkL_lt1 (La1i bkL_lenNat) anr))))
		# The one heap case, after `z = 0`: `p4_nh D = ms z`, and heap `z`'s conditions
		(define p4w-nz '(Lsyl indNatCv (Lsyl anl anr)))
		(define p4w-nh '(mEqTrd (Lsyl anr anl) (mEqTrd (La1i Tb10) (Tsuceqd (opsSym (Lsyl anr anr))))))
		(define p4w-f
			`(Lmpd (iand (Lsyl anl anr) (mpbird (Lsyl ordLtCongR ,p4w-nh) (Lsyl ordLtSuccSelf ,p4w-nz)))
				(Lsyl (!! eal z) (Lsyl anrr anll))))
		(define p4w-ln `(Lsyl anr ,p4w-f))
		(define p4w-p0 '(mEqTrd (Lsyl p4_prefixCong (Lsyl anr anr)) (La1i p4_prefixZero)))
		(define p4w-s0 '(mEqTrd (Lsyl xi_sCong (Lsyl anr anr)) (La1i xi_sumZero)))
		(theorem F pub p4_blobSeq ((D class))
			#"p4_heapOk D -> bytes_seq (p4_blob D (p4_nh D)) (p4_blobLen D)"
			(let* ((cong (λ (e) `(bitrd (Lsyl wrW_seqCongM (Lsyl p4_blobCong ,e)) (Lsyl xSqCong (Lsyl xi_sCong ,e)))))
					(sq `(Lsyl anl ,p4w-f))
					(step `(p4_blobSucc ,p4w-nz ,sq ,p4w-ln))
					(seqz `(mpbird (bitrd (Lsyl wrW_seqCongM (mEqTrd (Lsyl p4_blobCong (Lsyl anr anr)) (La1i p4_blobZero)))
						(Lsyl xSqCong ,p4w-p0)) (La1i bytes_emptySeq)))
					(len `(mEqTrd (Lsyl Taddeq1 (mEqTrd ,p4w-p0 (opsSym ,p4w-s0)))
						(opsSym (mEqTrd (Lsyl xi_sumSucc ,p4w-nz) (Taddeq2d (La1i p4_dlenAt)))))))
				`(Lmpd p4_cases @ eord
					(exp @ mpbird ,(cong 'anr) (La1i (mpbir (wrW_seqCongM p4_blobZero) (mpbir (xSqCong xi_sumZero) bytes_emptySeq))))
					(exp @ !! opsUseNat z (La1i pZeroNat) @ mpbird ,(cong p4w-nh)
						(mpbird (bitrd (Lsyl wrW_seqCongM ,step) (Lsyl xSqCong (opsSym ,len))) (sylc bytes_catSeq ,seqz ,sq))))))
		# The heaps' octets in the image are no more than their lengths
		(theorem F pub p4_blobLe ((D class))
			#"p4_heapOk D -> ~ paLT (p4_prefix D (p4_nh D)) (p4_blobLen D)"
			(let* ((nl `(Lsyl anl ,p4w-ln))
					(e1 `(mEqTrd (Lsyl p4_prefixCong ,p4w-nh) (mEqTrd (Lsyl xi_sumSucc ,p4w-nz)
						(mEqTrd (Taddeqd ,p4w-p0 (p4_lenAtD ,nl)) (Dadd01 ,nl)))))
					(e2 `(mEqTrd (Lsyl xi_sCong ,p4w-nh) (mEqTrd (Lsyl xi_sumSucc ,p4w-nz)
						(mEqTrd (Taddeqd ,p4w-s0 (La1i p4_dlenAt)) (Dadd01 (La1i p4_dlenNat)))))))
				`(Lmpd p4_cases @ eord
					(exp @ mpbird
						(noteqd (bitrd (Lsyl word_ltCongL (mEqTrd (Lsyl p4_prefixCong anr) (La1i p4_prefixZero)))
							(Lsyl ordLtCongR (mEqTrd (Lsyl xi_sCong anr) (La1i xi_sumZero)))))
						(La1i (ordIrrefl pZeroNat)))
					(exp @ !! opsUseNat z (La1i pZeroNat) @ mpbird
						(noteqd (bitrd (Lsyl word_ltCongL ,e1) (Lsyl ordLtCongR ,e2))) (Lsyl anr ,p4w-ln)))))
		(def F p4_slotsLen ((T class)) class #"pMul bk_ten T")
		(def F p4_cellsLen ((D class)) class #"pMul u8 (bk_ncells (p4_old D))")
		(def F p4_oldLen ((T D class)) class #"pAdd (p4_slotsLen T) (p4_cellsLen D)")
		(def F p4_oldBody ((E T V D class)) class
			#"bytes_cat (xg_pre E T) (p4_slotsLen T) (xg_dpre V (bk_ncells (p4_old D)))")
		(def F p4_body ((E T V D class)) class
			#"bytes_cat (p4_oldBody E T V D) (p4_oldLen T D) (p4_blob D (p4_nh D))")
		(def F p4_bodyLen ((T D class)) class #"pAdd (p4_oldLen T D) (p4_blobLen D)")
		(def F p4_entryEnd () class #"pAdd x_elf78 x_lenMov")
		(def F p4_hstart ((T D R class)) class #"pAdd p4_entryEnd (pAdd (p4_oldLen T D) (p4_prefix D R))")
		# One past the last heap octet
		(def F p4_extent ((T D class)) class #"p4_hstart T D (p4_nh D)")
		# One past the last octet of the file
		(def F p4_fileEnd ((T D class)) class #"pAdd p4_entryEnd (p4_bodyLen T D)")
		# The startup's mappings start at the first page boundary from the end of the file
		(def F p4_ma ((T D class)) class #"x_addr (x_pageUp (p4_fileEnd T D))")
		# The reservation's length: an offset in the image past every heap grown to its most, so from `p4_ma`, which is past
		# the image's start, it reaches further
		(def F p4_rend ((T D class)) class #"pAdd (p4_hstart T D mz) (p4_maxSum D)")
		# The reservation is a word and holds the commit of `p4_extent` octets
		(def F p4_resOk ((T D class)) wff #"x_word (p4_rend T D) /\ ~ paLT (p4_rend T D) (p4_extent T D)")
		# The length of memory after the startup
		(def F p4_mlen ((T D class)) class #"pAdd (x_pageUp (p4_fileEnd T D)) (x_pageUp (p4_extent T D))")
		(def F p4_eUd2 () class #"bk_e2 x_escape x_ud2b")
		# Startup slot `Q` is `E`: reserve `p4_rend` octets at `p4_ma` (rax 9, rdi, rsi, rdx, r10, r9); rcx is the address
		# minus the result, 0 on success, which jumps over a `ud2`; commit `p4_extent` of them (rdi, r9 kept); clear r11,
		# which the call leaves as any word, so that block 0 starts from 1 bank; check alike, to block 0 or a `ud2`
		(def F p4_st ((T D Q E class)) wff
			#"((Q = mz /\ E = bk_eMovI x_rax x_mmapNr) \/ (Q = u1 /\ E = bk_eMovI x_rdi (p4_ma T D)) \/ (Q = u2 /\ E = bk_eMovI x_rsi (p4_rend T D)) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rdx mz) \/ (Q = u4 /\ E = bk_eMovI x_r10 x_mapReserve) \/ (Q = Tb1 u2 /\ E = bk_eMovI x_r9 mz) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eSys)) \/ ((Q = Tb1 (Tb1 u1) /\ E = bk_eMovI x_rcx (p4_ma T D)) \/ (Q = u8 /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 u4 /\ E = bk_eJrcxz (Tb0 (Tb1 u4))) \/ (Q = Tb0 (Tb1 u2) /\ E = p4_eUd2)) \/ ((Q = Tb1 (Tb1 u2) /\ E = bk_eMovI x_rax x_mmapNr) \/ (Q = Tb0 (Tb0 (Tb1 u1)) /\ E = bk_eMovI x_rsi (p4_extent T D)) \/ (Q = Tb1 (Tb0 (Tb1 u1)) /\ E = bk_eMovI x_rdx x_protRW) \/ (Q = Tb0 (Tb1 (Tb1 u1)) /\ E = bk_eMovI x_r10 x_mapCommit) \/ (Q = Tb1 (Tb1 (Tb1 u1)) /\ E = bk_eSys)) \/ ((Q = u10 /\ E = bk_eMovI x_r11 mz) \/ (Q = Tb1 u8 /\ E = bk_eMovI x_rcx (p4_ma T D)) \/ (Q = Tb0 (Tb1 u4) /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 (Tb1 u4) /\ E = bk_eJrcxz (Tb0 (Tb1 u4))) \/ (Q = Tb0 (Tb0 (Tb1 u2)) /\ E = p4_eUd2))")
		(def F p4_image ((E T V D class)) class #"bk_patch (wr_image bk_T0 bk_Z0 bk_Z0 u1 (p4_body E T V D))")
		(def F p4_parts ((E T V D class)) wff
			#"(pNat T /\ r34w_slotsOk E T) /\ (r34w_cellsW V (bk_ncells (p4_old D)) /\ p4_heapOk D)")
		(def F p4_layout ((E T V D class)) wff #"p4_parts E T V D /\ (paLT (x_addr (p4_extent T D)) u80000000 /\ p4_resOk T D)")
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
		(theorem F p4_addNlt
			((G wff) (A B C class) (bound k set) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(h #"G -> ~ paLT A B"))
			#"G -> ~ paLT (pAdd C A) (pAdd C B)"
			(let* ((nk '(Lsyl indNatCv (Lsyl anl anr))) (ncb '(sylc pAddNat (Lsyl nc anll) (Lsyl nb anll)))
					(e `(mEqTrd (Daddass (Lsyl nc anll) (Lsyl nb anll) ,nk) (Taddeq2d (Lsyl anr anr)))))
				`(Lmpd (sylc word_compare na nb) @ eord
					(exp @ !! opsUse k anr @ sylc bkP4_leN ,ncb
						(mpbid (oreqd (Lsyl ordLtCongR ,e) (Lsyl Teqeq2 ,e)) (sylc bkL_addLe ,ncb ,nk)))
					(exp @ sylc absurd (Lsyl h anl) anr))))
		(theorem F p4_hdrNat () #"pNat p4_entryEnd"
			'(pAddNat x_elf78Nat bkL_tenNat))
		(theorem F p4_extentNat ((E T V D class)) #"p4_parts E T V D -> pNat (p4_extent T D)"
			'(sylc pAddNat (La1i p4_hdrNat) (sylc pAddNat (Lsyl bytes_nat p4_oldSeq) (La1i bkS_sumNat))))
		(theorem F p4_fileNat ((E T V D class)) #"p4_parts E T V D -> pNat (p4_fileEnd T D)"
			'(sylc pAddNat (La1i p4_hdrNat) (Lsyl bytes_nat p4_bodySeq)))
		(theorem F pub p4_fileLe ((E T V D class))
			#"p4_parts E T V D -> ~ paLT (p4_extent T D) (p4_fileEnd T D)"
			'(!! p4_addNlt aux1 (sylc pAddNat (Lsyl bytes_nat p4_oldSeq) (La1i bkS_sumNat))
				(sylc pAddNat (Lsyl bytes_nat p4_oldSeq) (La1i bkS_sumNat)) (La1i p4_hdrNat)
				(!! p4_addNlt aux2 (La1i bkS_sumNat) (La1i bkS_sumNat) (Lsyl bytes_nat p4_oldSeq) (Lsyl p4_blobLe anrr))))
		(theorem F p4_off1 () #"wr_off bk_T0 u1 = x_lenMov"
			'(Teqtr (wrW_offCong Tb10)
				(Teqtr (wr_offSucc pZeroNat)
					(Teqtr (pAddEq wr_offZero (wr_insLenMov bkI_notSys)) (Tadd01 bkL_tenNat)))))
		(theorem F pub p4_size ((E T V D class))
			#"p4_parts E T V D -> wr_size bk_T0 u1 (p4_body E T V D) = p4_fileEnd T D"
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
								`(bkS_Tsyl3 ordTrans (Lsyl p4_fileNat anl)
									(bkS_Tsyl3 bkL_leLt (Lsyl p4_fileNat anl)
										(Lmpd (sylc xi_tri ,ns (Lsyl p4_fileNat anl)) @ eord
											(eord (exp @ Lsyl orr anr) (exp @ Lsyl orl anr))
											(exp @ sylc absurd (Lsyl p4_fileLe anll) anr))
										(bkS_Tsyl3 bkL_leLt ,ns ,LE anrl))
									(La1i (ax_mp tu80000000 ordLtSuccSelf)))))))))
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
			#"p4_layout E T V D -> bytes_seq (p4_image E T V D) (p4_fileEnd T D)"
			'(mpbid (Lsyl xSqCong (Lsyl p4_size anl)) (Lsyl p4_rawSeq p4_writerOk)))
		(theorem F pub p4_imageLen ((E T V D class))
			#"p4_layout E T V D -> x_len (p4_image E T V D) = p4_fileEnd T D"
			'(Lsyl x_seqLength p4_exact))))
