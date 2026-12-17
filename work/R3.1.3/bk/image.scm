(define-library (R3.1.3 bk image)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 bk inv) F) R3.1.3/bk/inv:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk encM) F) R3.1.3/stagebe/R3.2.3/bk/encM:)
		(prefix (only (R3.1.3 bk exec) F) R3.1.3/bk/exec:)
		(prefix (only (R3.1.3 bk heap) F) R3.1.3/bk/heap:)
		(prefix (only (R3.1.3 bk slots) F) R3.1.3/bk/slots:)
		(prefix (only (R3.1.3 backend refMem) F) R3.1.3/backend/refMem:)
		(prefix (only (R3.1.3 bk dcell) F) R3.1.3/bk/dcell:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk image) F) R3.1.3/stagebe/R3.2.3/bk/image:)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-c bkLc-cong)
		(prefix (only (R3.1.3 bk table) bkLc-tab) table:)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sCat sEexs sElim sUp)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE)
		(only (R3.1.3 stagebe R3.2.3 bk image) iUp iH iExps iApp iHas iNe iOr iElimN iShape iQE iU iMc))
	(export F)
	(begin
		(define F (unit "R3.1.3/bk/image"))
		(import-unit F R3.1.3/bk/inv:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/encM:F)
		(import-unit F R3.1.3/bk/exec:F)
		(import-unit F R3.1.3/bk/heap:F)
		(import-unit F R3.1.3/bk/slots:F)
		(import-unit F R3.1.3/backend/refMem:F)
		(import-unit F R3.1.3/bk/dcell:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/image:F)
		(define bkLc-tab table:bkLc-tab)
		# The image: the writer's octets, a sequence of the writer's size
		(def F local p4c_code ((L D class)) class #"p4_body (p4c_E L D) (p4c_total L) (p4c_DV L D) D")
		(theorem F p4cI_ESeq ((L D K class))
			#"p4c_ok L D -> pNat K -> paLT K (p4c_total L) -> bytes_seq (x_at (p4c_E L D) K) bk_ten"
			(let*
				((c (lambda (k) `(Lsyl ,(iH 3 k) anl))) (u (lambda (x) `(Lsyl ,x anl))) (src `(Lsyl anl ,(c 1)))
					(wj '(Lsyl anll (Lsyl anr anr))) (wM '(Lsyl anlr (Lsyl anr anr))) (wT '(Lsyl anrl (Lsyl anr anr))) (wq '(Lsyl anrr (Lsyl anr anr)))
					(KE `(mEqTrd (Lsyl x_atCong ,(u '(Lsyl anl anr))) ,(iApp 'p4c_EAt (u src) (u wj) (u wM) (u wT) (u wq) '(Lsyl anl anr)))))
				(iExps 3
					`(!! p4cS_idxCases j9 m9 t9 q9 ,(iH 3 2) ,(iH 3 3)
						(Lmpd ,(iApp 'p4cI_insEx (c 1) wj wM wT wq) ,(sElim '(e9) `(mpbird (Lsyl wrW_seqCongM ,KE) (Lsyl anr anr))))))))
		(theorem F p4cI_layout ((L D class)) #"p4c_ok L D -> p4_layout (p4c_E L D) (p4c_total L) (p4c_DV L D) D"
			(with-dummies (aux1) '(iand (iand (iand (La1i p4cL_totalNat) (!! iald y @ exp @ bkS_Tsyl3 p4cI_ESeq anl (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anr anr)))
					(iand (!! iald y @ exp @ sylc p4cS_dvW (Lsyl p4c_okLayout anl) (Lsyl indNatCv (Lsyl anl anr)))
						(Lsyl anl (Lsyl anl (Lsyl p4cL_srcHeaps anl))))) anr)))
		(theorem F p4cI_wok ((L D class)) #"p4c_ok L D -> wr_ok bk_T0 bk_Z0 bk_Z0 u1 (p4c_code L D)"
			'(Lsyl p4_writerOk p4cI_layout))
		(theorem F p4cI_lt68 ((L D class))
			#"p4c_ok L D -> paLT (Tb0 (Tb0 (Tb1 u8))) (wr_size bk_T0 u1 (p4c_code L D))"
			(list 'Lmpd (list 'La1i (bkM-lt 68 120))
				(list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68))
					'(sylc pAddNat (Lsyl wrW_offNNat p4cI_wok) (Lsyl wrW_lenNat p4cI_wok)))))
		(theorem F p4cI_seq ((L D class))
			#"p4c_ok L D -> bytes_seq (p4c_image L D) (wr_size bk_T0 u1 (p4c_code L D))"
			'(sylc bkI_pSeq (Lsyl wr_imageSeq p4cI_wok) p4cI_lt68))
		(theorem F p4cI_len ((L D class)) #"p4c_ok L D -> x_len (p4c_image L D) = wr_size bk_T0 u1 (p4c_code L D)"
			'(Lsyl x_seqLength p4cI_seq))
		(theorem F p4cI_X ((L D I class))
			#"~ I = Tb0 (Tb0 (Tb1 u8)) -> x_at (p4c_image L D) I = x_at (wr_image bk_T0 bk_Z0 bk_Z0 u1 (p4c_code L D)) I"
			'bkI_pX)
		# A memory that keeps the code agrees with the writer's image below the data, away from the patched octet
		(theorem F p4cI_mByte ((L D class) (m set) (Q B class))
			#"p4c_ok L D -> p4c_mem L D m -> pNat Q -> paLT Q (x_offset (p4c_ca L mz)) -> ~ Q = Tb0 (Tb0 (Tb1 u8)) -> x_fetch (wr_image bk_T0 bk_Z0 bk_Z0 u1 (p4c_code L D)) (x_addr Q) -> x_byte (wr_image bk_T0 bk_Z0 bk_Z0 u1 (p4c_code L D)) (x_addr Q) = B -> x_fetch m (x_addr Q) /\ x_byte m (x_addr Q) = B"
			(mm1-proof
				(let* ((h (lambda (k) (iUp 1 (iH 7 k)))))
					(let*
						((LEN (list 'mEqTrd (list 'Lsyl 'anlr (h 2)) (list 'Lsyl 'p4cI_len (h 1))))
							(qQ '(Lsyl anr anr)) (nq '(Lsyl indNatCv (Lsyl anl anr))))
						(let*
							((SEQ (list 'mpbid (list 'Lsyl 'xSqCong LEN) (list 'Lsyl 'anll (h 2))))
								(QLT (list 'mpbid (list 'bitrd (list 'Lsyl 'word_ltCongL (list 'Lsyl 'x_offsetAddr (h 3))) (list 'Lsyl 'ordLtCongR (list 'Lsyl 'wr_imageLen (list 'Lsyl 'p4cI_wok (h 1))))) (list 'Lsyl 'anr (list 'Lsyl 'anll (h 6)))))
								(MEMq (list 'Lmpd (list 'mpbird (list 'Lsyl 'word_ltCongL qQ) (h 4)) (list 'Lmpd nq (list 'Lsyl 'eal (list 'Lsyl 'anr (h 2)))))))
							(let*
								((XM (list 'mEqTrd (list 'Lsyl 'x_atCong (list 'opsSym qQ)) (list 'mEqTrd MEMq (list 'mEqTrd (list 'Lsyl 'x_atCong qQ) (list 'mEqTrd (list 'Lsyl 'p4cI_X (h 5)) (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atCong (list 'Lsyl 'x_offsetAddr (h 3)))) (h 7))))))))
								(with-dummies (aux1 aux2) (iExps 7 (list '!! 'opsUseNat 'q (iH 7 3) (iApp 'wrW_fetchAt SEQ (h 3) QLT '(La1i mEqId) XM))))))))))
		(theorem F p4cI_caOff ((L class))
			#"x_offset (p4c_ca L mz) = pAdd (pAdd x_elf78 x_lenMov) (pMul bk_ten (p4c_total L))"
			(let*
				((nB0 (list 'La1i (list 'pAddNat 'x_elf78Nat (bkM-nat 10))))
					(nMul (list 'La1i (list 'ax_mp (bkM-nat 10) 'bkMe_mulNat))))
				(let*
					((BASE
							(list 'mEqTrd '(La1i bkI_base)
								(list 'Daddass '(La1i tu400000) '(La1i x_elf78Nat) (list 'La1i (bkM-nat 10))))))
					(let*
						((ADDRT
								(list 'mEqTrd (list 'Lsyl 'Taddeq1 BASE) (list 'Daddass '(La1i tu400000) nB0 nMul))))
						(let*
							((CA0 (list 'mEqTrd '(La1i (Taddeq2 (Tmul0 tu8))) (list 'Dadd02 (list 'mpbird (list 'Lsyl 'bNatCong ADDRT) (list 'sylc 'pAddNat '(La1i tu400000) (list 'sylc 'pAddNat nB0 nMul)))))))
							(list 'ax_mp 'tru
								(list 'mEqTrd (list 'Lsyl 'wrW_offsetCong (list 'mEqTrd CA0 ADDRT)) (list 'Lsyl 'x_offsetAddr (list 'sylc 'pAddNat nB0 nMul)))))))))
		# The ten entry octets in a memory that keeps the code
		(theorem F p4cI_entrySlot ((L D class) (m set))
			#"p4c_ok L D -> p4c_mem L D m -> bk_slot m x_entry (bk_eMovI x_rax mz)"
			(mm1-proof
				(let*
					((G (lambda (k) (iUp 1 (iH 2 k)))) (nj '(Lsyl indNatCv (Lsyl anl anr)))
						(ltj '(Lsyl anr anr)) (n10 (list 'La1i (bkM-nat 10))))
					(let*
						((ADDR (list 'Daddass '(La1i tu400000) '(La1i x_elf78Nat) nj))
							(nQ (list 'sylc 'pAddNat '(La1i x_elf78Nat) nj))
							(WF
								(iApp 'wr_fetch (list 'Lsyl 'p4cI_wok (G 1)) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 1)) nj (list 'mpbird '(Lsyl ordLtCongR (La1i (wr_insLenMov bkI_notSys))) ltj))))
						(let* ((RIP (list 'mEqTrd '(La1i (Taddeq1 wr_entryRip)) ADDR)))
							(let*
								((FW (list 'mpbid (list 'Lsyl 'wrW_fetchCong RIP) (list 'Lsyl 'anl WF))) (BW (list 'mEqTrd (list 'opsSym (list 'Lsyl 'wrW_byteCong RIP)) (list 'Lsyl 'anr WF))) (LTD (list 'mpbird '(Lsyl ordLtCongR (La1i p4cI_caOff)) (list 'Lmpd (iApp 'wrW_ltAddL nj '(La1i x_elf78Nat) ltj) (list 'sylc 'wrW_ltAddR nQ (list 'La1i (list 'ax_mp (bkM-nat 10) 'bkMe_mulNat)))))) (NE (list 'Lsyl 'bkI_ne68 (list 'Lmpd (list 'La1i (bkM-lt 68 120)) (list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68)) nj)))))
								(let* ((MB (iApp 'p4cI_mByte (G 1) (G 2) nQ LTD NE FW BW))) (refine (iExps 2 (list '!! 'iald 'j (list 'exp (list 'iand (list 'mpbird (list 'Lsyl 'wrW_fetchCong ADDR) (list 'Lsyl 'anl MB)) (list 'mEqTrd (list 'Lsyl 'wrW_byteCong ADDR) (list 'mEqTrd (list 'Lsyl 'anr MB) '(La1i (ax_mp bkI_enc0 bkI_atM))))))))))))))))
		(theorem F p4c_imageElf ((L D class)) #"p4c_ok L D -> a64_elf (p4c_image L D)"
			'(Lsyl p4_imageElf p4cI_layout))
		# The octets of the code: slot octets, then the little-endian data cells, then the heaps
		(theorem F p4cI_codeAt ((L D class) (i b set) (bound k j c set))
			#"E. k E. j ((word_below (p4c_total L) k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at (p4c_E L D) k) j b)) \/ E. c E. j ((word_below (bk_ncells (p4_old D)) c /\ word_below u8 j) /\ (pAdd (pMul bk_ten (p4c_total L)) (pAdd (pMul u8 c) j) = i /\ bytes_at (wr_le64 (x_at (p4c_DV L D) c)) j b)) -> bytes_at (p4c_code L D) i b"
			(with-dummies ()
				'(Lsyl (bi2i (!! bytes_catAt n)) (Lsyl orl (Lsyl (bi2i (!! bytes_catAt n))
							(eori (Lsyl orl (bi2i xg_preBit)) (Lsyl orr (bi1i xg_codeR))))))))
		(theorem F p4cI_heapAt ((L D class) (i b set) (bound r n j set))
			#"word_below (p4_nh D) r /\ word_below (p4_hlen D r) n -> bytes_at (p4_hbytes D r) n b -> pAdd (p4_oldLen (p4c_total L) D) (pAdd (p4_prefix D r) n) = i -> bytes_at (p4c_code L D) i b"
			(iExps 3
				'(Lsyl (bi2i (!! bytes_catAt j)) (Lsyl orr (Lmpd
							(Lsyl xi_natSet (sylc pAddNat (La1i bkS_sumNat) (Lsyl indNatCv (Lsyl anl (Lsyl anr anll)))))
							(!! eximd j (exp (iand
										(Lsyl (bi2i p4_blobBit) (Lsyl (!! iex r) (Lsyl (!! iex n)
													(iand (Lsyl anl anll) (iand (Lsyl Teqcom anr) (Lsyl anlr anl))))))
										(mEqTrd (Lsyl Taddeq2 anr) (Lsyl anr anl))))))))))
		# Octet `J` of data cell `c` in the image is octet `J` of its initial value
		(theorem F p4cI_cellByte ((L D class) (bound c set) (J class))
			#"p4c_ok L D -> word_below (bk_ncells (p4_old D)) c -> x_word (x_at (p4c_DV L D) c) -> pNat J -> paLT J u8 -> x_fetch (p4c_image L D) (pAdd (p4c_ca L c) J) /\ x_byte (p4c_image L D) (pAdd (p4c_ca L c) J) = x_at (wr_le64 (x_at (p4c_DV L D) c)) J"
			(mm1-proof
				(let*
					((h (lambda (k) (iH 5 k))) (g (lambda (p) (list 'Lsyl p '(Lsyl anl (Lsyl anl anl)))))
						(g2 (lambda (p) (list 'Lsyl p '(Lsyl anl anl)))) (jeq '(Lsyl anr (Lsyl anl anl)))
						(bat '(Lsyl anr anl)))
					(let*
						((ok (g (h 1))) (wbc (g (h 2))) (xw (g (h 3)))
							(nj '(Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl anl)))))
							(ni9 '(Lsyl indNatCv anrl))
							(nI
								(list 'sylc 'pAddNat '(sylc pMulNat (La1i bkL_tenNat) (La1i p4cL_totalNat)) (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(La1i tu8) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g2 (h 2))))) '(Lsyl indNatCv (Lsyl anrl anl))))))
						(let*
							((nc (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbc))) (wok (list 'Lsyl 'p4cI_wok ok))
								(WBJ (list 'iand (list 'Lsyl 'anl jeq) (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'Lsyl 'anr jeq)) (g (h 5))))))
							(let*
								((CA (list 'Lsyl '(!! p4cI_codeAt k8 j9 c) (list 'orrd (list 'Lsyl '(!! iex c) (list 'Lsyl '(!! iex j9) (list 'iand (list 'iand wbc WBJ) (list 'iand '(opsSym anrr) bat))))))) (XSEQ (list 'Lsyl 'anrl wok)) (nOff (list 'Lsyl 'wrW_offNNat wok)) (n8cj (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(La1i tu8) nc) nj)))
								(let* ((XL (list 'sylc 'x_atRead XSEQ CA)) (LT (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'sylc 'bytes_bound XSEQ CA)))) (nOI (list 'sylc 'pAddNat nOff ni9)) (nEO (list 'sylc 'pAddNat '(La1i x_elf78Nat) nOff))) (let* ((WD (iApp 'wr_data wok ni9 LT)) (nQ (list 'sylc 'pAddNat '(La1i x_elf78Nat) nOI)) (QLT (iApp 'wrW_ltAddL nOI '(La1i x_elf78Nat) (iApp 'wrW_ltAddL ni9 nOff LT))) (E4 (list 'mEqTrd (list 'Daddass '(La1i tu400000) nEO ni9) (list 'Taddeq2d (list 'Daddass '(La1i x_elf78Nat) nOff ni9))))) (let* ((ADDRQ (list 'mEqTrd (list 'Daddass '(La1i p4cL_caBase) (list 'sylc 'pMulNat '(La1i tu8) nc) nj) (list 'mEqTrd (list 'Daddass '(La1i bkL_baseNat) '(sylc pMulNat (La1i bkL_tenNat) (La1i p4cL_totalNat)) n8cj) (list 'mEqTrd '(Taddeq2d (opsSym anrr)) E4)))) (XQ (list 'mEqTrd (list 'Lsyl 'p4cI_X (list 'Lsyl 'bkI_ne68 (list 'Lmpd (list 'La1i (bkM-lt 68 120)) (list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68)) nOI)))) (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atMapped nQ)) (list 'mEqTrd (list 'Lsyl 'wrW_byteCong (list 'opsSym E4)) (list 'mEqTrd (list 'Lsyl 'anr WD) XL)))))) (let* ((R (iApp 'wrW_fetchAt (list 'Lsyl 'p4cI_seq ok) nQ QLT ADDRQ XQ)) (B9 (list 'sylc 'x_atRead (list 'sylc 'wr_le64Seq (list 'Lsyl 'anl xw) (list 'Lsyl 'anr xw)) bat))) (let* ((BODY (list '!! 'opsUseNat 'i9 nI (list 'iand (list 'Lsyl 'anl R) (list 'mEqTrd (list 'Lsyl 'anr R) (list 'opsSym B9))))) (xw1 (list 'Lsyl (h 3) 'anl))) (let* ((INNER (list 'Lmpd (list 'sylc '(!! bytes_total j9 b9) (list 'sylc 'wr_le64Seq (list 'Lsyl 'anl xw1) (list 'Lsyl 'anr xw1)) (list 'iand 'anrl (list 'mpbird '(Lsyl word_ltCongL anrr) (list 'Lsyl (h 5) 'anl)))) (sElim '(b9) BODY))) (AJ '(Taddeq2d (opsSym anrr)))) (refine (iExps 5 (list '!! 'opsUseNat 'j9 (h 4) (list 'mpbird (list 'aneqd (list 'Lsyl 'wrW_fetchCong AJ) (list 'Teqeqd (list 'Lsyl 'wrW_byteCong AJ) '(Lsyl x_atCong (opsSym anrr)))) INNER))))))))))))))))
		# The octets of the slots: octet `i` of the code is at `bk_base + i` in every memory that keeps the code
		(theorem F p4cI_caOff2 ((L D class))
			#"p4c_ok L D -> x_offset (p4c_ca L mz) = pAdd (pAdd x_elf78 (wr_off bk_T0 u1)) (pMul bk_ten (p4c_total L))"
			(let*
				((nE '(sylc pAddNat (La1i x_elf78Nat) (Lsyl wrW_offNNat p4cI_wok)))
					(nT '(sylc pMulNat (La1i bkL_tenNat) (La1i p4cL_totalNat))))
				(let*
					((CA0
							(list 'mEqTrd '(La1i (Taddeq2 (Tmul0 tu8)))
								(list 'Dadd02 (list 'sylc 'pAddNat (list 'sylc 'pAddNat '(La1i tu400000) nE) nT)))))
					(list 'mEqTrd
						(list 'Lsyl 'wrW_offsetCong (list 'mEqTrd CA0 (list 'Daddass '(La1i tu400000) nE nT)))
						(list 'Lsyl 'x_offsetAddr (list 'sylc 'pAddNat nE nT))))))
		(theorem F p4cI_codeOct ((L D class) (m set) (bound i b set))
			#"p4c_ok L D -> p4c_mem L D m -> paLT i (pMul bk_ten (p4c_total L)) -> bytes_at (p4c_code L D) i b -> x_fetch m (pAdd bk_base i) /\ x_byte m (pAdd bk_base i) = b"
			(let* ((h (lambda (k) (iH 4 k))))
				(let* ((wok (list 'Lsyl 'p4cI_wok (h 1))))
					(let* ((XSEQ (list 'Lsyl 'anrl wok)) (nOff (list 'Lsyl 'wrW_offNNat wok)))
						(let* ((BB (list 'sylc 'bytes_bound XSEQ (h 4))))
							(let*
								((ni (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (list 'Lsyl 'anl BB)))) (LT (list 'Lsyl 'anr (list 'Lsyl 'anl BB))))
								(let* ((nOI (list 'sylc 'pAddNat nOff ni)) (nEO (list 'sylc 'pAddNat '(La1i x_elf78Nat) nOff))) (let* ((nQ (list 'sylc 'pAddNat '(La1i x_elf78Nat) nOI)) (WD (iApp 'wr_data wok ni LT)) (E4 (list 'mEqTrd (list 'Daddass '(La1i tu400000) nEO ni) (list 'Taddeq2d (list 'Daddass '(La1i x_elf78Nat) nOff ni))))) (let* ((XQ (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atMapped nQ)) (list 'mEqTrd (list 'Lsyl 'wrW_byteCong (list 'opsSym E4)) (list 'mEqTrd (list 'Lsyl 'anr WD) (list 'sylc 'x_atRead XSEQ (h 4)))))) (QLT (iApp 'wrW_ltAddL nOI '(La1i x_elf78Nat) (iApp 'wrW_ltAddL ni nOff LT))) (QOFF (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cI_caOff2 (h 1))) (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'opsSym (list 'Daddass '(La1i x_elf78Nat) nOff ni))) (iApp 'wrW_ltAddL ni nEO (h 3))))) (NE (list 'Lsyl 'bkI_ne68 (list 'Lmpd (list 'La1i (bkM-lt 68 120)) (list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68)) nOI))))) (let* ((R (iApp 'wrW_fetchAt (list 'Lsyl 'wr_imageSeq wok) nQ QLT '(La1i mEqId) XQ))) (let* ((MB (iApp 'p4cI_mByte (h 1) (h 2) nQ QOFF NE (list 'Lsyl 'anl R) (list 'Lsyl 'anr R)))) (iExps 4 (list 'mpbird (list 'aneqd (list 'Lsyl 'wrW_fetchCong E4) (list 'Teqeqd (list 'Lsyl 'wrW_byteCong E4) '(La1i mEqId))) MB)))))))))))))
		# Octet `i` of the code is in the image after the header and the entry
		(theorem F p4cI_codeIn ((L D class) (bound i b set))
			#"p4c_ok L D -> bytes_at (p4c_code L D) i b -> x_at (p4c_image L D) (pAdd p4_entryEnd i) = b"
			(let*
				((wok '(Lsyl p4cI_wok anl)) (xseq `(Lsyl anrl ,wok)) (bb `(sylc bytes_bound ,xseq anr))
					(ni `(Lsyl indNatCv (Lsyl anl (Lsyl anl ,bb)))) (lt `(Lsyl anr (Lsyl anl ,bb))) (nh '(La1i x_elf78Nat)) (nOff `(Lsyl wrW_offNNat ,wok))
					(nq `(sylc pAddNat ,nh (sylc pAddNat ,nOff ,ni)))
					(addr `(mEqTrd (Daddass (La1i tu400000) (sylc pAddNat ,nh ,nOff) ,ni) (Taddeq2d (Daddass ,nh ,nOff ,ni))))
					(at `(mEqTrd (opsSym (Lsyl x_atMapped ,nq)) (mEqTrd (Lsyl wrW_byteCong (opsSym ,addr)) (mEqTrd (Lsyl anr ,(iApp 'wr_data wok ni lt)) (sylc x_atRead ,xseq anr)))))
					(q `(Lsyl x_atCong (mEqTrd (Lsyl Taddeq1 (Taddeq2d (La1i (Teqcom p4_off1)))) (Daddass ,nh ,nOff ,ni))))
					(ne `(Lsyl bkI_ne68 (Lmpd (La1i ,(bkM-lt 68 120)) (sylc wrW_ltAddR (La1i ,(bkM-nat 68)) (sylc pAddNat ,nOff ,ni))))))
				`(exp (mEqTrd ,q (mEqTrd (Lsyl p4cI_X ,ne) ,at)))))
		# A slot whose table entry is a 10-octet sequence is fetchable at its address
		(theorem F p4cI_slotOct ((L D class) (m set) (bound k set))
			#"p4c_ok L D -> p4c_mem L D m -> word_below (p4c_total L) k -> bytes_seq (x_at (p4c_E L D) k) bk_ten -> bk_slot m (bk_addr k) (x_at (p4c_E L D) k)"
			(mm1-proof
				(let*
					((g (lambda (n) (list 'Lsyl (iH 4 n) 'anl))) (u (lambda (p) (list 'Lsyl p 'anl)))
						(u2 (lambda (p) (list 'Lsyl p '(Lsyl anl anl)))))
					(let*
						((nk (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g 3)))) (ltk (list 'Lsyl 'anr (g 3)))
							(nj '(Lsyl indNatCv (Lsyl anl anr))) (ltj '(Lsyl anr anr)) (SEQ (g 4)))
						(let* ((n10k (list 'sylc 'pMulNat '(La1i bkL_tenNat) nk)))
							(let* ((nI (list 'sylc 'pAddNat n10k nj)))
								(let* ((CA (list 'Lsyl '(!! p4cI_codeAt k j c8) (list 'orld (list 'Lsyl '(!! iex k) (list 'Lsyl '(!! iex j) (list 'iand (list 'iand (u2 (g 3)) (u2 'anr)) (list 'iand '(opsSym anrr) '(Lsyl anr anl)))))))) (LT10 (list 'mpbird '(Lsyl word_ltCongL anrr) (u2 (iApp 'bkI_tenLt nk ltk nj ltj)))) (AE (list 'mEqTrd (u2 (list 'Daddass '(La1i bkL_baseNat) n10k nj)) '(Taddeq2d (opsSym anrr)))) (XA (list 'sylc 'x_atRead (u2 SEQ) '(Lsyl anr anl)))) (let* ((OCT (iApp 'p4cI_codeOct (u2 (g 1)) (u2 (g 2)) LT10 CA))) (let* ((BODY (list '!! 'opsUseNat 'i9 (u nI) (list 'mpbird (list 'aneqd (list 'Lsyl 'wrW_fetchCong AE) (list 'Teqeqd (list 'Lsyl 'wrW_byteCong AE) XA)) OCT)))) (refine (iExps 4 (list '!! 'iald 'j (list 'exp (list 'Lmpd (list 'sylc '(!! bytes_total j b9) SEQ 'anr) (sElim '(b9) BODY)))))))))))))))
		# Frozen interface: the image
		# Every slot is a 10-octet sequence, fetchable at its address in every memory that keeps the image's code
		(theorem F p4c_slotAt ((L D class) (m set) (K class))
			#"p4c_ok L D -> p4c_mem L D m -> pNat K -> paLT K (p4c_total L) -> bk_slot m (bk_addr K) (x_at (p4c_E L D) K) /\ bytes_seq (x_at (p4c_E L D) K) bk_ten"
			(mm1-proof
				(let*
					((c (lambda (k) (list 'Lsyl (iH 4 k) 'anl)))
						(p (lambda (x) (list 'Lsyl x '(Lsyl anr anr)))) (u (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((wj (p 'anll)) (wM (p 'anlr)) (wT (p 'anrl)) (wq (p 'anrr)) (Keq '(Lsyl anl anr))
							(src (list 'Lsyl 'anl (c 1))))
						(let*
							((KE (list 'mEqTrd (list 'Lsyl 'x_atCong (u Keq)) (iApp 'p4c_EAt (u src) (u wj) (u wM) (u wT) (u wq) '(Lsyl anl anr)))))
							(let* ((SEQK (list 'mpbird (list 'Lsyl 'wrW_seqCongM KE) '(Lsyl anr anr))))
								(let* ((S9 (iApp 'p4cI_slotOct (u (u (c 1))) (u (u (c 2))) (list 'iand 'anrl (list 'mpbird '(Lsyl word_ltCongL anrr) (u (u (c 4))))) (list 'mpbird '(Lsyl wrW_seqCongM (Lsyl x_atCong anrr)) (u SEQK))))) (let* ((B2 (list 'iand (list 'mpbid (list 'bitrd '(Lsyl bkI_slotP (Lsyl bkL_addrCong anrr)) '(Lsyl bkI_slotE (Lsyl x_atCong anrr))) S9) (u SEQK)))) (let* ((B1 (list '!! 'opsUseNat 'k9 (u (c 3)) B2))) (refine (iExps 4 (list '!! 'p4cS_idxCases 'j9 'm9 't9 'q9 (iH 4 3) (iH 4 4) (list 'Lmpd (iApp 'p4cI_insEx (c 1) wj wM wT wq) (sElim '(e9) B1))))))))))))))
		# The image is an ELF with one RWX segment; the loaded memory keeps its code; data cell `C` holds its initial value
		(theorem F p4c_imageMem ((L D class) (m set)) #"p4c_ok L D -> m = p4c_image L D -> p4c_mem L D m"
			(let* ((SQ '(mpbird (Lsyl wrW_seqCongM anr) (Lsyl p4cI_seq anl))))
				(list 'exp
					(list 'iand
						(list 'iand (list 'Lsyl 'x_seqView SQ)
							(list 'mEqTrd (list 'Lsyl 'x_seqLength SQ) '(opsSym (Lsyl p4cI_len anl))))
						'(!! iald i (exp (exp (Lsyl bkI_atM (Lsyl anr anll)))))))))
		(theorem F p4c_imageCell ((L D C class))
			#"p4c_ok L D -> pNat C -> paLT C (bk_ncells (p4_old D)) -> a64_rd (p4c_image L D) (p4c_ca L C) (x_at (p4c_DV L D) C)"
			(mm1-proof
				(let*
					((ok '(Lsyl anll anl)) (WBC '(iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl anr anl)))))
					(let* ((XW (list 'sylc 'p4cS_dvW (list 'Lsyl 'p4c_okLayout ok) '(Lsyl indNatCv anrl))))
						(let*
							((R (lambda (k) (iApp 'p4cI_cellByte ok WBC XW (list 'La1i (bkM-nat k)) (list 'La1i (bkM-lt k 8))))))
							(let*
								((F% (lambda (k) (list 'Lsyl 'anl (R k)))) (B (lambda (k) (list 'Lsyl 'anr (R k)))))
								(let* ((FETCH (list 'iand (list 'iand (list 'iand (list 'iand (F% 0) (F% 1)) (F% 2)) (F% 3)) (list 'iand (list 'iand (list 'iand (F% 4) (F% 5)) (F% 6)) (F% 7)))) (VAL (list 'opsSym (list 'mEqTrd (list 'x_digitEq (B 0) (list 'x_digitEq (B 1) (list 'x_digitEq (B 2) (list 'x_digitEq (B 3) (list 'x_digitEq (B 4) (list 'x_digitEq (B 5) (list 'x_digitEq (B 6) (B 7)))))))) (list 'Lsyl 'bkI_le64Rd (list 'Lsyl 'anl XW)))))) (refine (iExps 3 (list '!! 'opsUseNat 'c9 'anlr (list 'mpbid '(bkM_rdD (La1i mEqId) (Lsyl p4cL_caCong anrr) (Lsyl x_atCong anrr)) (list 'iand FETCH VAL))))))))))))
		# The entry `mov rax, 0` falls into slot 0
		(theorem F p4c_entryIns ((L D class) (m set) (r N S m2 class))
			#"p4c_ok L D -> p4c_mem L D m -> p4_ins m x_entry r N S m2 -> (N = bk_addr mz /\ m2 = m) /\ x_movEffect r S x_rax mz"
			(let*
				((EX
						(iApp 'p4c_exMovI (iApp 'p4cI_entrySlot (iH 3 1) (iH 3 2)) '(La1i pZeroNat)
							(list 'La1i (bkM-lt 0 16)) '(La1i entryZeroWord) '(La1i bkI_entryNat) (iH 3 3))))
				(iExps 3
					(list 'iand
						(list 'iand (list 'mEqTrd (list 'Lsyl 'anll EX) '(La1i (Teqcom bkI_addr0)))
							(list 'Lsyl 'anlr EX)) (list 'Lsyl 'anr EX)))))
		(theorem F p4c_entryNoSys ((L D class) (m set) (r bit class) (bound n s b z d e set))
			#"p4c_ok L D -> p4c_mem L D m -> ~ x_exitStep m x_entry r bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m x_entry r n s b z d e"
			(iExps 2
				(iApp 'bk_noSys (iApp 'p4cI_entrySlot (iH 2 1) (iH 2 2)) '(La1i bkI_entryNat)
					'(mpbird
						(noteqd
							(La1i
								(ax_mp (ax_mp (ax_mp bkMe_hiNat (ax_mp pZeroNat bkMe_rexNat)) bkMe_movIAt0) Teqeq1)))
						(La1i (ax_mp bkMe_hiNat (ax_mp pZeroNat bkM_rexNe)))))))
		# The heap octets of the image
		(theorem F p4cI_heapOct ((L D class) (bound r i set))
			#"p4c_ok L D -> word_below (p4_nh D) r -> word_below (p4_hlen D r) i -> x_at (p4c_image L D) (pAdd (p4_hstart (p4c_total L) D r) i) = x_at (p4_hbytes D r) i"
			(with-dummies (aux1)
				(let*
					((hs '(Lsyl p4cL_srcHeaps (Lsyl anl (Lsyl anll anl)))) (wr '(Lsyl anlr anl)) (wi '(Lsyl anr anl)) (seq `(sylc p4cH_octets ,hs ,wr))
						(ni `(Lsyl indNatCv (Lsyl anl ,wi))) (ol '(La1i (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN)))) (ps '(La1i bkS_sumNat))
						(u (lambda (x) `(Lsyl ,x anl))) (hd '(La1i p4_hdrNat)))
					(iExps 3
						`(Lmpd (sylc (!! bytes_total i b) (sylc p4cH_octets (Lsyl p4cL_srcHeaps (Lsyl anl anll)) anlr) anr)
							,(sElim '(b)
								`(!! opsUseNat n (sylc pAddNat ,ol (sylc pAddNat ,ps ,ni))
									(mEqTrd (Lsyl x_atCong (mEqTrd (Daddass ,hd ,(u `(sylc pAddNat ,ol ,ps)) ,(u ni))
												(Taddeq2d (mEqTrd (Daddass ,(u ol) ,(u ps) ,(u ni)) (opsSym anrr)))))
										(mEqTrd (sylc p4cI_codeIn (Lsyl anll (Lsyl anl anl))
												(bkS_Tsyl3 p4cI_heapAt (iand ,(u wr) ,(u wi)) (Lsyl anr anl) (opsSym anrr)))
											(opsSym (sylc x_atRead ,(u seq) (Lsyl anr anl))))))))))))
		# The loaded image relates every heap to a world with its declared octets
		(def F local p4c_heapsAt ((D class) (w set) (dummy r i set)) wff
			#"A. r (word_below (p4_nh D) r -> fe_heap (p4_hlen D r) w /\ A. i (word_below (p4_hlen D r) i -> fe_hb w i (x_at (p4_hbytes D r) i)))")
		(theorem F p4c_imageMems ((L D class) (m w set)) #"p4c_ok L D -> m = p4c_image L D -> p4c_heapsAt D w -> p4c_mems L D w m"
			(with-dummies (aux1) (let*
				((ok '(Lsyl anl (Lsyl anl anl))) (eq '(Lsyl anr (Lsyl anl anl))) (s '(Lmpd anr (Lsyl (!! eal r) (Lsyl anr anl)))) (u (lambda (x) `(Lsyl ,x anl))))
				`(exp (exp (!! iald r (exp (iand
								(iand (iand (mpbird (Lsyl wrW_seqCongM ,eq) (Lsyl p4_exact (Lsyl p4cI_layout ,ok))) (sylc p4cH_fits (Lsyl p4cL_srcHeaps (Lsyl anl ,ok)) anr))
									(Lsyl anl ,s))
								(!! iald i (exp (mpbird (Lsyl fem_hbCongB (mEqTrd (Lsyl bkI_atM ,(u eq)) (bkS_Tsyl3 p4cI_heapOct ,(u ok) anlr anr)))
											(Lmpd anr (Lsyl (!! eal i) (Lsyl anr ,(u s)))))))))))))))))
