(define-library (backend amd64 step image)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 block encM) F) backend/amd64/block/encM:)
		(prefix (only (backend amd64 step exec) F) backend/amd64/step/exec:)
		(prefix (only (backend amd64 step heap) F) backend/amd64/step/heap:)
		(prefix (only (backend amd64 step slots) F) backend/amd64/step/slots:)
		(prefix (only (backend amd64 layout refMem) F) backend/amd64/layout/refMem:)
		(prefix (only (backend amd64 step dcell) F) backend/amd64/step/dcell:)
		(prefix (only (backend amd64 block image) F) backend/amd64/block/image:)
		(only (model yair irSem) sem-unfold)
		(only (model amd64 mem sem) bkM-lt bkM-nat bkM-add)
		(only (backend amd64 step inv) p4c-st)
		(only (backend amd64 step table) p4cL-stTree)
		(only (backend amd64 block bkLcong) bkLc-c bkLc-cong)
		(prefix (only (backend amd64 step table) bkLc-tab) table:)
		(only (backend amd64 block dcell) sApp sCat sEexs sElim sUp)
		(only (backend amd64 block sNode) bkA bkE)
		(only (backend amd64 block image) iUp iH iExps iApp iHas iNe iOr iElimN iShape iQE iU iMc))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/image"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/block/encM:F)
		(import-unit F backend/amd64/step/exec:F)
		(import-unit F backend/amd64/step/heap:F)
		(import-unit F backend/amd64/step/slots:F)
		(import-unit F backend/amd64/layout/refMem:F)
		(import-unit F backend/amd64/step/dcell:F)
		(import-unit F backend/amd64/block/image:F)
		(define bkLc-tab table:bkLc-tab)
		# The image: the writer's octets, a sequence of the writer's size
		(def F local p4c_code ((L D class)) class #"p4_body (p4c_E L D) (p4c_total L) (p4c_DV L D) D")
		# The startup slots are 10 octets each, their immediates being words: octets of registers and constants by numeral
		# evaluation
		(define (p4cI-oct n eq)
			(let ((b (list 'iani (bkM-nat n) (bkM-lt n 256))))
				(if eq (list 'mpbir (list 'ax_mp eq '(aneqd bNatCong word_ltCongL)) b) b)))
		(define (p4cI-word n eq)
			(let ((w (list 'iani (bkM-nat n) (bkM-lt n 18446744073709551616))))
				(list 'La1i (if eq (list 'mpbir (list 'ax_mp eq '(aneqd bNatCong word_ltCongL)) w) w))))
		(define (p4cI-hi g)
			(if (< g 8) (list 'ax_mp (bkM-lt g 8) 'wr_iteT)
				(list 'ax_mp (list 'ax_mp (list 'ax_mp (bkM-lt 8 g) 'orl) (list 'ax_mp (bkM-nat 8) 'bkP4_leN)) 'wr_iteF)))
		(define (p4cI-mov g w)
			(let* ((h (if (< g 8) 0 1)) (lo (- g (* 8 h)))
					(loEq
						(list 'ax_mp
							(list 'iani (bkM-nat lo)
								(list 'Teqtr (list 'Taddeq1 (list 'Teqtr (list 'Tmuleq2 (p4cI-hi g)) (if (= h 0) '(Tmul0 tu8) '(Teqtr (Tmuleq2 Tb10) (Tmul12 tu8)))))
									(if (= h 0) (list 'Tadd01 (bkM-nat g)) (bkM-add 8 lo)))) 'bkMe_loEq))
					(rexEq
						(list 'Teqtr (list 'Taddeq2 (list 'Teqtr (list 'pAddEq '(Tmul0 tu4) (p4cI-hi g)) (if (= h 0) '(Tadd0 pZeroNat) '(Tadd01 tu1))))
							(if (= h 0) (list 'Tadd0 (bkM-nat 72)) (bkM-add 72 1)))))
				(list 'sylc
					(list 'ax_mp (p4cI-oct (+ 184 lo) (list 'Teqtr (list 'Taddeq2 loEq) (bkM-add 184 lo)))
						(list 'ax_mp (p4cI-oct (+ 72 h) rexEq) 'bkI_movISeq)) (list 'Lsyl 'anl w) (list 'Lsyl 'anr w))))
		# Under the words `(x_word (p4_ma T D) /\ x_word (p4_rend T D)) /\ x_word (p4_extent T D)`
		(define (p4cI-stOct n)
			(let ((s (list-ref p4c-st n)))
				(case (car s)
					((mov)
						(p4cI-mov (cadr (assoc (cadr s) '(("x_rax" 0) ("x_rcx" 1) ("x_rdx" 2) ("x_rsi" 6) ("x_rdi" 7) ("x_r9" 9) ("x_r10" 10) ("x_r11" 11))))
							(cadr
								(assoc (caddr s)
									`(("p4_ma (p4c_total L) D" anll) ("p4_rend (p4c_total L) D" anlr) ("p4_extent (p4c_total L) D" anr)
										("mz" ,(p4cI-word 0 #f)) ("x_mmapNr" ,(p4cI-word 9 #f)) ("x_protRW" ,(p4cI-word 3 #f))
										("x_mapReserve" ,(p4cI-word 1064994 (list 'Teqtr (list 'Taddeq2 (list 'Teqtr (list 'Taddeq2 (bkM-add 32 2)) (bkM-add 16384 34))) (bkM-add 1048576 16418))))
										("x_mapCommit" ,(p4cI-word 50 (list 'Teqtr (list 'Taddeq2 (bkM-add 16 2)) (bkM-add 32 18)))))))))
					((sys) '(La1i bkI_sSys)) ((sub) '(La1i bkI_sSubAC)) ((jrcxz) '(La1i bkI_sJz18))
					(else (list 'La1i (list 'ax_mp (p4cI-oct 11 #f) (list 'ax_mp (p4cI-oct 15 #f) 'bkI_e2Seq)))))))
		(theorem F p4cL_stSeq ((T D K E class))
			#"x_word (p4_ma T D) -> x_word (p4_rend T D) -> x_word (p4_extent T D) -> p4_st T D K E -> bytes_seq E bk_ten"
			(list 'exp (list 'exp (p4cL-stTree (λ (n) (list 'exp (list 'mpbird '(Lsyl wrW_seqCongM (Lsyl anr anr)) (list 'Lsyl (p4cI-stOct n) 'anl))))))))
		(theorem F p4cI_okRes ((L D class)) #"p4c_ok L D -> p4_resOk (p4c_total L) D" 'anrr)
		# The startup's immediates are words: the mappings start at most a page past the file, which ends before the heaps
		(theorem F p4cI_stWords ((L D class))
			#"p4c_ok L D -> (x_word (p4_ma (p4c_total L) D) /\ x_word (p4_rend (p4c_total L) D)) /\ x_word (p4_extent (p4c_total L) D)"
			(let*
				((b '(La1i tu400000)) (c '(La1i tu1000)) (nX '(La1i p4cH_hstartNat)) (lt 'anrl)
					(nO '(La1i (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN))))
					(nF `(La1i (pAddNat p4_hdrNat (pAddNat (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN)) bkS_sumNat))))
					(sp `(Lsyl (!! x_pageUpSpec q5) ,nF)) (nP `(Lsyl anll ,sp))
					(nOS `(sylc pAddNat ,nO (La1i bkS_sumNat)))
					(fLe
						`(!! p4_addNlt k5 ,nOS ,nOS (La1i p4_hdrNat)
							(!! p4_addNlt k6 (La1i bkS_sumNat) (La1i bkS_sumNat) ,nO (Lsyl p4_blobLe (Lsyl anl (Lsyl anl (Lsyl p4cL_srcHeaps anl)))))))
					(le `(Lmpd (sylc bkS_Ttri ,nX ,nF) (eord (La1i orcom) (exp (sylc absurd (Lsyl ,fLe anl) anr)))))
					(px
						(iApp 'bkS_fltLe nP `(sylc pAddNat ,c ,nF) `(sylc pAddNat ,c ,nX) `(mpbid (Lsyl ordLtCongR (Daddcom ,nF ,c)) (Lsyl anrr ,sp))
							`(sylc bkP4_leN (sylc pAddNat ,c ,nF) (bkS_Tsyl3 bkI_leAdd ,nF ,c ,le))))
					(nBX `(sylc pAddNat ,b ,nX)) (nBP `(sylc pAddNat ,b ,nP))
					(ma
						`(iand ,nBP
							(bkS_Tsyl3 ordTrans ,nBP
								(bkS_Tsyl3 ordTrans ,nBP
									(mpbid (Lsyl ordLtCongR (mEqTrd (opsSym (Daddass ,b ,c ,nX)) (mEqTrd (Lsyl Taddeq1 (Daddcom ,b ,c)) (Daddass ,c ,b ,nX))))
										,(iApp 'wrW_ltAddL nP b px))
									,(iApp 'wrW_ltAddL nBX c lt))
								(La1i (mpbir (ax_mp ,(bkM-add 4096 2147483648) word_ltCongL) ,(bkM-lt 2147487744 18446744073709551616))))))
					(ext
						`(iand ,nX
							(bkS_Tsyl3 bkL_leLt ,nX (mpbird (oreqd (Lsyl ordLtCongR (Daddcom ,b ,nX)) (Lsyl Teqeq2 (Daddcom ,b ,nX))) (sylc bkL_addLe ,nX ,b))
								(bkS_Tsyl3 ordTrans ,nBX ,lt (La1i ,(bkM-lt 2147483648 18446744073709551616)))))))
				(with-dummies (aux1) `(iand (iand ,ma (Lsyl anl p4cI_okRes)) ,ext))))
		(theorem F p4cI_ESeq ((L D K class))
			#"p4c_ok L D -> pNat K -> paLT K (p4c_total L) -> bytes_seq (x_at (p4c_E L D) K) bk_ten"
			(let*
				((c (lambda (k) `(Lsyl ,(iH 3 k) (Lsyl anl anl)))) (u (lambda (x) `(Lsyl ,x anl))) (src `(Lsyl anl ,(c 1)))
					(h (lambda (k) `(Lsyl ,(iH 3 k) anl))) (w `(Lsyl p4cI_stWords ,(h 1)))
					(wj '(Lsyl anll (Lsyl anr anr))) (wM '(Lsyl anlr (Lsyl anr anr))) (wT '(Lsyl anrl (Lsyl anr anr))) (wq '(Lsyl anrr (Lsyl anr anr)))
					(KE `(mEqTrd (Lsyl x_atCong ,(u '(Lsyl anl anr))) ,(iApp 'p4c_EAt (u src) (u wj) (u wM) (u wT) (u wq) '(Lsyl anl anr)))))
				(iExps 3
					`(casesd
						(exp (Lmpd (sylc p4cL_stAt ,(h 2) anr) (bkS_Tsyl3 p4cL_stSeq (Lsyl anll ,w) (Lsyl anlr ,w) (Lsyl anr ,w))))
						(exp (!! p4cS_idxCases j9 m9 t9 q9 ,(h 2) ,(h 3) anr
							(Lmpd ,(iApp 'p4cI_insEx (c 1) wj wM wT wq) ,(sElim '(e9) `(mpbird (Lsyl wrW_seqCongM ,KE) (Lsyl anr anr))))))))))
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
						((QLTI (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cI_len (h 1))) (list 'mpbid (list 'bitrd (list 'Lsyl 'word_ltCongL (list 'Lsyl 'x_offsetAddr (h 3))) (list 'Lsyl 'ordLtCongR (list 'Lsyl 'wr_imageLen (list 'Lsyl 'p4cI_wok (h 1))))) (list 'Lsyl 'anr (list 'Lsyl 'anll (h 6))))))
							(qQ '(Lsyl anr anr)) (nq '(Lsyl indNatCv (Lsyl anl anr))))
						(let*
							((SEQ (list 'Lsyl 'anll (h 2)))
								(QLT (iApp 'bkS_fltLe (h 3) '(La1i pTheNat) '(La1i pTheNat) QLTI (list 'Lsyl 'anlr (h 2))))
								(MEMq (list 'Lmpd (list 'mpbird (list 'Lsyl 'word_ltCongL qQ) (h 4)) (list 'Lmpd nq (list 'Lsyl 'eal (list 'Lsyl 'anr (h 2)))))))
							(let*
								((XM (list 'mEqTrd (list 'Lsyl 'x_atCong (list 'opsSym qQ)) (list 'mEqTrd MEMq (list 'mEqTrd (list 'Lsyl 'x_atCong qQ) (list 'mEqTrd (list 'Lsyl 'p4cI_X (h 5)) (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atCong (list 'Lsyl 'x_offsetAddr (h 3)))) (h 7))))))))
								(with-dummies (aux1 aux2 aux3 aux4) (iExps 7 (list '!! 'opsUseNat 'q (iH 7 3) (iApp 'wrW_fetchAt SEQ (h 3) QLT '(La1i mEqId) XM))))))))))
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
			(let*
				((c (lambda (k) `(Lsyl ,(iH 4 k) anl))) (SEQ `(Lsyl (bkS_Tsyl3 p4cI_ESeq ,(iH 4 1) ,(iH 4 3) ,(iH 4 4)) anl))
					(S9
						(iApp 'p4cI_slotOct (c 1) (c 2) `(iand anrl (mpbird (Lsyl word_ltCongL anrr) ,(c 4)))
							`(mpbird (Lsyl wrW_seqCongM (Lsyl x_atCong anrr)) ,SEQ))))
				(iExps 4
					`(!! opsUseNat k9 ,(iH 4 3)
						(iand (mpbid (bitrd (Lsyl bkI_slotP (Lsyl bkL_addrCong anrr)) (Lsyl bkI_slotE (Lsyl x_atCong anrr))) ,S9) ,SEQ)))))
		# The image is an ELF with one RWX segment; the loaded memory keeps its code; data cell `C` holds its initial value
		(theorem F p4c_imageMem ((L D class) (m set)) #"p4c_ok L D -> m = p4c_image L D -> p4c_mem L D m"
			(let* ((SQ '(mpbird (Lsyl wrW_seqCongM anr) (Lsyl p4cI_seq anl))))
				(list 'exp
					(list 'iand
						(list 'iand (list 'Lsyl 'x_seqView SQ)
							(list 'mpbird (list 'noteqd (list 'Lsyl 'word_ltCongL (list 'mEqTrd (list 'Lsyl 'x_seqLength SQ) '(opsSym (Lsyl p4cI_len anl)))))
								'(Lsyl ordIrrefl (mpbird (Lsyl bNatCong (Lsyl p4cI_len anl)) (Lsyl xSqNat (Lsyl p4cI_seq anl))))))
						'(!! iald i (exp (exp (Lsyl bkI_atM (Lsyl anr anll)))))))))
		# Memory grown from `M` keeps its octets and is not shorter; past it, zeros
		(theorem F p4cI_grownAt ((M X N I class)) #"x_grown M X N -> pNat I -> paLT I (x_len M) -> x_at N I = x_at M I"
			(iExps 3
				'(!! opsUseNat i anlr
					(mEqTrd (Lsyl x_atCong (opsSym anrr))
						(mEqTrd
							(Lmpd (mpbird (Lsyl word_ltCongL anrr) (Lsyl anr anl))
								(Lsyl anl (Lmpd (Lsyl indNatCv anrl) (Lsyl eal (Lsyl anr (Lsyl anll anl))))))
							(Lsyl x_atCong anrr))))))
		(theorem F p4cI_grownZero ((M X N I class)) #"x_grown M X N -> pNat I -> ~ paLT I (x_len M) -> x_at N I = mz"
			(iExps 3
				'(!! opsUseNat i anlr
					(mEqTrd (Lsyl x_atCong (opsSym anrr))
						(Lmpd (mpbird (noteqd (Lsyl word_ltCongL anrr)) (Lsyl anr anl))
							(Lsyl anr (Lmpd (Lsyl indNatCv anrl) (Lsyl eal (Lsyl anr (Lsyl anll anl))))))))))
		(theorem F p4cI_grownLen ((M X N class)) #"x_grown M X N -> ~ paLT (x_len N) (x_len M)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				`(mpbird (noteqd (Lsyl word_ltCongL anlr))
					,(iApp 'bkS_fgeFs '(La1i pTheNat) '(La1i pTheNat) '(Lsyl anrl (Lsyl x_pageUpSpec (La1i pTheNat)))))))
		(theorem F p4cI_grownFetch ((M X N P class))
			#"x_grown M X N -> x_fetch M P -> x_fetch N P /\ x_byte N P = x_byte M P"
			(let* ((lt '(Lsyl anr (Lsyl anll anr))) (by (iApp 'p4cI_grownAt 'anl '(La1i pTheNat) lt)))
				(with-dummies (aux1 aux2) `(exp (iand
						(iand
							(iand
								(iand (Lsyl anl (Lsyl anll anr))
									,(iApp 'bkS_fltLe '(La1i pTheNat) '(La1i pTheNat) '(La1i pTheNat) lt '(Lsyl p4cI_grownLen anl)))
								(mpbird (Lsyl bNatCong ,by) (Lsyl anlr anr)))
							(mpbird (Lsyl word_ltCongL ,by) (Lsyl anr anr)))
						,by)))))
		(theorem F p4cI_grownRd ((M X N A V class)) #"x_grown M X N -> a64_rd M A V -> a64_rd N A V"
			(let*
				((ps '((Lsyl anll (Lsyl anl anl)) (Lsyl anlr (Lsyl anl anl)) (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl)
							(Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr)))
					(bs (map (lambda (p) `(sylc p4cI_grownFetch anl (Lsyl ,p (Lsyl anl anr)))) ps))
					(f (lambda (i) `(Lsyl anl ,(list-ref bs i)))) (e (lambda (i) `(opsSym (Lsyl anr ,(list-ref bs i))))))
				`(exp (iand
						(iand (iand (iand (iand ,(f 0) ,(f 1)) ,(f 2)) ,(f 3)) (iand (iand (iand ,(f 4) ,(f 5)) ,(f 6)) ,(f 7)))
						(mEqTrd (Lsyl anr anr)
							(x_digitEq ,(e 0) (x_digitEq ,(e 1) (x_digitEq ,(e 2) (x_digitEq ,(e 3) (x_digitEq ,(e 4) (x_digitEq ,(e 5) (x_digitEq ,(e 6) ,(e 7)))))))))))))
		# The memory after the startup keeps the code
		(theorem F p4c_grownMem ((L D X class) (m set)) #"p4c_ok L D -> x_grown (p4c_image L D) X m -> p4c_mem L D m"
			(let*
				((ok '(Lsyl anl anll)) (g '(Lsyl anr anll)) (ni 'anlr)
					(nE '(La1i (pAddNat x_elf78Nat bkL_tenNat))) (nS '(La1i (pMulNat bkL_tenNat p4cL_totalNat)))
					(nC '(La1i (pMulNat tu8 p4c_cellsN))) (nB '(La1i bkS_sumNat))
					(l1 (iApp 'wrW_ltAddR ni nC '(mpbid (Lsyl ordLtCongR (La1i p4cI_caOff)) anr)))
					(l2 `(mpbid (Lsyl ordLtCongR (Daddass ,nE ,nS ,nC)) ,l1))
					(l3 (iApp 'wrW_ltAddR ni nB l2))
					(l4 `(mpbid (Lsyl ordLtCongR (Daddass ,nE (sylc pAddNat ,nS ,nC) ,nB)) ,l3))
					(l5 `(mpbid (Lsyl ordLtCongR (opsSym (Lsyl p4_imageLen (Lsyl p4cI_layout ,ok)))) ,l4)))
				(with-dummies (aux1)
					`(exp (iand (iand (Lsyl anll anr) (Lsyl p4cI_grownLen anr))
							(!! iald i (exp (exp ,(iApp 'p4cI_grownAt g ni l5)))))))))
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
			#"p4c_ok L D -> word_below (p4_nh D) r -> word_below (p4_dlen D r) i -> x_at (p4c_image L D) (pAdd (p4_hstart (p4c_total L) D r) i) = x_at (p4_hbytes D r) i"
			(with-dummies (aux1)
				(let*
					((hs '(Lsyl p4cL_srcHeaps (Lsyl anl (Lsyl anll anl)))) (wr '(Lsyl anlr anl)) (wi '(Lsyl anr anl))
						(oc `(sylc p4cH_octets ,hs ,wr)) (seq `(Lsyl anl ,oc))
						(ni `(Lsyl indNatCv (Lsyl anl ,wi))) (ol '(La1i (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN)))) (ps '(La1i bkS_sumNat))
						(u (lambda (x) `(Lsyl ,x anl))) (hd '(La1i p4_hdrNat))
						(wh `(iand (Lsyl anl ,wi) ,(iApp 'bkS_fltLe ni '(La1i p4_dlenNat) `(Lsyl anrl ,oc) `(Lsyl anr ,wi) `(Lsyl anrr ,oc)))))
					(iExps 3
						`(Lmpd (sylc (!! bytes_total i b) (Lsyl anl (sylc p4cH_octets (Lsyl p4cL_srcHeaps (Lsyl anl anll)) anlr)) anr)
							,(sElim '(b)
								`(!! opsUseNat n (sylc pAddNat ,ol (sylc pAddNat ,ps ,ni))
									(mEqTrd (Lsyl x_atCong (mEqTrd (Daddass ,hd ,(u `(sylc pAddNat ,ol ,ps)) ,(u ni))
												(Taddeq2d (mEqTrd (Daddass ,(u ol) ,(u ps) ,(u ni)) (opsSym anrr)))))
										(mEqTrd (sylc p4cI_codeIn (Lsyl anll (Lsyl anl anl))
												(bkS_Tsyl3 p4cI_heapAt (iand ,(u wr) ,(u wh)) (Lsyl anr anl) (opsSym anrr)))
											(opsSym (sylc x_atRead ,(u seq) (Lsyl anr anl))))))))))))
		# The loaded image relates every heap to a world with its declared octets
		(def F local p4c_heapsAt ((D class) (w set) (dummy r i set)) wff
			#"A. r (word_below (p4_nh D) r -> fe_heap (p4_hlen D r) w /\ A. i (word_below (p4_hlen D r) i -> fe_hb w i (x_at (p4_hbytes D r) i)))")
		(theorem F p4cI_atEnd ((M class) (bound i set)) #"x_seq M -> ~ paLT i (x_len M) -> x_at M i = mz"
			'(exp (!! iald z (binthd
						(mtbird (La1i (!! x_atEdge b))
							(!! nexd b (mtd anr (exp (Lsyl anr (Lsyl anl (sylc bytes_bound anll (Lsyl anl anr))))))))
						(La1i bkS_TnoMz)))))
		(theorem F p4cI_leOr ((A B class)) #"pNat A -> word_le A B -> paLT A B \/ A = B"
			'(exp (!! opsUse k anr
					(mpbid (oreqd (Lsyl ordLtCongR anrr) (Lsyl Teqeq2 anrr)) (sylc bkL_addLe anll (Lsyl indNatCv anrl))))))
		# There is at most 1 heap, so a declared one is heap 0 and the image ends with its data
		(theorem F p4cI_last ((D class) (r set)) #"p4_heapOk D -> word_below (p4_nh D) r -> r = mz /\ p4_nh D = ms mz"
			(let* ((nr '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))) (lt '(mpbid (Lsyl ordLtCongR anr) (Lsyl anr (Lsyl anr anl)))))
				`(exp (Lmpd (Lsyl p4_cases anl)
						(eord (exp (sylc absurd (Lsyl ordZeroLeast ,nr) ,lt))
							(exp (iand (sylc bkL_lt1 ,nr ,lt) (mEqTrd anr (La1i Tb10)))))))))
		(theorem F p4cI_lastLen ((L D class) (r set))
			#"p4c_ok L D -> word_below (p4_nh D) r -> x_len (p4c_image L D) = pAdd (p4_hstart (p4c_total L) D r) (p4_dlen D r)"
			(let*
				((ls '(sylc p4cI_last (Lsyl anl (Lsyl anl (Lsyl p4cL_srcHeaps (Lsyl anl anl)))) anr))
					(r0 `(Lsyl anl ,ls)) (nh `(Lsyl anr ,ls))
					(nE '(La1i (pAddNat x_elf78Nat bkL_tenNat)))
					(nO '(La1i (pAddNat (pMulNat bkL_tenNat p4cL_totalNat) (pMulNat tu8 p4c_cellsN))))
					(bl `(mEqTrd (Lsyl xi_sCong (mEqTrd ,nh (Tsuceqd (opsSym ,r0))))
							(mEqTrd (Lsyl xi_sumSucc (Lsyl indNatCv (Lsyl anl anr)))
								(mEqTrd (Taddeqd (mEqTrd (Lsyl xi_sCong ,r0) (La1i xi_sumZero)) (La1i p4_dlenAt))
									(Dadd01 (La1i p4_dlenNat))))))
					(pf `(mEqTrd (Lsyl p4_prefixCong ,r0) (La1i p4_prefixZero))))
				(with-dummies (aux1 aux2 aux3 aux4)
					`(exp (mEqTrd (mEqTrd (Lsyl p4_imageLen (Lsyl p4cI_layout anl)) (Taddeq2d (Taddeq2d ,bl)))
							(opsSym (mEqTrd (Daddass ,nE (sylc pAddNat ,nO (La1i bkS_sumNat)) (La1i p4_dlenNat))
									(Taddeq2d (Lsyl Taddeq1 (mEqTrd (Taddeq2d ,pf) (Dadd02 ,nO)))))))))))
		# The memory after the startup relates every heap to a world with its declared octets: the image's, then zeros
		(theorem F p4c_grownMems ((L D class) (m w set))
			#"p4c_ok L D -> x_grown (p4c_image L D) (p4_extent (p4c_total L) D) m -> p4c_heapsAt D w -> p4c_mems L D w m"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (let*
				((ok '(Lsyl anl (Lsyl anl anl))) (g '(Lsyl anr (Lsyl anl anl))) (s '(Lmpd anr (Lsyl (!! eal r) (Lsyl anr anl))))
					(u (lambda (x) `(Lsyl ,x anl))) (pt '(La1i pTheNat)) (nH '(La1i p4cH_hstartNat)) (nD '(La1i p4_dlenNat))
					(hs `(Lsyl p4cL_srcHeaps (Lsyl anl ,ok))))
				(let*
					((nHZ `(sylc pAddNat ,nH (sylc p4cH_lenNat ,hs anr)))
						(len `(mEqTrd (Lsyl anlr ,g) (Lsyl Taddeq1 (p4cX_puD (Lsyl p4_imageLen (Lsyl p4cI_layout ,ok))))))
						(le1 `(sylc p4cI_leOr ,nHZ (sylc p4cH_fits ,hs anr)))
						(nlt `(mpbird (noteqd (Lsyl word_ltCongL (Daddcom ,pt ,pt)))
								,(iApp 'bkS_fgeFs pt pt `(Lsyl anrl (Lsyl x_pageUpSpec ,nH)))))
						(le2 `(sylc p4cI_leOr ,nH (bkM_nlt (sylc pAddNat ,pt ,pt) ,nH ,nlt)))
						(ni '(Lsyl indNatCv (Lsyl anl anr))) (ll `(sylc p4cI_lastLen ,(u ok) ,(u 'anr))))
					(let*
						((nHi `(sylc pAddNat ,nH ,ni))
							(lo `(exp (mEqTrd
									,(iApp 'p4cI_grownAt (u (u g)) (u nHi) `(mpbird (Lsyl ordLtCongR ,(u ll)) ,(iApp 'wrW_ltAddL (u ni) nH 'anr)))
									,(iApp 'p4cI_heapOct (u (u ok)) (u (u 'anr)) `(iand (Lsyl anl (Lsyl anr anl)) anr)))))
							(eqk `(mEqTrd (Taddeq2d (opsSym anrr))
									(mEqTrd (opsSym (Daddass ,nH ,nD (Lsyl indNatCv anrl))) (Lsyl Taddeq1 (opsSym ,(u (u ll)))))))
							(far `(!! opsUse k (bkM_nlt ,(u ni) ,nD anr)
									(mpbird (noteqd (Lsyl word_ltCongL ,eqk)) ,(iApp 'bkS_fgeFs pt '(Lsyl indNatCv anrl) `(Lsyl ordIrrefl ,pt)))))
							(hi `(exp (mEqTrd ,(iApp 'p4cI_grownZero (u (u g)) (u nHi) far)
									(opsSym (sylc p4cI_atEnd (Lsyl anl (sylc p4cH_octets ,(u (u hs)) (Lsyl anr anll))) anr))))))
						`(exp (exp (!! iald r (exp (iand
										(iand (iand (mpbid (Lsyl xSqCong ,len) (Lsyl anll ,g)) (sylc bkS_leW ,nHZ ,(iApp 'bkS_leTr nHZ le1 le2)))
											(Lsyl anl ,s))
										(!! iald i (exp (mpbird (Lsyl fem_hbCongB (casesd ,lo ,hi))
													(Lmpd anr (Lsyl (!! eal i) (Lsyl anr ,(u s)))))))))))))))))))
