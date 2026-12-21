(define-library (backend amd64 step mems)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step exec) F) backend/amd64/step/exec:)
		(prefix (only (backend amd64 step heap) F) backend/amd64/step/heap:)
		(prefix (only (backend amd64 step auto) F) backend/amd64/step/auto:)
		(prefix (only (backend amd64 layout refMem) F) backend/amd64/layout/refMem:)
		(prefix (only (backend amd64 layout refMem64) F) backend/amd64/layout/refMem64:)
		(prefix (only (backend amd64 block flow) F) backend/amd64/block/flow:)
		(only (model amd64 mem sem) bkM-lt bkM-nat)
		(only (backend amd64 step auto) apart)
		(only (backend amd64 block image) iUp iH iExps iApp))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/mems"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/exec:F)
		(import-unit F backend/amd64/step/heap:F)
		(import-unit F backend/amd64/step/auto:F)
		(import-unit F backend/amd64/layout/refMem:F)
		(import-unit F backend/amd64/layout/refMem64:F)
		(import-unit F backend/amd64/block/flow:F)
		(define (use th hs) (let loop ((hs (cdr hs)) (p `(Lsyl ,th ,(car hs)))) (if (null? hs) p (loop (cdr hs) `(Lmpd ,(car hs) ,p)))))
		# `W` is `M` but for the octets from offset `B` on
		(def F local p4cM_low ((M W B class) (dummy i set)) wff
			#"(x_seq W /\ x_len W = x_len M) /\ A. i (pNat i -> paLT i B -> x_at W i = x_at M i)")
		(theorem F p4cM_lowAt ((M W B I class)) #"p4cM_low M W B -> pNat I -> paLT I B -> x_at W I = x_at M I"
			(iExps 3
				'(!! opsUseNat i anlr
					(mpbid (Teqeqd (Lsyl x_atCong anrr) (Lsyl x_atCong anrr))
						(Lmpd (mpbird (Lsyl word_ltCongL anrr) (Lsyl anr anl))
							(Lmpd (Lsyl indNatCv anrl) (Lsyl (!! eal i) (Lsyl anr (Lsyl anl anll)))))))))
		(theorem F p4cM_lowFetch ((M W B A Q class))
			#"p4cM_low M W B -> x_fetch M A -> A = x_addr Q -> pNat Q -> paLT Q B -> x_fetch W A /\ x_byte W A = x_byte M A"
			(let*
				((off `(mEqTrd (Lsyl wrW_offsetCong ,(iH 5 3)) (Lsyl x_offsetAddr ,(iH 5 4)))) (f (iH 5 2))
					(eq `(mEqTrd (Lsyl x_atCong ,off) (mEqTrd ,(iApp 'p4cM_lowAt (iH 5 1) (iH 5 4) (iH 5 5)) (opsSym (Lsyl x_atCong ,off))))))
				(with-dummies (aux1)
					(iExps 5
						`(iand (iand (iand (iand (Lsyl anl (Lsyl anll ,f))
										(mpbird (Lsyl ordLtCongR (Lsyl anr (Lsyl anl ,(iH 5 1)))) (Lsyl anr (Lsyl anll ,f))))
									(mpbird (Lsyl bNatCong ,eq) (Lsyl anlr ,f)))
								(mpbird (Lsyl word_ltCongL ,eq) (Lsyl anr ,f))) ,eq)))))
		(theorem F p4cM_lowRd ((M W B Q Y class))
			#"p4cM_low M W B -> a64_rd M (x_addr Q) Y -> pNat Q -> word_le (pAdd Q u8) B -> a64_rd W (x_addr Q) Y"
			(let*
				((u (lambda (p) `(Lsyl ,p ,(iH 4 2)))) (nq (iH 4 3))
					(by
						(lambda (k p)
							(let ((nk `(La1i ,(bkM-nat k))))
								(iApp 'p4cM_lowFetch (iH 4 1) `(Lsyl ,p (Lsyl anl ,(iH 4 2)))
									`(Daddass (La1i tu400000) ,nq ,nk) `(sylc pAddNat ,nq ,nk)
									`(bkM_ltLe (sylc pAddNat ,nq ,nk) (bkM_addLtD ,nq ,nk (La1i ,(bkM-lt k 8))) ,(iH 4 4))))))
					(bs
						(list (by 0 '(Lsyl anll (Lsyl anl anl))) (by 1 '(Lsyl anlr (Lsyl anl anl)))
							(by 2 '(Lsyl anr (Lsyl anl anl))) (by 3 '(Lsyl anr anl)) (by 4 '(Lsyl anll (Lsyl anl anr)))
							(by 5 '(Lsyl anlr (Lsyl anl anr))) (by 6 '(Lsyl anr (Lsyl anl anr))) (by 7 '(Lsyl anr anr))))
					(f (lambda (i) `(Lsyl anl ,(list-ref bs i)))) (e (lambda (i) `(opsSym (Lsyl anr ,(list-ref bs i))))))
				(iExps 4
					`(iand (iand (iand (iand (iand ,(f 0) ,(f 1)) ,(f 2)) ,(f 3)) (iand (iand (iand ,(f 4) ,(f 5)) ,(f 6)) ,(f 7)))
						(mEqTrd (Lsyl anr ,(iH 4 2))
							(x_digitEq ,(e 0) (x_digitEq ,(e 1) (x_digitEq ,(e 2) (x_digitEq ,(e 3)
											(x_digitEq ,(e 4) (x_digitEq ,(e 5) (x_digitEq ,(e 6) ,(e 7)))))))))))))
		# An octet write: the octet, and the others
		(theorem F p4cM_wr8At ((M Q B W class)) #"p4_wr8 M (x_addr Q) B W -> pNat Q -> x_at W Q = B"
			(with-dummies (aux1)
				'(exp (mEqTrd (opsSym (Lsyl x_atMapped anr))
					(mEqTrd (Lsyl wrW_byteCong (opsSym (Dadd02 (sylc pAddNat (La1i tu400000) anr)))) (Lsyl anr (Lsyl anlr anl)))))))
		(theorem F p4cM_wr8Out ((M Q B W I class)) #"p4_wr8 M (x_addr Q) B W -> pNat Q -> pNat I -> ~ I = Q -> x_at W I = x_at M I"
			(let ((off `(Lsyl x_offsetAddr (Lsyl ,(iH 4 2) anl))))
				(iExps 4
					`(!! opsUseNat i ,(iH 4 3)
						(mpbid (Teqeqd (Lsyl x_atCong anrr) (Lsyl x_atCong anrr))
							(Lmpd
								(mpbird (oreqd (bitrd (Lsyl word_ltCongL anrr) (Lsyl ordLtCongR ,off))
										(noteqd (bitrd (Lsyl word_ltCongL anrr) (Lsyl ordLtCongR (Lsyl Taddeq1 ,off)))))
									(p4R_outside (Lsyl ,(iH 4 3) anl) (Lsyl ,(iH 4 2) anl) (Lsyl ,(iH 4 4) anl)))
								(Lmpd (Lsyl indNatCv anrl) (Lsyl (!! eal i) (Lsyl anr (Lsyl ,(iH 4 1) anl))))))))))
		(theorem F p4cM_wr8Low ((M Q B W C class))
			#"p4_wr8 M (x_addr Q) B W -> pNat Q -> word_le C Q -> p4cM_low M W C"
			(with-dummies (aux1)
				(let ((h (lambda (k) (iUp 2 (iH 3 k)))))
					(iExps 3
						`(iand (Lsyl anll ,(iH 3 1))
							(!! iald i (exp (exp ,(iApp 'p4cM_wr8Out (h 1) (h 2) '(Lsyl anr anl)
								`(inotda (sylc absurd (Lsyl ordIrrefl (Lsyl ,(h 2) anl))
									(mpbid (Lsyl word_ltCongL anr) (Lsyl (bkM_ltLe (Lsyl anr anl) anr ,(h 3)) anl)))))))))))))
		# A quadword write keeps the octets below it
		(theorem F p4cM_wrLow ((M Q X W C class))
			#"a64_wr M (x_addr Q) X W -> pNat Q -> word_le C Q -> p4cM_low M W C"
			(with-dummies (aux1)
				(let ((h (lambda (k) (iUp 2 (iH 3 k)))))
					(iExps 3
						`(iand (Lsyl anll ,(iH 3 1))
							(!! iald i (exp (exp
								(Lmpd (orld (mpbird (Lsyl ordLtCongR (Lsyl x_offsetAddr ,(h 2))) (bkM_ltLe (Lsyl anr anl) anr ,(h 3))))
									(Lmpd (Lsyl anr anl) (Lsyl (!! eal i) (Lsyl anr ,(h 1)))))))))))))
		# A quadword write below offset `H` keeps the octets from `H` on
		(theorem F p4cM_wrHi ((M Q X W H class) (i set))
			#"a64_wr M (x_addr Q) X W -> pNat Q -> word_le (pAdd Q u8) H -> pNat i -> x_at W (pAdd H i) = x_at M (pAdd H i)"
			(let ((off `(Lsyl x_offsetAddr ,(iUp 2 (iH 4 2)))) (q8 `(sylc pAddNat ,(iUp 2 (iH 4 2)) (La1i tu8))) (nt '(Lsyl indNatCv (Lsyl anrl anl))) (ni (iUp 2 (iH 4 4))))
				(iExps 4
					`(!! opsUse t ,(iH 4 3)
						(!! opsUseNat j (sylc pAddNat (mpbid (Lsyl bNatCong anrr) (sylc pAddNat (sylc pAddNat (Lsyl ,(iH 4 2) anl) (La1i tu8)) (Lsyl indNatCv anrl))) (Lsyl ,(iH 4 4) anl))
							(mpbid (Teqeqd (Lsyl x_atCong anrr) (Lsyl x_atCong anrr))
								(Lmpd
									(orrd (mpbird (noteqd (bitrd (Lsyl ordLtCongR (Lsyl Taddeq1 ,off))
											(Lsyl word_ltCongL (mEqTrd anrr (mEqTrd (Lsyl Taddeq1 (opsSym (Lsyl anrr anl))) (Daddass ,q8 ,nt ,ni))))))
										(sylc bkS_fnlt ,q8 (sylc pAddNat ,nt ,ni))))
									(Lmpd (Lsyl indNatCv anrl) (Lsyl (!! eal j) (Lsyl anr ,(iUp 2 (iH 4 1))))))))))))
		(theorem F p4cM_lenSeq ((M W N class)) #"bytes_seq M N -> x_seq W /\ x_len W = x_len M -> bytes_seq W N"
			'(exp (mpbid (Lsyl xSqCong (mEqTrd (Lsyl anr anr) (Lsyl x_seqLength anl))) (Lsyl anl anr))))
		# The relation of a heap to its octets: kept by what changes neither, and by an octet store
		(def F local p4cM_hi ((M W H class) (dummy i set)) wff #"(x_seq W /\ x_len W = x_len M) /\ A. i (pNat i -> x_at W (pAdd H i) = x_at M (pAdd H i))")
		(theorem F p4cM_keep ((N H Z M W class) (w set))
			#"p4_matches N H Z w M -> p4cM_hi M W H -> p4_matches N H Z w W"
			(with-dummies (aux1 aux2 aux3 aux4)
				(iExps 2
					`(iand (iand (iand ,(iApp 'p4cM_lenSeq `(Lsyl an3l ,(iH 2 1)) '(Lsyl anl anr)) (Lsyl anllr ,(iH 2 1))) (Lsyl anlr ,(iH 2 1)))
						(!! iald i (exp (mpbird (Lsyl fem_hbCongB (Lmpd (Lsyl indNatCv (Lsyl anl anr)) (Lsyl (!! eal i) (Lsyl anr (Lsyl anr anl)))))
							(Lmpd anr (Lsyl (!! eal i) (Lsyl anr (Lsyl ,(iH 2 1) anl)))))))))))
		(theorem F p4cM_point ((M W N H Z E B class) (w d set) (bound i set))
			#"p4_matches N H Z w M -> pNat H -> pNat E -> paLT E word_mod64 -> pNat B /\ paLT B word_mod8 -> fe_st w E B d -> p4_wr8 M (x_addr (pAdd H E)) B W -> word_below Z i -> fe_hb d i (x_at W (pAdd H i))"
			(let*
				((u (lambda (k) `(Lsyl ,(iH 8 k) anl))) (ni `(Lsyl indNatCv (Lsyl anl ,(u 8)))) (nq `(sylc pAddNat ,(u 2) ,(u 3)))
					(st (list (u 6) (u 3) (u 4) `(Lsyl anl ,(u 5)) `(Lsyl anr ,(u 5)))))
				(iExps 8
					`(casesd
						(exp (mpbird (Lsyl p4R_hbQ anr) (mpbird (Lsyl fem_hbCongB (mEqTrd (Lsyl x_atCong (Lsyl Taddeq2 anr)) ,(iApp 'p4cM_wr8At (u 7) nq)))
							,(use 'fe_stHb st))))
						(exp (mpbird (Lmpd anr ,(use 'fe_stAway st))
							(mpbird (Lsyl fem_hbCongB ,(iApp 'p4cM_wr8Out (u 7) nq `(sylc pAddNat ,(u 2) ,ni) `(mtd anr (Lmpd ,(u 2) (sylc word_cancel ,ni ,(u 3))))))
								(Lmpd ,(u 8) (Lsyl (!! eal i) (Lsyl anr ,(u 1)))))))))))
		(theorem F p4cM_store ((M W N H Z E B class) (w d set))
			#"p4_matches N H Z w M -> pNat H -> pNat E -> paLT E Z -> ws_w64 Z -> pNat B /\ paLT B word_mod8 -> fe_st w E B d -> p4_wr8 M (x_addr (pAdd H E)) B W -> p4_matches N H Z d W"
			(let* ((h (lambda (k) (iH 8 k))) (b `(Lsyl anl ,(h 6))) (o `(Lsyl anr ,(h 6))) (u (lambda (k) `(Lsyl ,(h k) anl)))
					(lim (lambda (h) (list 'bkS_Tsyl3 'ordTrans (h 3) (h 4) `(Lsyl anr ,(h 5))))))
				(with-dummies (aux1 aux2 aux3 aux4)
					(iExps 8
						`(iand (iand (iand ,(iApp 'p4cM_lenSeq `(Lsyl an3l ,(h 1)) `(Lsyl anll ,(h 8))) (Lsyl anllr ,(h 1)))
								,(iApp 'fe_stHeap (h 7) `(Lsyl anlr ,(h 1)) (h 3) (h 4) (h 5) b o))
							(!! iald i (exp ,(iApp 'p4cM_point (u 1) (u 2) (u 3) (lim u) (u 6) (u 7) (u 8) 'anr))))))))
		(theorem F p4cM_load ((M N H Z class) (w set) (bound e set)) #"p4_matches N H Z w M -> pNat H -> word_below Z e -> fe_hb w e (x_byte M (x_addr (pAdd H e)))"
			(with-dummies ()
				(iExps 3
					`(mpbird (Lsyl fem_hbCongB (Lsyl x_atMapped (sylc pAddNat ,(iH 3 2) (Lsyl indNatCv (Lsyl anl anr)))))
						(Lmpd anr (Lsyl (!! eal e) (Lsyl anr ,(iH 3 1))))))))
		# Every table cell lies before every heap
		(def F local p4cM_off ((L C class)) class #"pAdd p4_entryEnd (pAdd (p4_slotsLen (p4c_total L)) (pMul u8 C))")
		(define hdr '(La1i (pAddNat x_elf78Nat bkL_tenNat)))
		(define slots '(La1i (pMulNat bkL_tenNat p4cL_totalNat)))
		(theorem F p4cM_offNat ((L C class)) #"pNat C -> pNat (p4cM_off L C)"
			`(sylc pAddNat ,hdr (sylc pAddNat ,slots (sylc pMulNat (La1i tu8) Lid))))
		(theorem F p4cM_caOff ((L C class)) #"pNat C -> p4c_ca L C = x_addr (p4cM_off L C)"
			(let ((base '(mEqTrd (La1i bkI_base) (Daddass (La1i tu400000) (La1i x_elf78Nat) (La1i bkL_tenNat)))) (cells '(sylc pMulNat (La1i tu8) Lid)))
				`(mEqTrd (Lsyl Taddeq1 @ mEqTrd (Lsyl Taddeq1 ,base) (Daddass (La1i tu400000) ,hdr ,slots)) @ mEqTrd
					(Daddass (La1i tu400000) (sylc pAddNat ,hdr ,slots) ,cells) (Taddeq2d (Daddass ,hdr ,slots ,cells)))))
		(theorem F p4cM_offFit ((L D C R class))
			#"pNat C -> paLT C (bk_ncells (p4_old D)) -> word_le (pAdd (p4cM_off L C) u8) (p4_hstart (p4c_total L) D R)"
			(let*
				((n8 '(La1i tu8)) (nc '(Lsyl anl anl)) (nd '(Lsyl indNatCv anrl)) (c8 `(sylc pMulNat ,n8 ,nc)) (d8 `(sylc pMulNat ,n8 ,nd)) (ps '(La1i bkS_sumNat))
					(sc `(sylc pAddNat ,slots ,c8)) (o `(sylc pAddNat ,hdr ,sc)) (rest `(sylc pAddNat ,d8 ,ps))
					(cells `(mEqTrd (Tmuleq2d (mEqTrd (opsSym anrr) (DaddSass ,nc ,nd))) (mEqTrd (Dmuladd ,n8 ,nc (Lsyl pSuccNat ,nd))
							(Taddeq2d (mEqTrd (DmulS2 ,n8 ,nd) (Daddcom ,d8 ,n8)))))))
				`(exp @ !! opsUse d anr @ word_leI ,rest
					(mEqTrd (Daddass ,o ,n8 ,rest) @ mEqTrd (Daddass ,hdr ,sc (sylc pAddNat ,n8 ,rest)) @ Taddeq2d @ mEqTrd
						(Daddass ,slots ,c8 (sylc pAddNat ,n8 ,rest)) @ opsSym @ mEqTrd (Lsyl Taddeq1 (Taddeq2d ,cells)) @ mEqTrd
						(Daddass ,slots (sylc pAddNat ,c8 (sylc pAddNat ,n8 ,d8)) ,ps) @ Taddeq2d @ mEqTrd
						(Daddass ,c8 (sylc pAddNat ,n8 ,d8) ,ps) @ Taddeq2d @ Daddass ,n8 ,d8 ,ps))))
		# The heaps of a world in memory
		(theorem F p4cM_hiOf ((M Q X W H class))
			#"a64_wr M (x_addr Q) X W -> pNat Q -> word_le (pAdd Q u8) H -> p4cM_hi M W H"
			(with-dummies ()
				(iExps 3 `(iand (Lsyl bkM_wrSeq ,(iH 3 1)) (!! iald i (imp (imp p4cM_wrHi)))))))
		(theorem F p4cM_memsWr ((L D C X class) (w m m2 set))
			#"p4c_mems L D w m -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> paLT C (bk_ncells (p4_old D)) -> p4c_mems L D w m2"
			(with-dummies ()
				(let ((u (lambda (k) (iUp 2 (iH 4 k)))))
					(iExps 4
						`(!! iald r (exp
								,(use 'p4cM_keep
									(list `(Lmpd anr (Lsyl (!! eal r) (Lsyl ,(iH 4 1) anl)))
										(use 'p4cM_hiOf
											(list `(mpbid (bkM_wrD (La1i mEqId) (Lsyl p4cM_caOff (Lsyl ,(iH 4 3) anl)) (La1i mEqId)) (Lsyl ,(iH 4 2) anl))
												`(Lsyl p4cM_offNat (Lsyl ,(iH 4 3) anl))
												`(sylc p4cM_offFit (Lsyl ,(iH 4 3) anl) (Lsyl ,(iH 4 4) anl))))))))))))
		(theorem F p4cM_memsSame ((L D class) (w d m set)) #"p4c_mems L D w m -> fem_msame w d -> p4c_mems L D d m"
			'(Lcom12 (bi2d (!! aleqd r @ imeq2d @ aneqd (aneq2d fem_msHeap) (!! aleqd i @ imeq2d fem_msHb)))))
		(theorem F p4cM_placeCong ((L D R S class)) #"R = S -> p4_hstart (p4c_total L) D R = p4_hstart (p4c_total L) D S"
			'(Taddeq2d (Taddeq2d p4_prefixCong)))
		(theorem F p4cM_memsStore ((L D E B class) (w d m m2 r set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) r -> pNat E -> paLT E (p4_hlen D r) -> pNat B /\ paLT B word_mod8 -> fe_st w E B d -> p4_wr8 m (pAdd (p4c_ha L D r) E) B m2 -> p4c_mems L D d m2"
			(with-dummies ()
				(let* ((u (lambda (k) (iUp 1 (iH 8 k)))) (hp `(Lsyl p4cL_srcHeaps (Lsyl anl ,(u 1)))) (hn '(La1i p4cH_hstartNat))
						(sr (use 'p4cH_one (list hp 'anr (u 3)))))
					(iExps 8
						`(!! iald s (exp
								,(use 'p4cM_store
									(list `(Lmpd anr (Lsyl (!! eal s) (Lsyl ,(iH 8 2) anl))) hn (u 4)
										`(mpbird (Lsyl ordLtCongR (Lsyl p4_hlenCong ,sr)) ,(u 5))
										`(sylc p4cH_lenWord ,(u 1) anr) (u 6) (u 7)
										`(mpbid (p4cX_wr8D (La1i mEqId)
												(mEqTrd (Daddass (La1i tu400000) ,hn ,(u 4)) (Taddeq2d (Lsyl Taddeq1 (opsSym (Lsyl p4cM_placeCong ,sr))))) (La1i mEqId)) ,(u 8))))))))))
		(theorem F p4cM_memsStore64 ((L D E X class) (w d m m2 r set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) r -> pNat E -> paLT E (p4_lim64 (p4_hlen D r)) -> pNat X /\ paLT X word_mod64 -> p4_st64 w E X d -> a64_wr m (pAdd (p4c_ha L D r) E) X m2 -> p4c_mems L D d m2"
			(with-dummies ()
				(let* ((u (lambda (k) (iUp 1 (iH 8 k)))) (hp `(Lsyl p4cL_srcHeaps (Lsyl anl ,(u 1)))) (hn '(La1i p4cH_hstartNat))
						(sr (use 'p4cH_one (list hp 'anr (u 3)))))
					(iExps 8
						`(!! iald s (exp
								,(use 'p4_refStore64
									(list `(Lmpd anr (Lsyl (!! eal s) (Lsyl ,(iH 8 2) anl))) hn (u 4)
										`(mpbird (Lsyl ordLtCongR (Lsyl p4_lim64Cong (Lsyl p4_hlenCong ,sr))) ,(u 5))
										`(sylc p4cH_lenWord ,(u 1) anr) (u 6) (u 7)
										`(mpbid (bkM_wrD (La1i mEqId)
												(mEqTrd (Daddass (La1i tu400000) ,hn ,(u 4)) (Taddeq2d (Lsyl Taddeq1 (opsSym (Lsyl p4cM_placeCong ,sr))))) (La1i mEqId)) ,(u 8))))))))))
		(theorem F p4cM_memsLoad64 ((L D P E X class) (w m set) (bound r set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) r -> pNat E -> paLT E (p4_lim64 (p4_hlen D r)) -> a64_rd m (pAdd (p4c_ha L D r) E) X -> fer_op word_V P ir_fLoad64 (ir_l3 E fe_hM w) X"
			(with-dummies ()
				(let ((hn '(La1i p4cH_hstartNat)))
					(iExps 6
						(use 'p4_refLoad64
							(list `(Lmpd ,(iH 6 3) (Lsyl (!! eal r) ,(iH 6 2))) hn (iH 6 4) (iH 6 5) `(sylc p4cH_lenWord ,(iH 6 1) ,(iH 6 3))
								`(mpbid (bkM_rdD (La1i mEqId) (Daddass (La1i tu400000) ,hn ,(iH 6 4)) (La1i mEqId)) ,(iH 6 6))))))))
		(theorem F p4cM_memsLoad ((L D class) (w m set) (bound r e set))
			#"p4c_mems L D w m -> word_below (p4_nh D) r -> word_below (p4_hlen D r) e -> fe_hb w e (x_byte m (pAdd (p4c_ha L D r) e))"
			(with-dummies ()
				(let ((hn '(La1i p4cH_hstartNat)))
					(iExps 3
						`(mpbird (Lsyl fem_hbCongB (Lsyl wrW_byteCong (Daddass (La1i tu400000) ,hn (Lsyl indNatCv (Lsyl anl anr)))))
							,(use 'p4cM_load (list `(Lmpd ,(iH 3 2) (Lsyl (!! eal r) ,(iH 3 1))) hn 'anr)))))))
		(theorem F p4cM_sok ((L D P E B class) (w m set) (bound r set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) r -> pNat E -> paLT E (p4_hlen D r) -> pNat B /\ paLT B word_mod8 -> fem_sok P B E w"
			(with-dummies (aux1)
				(let ((hp `(Lsyl p4cL_srcHeaps (Lsyl anl ,(iH 6 1)))))
					(iExps 6
						(use '(! fem_sokI P (p4_hlen D r) B E w)
								(list `(Lsyl anlr (Lmpd ,(iH 6 3) (Lsyl (!! eal r) ,(iH 6 2)))) (iH 6 4) (iH 6 5)
									`(sylc p4cH_lenWord ,(iH 6 1) ,(iH 6 3)) `(Lsyl anl ,(iH 6 6)) `(Lsyl anr ,(iH 6 6))))))))
		# What a heap store keeps: every cell, and the octets below the cells
		(theorem F p4cM_storeLow ((L D E B class) (m m2 r set))
			#"pNat E -> p4_wr8 m (pAdd (p4c_ha L D r) E) B m2 -> p4cM_low m m2 (p4_hstart (p4c_total L) D r)"
			(let ((hn '(La1i p4cH_hstartNat)))
				`(exp ,(use 'p4cM_wr8Low
						(list `(mpbid (p4cX_wr8D (La1i mEqId) (Daddass (La1i tu400000) ,hn anl) (La1i mEqId)) anr)
							`(sylc pAddNat ,hn anl) '(word_leI anl (La1i mEqId)))))))
		(theorem F p4cM_storeLow64 ((L D E X class) (m m2 r set))
			#"pNat E -> a64_wr m (pAdd (p4c_ha L D r) E) X m2 -> p4cM_low m m2 (p4_hstart (p4c_total L) D r)"
			(let ((hn '(La1i p4cH_hstartNat)))
				`(exp ,(use 'p4cM_wrLow
						(list `(mpbid (bkM_wrD (La1i mEqId) (Daddass (La1i tu400000) ,hn anl) (La1i mEqId)) anr)
							`(sylc pAddNat ,hn anl) '(word_leI anl (La1i mEqId)))))))
		# A store `f` of 8 or 64 bits: the value stored, the step of the world, the one of the memory, and the precondition
		(def F local p4cM_val ((F X class)) wff #"F = ir_eStore8 /\ (pNat X /\ paLT X word_mod8) \/ F = ir_eStore64 /\ (pNat X /\ paLT X word_mod64)")
		(def F local p4cM_st ((F class) (w set) (E X class) (d set)) wff #"F = ir_eStore8 /\ fe_st w E X d \/ F = ir_eStore64 /\ p4_st64 w E X d")
		(def F local p4cM_wr ((F M A X W class)) wff #"F = ir_eStore8 /\ p4_wr8 M A X W \/ F = ir_eStore64 /\ a64_wr M A X W")
		(def F local p4cM_can ((F P X E class) (w set)) wff #"F = ir_eStore8 /\ fem_sok P X E w \/ F = ir_eStore64 /\ p4_sok64 P X E w")
		(define kinds-ne (apart '(ir_eStore8) '(ir_eStore64)))
		(theorem F p4cM_at8 ((F class) (A B wff)) #"F = ir_eStore8 -> (F = ir_eStore8 /\ A \/ F = ir_eStore64 /\ B <-> A)"
			`(ibid (eord (exp anrr) (exp (p4c_clash ,kinds-ne anl anrl))) (exp (orld (iand anl anr)))))
		(theorem F p4cM_at64 ((F class) (A B wff)) #"F = ir_eStore64 -> (F = ir_eStore8 /\ A \/ F = ir_eStore64 /\ B <-> B)"
			`(ibid (eord (exp (p4c_clash ,kinds-ne anrl anl)) (exp anrr)) (exp (orrd (iand anl anr)))))
		(theorem F p4cM_limAt8 ((f set) (Z class)) #"f = ir_eStore8 -> p4c_lim f Z = Z" '(Lsyl wr_iteF (Lsyl p4c_wide8 orr)))
		(theorem F p4cM_limAt64 ((f set) (Z class)) #"f = ir_eStore64 -> p4c_lim f Z = p4_lim64 Z" '(Lsyl wr_iteT orr))
		# `(kinds n p)`: a proof for both kinds with `p4c_store f` the first of `n` hypotheses. `p` gets the lemma of the
		# kind among 2, hypothesis `k`, hypothesis `k` at the kind, hypothesis `k` as the bound
		(define (kinds n goal p)
			(let ((one (lambda (at lim pick)
							(let* ((h (lambda (k) `(Lsyl ,(iH n k) anl))) (q (p pick h (lambda (k) `(mpbid (Lsyl ,at anr) ,(h k))) (lambda (k) `(mpbid (Lsyl ordLtCongR (Lsyl ,lim anr)) ,(h k))))))
								`(exp ,(if goal `(mpbird (Lsyl ,at anr) ,q) q))))))
				(iExps n
					`(Lmpd ,(iH n 1)
						(eord ,(one 'p4cM_at8 'p4cM_limAt8 (lambda (a b) a)) ,(one 'p4cM_at64 'p4cM_limAt64 (lambda (a b) b)))))))
		(theorem F p4cM_canI ((L D P E X class) (f w m set) (bound r set))
			#"p4c_store f -> p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) r -> pNat E -> paLT E (p4c_lim f (p4_hlen D r)) -> p4cM_val f X -> p4cM_can f P X E w"
			(kinds 7 #t
				(lambda (pick h at lim)
					(pick (use 'p4cM_sok (list (h 2) (h 3) (h 4) (h 5) (lim 6) (at 7)))
						(use 'p4_refSok64 (list `(Lmpd ,(h 4) (Lsyl (!! eal r) ,(h 3))) (h 5) (lim 6) `(sylc p4cH_lenWord ,(h 2) ,(h 4)) (at 7)))))))
		(theorem F p4cM_canSt ((P E X class) (f w set) (bound d set))
			#"p4c_store f -> p4cM_can f P X E w -> E. d p4cM_st f w E X d"
			(with-dummies (aux1 aux2 aux3 aux4)
				(kinds 2 #f
					(lambda (pick h at lim)
						`(Lmpd (Lsyl anr ,(at 2)) (!! eximd d (exp (mpbird (Lsyl ,(pick 'p4cM_at8 'p4cM_at64) (Lsyl anr anl)) anr))))))))
		(theorem F p4cM_stSame ((E X class) (f w d set))
			#"p4c_store f -> p4cM_st f w E X d -> pNat E -> paLT E word_mod64 -> p4cM_val f X -> fem_tsame w d"
			(kinds 5 #f
				(lambda (pick h at lim)
					(pick (use 'fem_stTs (list (at 2) (h 3) (h 4) `(Lsyl anl ,(at 5)) `(Lsyl anr ,(at 5))))
						(use 'p4_st64Same (list (at 2) (h 3) (h 4) (at 5)))))))
		(theorem F p4cM_wrMems ((L D E X class) (f w d m m2 r set))
			#"p4c_store f -> p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) r -> pNat E -> paLT E (p4c_lim f (p4_hlen D r)) -> p4cM_val f X -> p4cM_st f w E X d -> p4cM_wr f m (pAdd (p4c_ha L D r) E) X m2 -> p4c_mems L D d m2"
			(kinds 9 #f
				(lambda (pick h at lim)
					(use (pick 'p4cM_memsStore 'p4cM_memsStore64) (list (h 2) (h 3) (h 4) (h 5) (lim 6) (at 7) (at 8) (at 9))))))
		(theorem F p4cM_wrLows ((L D E X class) (f m m2 r set))
			#"p4c_store f -> pNat E -> p4cM_wr f m (pAdd (p4c_ha L D r) E) X m2 -> p4cM_low m m2 (p4_hstart (p4c_total L) D r)"
			(kinds 3 #f (lambda (pick h at lim) (use (pick 'p4cM_storeLow 'p4cM_storeLow64) (list (h 2) (at 3))))))
		(theorem F p4cM_lowCell ((L D C R Y M W class))
			#"p4cM_low M W (p4_hstart (p4c_total L) D R) -> a64_rd M (p4c_ca L C) Y -> pNat C -> paLT C (bk_ncells (p4_old D)) -> a64_rd W (p4c_ca L C) Y"
			(let ((ca `(bkM_rdD (La1i mEqId) (Lsyl p4cM_caOff ,(iH 4 3)) (La1i mEqId))))
				(iExps 4
					`(mpbird ,ca ,(use 'p4cM_lowRd (list (iH 4 1) `(mpbid ,ca ,(iH 4 2)) `(Lsyl p4cM_offNat ,(iH 4 3)) `(sylc p4cM_offFit ,(iH 4 3) anr)))))))
		(theorem F p4cM_lowMem ((L D R class) (m m2 set))
			#"p4cM_low m m2 (p4_hstart (p4c_total L) D R) -> p4c_mem L D m -> p4c_mem L D m2"
			(let* ((nz 'pZeroNat) (pos `(ax_mp ,(bkM-lt 0 64) (ax_mp (pMulNat bkL_lenNat pTheNat) (ax_mp pZeroNat wrW_ltAddR)))) (noff `(ax_mp ,nz p4cM_offNat)) (off `(mEqTrd (Lsyl wrW_offsetCong (La1i (ax_mp ,nz p4cM_caOff))) (La1i (ax_mp ,noff x_offsetAddr)))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				`(exp (iand (iand (Lsyl anl (Lsyl anl anl)) (mpbird (noteqd (Lsyl word_ltCongL (Lsyl anr (Lsyl anl anl)))) (Lsyl anr (Lsyl anl anr))))
						(!! iald i (exp (exp (mEqTrd
								,(use 'p4cM_lowAt (list '(Lsyl anl anll) '(Lsyl anr anl)
										`(bkM_ltLe (Lsyl anr anl)
											(bkS_Tsyl3 wrW_ltAddR (Lsyl anr anl) (La1i tu8) (mpbid (Lsyl ordLtCongR ,off) anr)) (La1i (ax_mp ,pos (ax_mp ,nz p4cM_offFit))))))
								(Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl (!! eal i) (Lsyl anr ,(iUp 2 'anr))))))))))))))))
