# Transpiled once from R3.2.1/stage/R3.3.1/writer/writer.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R3.3.1 writer writer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R3.3.1 writer image) F) R3.2.1/stage/R3.3.1/writer/image:))
	(export F wrW_step wrW_growN)
	(begin
		(define F (unit "R3.2.1/stage/R3.3.1/writer/writer"))
		(import-unit F R3.2.1/stage/R3.3.1/writer/image:F)
		(theorem F wrW_offCong ((T A B class)) #"A = B -> wr_off T A = wr_off T B"
			(fresh
				'(!! mAbsCond i @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @
					aneq2d @ aneq1d Teqeq2)))
		(theorem F wrW_peCong ((A B class) (i set)) #"A = B -> (pEl i A <-> pEl i B)"
			'(bitr3g (bicom bElCv) (bicom bElCv) bCEval))
		(theorem F wrW_offsetCong ((A B class)) #"A = B -> x_offset A = x_offset B"
			(fresh
				'(!! mAbsCond k @ !! exeqd y @ aneq1d @ aneq2d @ !! aleqd i @ imeq2d @ bieq1d @ Lsyl
					wrW_peCong @ !! mAbsCond j @ aneq2d Teqeq2)))
		(theorem F wrW_byteCong ((M A B class)) #"A = B -> x_byte M A = x_byte M B"
			'(Lsyl x_atCong wrW_offsetCong))
		(theorem F wrW_rxCong ((M A B class)) #"A = B -> (x_rx M A <-> x_rx M B)"
			'(aneqd (Teqeqd (Lsyl Taddeq2 wrW_offsetCong) Lid) (Lsyl word_ltCongL wrW_offsetCong)))
		(theorem F wrW_fetchCong ((M A B class)) #"A = B -> (x_fetch M A <-> x_fetch M B)"
			'(aneqd (aneqd wrW_rxCong (Lsyl bNatCong wrW_byteCong)) (Lsyl word_ltCongL wrW_byteCong)))
		(theorem F wrW_atCongM ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			(fresh '(!! exeqd p @ aneq2d bCEval)))
		(theorem F wrW_seqCongM ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)"
			(fresh
				'(aneqd
					(aneqd
						(aneqd (aneq2d (!! aleqd t @ imeq1d bCEval))
							(!! aleqd i @ imeq2d @ !! exeqd b wrW_atCongM))
						(!! aleqd i @ !! aleqd b @ imeq1d wrW_atCongM))
					(!! aleqd i @ !! aleqd b @ !! aleqd c @ imeqd wrW_atCongM (imeq1d wrW_atCongM)))))
		(theorem F wrW_atR ((A N B S L J class))
			#"bytes_seq (bytes_cat A N B) S -> bytes_seq B L -> pNat N -> pNat J -> paLT J L -> x_at (bytes_cat A N B) (pAdd N J) = x_at B J"
			(fresh
				'(exp @ exp @ exp @ exp @ !! opsUseNat j anlr @ !! opsUse b
					(sylc bytes_total (anwl an3lr) (iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl anr)))) @
					!! opsUseNat i (anwll (sylc pAddNat anllr anlr)) @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @
					mEqTrd
					(sylc x_atRead (anwll (anwl an4l))
						(sylc bytes_catR anlr (mEqTrd (Taddeq2d (anwll anrr)) (opsSym anrr)))) @ mEqTrd
					(opsSym @ sylc x_atRead (anwll (anwl an3lr)) anlr) (anwll (Lsyl x_atCong anrr)))))
		(theorem F wrW_atL ((A N B S L J class))
			#"bytes_seq (bytes_cat A N B) S -> bytes_seq A L -> pNat J -> paLT J L -> x_at (bytes_cat A N B) J = x_at A J"
			(fresh
				'(exp @ exp @ exp @ !! opsUseNat j anlr @ !! opsUse b
					(sylc bytes_total (anwl anllr) (iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl anr)))) @
					mEqTrd (anwl (Lsyl x_atCong (opsSym anrr))) @ mEqTrd
					(sylc x_atRead (anwl (anwl an3l)) (Lsyl bytes_catL anr)) @ mEqTrd
					(opsSym @ sylc x_atRead (anwl (anwl anllr)) anr) (anwl (Lsyl x_atCong anrr)))))
		(theorem F wrW_oct ((M S Q class))
			#"bytes_seq M S -> pNat Q -> paLT Q S -> pNat (x_at M Q) /\ paLT (x_at M Q) word_mod8"
			(fresh
				'(exp @ exp @ !! opsUseNat q anlr @ !! opsUse b
					(sylc bytes_total (anwl anll) (iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl anr)))) @
					iand
					(mpbird
						(Lsyl bNatCong @ mEqTrd (anwl (Lsyl x_atCong (opsSym anrr)))
							(sylc x_atRead (anwl (anwl anll)) anr))
						(Lsyl bNatCv @ Lsyl anl @ Lsyl anr @ sylc bytes_bound (anwl (anwl anll)) anr))
					(mpbird
						(Lsyl word_ltCongL @ mEqTrd (anwl (Lsyl x_atCong (opsSym anrr)))
							(sylc x_atRead (anwl (anwl anll)) anr))
						(Lsyl anr @ Lsyl anr @ sylc bytes_bound (anwl (anwl anll)) anr)))))
		(theorem F wrW_ltAddR ((A B C class)) #"pNat A -> pNat C -> paLT A B -> paLT A (pAdd B C)"
			(fresh
				'(exp @ exp @ !! opsUse d anr @ word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (anwl anlr)) @
					mEqTrd (opsSym @ Daddass (Lsyl pSuccNat (anwl anll)) (Lsyl indNatCv anrl) (anwl anlr))
					(Lsyl Taddeq1 anrr))))
		(theorem F wrW_ltAddL ((A B C class)) #"pNat A -> pNat C -> paLT A B -> paLT (pAdd C A) (pAdd C B)"
			(fresh
				'(exp @ exp @ !! opsUse d anr @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(Lsyl Taddeq1 @ opsSym @ DaddS2 (anwl anlr) (anwl anll)) @ mEqTrd
					(Daddass (anwl anlr) (Lsyl pSuccNat (anwl anll)) (Lsyl indNatCv anrl)) (Lsyl Taddeq2 anrr))))
		(theorem F wrW_ltLe ((A B C class)) #"pNat A -> paLT A B -> word_le B C -> paLT A C"
			(fresh
				'(exp @ exp @ !! opsUse d (anwl anr) @ !! opsUse e (anwl anr) @ word_ltI
					(sylc pAddNat (anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl)) @ mEqTrd
					(opsSym @ Daddass (Lsyl pSuccNat (anwl (anwl anll))) (anwl (Lsyl indNatCv anrl))
						(Lsyl indNatCv anrl)) @ mEqTrd (Lsyl Taddeq1 (anwl anrr)) anrr)))
		(theorem F wrW_offLe ((T K N class)) #"pNat K -> paLT K N -> word_le (wr_off T (ms K)) (wr_off T N)"
			(fresh
				'(exp @ !! opsUse e anr @ !! opsUse d
					(sylc wr_offMono (anwl (Lsyl pSuccNat anl)) (Lsyl indNatCv anrl)) @ word_leI
					(Lsyl indNatCv anrl) (mEqTrd anrr (anwl (Lsyl wrW_offCong anrr))))))
		(theorem F wrW_idx ((T K N J class))
			#"pNat K -> paLT K N -> pNat J -> paLT J (wr_insLen T K) -> paLT (pAdd (wr_off T K) J) (wr_off T N)"
			'(exp @ exp @ exp @ Lmpd (anwl @ anwl @ sylc wrW_offLe anl anr) @ Lmpd
				(mpbird (Lsyl ordLtCongR (Lsyl wr_offSucc an3l))
					(Lmpd anr @ sylc wrW_ltAddL anlr (Lsyl wr_offNat an3l))) @ Lsyl wrW_ltLe
				(sylc pAddNat (Lsyl wr_offNat an3l) anlr)))
		(theorem F pub wr_entryRip ((T class)) #"wr_rip T mz = x_entry"
			'(Taddeq2 @ Teqtr (Taddeq2 wr_offZero) (Tadd0 x_elf78Nat)))
		(theorem F pub wr_ripNext ((T K class))
			#"pNat K -> wr_rip T (ms K) = pAdd (wr_rip T K) (wr_insLen T K)"
			'(mEqTrd (Taddeq2d @ Taddeq2d wr_offSucc) @ mEqTrd
				(Taddeq2d @ opsSym @ Daddass (La1i x_elf78Nat) wr_offNat (La1i wr_insLenNat))
				(opsSym @ Daddass (La1i tu400000) (sylc pAddNat (La1i x_elf78Nat) wr_offNat)
					(La1i wr_insLenNat))))
		(theorem F pub wr_imageLen ((T V F N D class))
			#"wr_ok T V F N D -> x_len (wr_image T V F N D) = wr_size T N D"
			'(Lsyl x_seqLength wr_imageSeq))
		(theorem F wrW_fetchAt ((M A Q S B class))
			#"bytes_seq M S -> pNat Q -> paLT Q S -> A = x_addr Q -> x_at M Q = B -> x_fetch M A /\ x_byte M A = B"
			'(exp @ exp @ exp @ exp @ iand
				(iand
					(iand
						(mpbird (Lsyl wrW_rxCong anlr)
							(sylc x_mapped an3lr (mpbird (Lsyl ordLtCongR (Lsyl x_seqLength an4l)) anllr)))
						(mpbird (Lsyl bNatCong @ mEqTrd (Lsyl wrW_byteCong anlr) (Lsyl x_atMapped an3lr))
							(Lsyl anl @ Lmpd anllr @ sylc wrW_oct an4l an3lr)))
					(mpbird (Lsyl word_ltCongL @ mEqTrd (Lsyl wrW_byteCong anlr) (Lsyl x_atMapped an3lr))
						(Lsyl anr @ Lmpd anllr @ sylc wrW_oct an4l an3lr)))
				(mEqTrd (mEqTrd (Lsyl wrW_byteCong anlr) (Lsyl x_atMapped an3lr)) anr)))
		(theorem F wrW_seqC ((T V F N D class))
			#"wr_ok T V F N D -> bytes_seq (wr_code T V F N N) (wr_off T N)"
			(fresh '(Lmpd (orld (La1i mEqId)) @ Lmpd (Lsyl anl anll) @ Lsyl wr_codeSeq anll)))
		(theorem F wrW_seqCD ((T V F N D class))
			#"wr_ok T V F N D -> bytes_seq (bytes_cat (wr_code T V F N N) (wr_off T N) D) (pAdd (wr_off T N) (x_len D))"
			'(sylc bytes_catSeq wrW_seqC anrl))
		(theorem F wrW_lenNat ((T V F N D class)) #"wr_ok T V F N D -> pNat (x_len D)"
			'(Lsyl bytes_nat anrl))
		(theorem F wrW_offNNat ((T V F N D class)) #"wr_ok T V F N D -> pNat (wr_off T N)"
			(fresh '(Lsyl wr_offNat @ Lsyl anl anll)))
		(theorem F wrW_core ((T V F N D K J B class))
			#"wr_ok T V F N D -> pNat K -> pNat J -> paLT (pAdd (wr_off T K) J) (pAdd (wr_off T N) (x_len D)) -> x_at (bytes_cat (wr_code T V F N N) (wr_off T N) D) (pAdd (wr_off T K) J) = B -> x_fetch (wr_image T V F N D) (pAdd (wr_rip T K) J) /\ x_byte (wr_image T V F N D) (pAdd (wr_rip T K) J) = B"
			'(exp @ exp @ exp @ exp @ Lmpd
				(mEqTrd
					(Lmpd anlr @ Lmpd (sylc pAddNat (Lsyl wr_offNat an3lr) anllr) @ Lmpd (La1i x_elf78Nat) @
						sylc wrW_atR (Lsyl wr_imageSeq an4l) (Lsyl wrW_seqCD an4l)) anr) @ Lmpd
				(mEqTrd
					(Daddass (La1i tu400000) (sylc pAddNat (La1i x_elf78Nat) (Lsyl wr_offNat an3lr)) anllr)
					(Taddeq2d @ Daddass (La1i x_elf78Nat) (Lsyl wr_offNat an3lr) anllr)) @ Lmpd
				(Lmpd anlr @ sylc wrW_ltAddL (sylc pAddNat (Lsyl wr_offNat an3lr) anllr) (La1i x_elf78Nat)) @
				Lmpd (sylc pAddNat (La1i x_elf78Nat) (sylc pAddNat (Lsyl wr_offNat an3lr) anllr)) @ Lsyl
				wrW_fetchAt (Lsyl wr_imageSeq an4l)))
		(theorem F pub wr_fetch ((T V F N D K J class))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> pNat J -> paLT J (wr_insLen T K) -> x_fetch (wr_image T V F N D) (pAdd (wr_rip T K) J) /\ x_byte (wr_image T V F N D) (pAdd (wr_rip T K) J) = x_at (wr_enc T V F N K) J"
			'(exp @ exp @ exp @ exp @ Lmpd
				(mEqTrd
					(Lmpd (Lmpd anr @ Lmpd anlr @ sylc wrW_idx an3lr anllr) @ Lmpd
						(sylc pAddNat (Lsyl wr_offNat an3lr) anlr) @ sylc wrW_atL (Lsyl wrW_seqCD an4l)
						(Lsyl wrW_seqC an4l))
					(Lmpd anr @ Lmpd anlr @ Lmpd anllr @ sylc wr_codeRead (Lsyl anll an4l) an3lr)) @ Lmpd
				(Lmpd (Lmpd anr @ Lmpd anlr @ sylc wrW_idx an3lr anllr) @ sylc wrW_ltAddR
					(sylc pAddNat (Lsyl wr_offNat an3lr) anlr) (Lsyl wrW_lenNat an4l)) @ Lmpd anlr @ sylc
				wrW_core an4l an3lr))
		(theorem F wrW_decCong
			((G wff) (M P I V L N I2 V2 L2 N2 class) (hi #"G -> I = I2") (hv #"G -> V = V2")
				(hl #"G -> L = L2") (hn #"G -> N = N2") (h #"G -> x_decode M P I V L N"))
			#"G -> x_decode M P I2 V2 L2 N2"
			(let* ((f '(aneqd (aneqd (Teqeq1d hi) (Teqeq1d hv)) (aneqd (Teqeq1d hl) (Teqeq1d hn)))))
				`(mpbid
					(oreqd
						(aneqd
							(aneqd
								(aneq2d (oreqd (oreqd (Teqeq1d hi) (Teqeq1d hi)) (oreqd (Teqeq1d hi) (Teqeq1d hi))))
								(aneq2d (Teqeq1d hi))) ,f) (aneq2d ,f)) h)))
		(theorem F wrW_read
			((G wff) (M A N I V class) (e #"G -> M = A") (s #"G -> bytes_seq M N") (ni #"pNat I")
				(nv #"G -> pNat V") (h #"lit_hit A I V"))
			#"G -> x_at M I = V"
			(fresh
				'(!! opsUseNat i (La1i ni) @ !! opsUseNat b (anwl nv) @ mEqTrd
					(Lsyl x_atCong (opsSym (anwl anrr))) @ mEqTrd
					(sylc x_atRead (anwll s)
						(mpbird (Lsyl wrW_atCongM (anwll e)) (sylc (!! lit_get i b h) (anwl anrr) anrr))) anrr)))
		(theorem F wrW_byteAt
			((G wff) (T V F N D K J W A L class) (ok #"G -> wr_ok T V F N D") (nk #"G -> pNat K")
				(lk #"G -> paLT K N") (el #"G -> wr_insLen T K = L") (ea #"G -> wr_enc T V F N K = A")
				(nj #"pNat J") (lj #"paLT J L") (nw #"G -> pNat W") (h #"lit_hit A J W"))
			#"G -> x_fetchAt (wr_image T V F N D) (wr_rip T K) J /\ W = x_codeAt (wr_image T V F N D) (wr_rip T K) J"
			(fresh
				(let*
					((f
							'(Lmpd (mpbird (Lsyl ordLtCongR el) (La1i lj))
								(Lmpd (La1i nj) (Lmpd lk (sylc wr_fetch ok nk))))))
					`(iand (Lsyl anl ,f)
						(opsSym
							(mEqTrd (Lsyl anr ,f)
								(wrW_read ea (sylc wr_encSeq (Lsyl anl (Lsyl anll ok)) (Lmpd lk (sylc wr_listAt (Lsyl anll ok) nk))) nj nw h)))))))
		(theorem F wrW_tagNat ((I class)) #"wr_tagOk I -> pNat I"
			(let* ((c (lambda (n) `(mpbird (Lsyl bNatCong Lid) (La1i ,n)))))
				`(eori
					(eori
						(eori ,(c '(gd0 (gd0 (gd0 (gd1 (gd1 (gd1 tu2)))))))
							,(c '(gd0 (gd1 (gd0 (gd1 (gd1 (gd1 tu2))))))))
						(eori ,(c '(gd0 (gd1 (gd1 (gd1 (gd1 (gd1 tu2)))))))
							,(c '(gd1 (gd1 (gd1 (gd1 (gd1 (gd1 tu2))))))))) ,(c '(gd1 tu2)))))
		(theorem F wrW_s0 () #"ms mz = u1"
			'(Teqcom Tb10))
		(theorem F wrW_s1 () #"ms u1 = u2"
			'(Teqtr (Tsucb1 pZeroNat) (Tb0eq wrW_s0)))
		(theorem F wrW_s2 () #"ms u2 = Tb1 u1"
			'(Tsucb0 tu1))
		(theorem F wrW_s3 () #"ms (Tb1 u1) = u4"
			'(Teqtr (Tsucb1 tu1) (Tb0eq wrW_s1)))
		(theorem F wrW_s4 () #"ms u4 = Tb1 u2"
			'(Tsucb0 tu2))
		(theorem F wrW_s5 () #"ms (Tb1 u2) = Tb0 (Tb1 u1)"
			'(Teqtr (Tsucb1 tu2) (Tb0eq wrW_s2)))
		(theorem F wrW_s6 () #"ms (Tb0 (Tb1 u1)) = Tb1 (Tb1 u1)"
			'(Tsucb0 (gd1 tu1)))
		(theorem F wrW_s7 () #"ms (Tb1 (Tb1 u1)) = u8"
			'(Teqtr (Tsucb1 (gd1 tu1)) (Tb0eq wrW_s3)))
		(theorem F wrW_s8 () #"ms u8 = Tb1 u4"
			'(Tsucb0 tu4))
		(theorem F wrW_s9 () #"ms (Tb1 u4) = x_lenMov"
			'(Teqtr (Tsucb1 tu4) (Tb0eq wrW_s4)))
		(define (wrW_step n s next)
			(list 'ordTrans n (list 'mpbi (list 'ordLtCongR s) (list 'ordLtSuccSelf n)) next))
		(theorem F wrW_m9 () #"paLT (Tb1 u4) x_lenMov"
			'(gLt pZeroNat (Teqtr (Tadd0 (pSuccNat (gd1 tu4))) wrW_s9)))
		(theorem F wrW_m8 () #"paLT u8 x_lenMov"
			(wrW_step 'tu8 'wrW_s8 'wrW_m9))
		(theorem F wrW_m7 () #"paLT (Tb1 (Tb1 u1)) x_lenMov"
			(wrW_step '(gd1 (gd1 tu1)) 'wrW_s7 'wrW_m8))
		(theorem F wrW_m6 () #"paLT (Tb0 (Tb1 u1)) x_lenMov"
			(wrW_step '(gd0 (gd1 tu1)) 'wrW_s6 'wrW_m7))
		(theorem F wrW_m5 () #"paLT (Tb1 u2) x_lenMov"
			(wrW_step '(gd1 tu2) 'wrW_s5 'wrW_m6))
		(theorem F wrW_m4 () #"paLT u4 x_lenMov"
			(wrW_step 'tu4 'wrW_s4 'wrW_m5))
		(theorem F wrW_m3 () #"paLT (Tb1 u1) x_lenMov"
			(wrW_step '(gd1 tu1) 'wrW_s3 'wrW_m4))
		(theorem F wrW_m2 () #"paLT u2 x_lenMov"
			(wrW_step 'tu2 'wrW_s2 'wrW_m3))
		(theorem F wrW_m1 () #"paLT u1 x_lenMov"
			(wrW_step 'tu1 'wrW_s1 'wrW_m2))
		(theorem F wrW_m0 () #"paLT mz x_lenMov"
			(wrW_step 'pZeroNat 'wrW_s0 'wrW_m1))
		(theorem F wrW_y1 () #"paLT u1 u2"
			'(mpbi (ordLtCongR wrW_s1) (ordLtSuccSelf tu1)))
		(theorem F wrW_y0 () #"paLT mz u2"
			(wrW_step 'pZeroNat 'wrW_s0 'wrW_y1))
		(theorem F wrW_a11 () #"pAdd u1 u1 = u2"
			'(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq @ Teqtr (Tsuceq (Tadd0 pZeroNat)) wrW_s0)))
		(theorem F wrW_a12 () #"pAdd u1 u2 = Tb1 u1"
			'(Teqtr (Taddb10 pZeroNat tu1) (Tb1eq (Tadd01 tu1))))
		(theorem F wrW_a13 () #"pAdd u1 (Tb1 u1) = u4"
			'(Teqtr (Taddb11 pZeroNat tu1) (Tb0eq @ Teqtr (Tsuceq (Tadd01 tu1)) wrW_s1)))
		(theorem F wrW_a21 () #"pAdd u2 u1 = Tb1 u1"
			'(Teqtr (Taddb01 tu1 pZeroNat) (Tb1eq (Tadd0 tu1))))
		(theorem F wrW_a22 () #"pAdd u2 u2 = u4"
			'(Teqtr (Taddb00 tu1 tu1) (Tb0eq wrW_a11)))
		(theorem F wrW_a23 () #"pAdd u2 (Tb1 u1) = Tb1 u2"
			'(Teqtr (Taddb01 tu1 tu1) (Tb1eq wrW_a11)))
		(theorem F wrW_a24 () #"pAdd u2 u4 = Tb0 (Tb1 u1)"
			'(Teqtr (Taddb00 tu1 tu2) (Tb0eq wrW_a12)))
		(theorem F wrW_a25 () #"pAdd u2 (Tb1 u2) = Tb1 (Tb1 u1)"
			'(Teqtr (Taddb01 tu1 tu2) (Tb1eq wrW_a12)))
		(theorem F wrW_a26 () #"pAdd u2 (Tb0 (Tb1 u1)) = u8"
			'(Teqtr (Taddb00 tu1 (gd1 tu1)) (Tb0eq wrW_a13)))
		(theorem F wrW_a27 () #"pAdd u2 (Tb1 (Tb1 u1)) = Tb1 u4"
			'(Teqtr (Taddb01 tu1 (gd1 tu1)) (Tb1eq wrW_a13)))
		(theorem F wrW_a41 () #"pAdd u4 u1 = Tb1 u2"
			'(Teqtr (Taddb01 tu2 pZeroNat) (Tb1eq (Tadd0 tu2))))
		(theorem F wrW_a42 () #"pAdd u4 u2 = Tb0 (Tb1 u1)"
			'(Teqtr (Taddb00 tu2 tu1) (Tb0eq wrW_a21)))
		(theorem F wrW_a43 () #"pAdd u4 (Tb1 u1) = Tb1 (Tb1 u1)"
			'(Teqtr (Taddb01 tu2 tu1) (Tb1eq wrW_a21)))
		(theorem F wrW_decSys ((T V F N D K class))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> wr_sys T K -> x_decode (wr_image T V F N D) (wr_rip T K) (x_at T K) (wr_imm T V F N K) (wr_insLen T K) (wr_rip T (ms K))"
			(fresh
				(let*
					((b
							(lambda (j l w h)
								(list 'wrW_byteAt 'an3l 'anllr 'anlr '(Lsyl wr_insLenSys anr) '(Lsyl wr_encSysEq anr) j l w h)))
						(e0 '(Dadd02 (Lsyl wr_ripNat anllr)))
						(ins '(Lmpd anlr (sylc wr_listAt (Lsyl anll an3l) anllr))))
					(let*
						((b0 (b 'pZeroNat 'wrW_y0 '(La1i (gd1 (gd1 (gd1 tu1)))) '(lit_left lit_hitOne)))
							(b1
								(b 'tu1 'wrW_y1 '(La1i (gd1 tu2)) '(lit_right pZeroNat (Tadd0 tu1) lit_hitOne))))
						`(exp
							(exp
								(exp (wrW_decCong (opsSym anr) (opsSym (Lmpd anr (sylc wr_immSys (Lsyl anl (Lsyl anll an3l)) ,ins))) (opsSym (Lsyl wr_insLenSys anr)) (opsSym (mEqTrd (Lsyl wr_ripNext anllr) (Taddeq2d (Lsyl wr_insLenSys anr)))) (Lsyl x_decodeSys (iand (iand (mpbid (Lsyl wrW_fetchCong ,e0) (Lsyl anl ,b0)) (Lsyl anl ,b1)) (iand (mEqTrd (Lsyl wrW_byteCong (opsSym ,e0)) (opsSym (Lsyl anr ,b0))) (Lsyl anr ,b1))))))))))))
		(theorem F wrW_decMov ((T V F N D K class))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> ~ wr_sys T K -> x_decode (wr_image T V F N D) (wr_rip T K) (x_at T K) (wr_imm T V F N K) (wr_insLen T K) (wr_rip T (ms K))"
			(fresh
				(let*
					((b
							(lambda (j l w h)
								(list 'wrW_byteAt 'an3l 'anllr 'anlr '(Lsyl wr_insLenMov anr) '(Lsyl wr_encMovEq anr) j l w h)))
						(e0 '(Dadd02 (Lsyl wr_ripNat anllr)))
						(ins '(Lmpd anlr (sylc wr_listAt (Lsyl anll an3l) anllr))))
					(let* ((nx `(sylc wr_immNat (Lsyl anl (Lsyl anll an3l)) ,ins)))
						(let* ((by `(sylc wr_le64Bytes ,nx (Lsyl anr (Lsyl anl (Lsyl anr ,ins))))))
							(let* ((nb (lambda (h q) (list 'Lsyl 'anl (list 'Lsyl q (list 'Lsyl h by))))))
								(let* ((b0 (b 'pZeroNat 'wrW_m0 '(La1i (gd0 (gd0 (gd0 (gd1 tu4))))) '(lit_left (lit_left lit_hitOne)))) (b1 (b 'tu1 'wrW_m1 `(Lsyl wrW_tagNat (Lsyl anl (Lsyl anl ,ins))) '(lit_left (lit_right pZeroNat (Tadd0 tu1) lit_hitOne)))) (b2 (b 'tu2 'wrW_m2 (nb 'anl 'anll) '(lit_right pZeroNat (Tadd0 tu2) (lit_left (lit_left (lit_left lit_hitOne)))))) (b3 (b '(gd1 tu1) 'wrW_m3 (nb 'anl 'anlr) '(lit_right tu1 wrW_a21 (lit_left (lit_left (lit_right pZeroNat (Tadd0 tu1) lit_hitOne)))))) (b4 (b 'tu4 'wrW_m4 (nb 'anl 'anrl) '(lit_right tu2 wrW_a22 (lit_left (lit_right pZeroNat (Tadd0 tu2) (lit_left lit_hitOne)))))) (b5 (b '(gd1 tu2) 'wrW_m5 (nb 'anl 'anrr) '(lit_right (gd1 tu1) wrW_a23 (lit_left (lit_right tu1 wrW_a21 (lit_right pZeroNat (Tadd0 tu1) lit_hitOne)))))) (b6 (b '(gd0 (gd1 tu1)) 'wrW_m6 (nb 'anr 'anll) '(lit_right tu4 wrW_a24 (lit_right pZeroNat (Tadd0 tu4) (lit_left (lit_left lit_hitOne)))))) (b7 (b '(gd1 (gd1 tu1)) 'wrW_m7 (nb 'anr 'anlr) '(lit_right (gd1 tu2) wrW_a25 (lit_right tu1 wrW_a41 (lit_left (lit_right pZeroNat (Tadd0 tu1) lit_hitOne)))))) (b8 (b 'tu8 'wrW_m8 (nb 'anr 'anrl) '(lit_right (gd0 (gd1 tu1)) wrW_a26 (lit_right tu2 wrW_a42 (lit_right pZeroNat (Tadd0 tu2) (lit_left lit_hitOne)))))) (b9 (b '(gd1 tu4) 'wrW_m9 (nb 'anr 'anrr) '(lit_right (gd1 (gd1 tu1)) wrW_a27 (lit_right (gd1 tu1) wrW_a43 (lit_right tu1 wrW_a21 (lit_right pZeroNat (Tadd0 tu1) lit_hitOne))))))) (let* ((f (lambda (x) (list 'Lsyl 'anl x))) (v (lambda (x) (list 'Lsyl 'anr x)))) `(exp (exp (exp (wrW_decCong (La1i mEqId) (Lsyl wr_le64Value ,nx) (opsSym (Lsyl wr_insLenMov anr)) (opsSym (mEqTrd (Lsyl wr_ripNext anllr) (Taddeq2d (Lsyl wr_insLenMov anr)))) (Lsyl x_literalMov (iand (iand (iand (iand (iand (mpbid (Lsyl wrW_fetchCong ,e0) ,(f b0)) ,(f b1)) (iand (iand (iand (iand ,(f b2) ,(f b3)) ,(f b4)) ,(f b5)) (iand (iand (iand ,(f b6) ,(f b7)) ,(f b8)) ,(f b9)))) (Lmpd (Lsyl anl (Lsyl anl ,ins)) (eord (La1i Lid) (Lsyl absurd anr)))) (iand (mEqTrd (Lsyl wrW_byteCong (opsSym ,e0)) (opsSym ,(v b0))) ,(v b1))) (iand (iand (iand ,(v b2) ,(v b3)) (iand ,(v b4) ,(v b5))) (iand (iand ,(v b6) ,(v b7)) (iand ,(v b8) ,(v b9))))))))))))))))))
		(theorem F pub wr_decode ((T V F N D K class))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> x_decode (wr_image T V F N D) (wr_rip T K) (x_at T K) (wr_imm T V F N K) (wr_insLen T K) (wr_rip T (ms K))"
			'(exp @ exp @ casesd (Lmpd anr @ sylc wrW_decSys anll anlr) (Lmpd anr @ sylc wrW_decMov anll anlr)))
		(theorem F pub wr_data ((T V F N D I class))
			#"wr_ok T V F N D -> pNat I -> paLT I (x_len D) -> x_rx (wr_image T V F N D) (pAdd (wr_rip T N) I) /\ x_byte (wr_image T V F N D) (pAdd (wr_rip T N) I) = x_at D I"
			(fresh
				(let*
					((c
							'(Lmpd
								(Lmpd anr (Lmpd anlr (Lmpd (Lsyl wrW_offNNat anll) (sylc wrW_atR (Lsyl wrW_seqCD anll) (Lsyl anrl anll)))))
								(Lmpd (Lmpd anr (sylc wrW_ltAddL anlr (Lsyl wrW_offNNat anll))) (Lmpd anlr (sylc wrW_core anll (Lsyl anl (Lsyl anll anll))))))))
					`(exp (exp (iand (Lsyl anll (Lsyl anl ,c)) (Lsyl anr ,c)))))))
		(theorem F wrW_lt80 () #"paLT x_elf78 u80"
			'(gLt tu7 @ Teqtr (Taddeq1 (Tsucb0 (gd0 (gd0 tuf)))) @ Teqtr (Taddb11 (gd0 (gd0 tuf)) tu3) @ Tb0eq
				@ Teqtr
				(Tsuceq @ Teqtr (Taddb01 (gd0 tuf) tu1) @ Tb1eq @ Teqtr (Taddb01 tuf pZeroNat)
					(Tb1eq (Tadd0 tuf))) @ Teqtr (Tsucb1 tu1f) @ Tb0eq @ Teqtr (Tsucb1 tuf) @ Tb0eq @ Teqtr
				(Tsucb1 tu7) @ Tb0eq @ Teqtr (Tsucb1 tu3) @ Tb0eq @ Teqtr (Tsucb1 tu1) @ Tb0eq @ Teqtr
				(Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))
		(theorem F wrW_grow ((A B class) (na #"pNat A") (h #"pNat B /\ paLT A B"))
			#"pNat (Tb0 B) /\ paLT A (Tb0 B)"
			(fresh
				'(iani (gd0 (anli h)) @ ax_mp (anri h) @ !! eex k @ word_ltI
					(sylc pAddNat (Lsyl indNatCv anl) (La1i (anli h))) @ mEqTrd
					(opsSym (Daddass (La1i (pSuccNat na)) (Lsyl indNatCv anl) (La1i (anli h))))
					(Lsyl Taddeq1 anr))))
		(define (wrW_growN n na h) (if (= n 0) h (list 'wrW_grow na (wrW_growN (- n 1) na h))))
		(theorem F wrW_lt64 () #"pNat word_mod64 /\ paLT x_elf78 word_mod64"
			(wrW_growN 57 'x_elf78Nat '(iani tu80 wrW_lt80)))
		(theorem F wrW_list0 ((T V F class)) #"wr_list T V F mz"
			(fresh '(iani pZeroNat @ !! ax_gen k @ sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr)))
		(theorem F wrW_len0 ((T class)) #"pAdd x_elf78 (pAdd (wr_off T mz) mz) = x_elf78"
			'(Teqtr (Taddeq2 @ Teqtr (Taddeq1 wr_offZero) (Tadd0 pZeroNat)) (Tadd0 x_elf78Nat)))
		(theorem F pub wr_noEntry ((T V F D class)) #"bytes_seq D mz -> ~ x_elf (wr_image T V F mz D)"
			'(Lsyl x_elfNoEntry @ mpbird
				(noteqd @ Lsyl ordLtCongR @ mEqTrd
					(Lsyl x_seqLength @ sylc bytes_catSeq
						(sylc wr_headerSeq (La1i (wr_sizeNat pZeroNat))
							(mpbird
								(Lsyl word_ltCongL @ mEqTrd (Taddeq2d @ Taddeq2d x_seqLength) (La1i wrW_len0))
								(La1i (anri wrW_lt64))))
						(sylc bytes_catSeq
							(Lmpd (orld (La1i mEqId)) @ Lmpd (La1i pZeroNat) @ Lsyl wr_codeSeq
								(La1i wrW_list0)) Lid)) (La1i wrW_len0)) (La1i (ordIrrefl x_elf78Nat))))))
