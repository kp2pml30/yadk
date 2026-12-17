# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/image.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk image)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk inv) F) R3.1.3/stagebe/R3.2.3/bk/inv:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk encM) F) R3.1.3/stagebe/R3.2.3/bk/encM:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk exec) F) R3.1.3/stagebe/R3.2.3/bk/exec:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk dcell) F) R3.1.3/stagebe/R3.2.3/bk/dcell:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-ne bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-c bkLc-cong)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk table) bkLc-tab) table:)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sCat sEexs sElim sUp)
		(only (R3.1.3 stagebe R3.2.3 bk encM) bkMe-4 bkMe-abs bkMe-e2 bkMe-e3 bkMe-e4 bkMe-th)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE))
	(export F iUp iH iExps iApp iHd iArgs iHas iHasl iP iEv iNe iLEN iPc iPw iElfPf iSeqW iSeq iSeqPf iB iBe iHi iLo iRex2 iRexM iMod iLdS iMvS iE3 iCasesF iOr iElimN iShape iPh iQE iU iCaN iMc iMcSeq iBinPf iMoveR)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/image"))
		# the lemma table of table
		(define bkLc-tab table:bkLc-tab)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/inv:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/encM:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/exec:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/dcell:F)
		(define (iUp n p) (if (= n 0) p (list 'Lsyl (iUp (- n 1) p) 'anl)))
		(define (iH n k) (if (= k 1) (iUp (- n 1) 'Lid) (iUp (- n k) 'anr)))
		(define (iExps n h) (if (< n 2) h (iExps (- n 1) (list 'exp h))))
		(define iApp
			(mm1-fix-variadic
				(lambda (iApp %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		# The patched octet: `bk_patch M` is `M` with octet `0x44` replaced by 7
		(theorem F bkI_pAt ((M class) (i b set))
			#"bytes_at (bk_patch M) i b <-> (i = Tb0 (Tb0 (Tb1 u8)) /\ b = Tb1 (Tb1 u1)) \/ (~ i = Tb0 (Tb0 (Tb1 u8)) /\ bytes_at M i b)"
			'(!! relationAt x y @ exp @ oreqd (aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))
				(aneqd (noteqd (Lsyl bEqSet1 anl)) (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)))))
		(theorem F bkI_pAtNe ((M class) (i b set))
			#"~ i = Tb0 (Tb0 (Tb1 u8)) -> (bytes_at (bk_patch M) i b <-> bytes_at M i b)"
			'(bitrd (La1i bkI_pAt)
				(ibid (eord (exp (sylc absurd anl (Lsyl anl anr))) (exp (Lsyl anr anr)))
					(exp (orrd (iand anl anr))))))
		(theorem F bkI_pAt68 ((M class) (i b set))
			#"i = Tb0 (Tb0 (Tb1 u8)) -> bytes_at (bk_patch M) i b -> b = Tb1 (Tb1 u1)"
			'(exp @ Lmpd (mpbid (La1i bkI_pAt) anr) @ eord (exp (Lsyl anr anr))
				(exp (sylc absurd (Lsyl anl anr) (Lsyl anl anl)))))
		(theorem F bkI_anC ((G a b c wff) (h #"G -> a -> (b <-> c)")) #"G -> (a /\ b <-> a /\ c)"
			'(ibid (exp (iand anrl (mpbid (Lmpd anrl (Lsyl h anl)) anrr)))
				(exp (iand anrl (mpbird (Lmpd anrl (Lsyl h anl)) anrr)))))
		(theorem F bkI_pX ((M I class)) #"~ I = Tb0 (Tb0 (Tb1 u8)) -> x_at (bk_patch M) I = x_at M I"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ bkI_anC @ exp @ Lsyl bkI_pAtNe @ mpbird
				(noteqd (Lsyl Teqeq1 anr)) anl))
		(theorem F bkI_p68 ((M class)) #"x_at (bk_patch M) (Tb0 (Tb0 (Tb1 u8))) = Tb1 (Tb1 u1)"
			(list 'ax_mp
				'(!! ax_gen i
					(!! ax_gen b (ibid bkI_pAt68 (exp (mpbird (La1i bkI_pAt) (orld (iand anl anr)))))))
				(list 'ax_mp (bkM-nat 7) (list 'ax_mp (bkM-nat 68) 'bkMe_isAt))))
		(theorem F bkI_pSeq ((M S class))
			#"bytes_seq M S -> paLT (Tb0 (Tb0 (Tb1 u8))) S -> bytes_seq (bk_patch M) S"
			(mm1-proof
				(let* ((n68 (list 'La1i (bkM-nat 68))) (n7 (list 'La1i (bkM-nat 7))))
					(let*
						((TOT
								(list '!! 'iald 'i (list 'exp (list 'casesd (list 'exp (list 'Lmpd (list 'Lsyl '(!! eximi b anr) n7) (list '!! 'eximd 'b (list 'exp '(mpbird (La1i bkI_pAt) (orld (iand (Lsyl anr anl) anr))))))) '(exp (Lmpd (sylc bytes_total (Lsyl anl anll) (Lsyl anr anl)) (!! eximd b (exp (mpbird (Lsyl bkI_pAtNe (Lsyl anr anl)) anr)))))))))
							(BND
								(list '!! 'iald 'i (list '!! 'iald 'b (list 'exp (list 'Lmpd '(mpbid (La1i bkI_pAt) anr) (list 'eord (list 'exp (list 'iand (list 'iand (list 'bytes_catFin n68 '(opsSym (Lsyl anl anr))) '(mpbird (Lsyl word_ltCongL (Lsyl anl anr)) (Lsyl anr anll))) (list 'iand (list 'bytes_catFin n7 '(opsSym (Lsyl anr anr))) (list 'mpbird '(Lsyl word_ltCongL (Lsyl anr anr)) (list 'La1i (bkM-lt 7 256)))))) '(exp (sylc bytes_bound (Lsyl anl anll) (Lsyl anr anr)))))))))
							(UNQ
								'(!! iald i (!! iald b (!! iald c (exp (exp (casesd (exp (Lsyl (bi1i mSetEq) (mEqTrd (sylc bkI_pAt68 anr (Lsyl anlr anl)) (opsSym (sylc bkI_pAt68 anr (Lsyl anr anl)))))) (exp (Lmpd (mpbid (Lsyl bkI_pAtNe anr) (Lsyl anr anl)) (sylc bytes_unique (Lsyl anl (Lsyl anll anl)) (mpbid (Lsyl bkI_pAtNe anr) (Lsyl anlr anl)))))))))))))
						(refine
							(list 'exp
								(list 'iand (list 'iand (list 'iand (list 'iand '(Lsyl bytes_nat anl) '(La1i (!! ax_gen t bytes_cleanRel))) TOT) BND) UNQ)))))))
		(theorem F bkI_atM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ aneq2d wrW_atCongM))
		# The image: the writer's octets, a sequence of the writer's size
		(theorem F bkI_wok ((L D class)) #"bk_ok L D -> wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code L D)"
			'(Lsyl anl anr))
		(theorem F bkI_lt68 ((L D class))
			#"bk_ok L D -> paLT (Tb0 (Tb0 (Tb1 u8))) (wr_size bk_T0 u1 (bk_code L D))"
			(list 'Lmpd (list 'La1i (bkM-lt 68 120))
				(list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68))
					'(sylc pAddNat (Lsyl wrW_offNNat bkI_wok) (Lsyl wrW_lenNat bkI_wok)))))
		(theorem F bkI_seq ((L D class))
			#"bk_ok L D -> bytes_seq (bk_image L D) (wr_size bk_T0 u1 (bk_code L D))"
			'(sylc bkI_pSeq (Lsyl wr_imageSeq bkI_wok) bkI_lt68))
		(theorem F bkI_len ((L D class)) #"bk_ok L D -> x_len (bk_image L D) = wr_size bk_T0 u1 (bk_code L D)"
			'(Lsyl x_seqLength bkI_seq))
		(theorem F bkI_X ((L D I class))
			#"~ I = Tb0 (Tb0 (Tb1 u8)) -> x_at (bk_image L D) I = x_at (wr_image bk_T0 bk_Z0 bk_Z0 u1 (bk_code L D)) I"
			'bkI_pX)
		(theorem F bkI_ne68 ((Q class)) #"paLT (Tb0 (Tb0 (Tb1 u8))) Q -> ~ Q = Tb0 (Tb0 (Tb1 u8))"
			(list 'mtd (list 'La1i (list 'ordIrrefl (bkM-nat 68))) '(exp (mpbid (Lsyl ordLtCongR anr) anl))))
		# A memory that keeps the code agrees with the writer's image below the data, away from the patched octet
		(theorem F bkI_mByte ((L D class) (m set) (Q B class))
			#"bk_ok L D -> bk_mem L D m -> pNat Q -> paLT Q (x_offset (bk_ca L mz)) -> ~ Q = Tb0 (Tb0 (Tb1 u8)) -> x_fetch (wr_image bk_T0 bk_Z0 bk_Z0 u1 (bk_code L D)) (x_addr Q) -> x_byte (wr_image bk_T0 bk_Z0 bk_Z0 u1 (bk_code L D)) (x_addr Q) = B -> x_fetch m (x_addr Q) /\ x_byte m (x_addr Q) = B"
			(mm1-proof
				(let* ((h (lambda (k) (iUp 1 (iH 7 k)))))
					(let*
						((LEN (list 'mEqTrd (list 'Lsyl 'anlr (h 2)) (list 'Lsyl 'bkI_len (h 1))))
							(qQ '(Lsyl anr anr)) (nq '(Lsyl indNatCv (Lsyl anl anr))))
						(let*
							((SEQ (list 'mpbid (list 'Lsyl 'xSqCong LEN) (list 'Lsyl 'anll (h 2))))
								(QLT (list 'mpbid (list 'bitrd (list 'Lsyl 'word_ltCongL (list 'Lsyl 'x_offsetAddr (h 3))) (list 'Lsyl 'ordLtCongR (list 'Lsyl 'wr_imageLen (list 'Lsyl 'bkI_wok (h 1))))) (list 'Lsyl 'anr (list 'Lsyl 'anll (h 6)))))
								(MEMq (list 'Lmpd (list 'mpbird (list 'Lsyl 'word_ltCongL qQ) (h 4)) (list 'Lmpd nq (list 'Lsyl 'eal (list 'Lsyl 'anr (h 2)))))))
							(let*
								((XM (list 'mEqTrd (list 'Lsyl 'x_atCong (list 'opsSym qQ)) (list 'mEqTrd MEMq (list 'mEqTrd (list 'Lsyl 'x_atCong qQ) (list 'mEqTrd (list 'Lsyl 'bkI_X (h 5)) (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atCong (list 'Lsyl 'x_offsetAddr (h 3)))) (h 7))))))))
								(with-dummies (aux1 aux2) (iExps 7 (list '!! 'opsUseNat 'q (iH 7 3) (iApp 'wrW_fetchAt SEQ (h 3) QLT '(La1i mEqId) XM))))))))))
		# The writer's entry instruction is `mov rax, 0`, the slot encoding `bk_eMovI x_rax mz`
		(theorem F bkI_T0At ((i b set)) #"bytes_at bk_T0 i b <-> i = mz /\ b = x_movRax"
			'(!! relationAt x y @ exp @ aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr)))
		(theorem F bkI_Z0At ((i b set)) #"bytes_at bk_Z0 i b <-> i = mz /\ b = mz"
			'(!! relationAt x y @ exp @ aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr)))
		(theorem F bkI_T0 () #"x_at bk_T0 mz = x_movRax"
			(list 'ax_mp '(!! ax_gen i (!! ax_gen b (syl5bb bkI_T0At bian1)))
				(list 'ax_mp (bkM-nat 184) '(ax_mp pZeroNat bkMe_isAt))))
		(theorem F bkI_Z0 () #"x_at bk_Z0 mz = mz"
			(list 'ax_mp '(!! ax_gen i (!! ax_gen b (syl5bb bkI_Z0At bian1)))
				'(ax_mp pZeroNat (ax_mp pZeroNat bkMe_isAt))))
		(theorem F bkI_notSys () #"~ wr_sys bk_T0 mz"
			(list 'mt
				(list 'Lsyl (list 'mpbid '(Lsyl ordLtCongR Lid) (list 'La1i (bkM-lt 5 184)))
					'(Teqtr (Teqcom bkI_T0))) (list 'ordIrrefl (bkM-nat 5))))
		(theorem F bkI_wimm () #"wr_imm bk_T0 bk_Z0 bk_Z0 u1 mz = mz"
			'(Teqtr (pAddEq bkI_Z0 (Teqtr (Tmuleq1 bkI_Z0) (Tmul01 (! wr_ripNat bk_T0 u1 tu1))))
				(Tadd0 pZeroNat)))
		(theorem F bkI_hi0 () #"bk_hi x_rax = mz"
			(list 'ax_mp (bkM-lt 0 8) 'wr_iteT))
		(theorem F bkI_lo0 () #"bk_lo x_rax = mz"
			'(ax_mp
				(iani pZeroNat
					(Teqtr (Tadd0 (ax_mp bkMe_hiNat (ax_mp tu8 pMulNat)))
						(Teqtr (Tmuleq2 bkI_hi0) (Tmul0 tu8)))) bkMe_loEq))
		(theorem F bkI_enc0 () #"wr_enc bk_T0 bk_Z0 bk_Z0 u1 mz = bk_eMovI x_rax mz"
			(let*
				((REX
						(list 'Teqtr '(Taddeq2 (Teqtr (pAddEq (Tmul0 tu4) bkI_hi0) (Tadd0 pZeroNat)))
							(list 'Tadd0 (bkM-nat 72))))
					(RAX
						(list 'Teqtr 'bkI_T0
							(list 'Teqcom (list 'Teqtr '(Taddeq2 bkI_lo0) (list 'Tadd0 (bkM-nat 184)))))))
				(list 'ax_mp 'tru
					(list 'mEqTrd '(La1i (wr_encMovEq bkI_notSys))
						(list 'wrCode_catCong
							(list 'wrCode_catCong (list 'La1i (list 'wrCode_oneCong (list 'Teqcom REX)))
								(list 'La1i (list 'wrCode_oneCong RAX))) '(La1i (wrCode_le64Cong bkI_wimm)))))))
		(theorem F bkI_entryNat () #"pNat x_entry"
			'(mpbi (bNatCong (! wr_entryRip bk_T0)) (wr_ripNat pZeroNat)))
		# The slot base: `mov rax, 0` is 10 octets after the entry; the data start
		(theorem F bkI_base () #"bk_base = pAdd x_entry x_lenMov"
			'(Teqtr (Taddeq2 (Taddeq2 (wrW_offCong Tb10)))
				(Teqtr (wr_ripNext pZeroNat) (pAddEq wr_entryRip (wr_insLenMov bkI_notSys)))))
		(theorem F bkI_addr0 () #"bk_addr mz = pAdd x_entry x_lenMov"
			(list 'Teqtr (list 'Taddeq2 (list 'Tmul0 (bkM-nat 10)))
				(list 'Teqtr
					(list 'Tadd0 (list 'mpbir '(bNatCong bkI_base) (list 'pAddNat 'bkI_entryNat (bkM-nat 10))))
					'bkI_base)))
		(theorem F bkI_caOff ((L class))
			#"x_offset (bk_ca L mz) = pAdd (pAdd x_elf78 x_lenMov) (pMul bk_ten (bk_total L))"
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
		(theorem F bkI_entrySlot ((L D class) (m set))
			#"bk_ok L D -> bk_mem L D m -> bk_slot m x_entry (bk_eMovI x_rax mz)"
			(mm1-proof
				(let*
					((G (lambda (k) (iUp 1 (iH 2 k)))) (nj '(Lsyl indNatCv (Lsyl anl anr)))
						(ltj '(Lsyl anr anr)) (n10 (list 'La1i (bkM-nat 10))))
					(let*
						((ADDR (list 'Daddass '(La1i tu400000) '(La1i x_elf78Nat) nj))
							(nQ (list 'sylc 'pAddNat '(La1i x_elf78Nat) nj))
							(WF
								(iApp 'wr_fetch (list 'Lsyl 'bkI_wok (G 1)) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 1)) nj (list 'mpbird '(Lsyl ordLtCongR (La1i (wr_insLenMov bkI_notSys))) ltj))))
						(let* ((RIP (list 'mEqTrd '(La1i (Taddeq1 wr_entryRip)) ADDR)))
							(let*
								((FW (list 'mpbid (list 'Lsyl 'wrW_fetchCong RIP) (list 'Lsyl 'anl WF))) (BW (list 'mEqTrd (list 'opsSym (list 'Lsyl 'wrW_byteCong RIP)) (list 'Lsyl 'anr WF))) (LTD (list 'mpbird '(Lsyl ordLtCongR (La1i bkI_caOff)) (list 'Lmpd (iApp 'wrW_ltAddL nj '(La1i x_elf78Nat) ltj) (list 'sylc 'wrW_ltAddR nQ (list 'La1i (list 'ax_mp (bkM-nat 10) 'bkMe_mulNat)))))) (NE (list 'Lsyl 'bkI_ne68 (list 'Lmpd (list 'La1i (bkM-lt 68 120)) (list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68)) nj)))))
								(let* ((MB (iApp 'bkI_mByte (G 1) (G 2) nQ LTD NE FW BW))) (refine (iExps 2 (list '!! 'iald 'j (list 'exp (list 'iand (list 'mpbird (list 'Lsyl 'wrW_fetchCong ADDR) (list 'Lsyl 'anl MB)) (list 'mEqTrd (list 'Lsyl 'wrW_byteCong ADDR) (list 'mEqTrd (list 'Lsyl 'anr MB) '(La1i (ax_mp bkI_enc0 bkI_atM))))))))))))))))
		# ELF fields of the patched image: every field but the flags word reads octets other than `0x44`
		(define (iHd e) (if (mm1-atom? e) e (car e)))
		(define (iArgs e) (if (mm1-atom? e) '() (cdr e)))
		(define-values (iHas iHasl)
			(letrec
				((iHas (lambda (e) (if (mm1-atom? e) (mm1-equal? e 'MM) (if (mm1-pair? e) (iHasl e) #false))))
					(iHasl
						(lambda (l)
							(if (mm1-null? l) #false (if (mm1-truthy (iHas (car l))) #true (iHasl (cdr l)))))))
				(values iHas iHasl)))
		(define (iP r) (mm1-nth 1 r))
		(define (iEv e)
			(mm1-lazy
				(let* ((f (iHd e)))
					(if (mm1-equal? f 'mz) (tac-return (list 0 'mEqId))
						(if (mm1-equal? f 'Tb0)
							(tac-bind (iEv (mm1-nth 1 e))
								(lambda (r) (tac-return (list (* 2 (car r)) (list 'Tb0eq (iP r))))))
							(if (mm1-equal? f 'Tb1)
								(tac-bind (iEv (mm1-nth 1 e)) (lambda (r) (tac-return (list (+ (* 2 (car r)) 1) (list 'Tb1eq (iP r))))))
								(if (mm1-equal? f 'ms) (tac-bind (iEv (mm1-nth 1 e)) (lambda (r) (tac-return (list (+ (car r) 1) (list 'Teqtr (list 'Tsuceq (iP r)) (bkM-suc (car r))))))) (if (mm1-equal? f 'pAdd) (tac-bind (iEv (mm1-nth 1 e)) (lambda (a) (tac-bind (iEv (mm1-nth 2 e)) (lambda (b) (tac-return (list (+ (car a) (car b)) (list 'Teqtr (list 'pAddEq (iP a) (iP b)) (bkM-add (car a) (car b))))))))) (tac-bind (sem-unfold f (iArgs e)) (lambda (%v2) (iEv %v2)))))))))))
		(define (iNe e)
			(mm1-lazy
				(tac-bind (iEv e)
					(lambda (r)
						(tac-return (list 'mt (list 'bi1i (list 'ax_mp (iP r) 'Teqeq1)) (bkM-ne (car r) 68)))))))
		(define iLEN '(mEqTrd bkI_len (opsSym (Lsyl wr_imageLen bkI_wok))))
		(define (iPc e)
			(mm1-lazy
				(if (mm1-not (iHas e)) (tac-return 'sem_ceqidd)
					(let ((%m9 e))
						(cond
							((and (mm1-pair? %m9) (mm1-equal? (car %m9) 'x_at) (mm1-pair? (cdr %m9)) (mm1-pair? (cdr (cdr %m9))) (mm1-null? (cdr (cdr (cdr %m9)))))
								(let* ((m (car (cdr %m9))) (i (car (cdr (cdr %m9))))) (tac-bind (tac-bind (iNe i) (lambda (%v11) (tac-return (list 'ax_mp %v11 'bkI_pX)))) (lambda (%v12) (tac-return (list 'La1i %v12))))))
							((and (mm1-pair? %m9) (mm1-equal? (car %m9) 'x_len) (mm1-pair? (cdr %m9)) (mm1-null? (cdr (cdr %m9))))
								(let* ((m (car (cdr %m9)))) (tac-return iLEN)))
							((and (mm1-pair? %m9) (mm1-equal? (car %m9) 'pAdd) (mm1-pair? (cdr %m9)) (mm1-pair? (cdr (cdr %m9))) (mm1-null? (cdr (cdr (cdr %m9)))))
								(let* ((a (car (cdr %m9))) (b (car (cdr (cdr %m9))))) (tac-bind (iPc a) (lambda (%v13) (tac-bind (iPc b) (lambda (%v14) (tac-return (list 'Taddeqd %v13 %v14))))))))
							((and (mm1-pair? %m9) (mm1-equal? (car %m9) 'pMul) (mm1-pair? (cdr %m9)) (mm1-pair? (cdr (cdr %m9))) (mm1-null? (cdr (cdr (cdr %m9)))))
								(let* ((a (car (cdr %m9))) (b (car (cdr (cdr %m9))))) (tac-bind (iPc b) (lambda (%v15) (tac-return (list 'Tmuleq2d %v15))))))
							((mm1-pair? %m9)
								(let* ((f (car %m9)) (args (cdr %m9))) (tac-bind (sem-unfold f args) (lambda (%v16) (iPc %v16)))))
							(else (mm1-error "match: no arm matches" %m9)))))))
		(define (iPw e)
			(mm1-lazy
				(if (mm1-not (iHas e)) (tac-return 'biidd)
					(let ((%m22 e))
						(cond
							((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'wa) (mm1-pair? (cdr %m22)) (mm1-pair? (cdr (cdr %m22))) (mm1-null? (cdr (cdr (cdr %m22)))))
								(let* ((a (car (cdr %m22))) (b (car (cdr (cdr %m22))))) (tac-bind (iPw a) (lambda (%v24) (tac-bind (iPw b) (lambda (%v25) (tac-return (list 'aneqd %v24 %v25))))))))
							((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'wceq) (mm1-pair? (cdr %m22)) (mm1-pair? (cdr (cdr %m22))) (mm1-null? (cdr (cdr (cdr %m22)))))
								(let* ((a (car (cdr %m22))) (b (car (cdr (cdr %m22))))) (tac-bind (iPc a) (lambda (%v26) (tac-bind (iPc b) (lambda (%v27) (tac-return (list 'sem_ceqd %v26 %v27))))))))
							((mm1-pair? %m22)
								(let* ((f (car %m22)) (args (cdr %m22))) (tac-bind (sem-unfold f args) (lambda (%v28) (iPw %v28)))))
							(else (mm1-error "match: no arm matches" %m22)))))))
		(define (iElfPf)
			(mm1-lazy
				(let*
					((ELF '(Lsyl wr_imageElf bkI_wok)) (SEQW '(Lsyl wr_imageSeq bkI_wok))
						(N68 '(Tb0 (Tb0 (Tb1 (u8))))))
					(let*
						((SW (list 'Lsyl 'anrl ELF))
							(fix
								(mm1-efn (lambda (e p) (mm1-lazy (tac-bind (iPw e) (lambda (%v61) (tac-return (list 'mpbird %v61 p))))))))
							(Z
								(mm1-efn (lambda (lem e) (mm1-lazy (tac-bind (tac-bind (tac-bind (iNe e) (lambda (%v62) (tac-return (list 'ax_mp %v62 'bkI_pX)))) (lambda (%v63) (tac-return (list 'La1i %v63)))) (lambda (%v64) (tac-return (list 'mEqTrd %v64 (list 'Lsyl lem SEQW))))))))))
						(let* ((X (list 'Lsyl 'anl SW)) (n256 (bkM-nat 256)))
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-call Z 'wrImg_e641 (list 'ms N68)) (lambda (%v65) (tac-return (list 'Tmuleq2d %v65)))) (lambda (%v66) (tac-return (list 'Taddeqd '(La1i bkI_p68) %v66)))) (lambda (%v71) (tac-bind (tac-bind (tac-bind (mm1-call Z 'wrImg_e646 (list 'pAdd N68 '(u2))) (lambda (%v68) (tac-bind (tac-bind (mm1-call Z 'wrImg_e649 (list 'ms (list 'pAdd N68 '(u2)))) (lambda (%v67) (tac-return (list 'Tmuleq2d %v67)))) (lambda (%v69) (tac-return (list 'Taddeqd %v68 %v69)))))) (lambda (%v70) (tac-return (list 'Tmuleq2d %v70)))) (lambda (%v72) (tac-return (list 'Taddeqd %v71 %v72)))))) (lambda (%v73) (tac-return (list 'mEqTrd %v73 (list 'La1i (list 'Teqtr (list 'pAddEq (list 'Teqtr (list 'Taddeq2 (list 'Tmul0 n256)) (list 'Tadd0 (bkM-nat 7))) (list 'Teqtr (list 'Tmuleq2 (list 'Teqtr (list 'Taddeq2 (list 'Tmul0 n256)) '(Tadd0 pZeroNat))) (list 'Tmul0 (bkM-nat 65536)))) (list 'Tadd0 (bkM-nat 7))))))))
								(lambda (W68) (tac-bind (sem-unfold 'x_elfSegment '(MM)) (lambda (%m73) (cond ((and (mm1-pair? %m73) (mm1-equal? (car %m73) 'wa) (mm1-pair? (cdr %m73)) (mm1-pair? (car (cdr %m73))) (mm1-equal? (car (car (cdr %m73))) 'wa) (mm1-pair? (cdr (car (cdr %m73)))) (mm1-pair? (car (cdr (car (cdr %m73))))) (mm1-equal? (car (car (cdr (car (cdr %m73))))) 'wa) (mm1-pair? (cdr (car (cdr (car (cdr %m73)))))) (mm1-pair? (cdr (cdr (car (cdr (car (cdr %m73))))))) (mm1-null? (cdr (cdr (cdr (car (cdr (car (cdr %m73)))))))) (mm1-pair? (cdr (cdr (car (cdr %m73))))) (mm1-pair? (car (cdr (cdr (car (cdr %m73)))))) (mm1-equal? (car (car (cdr (cdr (car (cdr %m73)))))) 'wa) (mm1-pair? (cdr (car (cdr (cdr (car (cdr %m73))))))) (mm1-pair? (cdr (cdr (car (cdr (cdr (car (cdr %m73)))))))) (mm1-null? (cdr (cdr (cdr (car (cdr (cdr (car (cdr %m73))))))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m73)))))) (mm1-pair? (cdr (cdr %m73))) (mm1-pair? (car (cdr (cdr %m73)))) (mm1-equal? (car (car (cdr (cdr %m73)))) 'wa) (mm1-pair? (cdr (car (cdr (cdr %m73))))) (mm1-pair? (cdr (cdr (car (cdr (cdr %m73)))))) (mm1-null? (cdr (cdr (cdr (car (cdr (cdr %m73))))))) (mm1-null? (cdr (cdr (cdr %m73))))) (let* ((A (car (cdr (car (cdr (car (cdr %m73))))))) (B (car (cdr (cdr (car (cdr (car (cdr %m73)))))))) (C (car (cdr (car (cdr (cdr (car (cdr %m73)))))))) (D (car (cdr (cdr (car (cdr (cdr (car (cdr %m73))))))))) (E (car (cdr (car (cdr (cdr %m73)))))) (F% (car (cdr (cdr (car (cdr (cdr %m73)))))))) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call fix A (list 'Lsyl 'anll X)) (lambda (%v75) (tac-return (list 'iand %v75 W68)))) (lambda (%v78) (tac-bind (tac-bind (mm1-call fix C (list 'Lsyl 'anrl X)) (lambda (%v76) (tac-bind (mm1-call fix D (list 'Lsyl 'anrr X)) (lambda (%v77) (tac-return (list 'iand %v76 %v77)))))) (lambda (%v79) (tac-return (list 'iand %v78 %v79)))))) (lambda (%v82) (tac-bind (tac-bind (mm1-call fix E (list 'Lsyl 'anrl SW)) (lambda (%v80) (tac-bind (mm1-call fix F% (list 'Lsyl 'anrr SW)) (lambda (%v81) (tac-return (list 'iand %v80 %v81)))))) (lambda (%v83) (tac-return (list 'iand %v82 %v83)))))) (lambda (SEG) (let ((RANGE (list 'mpbird (list 'aneqd (list 'Lsyl 'ordLtCongR iLEN) (list 'oreqd (list 'Lsyl 'word_ltCongL (list 'Lsyl 'Taddeq2 iLEN)) (list 'Lsyl 'Teqeq1 (list 'Lsyl 'Taddeq2 iLEN)))) (list 'Lsyl 'anlr (list 'Lsyl 'anl ELF))))) (tac-bind (tac-bind (tac-bind (tac-bind (sem-unfold 'x_elfMain '(MM)) (lambda (%v84) (mm1-call fix %v84 (list 'Lsyl 'anrl (list 'Lsyl 'anl ELF))))) (lambda (%v86) (tac-bind (tac-bind (sem-unfold 'x_elfTable '(MM)) (lambda (%v85) (mm1-call fix %v85 (list 'Lsyl 'anrr (list 'Lsyl 'anl ELF))))) (lambda (%v87) (tac-return (list 'iand %v86 %v87)))))) (lambda (%v88) (tac-return (list 'iand (list 'iand '(Lsyl x_seqView bkI_seq) RANGE) %v88)))) (lambda (%v91) (tac-bind (tac-bind (tac-bind (sem-unfold 'x_elfExtent '(MM)) (lambda (%v89) (mm1-call fix %v89 (list 'Lsyl 'anrr ELF)))) (lambda (%v90) (tac-return (list 'iand SEG %v90)))) (lambda (%v92) (tac-return (list 'iand %v91 %v92))))))))))) (else (mm1-error "match: no arm matches" %m73))))))))))))
		(theorem F pub bk_imageElf ((L D class)) #"bk_ok L D -> a64_elf (bk_image L D)"
			(mm1-proof (iElfPf)))
		# Slot encodings are 10-octet sequences
		(theorem F bkI_padSeq ((N class)) #"pNat N -> bytes_seq (bk_pad N) N"
			(list 'iand
				(list 'iand
					(list 'iand '(iand Lid (La1i (!! ax_gen t bytes_cleanRel)))
						'(!! iald i
							(exp (!! opsUseNat c (La1i bkMe_nopNat) (!! put b (exp (Lsyl (bi2i bkMe_padAt) (iand (Lsyl anr (Lsyl anl anr)) (sylc Teqtr (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))))))))))
					(list 'La1i
						(list '!! 'ax_gen 'i
							(list '!! 'ax_gen 'b (list 'Lsyl (list 'iand 'anl (list 'iand '(bytes_catFin (La1i bkMe_nopNat) (Lsyl Teqcom anr)) (list 'mpbird '(Lsyl word_ltCongL anr) (list 'La1i (bkM-lt 144 256))))) '(bi1i bkMe_padAt))))))
				'(La1i
					(!! ax_gen i
						(!! ax_gen b
							(!! ax_gen c (exp (sylc labelUnique (Lsyl anr (Lsyl (bi1i bkMe_padAt) anl)) (Lsyl anr (Lsyl (bi1i bkMe_padAt) anr))))))))))
		(define (iSeqW t)
			(let ((%m92 t))
				(cond ((and (mm1-pair? %m92) (mm1-equal? (car %m92) 'one) (mm1-null? (cdr %m92))) 1)
					((and (mm1-pair? %m92) (mm1-equal? (car %m92) 'seq) (mm1-pair? (cdr %m92))
							(mm1-null? (cdr (cdr %m92)))) (let* ((w (car (cdr %m92)))) w))
					((and (mm1-pair? %m92) (mm1-equal? (car %m92) 'pad) (mm1-pair? (cdr %m92))
							(mm1-null? (cdr (cdr %m92)))) (let* ((n (car (cdr %m92)))) n))
					((and (mm1-pair? %m92) (mm1-equal? (car %m92) 'cat) (mm1-pair? (cdr %m92))
							(mm1-pair? (cdr (cdr %m92))) (mm1-pair? (cdr (cdr (cdr %m92))))
							(mm1-null? (cdr (cdr (cdr (cdr %m92))))))
						(let*
							((l (car (cdr %m92))) (n (car (cdr (cdr %m92)))) (r (car (cdr (cdr (cdr %m92))))))
							(+ n (iSeqW r)))) (else (error "match: no arm matches" %m92)))))
		(define (iSeq t ps)
			(let ((%m93 t))
				(cond
					((and (mm1-pair? %m93) (mm1-equal? (car %m93) 'one) (mm1-null? (cdr %m93)))
						(list (list 'Lsyl 'wrLe_one (car ps)) (cdr ps)))
					((and (mm1-pair? %m93) (mm1-equal? (car %m93) 'seq) (mm1-pair? (cdr %m93))
							(mm1-null? (cdr (cdr %m93))))
						(let* ((w (car (cdr %m93)))) (list (car ps) (cdr ps))))
					((and (mm1-pair? %m93) (mm1-equal? (car %m93) 'pad) (mm1-pair? (cdr %m93))
							(mm1-null? (cdr (cdr %m93))))
						(let* ((n (car (cdr %m93))))
							(list (list 'La1i (list 'ax_mp (bkM-nat n) 'bkI_padSeq)) ps)))
					((and (mm1-pair? %m93) (mm1-equal? (car %m93) 'cat) (mm1-pair? (cdr %m93))
							(mm1-pair? (cdr (cdr %m93))) (mm1-pair? (cdr (cdr (cdr %m93))))
							(mm1-null? (cdr (cdr (cdr (cdr %m93))))))
						(let*
							((l (car (cdr %m93))) (n (car (cdr (cdr %m93)))) (r (car (cdr (cdr (cdr %m93))))))
							(let* ((a (iSeq l ps)))
								(let* ((b (iSeq r (mm1-nth 1 a)))) (list (list 'mpbid (list 'La1i (list 'ax_mp (bkM-add n (iSeqW r)) 'xSqCong)) (list 'sylc 'bytes_catSeq (car a) (car b))) (mm1-nth 1 b))))))
					(else (error "match: no arm matches" %m93)))))
		(define (iSeqPf t n ps) (iExps n (car (iSeq t ps))))
		(theorem F bkI_e2Seq ((B C class))
			#"pNat B /\ paLT B word_mod8 -> pNat C /\ paLT C word_mod8 -> bytes_seq (bk_e2 B C) bk_ten"
			(iSeqPf bkMe-e2 2 '(anl anr)))
		(theorem F bkI_e3Seq ((B C D class))
			#"pNat B /\ paLT B word_mod8 -> pNat C /\ paLT C word_mod8 -> pNat D /\ paLT D word_mod8 -> bytes_seq (bk_e3 B C D) bk_ten"
			(iSeqPf bkMe-e3 3 '(anll anlr anr)))
		(theorem F bkI_e4Seq ((B C D E class))
			#"pNat B /\ paLT B word_mod8 -> pNat C /\ paLT C word_mod8 -> pNat D /\ paLT D word_mod8 -> pNat E /\ paLT E word_mod8 -> bytes_seq (bk_e4 B C D E) bk_ten"
			(iSeqPf bkMe-e4 4 '((Lsyl anll anl) (Lsyl anlr anl) anlr anr)))
		(theorem F bkI_absSeq ((O G A class))
			#"pNat O /\ paLT O word_mod8 -> pNat (pAdd (pMul u8 G) u4) /\ paLT (pAdd (pMul u8 G) u4) word_mod8 -> pNat A -> bytes_seq (bk_eAbs O G A) bk_ten"
			(iSeqPf bkMe-abs 3
				(list (list 'La1i (list 'iani (bkM-nat 72) (bkM-lt 72 256))) '(Lsyl anl anl) 'anlr
					(list 'La1i (list 'iani (bkM-nat 37) (bkM-lt 37 256))) '(Lsyl wrLe_byte anr)
					'(Lsyl wrLe_byte (Lsyl wrLe_hiNat anr))
					'(Lsyl wrLe_byte (Lsyl wrLe_hiNat (Lsyl wrLe_hiNat anr)))
					'(Lsyl wrLe_byte (Lsyl wrLe_hiNat (Lsyl wrLe_hiNat (Lsyl wrLe_hiNat anr)))))))
		(theorem F bkI_movISeq ((G X class))
			#"pNat (a64_rex mz (bk_hi G)) /\ paLT (a64_rex mz (bk_hi G)) word_mod8 -> pNat (pAdd x_movRax (bk_lo G)) /\ paLT (pAdd x_movRax (bk_lo G)) word_mod8 -> pNat X -> paLT X word_mod64 -> bytes_seq (bk_eMovI G X) bk_ten"
			(iSeqPf '(cat (cat (one) 1 (one)) 2 (seq 8)) 4
				'((Lsyl anll anl) (Lsyl anlr anl) (sylc wr_le64Seq anlr anr))))
		# The octets of the code: slot octets, then the little-endian data cells
		(theorem F bkI_codeAt ((L D class) (i b set) (bound k j c set))
			#"bytes_at (bk_code L D) i b <-> E. k E. j ((word_below (bk_total L) k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at (bk_E L D) k) j b)) \/ E. c E. j ((word_below (bk_ncells D) c /\ word_below u8 j) /\ (pAdd (pMul bk_ten (bk_total L)) (pAdd (pMul u8 c) j) = i /\ bytes_at (wr_le64 (x_at (bk_DV L D) c)) j b))"
			'(!! relationAt a8 b8 @ exp @ oreqd
				(!! exeqd k @ !! exeqd j @ aneq2d @ aneqd (Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl))
					(Lsyl edgeR anr))
				(!! exeqd c @ !! exeqd j @ aneq2d @ aneqd (Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl))
					(Lsyl edgeR anr))))
		(theorem F bkI_le64Rd ((X class))
			#"pNat X -> x_le64 (x_at (wr_le64 X) mz) (x_at (wr_le64 X) u1) (x_at (wr_le64 X) u2) (x_at (wr_le64 X) (Tb1 u1)) (x_at (wr_le64 X) u4) (x_at (wr_le64 X) (Tb1 u2)) (x_at (wr_le64 X) (Tb0 (Tb1 u1))) (x_at (wr_le64 X) (Tb1 (Tb1 u1))) = X"
			(mm1-proof
				(let* ((a (lambda (k) (bkMe-th (list 'cat bkMe-4 4 bkMe-4) k))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						(list 'mEqTrd
							(list 'x_digitEq (a 0)
								(list 'x_digitEq (a 1) (list 'x_digitEq (a 2) (list 'x_digitEq (a 3) (list 'x_digitEq (a 4) (list 'x_digitEq (a 5) (list 'x_digitEq (a 6) (a 7))))))))
							'wr_le64Value)))))
		# Octet `J` of data cell `c` in the image is octet `J` of its initial value
		(theorem F bkI_cellByte ((L D class) (bound c set) (J class))
			#"bk_ok L D -> word_below (bk_ncells D) c -> x_word (x_at (bk_DV L D) c) -> pNat J -> paLT J u8 -> x_fetch (bk_image L D) (pAdd (bk_ca L c) J) /\ x_byte (bk_image L D) (pAdd (bk_ca L c) J) = x_at (wr_le64 (x_at (bk_DV L D) c)) J"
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
								(list 'sylc 'pAddNat '(sylc pMulNat (La1i bkL_tenNat) (La1i bkL_totalNat)) (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(La1i tu8) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g2 (h 2))))) '(Lsyl indNatCv (Lsyl anrl anl))))))
						(let*
							((nc (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbc))) (wok (list 'Lsyl 'bkI_wok ok))
								(WBJ (list 'iand (list 'Lsyl 'anl jeq) (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'Lsyl 'anr jeq)) (g (h 5))))))
							(let*
								((CA (list 'mpbird '(La1i (!! bkI_codeAt k8 j9 c)) (list 'orrd (list 'Lsyl '(!! iex c) (list 'Lsyl '(!! iex j9) (list 'iand (list 'iand wbc WBJ) (list 'iand '(opsSym anrr) bat))))))) (XSEQ (list 'Lsyl 'anrl wok)) (nOff (list 'Lsyl 'wrW_offNNat wok)) (n8cj (list 'sylc 'pAddNat (list 'sylc 'pMulNat '(La1i tu8) nc) nj)))
								(let* ((XL (list 'sylc 'x_atRead XSEQ CA)) (LT (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'sylc 'bytes_bound XSEQ CA)))) (nOI (list 'sylc 'pAddNat nOff ni9)) (nEO (list 'sylc 'pAddNat '(La1i x_elf78Nat) nOff))) (let* ((WD (iApp 'wr_data wok ni9 LT)) (nQ (list 'sylc 'pAddNat '(La1i x_elf78Nat) nOI)) (QLT (iApp 'wrW_ltAddL nOI '(La1i x_elf78Nat) (iApp 'wrW_ltAddL ni9 nOff LT))) (E4 (list 'mEqTrd (list 'Daddass '(La1i tu400000) nEO ni9) (list 'Taddeq2d (list 'Daddass '(La1i x_elf78Nat) nOff ni9))))) (let* ((ADDRQ (list 'mEqTrd (list 'Daddass '(La1i bkL_caBase) (list 'sylc 'pMulNat '(La1i tu8) nc) nj) (list 'mEqTrd (list 'Daddass '(La1i bkL_baseNat) '(sylc pMulNat (La1i bkL_tenNat) (La1i bkL_totalNat)) n8cj) (list 'mEqTrd '(Taddeq2d (opsSym anrr)) E4)))) (XQ (list 'mEqTrd (list 'Lsyl 'bkI_X (list 'Lsyl 'bkI_ne68 (list 'Lmpd (list 'La1i (bkM-lt 68 120)) (list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68)) nOI)))) (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atMapped nQ)) (list 'mEqTrd (list 'Lsyl 'wrW_byteCong (list 'opsSym E4)) (list 'mEqTrd (list 'Lsyl 'anr WD) XL)))))) (let* ((R (iApp 'wrW_fetchAt (list 'Lsyl 'bkI_seq ok) nQ QLT ADDRQ XQ)) (B9 (list 'sylc 'x_atRead (list 'sylc 'wr_le64Seq (list 'Lsyl 'anl xw) (list 'Lsyl 'anr xw)) bat))) (let* ((BODY (list '!! 'opsUseNat 'i9 nI (list 'iand (list 'Lsyl 'anl R) (list 'mEqTrd (list 'Lsyl 'anr R) (list 'opsSym B9))))) (xw1 (list 'Lsyl (h 3) 'anl))) (let* ((INNER (list 'Lmpd (list 'sylc '(!! bytes_total j9 b9) (list 'sylc 'wr_le64Seq (list 'Lsyl 'anl xw1) (list 'Lsyl 'anr xw1)) (list 'iand 'anrl (list 'mpbird '(Lsyl word_ltCongL anrr) (list 'Lsyl (h 5) 'anl)))) (sElim '(b9) BODY))) (AJ '(Taddeq2d (opsSym anrr)))) (refine (iExps 5 (list '!! 'opsUseNat 'j9 (h 4) (list 'mpbird (list 'aneqd (list 'Lsyl 'wrW_fetchCong AJ) (list 'Teqeqd (list 'Lsyl 'wrW_byteCong AJ) '(Lsyl x_atCong (opsSym anrr)))) INNER))))))))))))))))
		# The octets of the slots: octet `i` of the code is at `bk_base + i` in every memory that keeps the code
		(theorem F bkI_caOff2 ((L D class))
			#"bk_ok L D -> x_offset (bk_ca L mz) = pAdd (pAdd x_elf78 (wr_off bk_T0 u1)) (pMul bk_ten (bk_total L))"
			(let*
				((nE '(sylc pAddNat (La1i x_elf78Nat) (Lsyl wrW_offNNat bkI_wok)))
					(nT '(sylc pMulNat (La1i bkL_tenNat) (La1i bkL_totalNat))))
				(let*
					((CA0
							(list 'mEqTrd '(La1i (Taddeq2 (Tmul0 tu8)))
								(list 'Dadd02 (list 'sylc 'pAddNat (list 'sylc 'pAddNat '(La1i tu400000) nE) nT)))))
					(list 'mEqTrd
						(list 'Lsyl 'wrW_offsetCong (list 'mEqTrd CA0 (list 'Daddass '(La1i tu400000) nE nT)))
						(list 'Lsyl 'x_offsetAddr (list 'sylc 'pAddNat nE nT))))))
		(theorem F bkI_tenLt ((K N J class))
			#"pNat K -> paLT K N -> pNat J -> paLT J bk_ten -> paLT (pAdd (pMul bk_ten K) J) (pMul bk_ten N)"
			(mm1-proof
				(let* ((u (lambda (p) (list 'Lsyl p 'anl))) (n10 '(La1i bkL_tenNat)))
					(let* ((nK (u (iH 4 1))) (nJ (u (iH 4 3))) (ltJ (u (iH 4 4))) (nd '(Lsyl indNatCv anrl)))
						(let* ((n10K (list 'sylc 'pMulNat n10 nK)))
							(let*
								((S1 (list 'bkS_Tsyl3 'wrW_ltAddL nJ n10K ltJ)) (E (list 'opsSym (list 'DmulS2 n10 nK))) (EQ (list 'mEqTrd (list 'opsSym (list 'Dmuladd n10 (list 'Lsyl 'pSuccNat nK) nd)) '(Tmuleq2d anrr))))
								(refine (iExps 4 (list 'Lmpd (iH 4 2) (sElim '(d) (list 'bkS_Tsyl3 'wrW_ltLe (list 'sylc 'pAddNat n10K nJ) (list 'mpbid (list 'Lsyl 'ordLtCongR E) S1) (list 'word_leI (list 'sylc 'pMulNat n10 nd) EQ))))))))))))
		(theorem F bkI_codeOct ((L D class) (m set) (bound i b set))
			#"bk_ok L D -> bk_mem L D m -> paLT i (pMul bk_ten (bk_total L)) -> bytes_at (bk_code L D) i b -> x_fetch m (pAdd bk_base i) /\ x_byte m (pAdd bk_base i) = b"
			(let* ((h (lambda (k) (iH 4 k))))
				(let* ((wok (list 'Lsyl 'bkI_wok (h 1))))
					(let* ((XSEQ (list 'Lsyl 'anrl wok)) (nOff (list 'Lsyl 'wrW_offNNat wok)))
						(let* ((BB (list 'sylc 'bytes_bound XSEQ (h 4))))
							(let*
								((ni (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (list 'Lsyl 'anl BB)))) (LT (list 'Lsyl 'anr (list 'Lsyl 'anl BB))))
								(let* ((nOI (list 'sylc 'pAddNat nOff ni)) (nEO (list 'sylc 'pAddNat '(La1i x_elf78Nat) nOff))) (let* ((nQ (list 'sylc 'pAddNat '(La1i x_elf78Nat) nOI)) (WD (iApp 'wr_data wok ni LT)) (E4 (list 'mEqTrd (list 'Daddass '(La1i tu400000) nEO ni) (list 'Taddeq2d (list 'Daddass '(La1i x_elf78Nat) nOff ni))))) (let* ((XQ (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atMapped nQ)) (list 'mEqTrd (list 'Lsyl 'wrW_byteCong (list 'opsSym E4)) (list 'mEqTrd (list 'Lsyl 'anr WD) (list 'sylc 'x_atRead XSEQ (h 4)))))) (QLT (iApp 'wrW_ltAddL nOI '(La1i x_elf78Nat) (iApp 'wrW_ltAddL ni nOff LT))) (QOFF (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkI_caOff2 (h 1))) (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'opsSym (list 'Daddass '(La1i x_elf78Nat) nOff ni))) (iApp 'wrW_ltAddL ni nEO (h 3))))) (NE (list 'Lsyl 'bkI_ne68 (list 'Lmpd (list 'La1i (bkM-lt 68 120)) (list 'sylc 'wrW_ltAddR (list 'La1i (bkM-nat 68)) nOI))))) (let* ((R (iApp 'wrW_fetchAt (list 'Lsyl 'wr_imageSeq wok) nQ QLT '(La1i mEqId) XQ))) (let* ((MB (iApp 'bkI_mByte (h 1) (h 2) nQ QOFF NE (list 'Lsyl 'anl R) (list 'Lsyl 'anr R)))) (iExps 4 (list 'mpbird (list 'aneqd (list 'Lsyl 'wrW_fetchCong E4) (list 'Teqeqd (list 'Lsyl 'wrW_byteCong E4) '(La1i mEqId))) MB)))))))))))))
		# A slot whose table entry is a 10-octet sequence is fetchable at its address
		(theorem F bkI_slotOct ((L D class) (m set) (bound k set))
			#"bk_ok L D -> bk_mem L D m -> word_below (bk_total L) k -> bytes_seq (x_at (bk_E L D) k) bk_ten -> bk_slot m (bk_addr k) (x_at (bk_E L D) k)"
			(mm1-proof
				(let*
					((g (lambda (n) (list 'Lsyl (iH 4 n) 'anl))) (u (lambda (p) (list 'Lsyl p 'anl)))
						(u2 (lambda (p) (list 'Lsyl p '(Lsyl anl anl)))))
					(let*
						((nk (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g 3)))) (ltk (list 'Lsyl 'anr (g 3)))
							(nj '(Lsyl indNatCv (Lsyl anl anr))) (ltj '(Lsyl anr anr)) (SEQ (g 4)))
						(let* ((n10k (list 'sylc 'pMulNat '(La1i bkL_tenNat) nk)))
							(let* ((nI (list 'sylc 'pAddNat n10k nj)))
								(let* ((CA (list 'mpbird '(La1i (!! bkI_codeAt k j c8)) (list 'orld (list 'Lsyl '(!! iex k) (list 'Lsyl '(!! iex j) (list 'iand (list 'iand (u2 (g 3)) (u2 'anr)) (list 'iand '(opsSym anrr) '(Lsyl anr anl)))))))) (LT10 (list 'mpbird '(Lsyl word_ltCongL anrr) (u2 (iApp 'bkI_tenLt nk ltk nj ltj)))) (AE (list 'mEqTrd (u2 (list 'Daddass '(La1i bkL_baseNat) n10k nj)) '(Taddeq2d (opsSym anrr)))) (XA (list 'sylc 'x_atRead (u2 SEQ) '(Lsyl anr anl)))) (let* ((OCT (iApp 'bkI_codeOct (u2 (g 1)) (u2 (g 2)) LT10 CA))) (let* ((BODY (list '!! 'opsUseNat 'i9 (u nI) (list 'mpbird (list 'aneqd (list 'Lsyl 'wrW_fetchCong AE) (list 'Teqeqd (list 'Lsyl 'wrW_byteCong AE) XA)) OCT)))) (refine (iExps 4 (list '!! 'iald 'j (list 'exp (list 'Lmpd (list 'sylc '(!! bytes_total j b9) SEQ 'anr) (sElim '(b9) BODY)))))))))))))))
		(theorem F bkI_slotP ((m E Xc Yc class)) #"Xc = Yc -> (bk_slot m Xc E <-> bk_slot m Yc E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkLc-cong bkLc-tab 'bk_slot 1))))
		(theorem F bkI_slotE ((m P Xc Yc class)) #"Xc = Yc -> (bk_slot m P Xc <-> bk_slot m P Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'bk_slot 2))))
		# The slot encodings are 10-octet sequences: octets of registers and constants by numeral evaluation
		(define (iB n) (list 'iani (bkM-nat n) (bkM-lt n 256)))
		(define (iBe n eq) (list 'mpbir (list 'ax_mp eq '(aneqd bNatCong word_ltCongL)) (iB n)))
		(define (iHi g) (list 'ax_mp (bkM-lt g 8) 'wr_iteT))
		(define (iLo g)
			(list 'ax_mp
				(list 'iani (bkM-nat g)
					(list 'Teqtr (list 'Taddeq1 (list 'Teqtr (list 'Tmuleq2 (iHi g)) '(Tmul0 tu8)))
						(list 'Tadd01 (bkM-nat g)))) 'bkMe_loEq))
		(define (iRex2 s d)
			(list 'Teqtr
				(list 'Taddeq2
					(list 'Teqtr (list 'pAddEq (list 'Teqtr (list 'Tmuleq2 (iHi s)) '(Tmul0 tu4)) (iHi d))
						'(Tadd0 pZeroNat))) (list 'Tadd0 (bkM-nat 72))))
		(define (iRexM g)
			(list 'Teqtr (list 'Taddeq2 (list 'Teqtr (list 'pAddEq '(Tmul0 tu4) (iHi g)) '(Tadd0 pZeroNat)))
				(list 'Tadd0 (bkM-nat 72))))
		(define (iMod s d)
			(list 'Teqtr
				(list 'Taddeq2
					(list 'Teqtr (list 'pAddEq (list 'Teqtr (list 'Tmuleq2 (iLo s)) (bkM-mul 8 s)) (iLo d))
						(bkM-add (* 8 s) d))) (bkM-add 192 (+ (* 8 s) d))))
		(define (iLdS o g)
			(list 'ax_mp (iBe (+ (* 8 g) 4) (list 'Teqtr (list 'Taddeq1 (bkM-mul 8 g)) (bkM-add (* 8 g) 4)))
				(list 'ax_mp (iB o) 'bkI_absSeq)))
		(define (iMvS g)
			(list 'sylc
				(list 'ax_mp (iBe (+ 184 g) (list 'Teqtr (list 'Taddeq2 (iLo g)) (bkM-add 184 g)))
					(list 'ax_mp (iBe 72 (iRexM g)) 'bkI_movISeq)) 'anl 'anr))
		(define (iE3 a b c) (list 'ax_mp c (list 'ax_mp b (list 'ax_mp a 'bkI_e3Seq))))
		(theorem F bkI_sLdA ((A class)) #"pNat A -> bytes_seq (bk_eLd x_rax A) bk_ten"
			(iLdS 139 0))
		(theorem F bkI_sLdC ((A class)) #"pNat A -> bytes_seq (bk_eLd x_rcx A) bk_ten"
			(iLdS 139 1))
		(theorem F bkI_sLdD ((A class)) #"pNat A -> bytes_seq (bk_eLd x_rdx A) bk_ten"
			(iLdS 139 2))
		(theorem F bkI_sLdI ((A class)) #"pNat A -> bytes_seq (bk_eLd x_rdi A) bk_ten"
			(iLdS 139 7))
		(theorem F bkI_sStA ((A class)) #"pNat A -> bytes_seq (bk_eSt x_rax A) bk_ten"
			(iLdS 137 0))
		(theorem F bkI_sMvA ((X class)) #"x_word X -> bytes_seq (bk_eMovI x_rax X) bk_ten"
			(iMvS 0))
		(theorem F bkI_sMvC ((X class)) #"x_word X -> bytes_seq (bk_eMovI x_rcx X) bk_ten"
			(iMvS 1))
		(theorem F bkI_sAdd () #"bytes_seq (bk_eAdd x_rcx x_rax) bk_ten"
			(iE3 (iBe 72 (iRex2 1 0)) (iB 1) (iBe 200 (iMod 1 0))))
		(theorem F bkI_sSubCA () #"bytes_seq (bk_eSub x_rcx x_rax) bk_ten"
			(iE3 (iBe 72 (iRex2 1 0)) (iB 41) (iBe 200 (iMod 1 0))))
		(theorem F bkI_sSubAC () #"bytes_seq (bk_eSub x_rax x_rcx) bk_ten"
			(iE3 (iBe 72 (iRex2 0 1)) (iB 41) (iBe 193 (iMod 0 1))))
		(theorem F bkI_sJz28 () #"bytes_seq (bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) bk_ten"
			(list 'ax_mp (iB 28) (list 'ax_mp (iB 227) 'bkI_e2Seq)))
		(theorem F bkI_sJz18 () #"bytes_seq (bk_eJrcxz (Tb0 (Tb1 u4))) bk_ten"
			(list 'ax_mp (iB 18) (list 'ax_mp (iB 227) 'bkI_e2Seq)))
		(theorem F bkI_sJmp () #"bytes_seq bk_eJmp bk_ten"
			(list 'ax_mp (iB 225) (list 'ax_mp (iB 255) 'bkI_e2Seq)))
		(theorem F bkI_sSys () #"bytes_seq bk_eSys bk_ten"
			(list 'ax_mp (iB 5) (list 'ax_mp (iB 15) 'bkI_e2Seq)))
		(theorem F bkI_sLdx () #"bytes_seq bk_eLdx bk_ten"
			(list 'ax_mp (iB 202) (list 'ax_mp (iB 4) (list 'ax_mp (iB 139) (list 'ax_mp (iB 72) 'bkI_e4Seq)))))
		(theorem F bkI_sStx () #"bytes_seq bk_eStx bk_ten"
			(list 'ax_mp (iB 202) (list 'ax_mp (iB 4) (list 'ax_mp (iB 137) (list 'ax_mp (iB 72) 'bkI_e4Seq)))))
		(theorem F bkI_sShr ((K class)) #"pNat K /\ paLT K word_mod8 -> bytes_seq (bk_eShr K) bk_ten"
			(list 'ax_mp (iB 233) (list 'ax_mp (iB 193) (list 'ax_mp (iB 72) 'bkI_e4Seq))))
		(theorem F bkI_w1 () #"x_word u1"
			(list 'iani 'tu1 (bkM-lt 1 18446744073709551616)))
		(theorem F bkI_w60 () #"x_word x_exitNr"
			(list 'iani (bkM-nat 60) (bkM-lt 60 18446744073709551616)))
		(theorem F bkI_enNat ((L J M T class)) #"pNat (bk_en L J M T)"
			'(pAddNat (pAddNat bkL_lenNat bkS_sumNat) bkS_sumNat))
		(theorem F bkI_dkB ((L D class)) #"bk_layout L D -> pNat (bk_dk D) /\ paLT (bk_dk D) word_mod8"
			(mm1-proof
				(let* ((DK '(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anr (Lsyl anr anl)))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
						(list 'iand (list 'Lsyl 'anl DK)
							(list 'bkS_Tsyl3 'ordTrans (list 'Lsyl 'anl DK) (list 'Lsyl 'anr DK)
								(list 'La1i (bkM-lt 32 256))))))))
		# A phase with a 10-octet slot; phases below a numeral by cases
		(def F local bkI_W ((L D J M T Q class) (dummy e set)) wff
			#"E. e (bk_ins L D J M T Q e /\ bytes_seq e bk_ten)")
		(theorem F bkI_wit ((L D J M T Q E class))
			#"bk_ins L D J M T Q E -> bytes_seq E bk_ten -> bkI_W L D J M T Q"
			'(exp @ Lmpd (Lsyl (!! bkL_insSet e) anl) @ !! eximd e @ exp @ mpbird
				(aneqd (Lsyl bkLc_k_bk_ins_6 anr) (Lsyl wrW_seqCongM anr)) anl))
		(theorem F bkI_lt0 ((G P wff) (Q class) (nq #"G -> pNat Q")) #"G -> paLT Q mz -> P"
			'(exp @ sylc absurd (Lsyl ordZeroLeast (Lsyl nq anl)) anr))
		(theorem F bkI_ltS
			((G P wff) (Q N M class) (e #"ms N = M") (nN #"pNat N") (nq #"G -> pNat Q")
				(h1 #"G -> paLT Q N -> P") (h2 #"G -> Q = N -> P"))
			#"G -> paLT Q M -> P"
			'(exp @ Lmpd (mpbid (sylc bkS_TltSucc (Lsyl nq anl) (La1i nN)) (mpbird (La1i (ordLtCongR e)) anr))
				@ eord (Lsyl h1 anl) (Lsyl h2 anl)))
		(define (iCasesF n nq hs)
			(if (= n 0) (list 'bkI_lt0 nq)
				(list 'bkI_ltS (bkM-suc (- n 1)) (bkM-nat (- n 1)) nq (iCasesF (- n 1) nq hs)
					(mm1-nth (- n 1) hs))))
		(define (iOr n i p) (if (= n 1) p (if (= i n) (list 'orrd p) (list 'orld (iOr (- n 1) i p)))))
		(define (iElimN gs h)
			(if (mm1-null? (cdr gs)) (sElim (car gs) h)
				(list 'Lcom12 (sEexs (car gs) (list 'Lcom12 (list 'impd (list 'exp (iElimN (cdr gs) h))))))))
		# Node shapes give their `bk_ins` disjunct
		(theorem F bkI_insI0 ((L D J M T Q V class) (bound f a k set))
			#"bk_node L J M T = ir_op f a k -> bk_immV L D f V -> Q = mz -> bk_ins L D J M T Q (bk_eMovI x_rax V)"
			(mm1-proof
				(let*
					((OP
							(lambda (p)
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand '(Lsyl anll anl) p))))))))))
						(B
							'(iand (Lsyl anl anr)
								(iand (Lsyl anr anl) (Lsyl bkLc_k_bk_eMovI_1 (Lsyl anr anr))))))
					(let*
						((CC
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex l) B))))))
							(CA
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl '(!! iex v) (list 'Lsyl '(!! iex s) B)))))))
							(CT
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl '(!! iex h) (list 'Lsyl '(!! iex e) B)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25)
							(bkE 3
								(list 'Lmpd (bkA 3 2) (list 'eord (list 'eord (sElim '(l) (OP CC)) (sElim '(v s) (OP CA))) (sElim '(h e) (OP CT))))))))))
		(theorem F bkI_insI1 ((L D J M T Q V class) (bound f a k set))
			#"bk_node L J M T = ir_op f a k -> bk_immV L D f V -> Q = u1 -> bk_ins L D J M T Q (bk_eSt x_rax (bk_ca L (bk_en L J M T)))"
			(mm1-proof
				(let*
					((OP
							(lambda (x)
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand '(Lsyl anll anl) (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'iand x '(iand (Lsyl anr anl) (La1i mEqId))))))))))))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25)
						(bkE 3
							(list 'Lmpd (bkA 3 2)
								(list 'eord (list 'eord (sElim '(l) (OP '(Lsyl orl (Lsyl (!! iex l) (Lsyl anl anr))))) (sElim '(v s) (OP '(Lsyl orr (Lsyl orl (Lsyl (!! iex v) (Lsyl (!! iex s) (Lsyl anl anr)))))))) (sElim '(h e) (OP '(Lsyl orr (Lsyl orr (Lsyl (!! iex h) (Lsyl (!! iex e) (Lsyl anl anr))))))))))))))
		(theorem F bkI_immC ((L D class) (f l set))
			#"(f = ir_fConst1 l \/ f = ir_fConst64 l) -> bk_immV L D f l"
			(mm1-proof
				(let* ((LL '(opsSym (Lsyl (bi2i mSetEq) anl))))
					(let* ((E1 (list 'sylc 'ir_pairEq '(La1i mEqId) LL)))
						(with-dummies (aux1 aux2 aux3 aux4)
							(list 'orld
								(list 'orld (list '!! 'put 'l8 (list 'exp (list 'iand (list 'mpbid (list 'oreqd (list 'Lsyl 'Teqeq2 E1) (list 'Lsyl 'Teqeq2 E1)) 'anr) LL))))))))))
		(theorem F bkI_immA ((L D class) (f set) (bound v s set))
			#"f = ir_fAddr v s -> bk_immV L D f (bk_cv L v)"
			(mm1-proof
				(let* ((V8 '(Lsyl (bi2i mSetEq) anl)))
					(mm1-with-dummies (aux1 aux2 aux3)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_fAddr (cv v8) (cv s)) (list (list 'v8 V8))) (lambda (%v95) (tac-return (list 'opsSym %v95)))) (lambda (%v96) (tac-return (list 'mEqTrd 'anr %v96)))) (lambda (%v98) (tac-bind (tac-bind (bkLc-c bkLc-tab '(bk_cv L (cv v8)) (list (list 'v8 V8))) (lambda (%v97) (tac-return (list 'opsSym %v97)))) (lambda (%v99) (tac-return (list 'iand %v98 %v99)))))) (lambda (%v100) (tac-return (list 'Lsyl '(!! iex s) %v100)))) (lambda (%v101) (tac-return (list 'exp %v101)))) (lambda (%v102) (tac-return (list '!! 'put 'v8 %v102))))
								(lambda (%v103) (tac-return (list 'orrd %v103))))
							(lambda (%v104) (tac-return (list 'orld %v104))))))))
		(theorem F bkI_immT ((L D class) (f set) (bound h e set))
			#"f = ir_fTable h e -> bk_immV L D f (bk_ta L D (bk_tix D h))"
			(mm1-proof
				(let* ((H8 '(Lsyl (bi2i mSetEq) anl)))
					(mm1-with-dummies (aux1 aux2 aux3)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_fTable (cv h8) (cv e)) (list (list 'h8 H8))) (lambda (%v106) (tac-return (list 'opsSym %v106)))) (lambda (%v107) (tac-return (list 'mEqTrd 'anr %v107)))) (lambda (%v109) (tac-bind (tac-bind (bkLc-c bkLc-tab '(bk_ta L D (bk_tix D (cv h8))) (list (list 'h8 H8))) (lambda (%v108) (tac-return (list 'opsSym %v108)))) (lambda (%v110) (tac-return (list 'iand %v109 %v110)))))) (lambda (%v111) (tac-return (list 'Lsyl '(!! iex e) %v111)))) (lambda (%v112) (tac-return (list 'exp %v112))))
								(lambda (%v113) (tac-return (list '!! 'put 'h8 %v113))))
							(lambda (%v114) (tac-return (list 'orrd %v114))))))))
		# Immediates are words: code addresses, table addresses
		(theorem F bkI_cvW ((L D class) (v s set) (bound j b set))
			#"bk_layout L D -> E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b) -> x_word (bk_cv L v)"
			(mm1-proof
				(let* ((SRC '(Lsyl anl anl)) (WB '(Lsyl anl anr)))
					(let*
						((BLK
								(sApp 'bkS_jBlkEq SRC WB (list 'Lsyl 'anl (list 'Lsyl 'bkS_fblockParts '(Lsyl anr anr)))))
							(AW (sApp 'bkS_addrW 'anl '(La1i bkS_sumNat) (sApp 'bkS_bsLe SRC WB))))
						(refine
							(sElim '(j b)
								(list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'Lsyl 'bkL_addrCong (list 'Lsyl 'bkSc_k_bk_bs_1 BLK))) (list 'sylc 'bkS_31w (list 'Lsyl 'anl AW) (list 'Lsyl 'anr AW)))))))))
		(theorem F bkI_caLt ((L D C class))
			#"bk_layout L D -> pNat C -> paLT C (bk_ncells D) -> pNat (bk_ca L C) /\ paLT (bk_ca L C) u80000000"
			(let* ((nca '(sylc bk_caNat (Lsyl anl anll) anlr)))
				(bkE 3
					(list 'iand nca
						(list 'bkS_Tsyl3 'ordTrans nca
							(list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Dadd02 nca))
								(list 'bkS_Tsyl3 'wrW_ltAddL '(La1i pZeroNat) nca (list 'La1i (bkM-lt 0 8))))
							'(bkS_Tsyl3 bk_caLt anll anlr anr))))))
		(theorem F bkI_taW ((L D class) (bound r set))
			#"bk_layout L D -> word_below (bk_nt D) r -> x_word (bk_ta L D r)"
			(mm1-proof
				(let*
					((nN '(La1i pTheNat)) (nr '(Lsyl indNatCv (Lsyl anl anr))) (nt '(La1i bkL_lenNat))
						(nfs '(La1i tu40)))
					(let* ((nrN (list 'sylc 'pMulNat nr nN)) (U (lambda (p) (list 'Lsyl p 'anl))))
						(let*
							((LT (sApp 'bkS_fcellLt (U nN) (U '(Lsyl anl anr)) (U '(Lsyl anr anr)) '(La1i pZeroNat) 'anr)))
							(let*
								((CL (sApp 'wrW_ltAddL (U nrN) (U nfs) (list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Dadd02 (U nrN))) LT))))
								(let* ((CW (sApp 'bkI_caLt '(Lsyl anl anl) (list 'sylc 'pAddNat (U nfs) (U nrN)) CL)) (E (list 'Lsyl 'Taddeq2 (list 'mEqTrd (list 'Tmuleq2d '(opsSym anr)) (list 'mEqTrd (list 'Dmul02 (U nr)) (list 'opsSym (list 'mEqTrd (list 'Tmuleq2d '(opsSym anr)) (list 'Dmul02 (U nt))))))))) (let* ((nC (list 'sylc 'pAddNat (U nfs) (list 'sylc 'pMulNat (U nt) (U nN))))) (with-dummies (aux1 aux2 aux3) (list 'exp (list 'Lmpd (list 'Lsyl 'bkS_TzeroLe nN) (list 'eord (list 'exp (list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'Lsyl 'bkLc_k_bk_ca_1 E)) (list 'sylc 'bkS_31w (list 'sylc 'bk_caNat '(Lsyl anl (Lsyl anl anl)) nC) '(Lsyl anr (Lsyl anl anl))))) (list 'exp (list 'sylc 'bkS_31w (list 'Lsyl 'anl CW) (list 'Lsyl 'anr CW)))))))))))))))
		(theorem F bkI_tixW ((L D class) (h e set) (bound r set))
			#"bk_layout L D -> E. r (word_below (bk_nt D) r /\ (bk_th D r = h /\ bk_te D r = e)) -> x_word (bk_ta L D (bk_tix D h))"
			(sElim '(r)
				(list 'mpbird
					(list 'Lsyl 'bkS_xwCong
						(list 'Lsyl 'bkLc_k_bk_ta_2
							(sApp 'bkS_ftix '(Lsyl anl anl) '(Lsyl anl anr) '(Lsyl anrl anr))))
					'(sylc bkI_taW anl (Lsyl anl anr)))))
		# The `bk_ins` bodies of operations with two arguments, `exit`, jumps, branches, jump argument copies
		(def F local bkI_xyI ((L D J M T Q E X Y class) (f set) (dummy e set)) wff
			#"(f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) /\ ((Q = mz /\ E = bk_eLd x_rax (bk_xa L (bk_en L J M T) X)) \/ (Q = u1 /\ E = bk_eLd x_rcx (bk_xa L (bk_en L J M T) Y))) \/ f = ir_fAdd64 /\ (Q = u2 /\ E = bk_eAdd x_rcx x_rax) \/ f = ir_fSub64 /\ (Q = u2 /\ E = bk_eSub x_rcx x_rax) \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ (Q = Tb1 u1 /\ E = bk_eSt x_rax (bk_ca L (bk_en L J M T))) \/ f = ir_fEq64 /\ ((Q = u2 /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rax u1) \/ (Q = u4 /\ E = bk_eJrcxz (Tb0 (Tb1 u4))) \/ (Q = Tb1 u2 /\ E = bk_eMovI x_rax mz) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eSt x_rax (bk_ca L (bk_en L J M T)))) \/ (E. e (f = ir_fGet e /\ (bk_mcode L D (bk_en L J M T) X Y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLdx) \/ (Q = u8 /\ E = bk_eSt x_rax (bk_ca L (bk_en L J M T))))) \/ (f = ir_fLtU64 /\ bk_ltCode (bk_xa L (bk_en L J M T) X) (bk_xa L (bk_en L J M T) Y) (bk_ca L (bk_en L J M T)) Q E))")
		(def F local bkI_xI ((L J M T Q E X class)) wff
			#"(Q = mz /\ E = bk_eLd x_rdi (bk_xa L (bk_en L J M T) X)) \/ (Q = u1 /\ E = bk_eMovI x_rax x_exitNr) \/ (Q = u2 /\ E = bk_eSys)")
		(def F local bkI_jI ((L J M T Q E X A class)) wff
			#"(Q = mz /\ E = bk_eLd x_rcx (bk_xa L (bk_en L J M T) X)) \/ bk_jcode L (bk_en L J M T) A Q E \/ (Q = pAdd (pMul u4 (bk_len A)) u1 /\ E = bk_eJmp)")
		(def F local bkI_bI ((L J M T Q E X class)) wff
			#"(Q = mz /\ E = bk_eLd x_rcx (bk_xa L (bk_en L J M T) X)) \/ (Q = u1 /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = u2 /\ E = bk_eMovI x_rcx (bk_addr (bk_idx L J M u1 mz))) \/ (Q = Tb1 u1 /\ E = bk_eJmp) \/ (Q = u4 /\ E = bk_eMovI x_rcx (bk_addr (bk_idx L J (ms M) mz mz))) \/ (Q = Tb1 u2 /\ E = bk_eJmp)")
		(def F local bkI_jc ((L N A Q E T class)) wff
			#"(Q = pAdd (pMul u2 T) u1 /\ E = bk_eLd x_rax (bk_xa L N (bk_at A T))) \/ (Q = pAdd (pMul u2 T) u2 /\ E = bk_eSt x_rax (bk_ca L (pAdd N T))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) T)) u1 /\ E = bk_eLd x_rax (bk_ca L (pAdd N T))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) T)) u2 /\ E = bk_eSt x_rax (bk_ca L T))")
		(theorem F bkI_xyX ((L D J M T Q E Y class) (f set) (Xc Yc class))
			#"Xc = Yc -> (bkI_xyI L D J M T Q E Xc Y f <-> bkI_xyI L D J M T Q E Yc Y f)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'bkI_xyI 7))))
		(theorem F bkI_xyY ((L D J M T Q E X class) (f set) (Xc Yc class))
			#"Xc = Yc -> (bkI_xyI L D J M T Q E X Xc f <-> bkI_xyI L D J M T Q E X Yc f)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'bkI_xyI 8))))
		(theorem F bkI_xIX ((L J M T Q E Xc Yc class))
			#"Xc = Yc -> (bkI_xI L J M T Q E Xc <-> bkI_xI L J M T Q E Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'bkI_xI 6)))
		(theorem F bkI_jIX ((L J M T Q E A Xc Yc class))
			#"Xc = Yc -> (bkI_jI L J M T Q E Xc A <-> bkI_jI L J M T Q E Yc A)"
			(mm1-proof (bkLc-cong bkLc-tab 'bkI_jI 6)))
		(theorem F bkI_jIA ((L J M T Q E X Xc Yc class))
			#"Xc = Yc -> (bkI_jI L J M T Q E X Xc <-> bkI_jI L J M T Q E X Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'bkI_jI 7))))
		(theorem F bkI_bIX ((L J M T Q E Xc Yc class))
			#"Xc = Yc -> (bkI_bI L J M T Q E Xc <-> bkI_bI L J M T Q E Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'bkI_bI 6)))
		(theorem F bkI_jcT ((L N A Q E Xc Yc class))
			#"Xc = Yc -> (bkI_jc L N A Q E Xc <-> bkI_jc L N A Q E Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'bkI_jc 5)))
		(theorem F bkI_mcX ((L D N Y Q E Xc Yc class))
			#"Xc = Yc -> (bk_mcode L D N Xc Y Q E <-> bk_mcode L D N Yc Y Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_mcode 3)))
		(theorem F bkI_mcY ((L D N X Q E Xc Yc class))
			#"Xc = Yc -> (bk_mcode L D N X Xc Q E <-> bk_mcode L D N X Yc Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_mcode 4)))
		(theorem F bkI_insXY ((L D J M T Q class) (bound f a k x y set) (E (class x y)))
			#"bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> bkI_xyI L D J M T Q E x y f -> bk_ins L D J M T Q E"
			(mm1-proof
				(let*
					((G (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))) (X8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr)))
						(Y8 '(Lsyl (bi2i mSetEq) anl)))
					(let*
						((BODY
								(list 'iand (list 'mEqTrd (G (bkA 3 2)) (list 'opsSym (list 'sylc 'ir_pairEq X8 (list 'sylc 'ir_pairEq Y8 '(La1i mEqId))))) (list 'mpbird (list 'bitrd (list 'Lsyl 'bkI_xyX X8) (list 'Lsyl 'bkI_xyY Y8)) (G (bkA 3 3))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
							(bkE 3
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand (bkA 3 1) (list 'orrd (list '!! 'put 'x8 (list 'exp (list '!! 'put 'y8 (list 'exp BODY)))))))))))))))))))
		(theorem F bkI_insS ((L D J M T Q class) (bound f a k e x y z set) (E (class x y z)))
			#"bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> (bk_mcode L D (bk_en L J M T) x y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLd x_rax (bk_xa L (bk_en L J M T) z))) \/ (Q = u8 /\ E = bk_eStx) -> bk_ins L D J M T Q E"
			(mm1-proof
				(let*
					((G (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anr anr)))))
						(X8 '(Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))))
						(Y8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (Z8 '(Lsyl (bi2i mSetEq) anl)))
					(let*
						((BODY
								(list 'iand (list 'mEqTrd (G (bkA 4 3)) (list 'opsSym (list 'sylc 'ir_pairEq X8 (list 'sylc 'ir_pairEq Y8 (list 'sylc 'ir_pairEq Z8 '(La1i mEqId)))))) (list 'mpbird (list 'oreqd (list 'oreqd (list 'bitrd (list 'Lsyl 'bkI_mcX X8) (list 'Lsyl 'bkI_mcY Y8)) (list 'aneq2d (list 'Lsyl 'Teqeq2 (list 'Lsyl 'bkLc_k_bk_eLd_1 (list 'Lsyl 'bkLc_k_bk_xa_2 Z8))))) 'biidd) (G (bkA 4 4))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							(bkE 4
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand (bkA 4 1) (list 'Lsyl '(!! iex e) (list 'iand (bkA 4 2) (list '!! 'put 'x8 (list 'exp (list '!! 'put 'y8 (list 'exp (list '!! 'put 'z8 (list 'exp BODY))))))))))))))))))))))
		(theorem F bkI_insX ((L D J M T Q class) (bound x set) (E (class x)))
			#"bk_node L J M T = ir_exit x -> bkI_xI L J M T Q E x -> bk_ins L D J M T Q E"
			(mm1-proof
				(let* ((X8 '(Lsyl (bi2i mSetEq) anl)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_exit (cv x8)) (list (list 'x8 X8))) (lambda (%v116) (tac-return (list 'opsSym %v116)))) (lambda (%v117) (tac-return (list 'mEqTrd '(Lsyl anl anr) %v117)))) (lambda (%v118) (tac-return (list 'iand %v118 (list 'mpbird (list 'Lsyl 'bkI_xIX X8) '(Lsyl anr anr)))))) (lambda (%v119) (tac-return (list 'exp %v119)))) (lambda (%v120) (tac-return (list '!! 'put 'x8 %v120)))) (lambda (%v121) (tac-return (list 'Lsyl 'orr %v121)))) (lambda (%v122) (tac-return (list 'Lsyl 'orl %v122))))
								(lambda (%v123) (tac-return (list 'Lsyl 'orl %v123))))
							(lambda (%v124) (tac-return (bkE 2 %v124))))))))
		(theorem F bkI_insJ ((L D J M T Q class) (bound x a set) (E (class x a)))
			#"bk_node L J M T = ir_jmp x a -> bkI_jI L J M T Q E x a -> bk_ins L D J M T Q E"
			(mm1-proof
				(let*
					((X8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (A8 '(Lsyl (bi2i mSetEq) anl))
						(G (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_jmp (cv x8) (cv a8)) (list (list 'x8 X8) (list 'a8 A8))) (lambda (%v126) (tac-return (list 'opsSym %v126)))) (lambda (%v127) (tac-return (list 'mEqTrd (G 'anl) %v127)))) (lambda (%v128) (tac-return (list 'iand %v128 (list 'mpbird (list 'bitrd (list 'Lsyl 'bkI_jIX X8) (list 'Lsyl 'bkI_jIA A8)) (G 'anr)))))) (lambda (%v129) (tac-return (list 'exp %v129)))) (lambda (%v130) (tac-return (list '!! 'put 'a8 %v130)))) (lambda (%v131) (tac-return (list 'exp %v131)))) (lambda (%v132) (tac-return (list '!! 'put 'x8 %v132)))) (lambda (%v133) (tac-return (list 'Lsyl 'orr %v133))))
								(lambda (%v134) (tac-return (list 'Lsyl 'orl %v134))))
							(lambda (%v135) (tac-return (bkE 2 %v135))))))))
		(theorem F bkI_insBr ((L D J M T Q class) (bound x b c set) (E (class x)))
			#"bk_node L J M T = ir_br x b c -> bkI_bI L J M T Q E x -> bk_ins L D J M T Q E"
			(mm1-proof
				(let* ((X8 '(Lsyl (bi2i mSetEq) anl)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_br (cv x8) (cv b) (cv c)) (list (list 'x8 X8))) (lambda (%v137) (tac-return (list 'opsSym %v137)))) (lambda (%v138) (tac-return (list 'mEqTrd '(Lsyl anl anr) %v138)))) (lambda (%v139) (tac-return (list 'iand %v139 (list 'mpbird (list 'Lsyl 'bkI_bIX X8) '(Lsyl anr anr)))))) (lambda (%v140) (tac-return (list 'Lsyl '(!! iex c) %v140)))) (lambda (%v141) (tac-return (list 'Lsyl '(!! iex b) %v141)))) (lambda (%v142) (tac-return (list 'exp %v142)))) (lambda (%v143) (tac-return (list '!! 'put 'x8 %v143))))
								(lambda (%v144) (tac-return (list 'Lsyl 'orr %v144))))
							(lambda (%v145) (tac-return (bkE 2 %v145))))))))
		(theorem F bkI_jcI ((L N A Q E T class))
			#"pNat T -> paLT T (bk_len A) -> bkI_jc L N A Q E T -> bk_jcode L N A Q E"
			(bkE 3
				(list '!! 'opsUseNat 't9 '(Lsyl anl anl)
					(list 'Lsyl '(!! iex t9)
						(list 'iand
							(list 'iand 'anrl (list 'mpbird '(Lsyl word_ltCongL anrr) '(Lsyl anlr anl)))
							'(mpbird (Lsyl bkI_jcT anrr) (Lsyl anr anl)))))))
		# Every phase of a node of each shape has a 10-octet slot
		(define (iShape n WQ SZ hs)
			(list 'Lmpd (list 'mpbid (list 'Lsyl 'ordLtCongR SZ) (list 'Lsyl 'anr WQ))
				(iCasesF n (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WQ)) hs)))
		(define (iPh INS SEQ) (list 'exp (list 'sylc 'bkI_wit INS SEQ)))
		(define iQE '(iand anr (La1i mEqId)))
		(define (iU p) (list 'Lsyl p 'anl))
		(define (iCaN ok c) (list 'sylc 'bk_caNat (list 'Lsyl 'anl ok) c))
		(define (iMc i) (iOr 3 1 (iOr 7 (+ i 1) iQE)))
		(define (iMcSeq i ok XA)
			(mm1-nth i
				(list (list 'Lsyl 'bkI_sLdC XA) (list 'Lsyl 'bkI_sShr (list 'Lsyl 'bkI_dkB ok))
					'(La1i bkI_sJz28) '(La1i (ax_mp bkS_x0W bkI_sMvC)) '(La1i bkI_sJmp)
					(list 'Lsyl 'bkI_sLdC XA) (list 'Lsyl 'bkI_sLdD XA))))
		(theorem F bkI_wImm ((L D J M T V class) (bound f a k set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_op f a k -> bk_immV L D f V -> x_word V -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(let* ((h (lambda (k) (iU (iH 5 k)))))
				(iExps 5
					(iShape 2 (iH 5 5) (list 'sylc 'bk_sizeImm (iH 5 2) (iH 5 3))
						(list (iPh (iApp 'bkI_insI0 (h 2) (h 3) 'anr) (list 'Lsyl 'bkI_sMvA (h 4)))
							(iPh (iApp 'bkI_insI1 (h 2) (h 3) 'anr)
								(list 'Lsyl 'bkI_sStA (iCaN (h 1) '(La1i bkI_enNat)))))))))
		(define (iBinPf kind)
			(mm1-lazy
				(let* ((h (lambda (k) (iU (iH 5 k)))))
					(let* ((F% (h 4)) (XA (iCaN (h 1) '(La1i pTheNat))) (EN (iCaN (h 1) '(La1i bkI_enNat))))
						(let*
							((FK (mm1-nth kind (list (list 'orld (list 'orld F%)) (list 'orld (list 'orrd F%)) (list 'orrd F%))))
								(P (lambda (xy sq) (iPh (iApp 'bkI_insXY (h 2) (h 3) xy) sq))))
							(let*
								((P01 (list (P (iOr 6 1 (list 'iand FK (list 'orld iQE))) (list 'Lsyl 'bkI_sLdA XA)) (P (iOr 6 1 (list 'iand FK (list 'orrd iQE))) (list 'Lsyl 'bkI_sLdC XA)))) (ST (list 'Lsyl 'bkI_sStA EN)))
								(let* ((SZ (mm1-nth kind (list (list 'sylc 'bk_sizeAS (iH 5 2) (list 'orld (iH 5 4))) (list 'sylc 'bk_sizeAS (iH 5 2) (list 'orrd (iH 5 4))) (list 'Lsyl 'bk_sizeEq (list 'mEqTrd (iH 5 2) (list 'bkS_n3Eq (iH 5 4) '(La1i mEqId) '(La1i mEqId))))))) (HS (mm1-nth kind (list (list (P (iOr 6 2 (list 'iand F% iQE)) '(La1i bkI_sAdd)) (P (iOr 6 4 (list 'iand (list 'orld F%) iQE)) ST)) (list (P (iOr 6 3 (list 'iand F% iQE)) '(La1i bkI_sSubCA)) (P (iOr 6 4 (list 'iand (list 'orrd F%) iQE)) ST)) (list (P (iOr 6 5 (list 'iand F% (iOr 5 1 iQE))) '(La1i bkI_sSubAC)) (P (iOr 6 5 (list 'iand F% (iOr 5 2 iQE))) '(La1i (ax_mp bkI_w1 bkI_sMvA))) (P (iOr 6 5 (list 'iand F% (iOr 5 3 iQE))) '(La1i bkI_sJz18)) (P (iOr 6 5 (list 'iand F% (iOr 5 4 iQE))) '(La1i (ax_mp bkS_x0W bkI_sMvA))) (P (iOr 6 5 (list 'iand F% (iOr 5 5 iQE))) ST)))))) (tac-return (iExps 5 (iShape (if (= kind 2) 7 4) (iH 5 5) SZ (sCat P01 HS)))))))))))
		(theorem F bkI_wAdd ((L D J M T class) (bound f a k x y set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fAdd64 -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (iBinPf 0))))
		(theorem F bkI_wSub ((L D J M T class) (bound f a k x y set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fSub64 -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (iBinPf 1))))
		(theorem F bkI_wEq ((L D J M T class) (bound f a k x y set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fEq64 -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (iBinPf 2))))
		(theorem F bkI_stD ((A class)) #"pNat A -> bytes_seq (bk_eSt x_rdx A) bk_ten"
			(iLdS 137 2))
		(define (iMoveR s d) (iE3 (iBe 72 (iRex2 s d)) (iB 137) (iBe (+ 192 (* 8 s) d) (iMod s d))))
		(theorem F bkI_moveCD () #"bytes_seq (bk_eMovR x_rcx x_rdx) bk_ten"
			(iMoveR 1 2))
		(theorem F bkI_moveAC () #"bytes_seq (bk_eMovR x_rax x_rcx) bk_ten"
			(iMoveR 0 1))
		(theorem F bkI_moveCA () #"bytes_seq (bk_eMovR x_rcx x_rax) bk_ten"
			(iMoveR 1 0))
		(theorem F bkI_moveAD () #"bytes_seq (bk_eMovR x_rax x_rdx) bk_ten"
			(iMoveR 0 2))
		(theorem F bkI_s63 () #"bytes_seq (bk_eShr bk_sh63) bk_ten"
			`(bkI_sShr (iani ,(bkM-nat 63) ,(bkM-lt 63 256))))
		(theorem F bkI_ltI ((L D J M T Q class) (bound f a k x y set) (E (class x y)))
			#"bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fLtU64 -> bk_ltCode (bk_xa L (bk_en L J M T) x) (bk_xa L (bk_en L J M T) y) (bk_ca L (bk_en L J M T)) Q E -> bk_ins L D J M T Q E"
			(with-dummies (aux1)
				(bkE 4
					(iApp 'bkI_insXY (bkA 4 1) (bkA 4 2)
						(list 'orrd (list 'orrd (list 'iand (bkA 4 3) (bkA 4 4))))))))
		(theorem F bkI_wLt ((L D J M T class) (bound f a k x y set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fLtU64 -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (k) (iU (iH 5 k)))))
					(let ((xa (iCaN (h 1) '(La1i pTheNat))))
						(let
							((sz (list 'Lsyl 'bk_sizeLt (list 'mEqTrd (iH 5 2) (list 'bkS_n3Eq (iH 5 4) '(La1i mEqId) '(La1i mEqId))))))
							(let
								((seq (list (list 'Lsyl 'bkI_sLdC xa) (list 'Lsyl 'bkI_sLdA xa) '(La1i bkI_sSubAC) '(La1i bkI_s63) '(La1i bkI_moveCD) '(La1i bkI_moveAC) '(La1i bkI_s63) '(La1i bkI_moveCA) (list 'Lsyl 'bkI_sLdC xa) '(La1i bkI_s63) '(La1i bkI_sSubAC) '(La1i bkI_sJz18) '(La1i bkI_moveAD) (list 'Lsyl 'bkI_stD (iCaN (h 1) '(La1i bkI_enNat))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (iExps 5 (iShape 14 (iH 5 5) sz (map (lambda (j) (iPh (iApp 'bkI_ltI (h 2) (h 3) (h 4) (iOr 14 (+ j 1) iQE)) (mm1-nth j seq))) '(0 1 2 3 4 5 6 7 8 9 10 11 12 13)))))))))))
		(theorem F bkI_wGet ((L D J M T class) (bound f a k e x y set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fGet e -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (k) (iU (iH 5 k)))))
					(let*
						((XA (iCaN (h 1) '(La1i pTheNat)))
							(P
								(lambda (inner sq) (iPh (iApp 'bkI_insXY (h 2) (h 3) (iOr 6 6 (list 'orld (list 'Lsyl '(!! iex e) (list 'iand (h 4) inner))))) sq))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							(iExps 5
								(iShape 9 (iH 5 5) (list 'Lsyl 'bk_sizeGet (list 'mEqTrd (iH 5 2) (list 'bkS_n3Eq (iH 5 4) '(La1i mEqId) '(La1i mEqId)))) (sCat (map (lambda (i) (P (iMc i) (iMcSeq i (h 1) XA))) '(0 1 2 3 4 5 6)) (list (P (iOr 3 2 iQE) '(La1i bkI_sLdx)) (P (iOr 3 3 iQE) (list 'Lsyl 'bkI_sStA (iCaN (h 1) '(La1i bkI_enNat)))))))))))))
		(theorem F bkI_wSet ((L D J M T class) (bound f a k e x y z set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (k) (iU (iH 5 k)))))
					(let*
						((XA (iCaN (h 1) '(La1i pTheNat)))
							(P (lambda (d sq) (iPh (iApp 'bkI_insS (h 2) (h 3) (h 4) d) sq))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
							(iExps 5
								(iShape 9 (iH 5 5) (list 'Lsyl 'bk_sizeSet (iH 5 2)) (sCat (map (lambda (i) (P (iMc i) (iMcSeq i (h 1) XA))) '(0 1 2 3 4 5 6)) (list (P (iOr 3 2 iQE) (list 'Lsyl 'bkI_sLdA XA)) (P (iOr 3 3 iQE) '(La1i bkI_sStx)))))))))))
		(theorem F bkI_wExit ((L D J M T class) (bound x set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_exit x -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (k) (iU (iH 3 k)))))
					(let* ((P (lambda (i sq) (iPh (iApp 'bkI_insX (h 2) (iOr 3 i iQE)) sq))))
						(with-dummies (aux1 aux2)
							(iExps 3
								(iShape 3 (iH 3 3) (list 'Lsyl 'bk_sizeExit (iH 3 2)) (list (P 1 (list 'Lsyl 'bkI_sLdI (iCaN (h 1) '(La1i pTheNat)))) (P 2 '(La1i (ax_mp bkI_w60 bkI_sMvA))) (P 3 '(La1i bkI_sSys))))))))))
		# Branch targets are words
		(theorem F bkI_leTr ((A B C class))
			#"pNat A -> (paLT A B \/ A = B) -> (paLT B C \/ B = C) -> (paLT A C \/ A = C)"
			'(exp @ eord (exp @ orld @ bkS_Tsyl3 bkL_leLt anll anlr anr)
				(exp @ mpbid (oreqd (Lsyl ordLtCongR anr) (Lsyl Teqeq2 anr)) anlr)))
		(theorem F bkI_leAdd ((A B C class))
			#"pNat A -> pNat C -> (paLT A B \/ A = B) -> (paLT (pAdd C A) (pAdd C B) \/ pAdd C A = pAdd C B)"
			'(exp @ eord (exp @ orld @ bkS_Tsyl3 wrW_ltAddL anll anlr anr) (exp @ orrd @ Taddeq2d anr)))
		(theorem F bkI_ltSle ((A B class)) #"pNat A -> pNat B -> paLT A B -> (paLT (ms A) B \/ ms A = B)"
			'(exp @ exp @ mpbid (sylc bkS_TltSucc (Lsyl pSuccNat anll) anlr) (sylc bkL_ltS anll anr)))
		(theorem F bkI_idxLe ((L D class) (j set) (M T class))
			#"bk_src L D -> word_below (bk_nb L) j -> pNat M -> paLT M (ms (bk_n L j)) -> pNat T -> (paLT T (bk_gl L j M) \/ T = bk_gl L j M) -> word_le (bk_idx L j M T mz) (bk_total L)"
			(mm1-proof
				(let*
					((h (lambda (k) (iH 6 k))) (nS '(La1i bkS_sumNat))
						(RW
							(lambda (e p)
								(list 'mpbid (list 'oreqd (list 'Lsyl 'ordLtCongR e) (list 'Lsyl 'Teqeq2 e)) p))))
					(let*
						((nj (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2)))) (nGS (list 'sylc 'pAddNat nS nS)))
						(let*
							((A1 (sApp 'bkS_sumLe (h 5) '(La1i pTheNat) '(La1i bkL_szH) (h 6)))
								(A3 (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkS_sumSucc (h 3)) (list 'Taddeq2d (list 'Lsyl 'bkL_gszAt (h 3))))))
								(A4 (sApp 'bkS_sumLe (list 'Lsyl 'pSuccNat (h 3)) '(La1i (pSuccNat pTheNat)) '(La1i bkL_gszH) (sApp 'bkI_ltSle (h 3) '(La1i (pSuccNat pTheNat)) (h 4))))
								(A7 (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkS_sumSucc nj) (list 'Taddeq2d (list 'Lsyl 'bkL_bszAt nj)))))
								(A8 (sApp 'bkS_sumLe (list 'Lsyl 'pSuccNat nj) '(La1i bkL_lenNat) '(La1i bkL_bszH) (sApp 'bkI_ltSle nj '(La1i bkL_lenNat) (list 'Lsyl 'anr (h 2))))))
							(let* ((A5 (sApp 'bkI_leTr nGS (RW A3 (sApp 'bkI_leAdd nS nS A1)) A4)))
								(let* ((A9 (sApp 'bkI_leTr (list 'sylc 'pAddNat nS nGS) (RW A7 (sApp 'bkI_leAdd nGS nS A5)) A8)) (IE '(opsSym (Taddeq2d (Taddeq2d (Dadd02 (La1i bkS_sumNat))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5) (iExps 6 (list 'sylc 'bkS_leW '(La1i (bkS_TaddNat bkS_sumNat)) (list 'mpbid (list 'oreqd (list 'Lsyl 'word_ltCongL IE) (list 'Lsyl 'Teqeq1 IE)) A9)))))))))))
		(theorem F bkI_brW ((L D T class))
			#"bk_layout L D -> pNat T -> word_le T (bk_total L) -> x_word (bk_addr T)"
			(let* ((AW (iApp 'bkS_addrW (iH 3 1) (iH 3 2) (iH 3 3))))
				(iExps 3 (list 'sylc 'bkS_31w (list 'Lsyl 'anl AW) (list 'Lsyl 'anr AW)))))
		(theorem F bkI_wBr ((L D class) (j M T set) (bound x b c set) (q set))
			#"bk_layout L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> T = mz -> bk_node L j M T = ir_br x b c -> word_below (bk_size L j M T) q -> bkI_W L D j M T q"
			(mm1-proof
				(let*
					((SRC (list 'Lsyl 'anl (iH 6 1))) (nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (iH 6 3))))
						(NI '(La1i (bkS_TaddNat bkS_sumNat))))
					(let*
						((BRS
								(iApp 'bk_idxBr SRC (iH 6 2) (iH 6 3) (list 'Lsyl 'bkL_isBrI (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_node_3 (list 'opsSym (iH 6 4))) (iH 6 5))))))
						(let*
							((W2 (iApp 'bkI_brW (iH 6 1) NI (iApp 'bkI_idxLe SRC (iH 6 2) nM (list 'Lsyl 'anr (iH 6 3)) '(La1i tu1) (list 'orld (list 'Lsyl 'anl BRS)))))
								(W4 (iApp 'bkI_brW (iH 6 1) NI (iApp 'bkI_idxLe SRC (iH 6 2) (list 'Lsyl 'pSuccNat nM) (list 'Lsyl 'anl (list 'Lsyl 'anr BRS)) '(La1i pZeroNat) (list 'orld (list 'Lsyl 'anr (list 'Lsyl 'anr BRS)))))))
							(let* ((P (lambda (i sq) (iPh (iApp 'bkI_insBr (iU (iH 6 5)) (iOr 6 i iQE)) sq))))
								(with-dummies (aux1 aux2) (iExps 6 (iShape 6 (iH 6 6) (list 'Lsyl 'bk_sizeBr (iH 6 5)) (list (P 1 (list 'Lsyl 'bkI_sLdC (iCaN (iU (iH 6 1)) '(La1i pTheNat)))) (P 2 '(La1i bkI_sJz28)) (P 3 (list 'Lsyl 'bkI_sMvC (iU W2))) (P 4 '(La1i bkI_sJmp)) (P 5 (list 'Lsyl 'bkI_sMvC (iU W4))) (P 6 '(La1i bkI_sJmp))))))))))))
		# The phases of a jump with `K` arguments: `0`, `4 K + 1`, or an argument copy `2 t + 1 .. 2 (K + t) + 2` with `t < K`
		(def F local bkI_jq ((K Q T class)) wff
			#"Q = pAdd (pMul u2 T) u1 \/ Q = pAdd (pMul u2 T) u2 \/ Q = pAdd (pMul u2 (pAdd K T)) u1 \/ Q = pAdd (pMul u2 (pAdd K T)) u2")
		(def F local bkI_jx ((K Q class) (dummy t set)) wff #"E. t (word_below K t /\ bkI_jq K Q t)")
		(theorem F bkI_jqT ((K Q Xc Yc class)) #"Xc = Yc -> (bkI_jq K Q Xc <-> bkI_jq K Q Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'bkI_jq 2)))
		(theorem F bkI_jqI ((K Q T class)) #"pNat T -> paLT T K -> bkI_jq K Q T -> bkI_jx K Q"
			(bkE 3
				(list '!! 'opsUseNat 't9 '(Lsyl anl anl)
					(list 'Lsyl '(!! iex t9)
						(list 'iand (list 'iand 'anrl '(mpbird (Lsyl word_ltCongL anrr) (Lsyl anlr anl)))
							'(mpbird (Lsyl bkI_jqT anrr) (Lsyl anr anl)))))))
		(theorem F bkI_mul2 ((A class)) #"pNat A -> pMul A u2 = Tb0 A"
			(list 'mEqTrd (list 'La1i (list 'Tmuleq2 (list 'Teqcom (bkM-suc 1))))
				'(mEqTrd (DmulS2 Lid (La1i tu1)) (Lsyl Taddeq1 (mEqTrd (La1i (Tmuleq2 Tb10)) (Dmul12 Lid))))))
		(theorem F bkI_par
			((G P wff) (Q class) (bound s set) (nQ #"G -> pNat Q")
				(h0 #"G /\ (finiteNat s /\ Q = Tb0 s) -> P") (h1 #"G /\ (finiteNat s /\ Q = Tb1 s) -> P"))
			#"G -> P"
			(mm1-proof
				(let* ((ns '(Lsyl indNatCv (Lsyl anrl anl))) (EQ '(opsSym (Lsyl anrr anl))))
					(let* ((n2s (list 'sylc 'pMulNat ns '(La1i tu2))))
						(let*
							((R0 (list 'exp (list 'Lsyl 'h0 (list 'iand (sUp 4 'Lid) (list 'iand '(Lsyl anrl anl) (list 'mEqTrd EQ (list 'mEqTrd '(Taddeq2d anr) (list 'mEqTrd (list 'Dadd02 n2s) (list 'Lsyl 'bkI_mul2 ns)))))))))
								(R1 (list 'exp (list 'Lsyl 'h1 (list 'iand (sUp 4 'Lid) (list 'iand '(Lsyl anrl anl) (list 'mEqTrd EQ (list 'mEqTrd '(Taddeq2d anr) (list 'mEqTrd (list 'bkS_nadd1 n2s) (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkI_mul2 ns)))))))))))
							(let*
								((BODY (list 'Lmpd '(Lsyl anr anl) (iCasesF 2 '(Lsyl indNatCv (Lsyl anr (Lsyl anl anl))) (list R0 R1)))))
								(refine (list 'Lmpd (sApp '(!! word_remTotal r9) '(La1i tu2) (list 'La1i (bkM-lt 0 2)) 'nQ) (list 'Lcom12 (sEexs '(r9) (list 'Lcom12 (list 'bkL_cd (list 'exp (list 'bkL_cd (list 'exp (sElim '(s) BODY))))))))))))))))
		(theorem F bkI_pred
			((G P wff) (Q class) (bound s set) (nQ #"G -> pNat Q") (h0 #"G -> Q = mz -> P")
				(h1 #"G /\ (finiteNat s /\ Q = ms s) -> P"))
			#"G -> P"
			(mm1-proof
				(let* ((ns '(Lsyl indNatCv anrl)))
					(refine
						(list 'Lmpd '(Lsyl bkS_TzeroLe nQ)
							(list 'eord '(exp (Lmpd (opsSym anr) (Lsyl h0 anl)))
								(sElim '(s) (list 'Lsyl 'h1 (list 'iand 'anl (list 'iand 'anrl (list 'mEqTrd '(opsSym anrr) (list 'mEqTrd (list 'DaddSass '(La1i pZeroNat) ns) (list 'Dadd01 (list 'Lsyl 'pSuccNat ns))))))))))))))
		(theorem F bkI_leAddW ((A B C class))
			#"pNat A -> pNat C -> word_le A B -> word_le (pAdd C A) (pAdd C B)"
			(list 'exp
				(sElim '(k9)
					(list 'word_leI '(Lsyl indNatCv anrl)
						'(mEqTrd (Daddass (Lsyl anr anl) (Lsyl anl anl) (Lsyl indNatCv anrl))
							(Taddeq2d anrr))))))
		(theorem F bkI_jSplit ((K Q Z class))
			#"pNat K -> pNat Z -> paLT Z (Tb0 K) -> (Q = Tb1 Z \/ Q = Tb0 (ms Z)) -> bkI_jx K Q"
			(mm1-proof
				(let* ((H (lambda (n k) (sUp n (iH 4 k)))))
					(let*
						((JQ1
								(list 'Lmpd (H 1 4) (list 'eord (list 'exp (iOr 4 1 (list 'mEqTrd 'anr (list 'opsSym (list 'Lsyl 'bkL_qO (H 2 2)))))) (list 'exp (iOr 4 2 (list 'mEqTrd 'anr (list 'opsSym (list 'Lsyl 'bkL_qE (H 2 2)))))))))
							(nd '(Lsyl indNatCv anrl)) (ZE 'anrr))
						(let* ((nKd (list 'sylc 'pAddNat (H 4 1) (sUp 2 nd))))
							(let*
								((JQ2 (list 'Lmpd (H 3 4) (list 'eord (list 'exp (iOr 4 3 (list 'mEqTrd 'anr (list 'mEqTrd (list 'Lsyl 'Tb1eq (list 'opsSym (sUp 2 ZE))) (list 'opsSym (list 'Lsyl 'bkL_qO nKd)))))) (list 'exp (iOr 4 4 (list 'mEqTrd 'anr (list 'mEqTrd (list 'Lsyl 'Tb0eq (list 'Lsyl 'Tsuceq (list 'opsSym (sUp 2 ZE)))) (list 'opsSym (list 'Lsyl 'bkL_qE nKd))))))))) (WL3 (sApp 'bkI_leAddW (H 3 1) (H 3 1) (list 'bkM_nlt (sUp 1 nd) (H 3 1) 'anr))))
								(let* ((NO (list 'exp (list 'Lmpd (list 'bkM_nlt (H 1 2) (H 1 1) 'anr) (sElim '(d9) (list 'casesd (list 'exp (sApp 'bkI_jqI (sUp 1 nd) 'anr JQ2)) (list 'exp (list 'sylc 'absurd (list 'Lsyl 'ordIrrefl (H 3 2)) (list 'mpbid (list 'Lsyl 'ordLtCongR (sUp 1 ZE)) (list 'bkS_Tsyl3 'wrW_ltLe (H 3 2) (H 3 3) WL3)))))))))) (refine (iExps 4 (list 'casesd (list 'exp (sApp 'bkI_jqI (H 1 2) 'anr JQ1)) NO))))))))))
		(theorem F bkI_jCases ((K Q class))
			#"pNat K -> pNat Q -> paLT Q (pAdd (pMul u4 K) u2) -> (Q = mz \/ Q = pAdd (pMul u4 K) u1) \/ bkI_jx K Q"
			(mm1-proof
				(let* ((nK (iH 3 1)) (nQ (iH 3 2)))
					(let*
						((E5 (list 'Lsyl 'bkL_q5 nK)) (NB (list 'Lsyl 'Tb0Nat nK))
							(n4K (list 'sylc 'pMulNat '(La1i tu4) nK)))
						(let*
							((NP (list 'Lsyl 'bkL_b1Nat NB))
								(ES (list 'mEqTrd (list 'La1i (list 'Taddeq2 (list 'Teqcom (bkM-suc 1)))) (list 'mEqTrd (list 'DaddS2 n4K '(La1i tu1)) (list 'Lsyl 'Tsuceq E5)))))
							(let*
								((ABS (lambda (n PQ) (list 'exp (list 'sylc 'absurd (list 'Lsyl 'ordIrrefl (sUp n nQ)) (list 'bkS_Tsyl3 'ordTrans (sUp n nQ) (sUp (- n 1) 'anr) PQ))))) (QE 'anrr) (ns '(Lsyl indNatCv anrl)))
								(let* ((OEQ (list 'exp (list 'sylc 'absurd (list 'Lsyl 'ordIrrefl (sUp 3 NP)) (list 'mpbid (list 'Lsyl 'word_ltCongL (list 'mEqTrd (sUp 1 QE) '(Lsyl Tb1eq anr))) (sUp 2 'anr))))) (OLT (list 'exp (list 'orrd (sApp 'bkI_jSplit (sUp 3 nK) (sUp 1 ns) 'anr (list 'orld (sUp 1 QE)))))) (OGT (ABS 3 (list 'mpbird (list 'Lsyl 'ordLtCongR (sUp 1 QE)) (list 'sylc 'bkL_ltS (list 'Lsyl 'Tb0Nat (sUp 3 NB)) (list 'sylc 'bkL_b0lt (sUp 3 NB) 'anr))))) (QE2 (list 'mEqTrd (sUp 1 QE) '(Lsyl Tb0eq anrr)))) (let* ((HO (list 'Lmpd (list 'sylc 'bkS_Ttri (sUp 2 NB) ns) (list 'eord (list 'eord OEQ OLT) OGT))) (EEQ (ABS 4 (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd (sUp 1 QE2) '(Lsyl Tb0eq (Lsyl Tsuceq anr)))) (list 'Lsyl 'bkL_lt10 (sUp 4 NB))))) (ELT (list 'exp (list 'orrd (sApp 'bkI_jSplit (sUp 4 nK) (sUp 1 ns) 'anr (list 'orrd (sUp 1 QE2)))))) (EGT (ABS 4 (list 'bkS_Tsyl3 'ordTrans (sUp 4 NP) (list 'Lsyl 'bkL_lt10 (sUp 4 NB)) (list 'mpbird (list 'Lsyl 'ordLtCongR (sUp 1 QE2)) (list 'sylc 'bkL_b0lt (list 'Lsyl 'pSuccNat (sUp 4 NB)) (list 'sylc 'bkL_ltS (sUp 4 NB) 'anr))))))) (let* ((HS (list 'Lmpd (list 'sylc 'bkS_Ttri (sUp 3 NB) ns) (list 'eord (list 'eord EEQ ELT) EGT))) (HZ (list 'exp (list 'orld (list 'orld (list 'mEqTrd (sUp 1 QE) '(mEqTrd (Lsyl Tb0eq anr) (La1i (Tadd0 pZeroNat))))))))) (let* ((HE (list '!! 'bkI_pred 'r9 ns HZ HS))) (refine (iExps 3 (list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc nQ NP) (list 'mpbid (list 'Lsyl 'ordLtCongR ES) (iH 3 3))) (list 'eord (list 'exp (list '!! 'bkI_par 's9 (sUp 1 nQ) HE HO)) (list 'exp (list 'orld (list 'orrd (list 'mEqTrd 'anr (list 'opsSym (sUp 1 E5))))))))))))))))))))
		(theorem F bkI_wJmp ((L D J M T class) (bound x a set) (q set))
			#"bk_layout L D -> bk_node L J M T = ir_jmp x a -> word_below (bk_size L J M T) q -> bkI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (n k) (sUp n (iH 3 k)))))
					(let*
						((XA (lambda (n) (iCaN (h n 1) '(La1i pTheNat))))
							(nT '(Lsyl indNatCv (Lsyl anll anr))) (ltT '(Lsyl anlr anr)))
						(let*
							((PJ (lambda (i sq) (iPh (iApp 'bkI_insJ (h 2 2) (iOr 3 2 (iApp 'bkI_jcI (sUp 1 nT) (sUp 1 ltT) (iOr 4 i iQE)))) sq)))
								(EN (list 'sylc 'pAddNat '(La1i bkI_enNat) (sUp 1 nT))))
							(let*
								((HJ (sElim '(t9) (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'eord (list 'eord (PJ 1 (list 'Lsyl 'bkI_sLdA (XA 2))) (PJ 2 (list 'Lsyl 'bkI_sStA (iCaN (h 2 1) EN)))) (PJ 3 (list 'Lsyl 'bkI_sLdA (iCaN (h 2 1) EN)))) (PJ 4 (list 'Lsyl 'bkI_sStA (iCaN (h 2 1) (sUp 1 nT)))))))) (WQ (iH 3 3)))
								(with-dummies (aux1 aux2 aux3 aux4) (iExps 3 (list 'Lmpd (iApp 'bkI_jCases '(La1i bkL_lenNat) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WQ)) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bk_sizeJmp (iH 3 2))) (list 'Lsyl 'anr WQ))) (list 'eord (list 'eord (iPh (iApp 'bkI_insJ (h 1 2) (iOr 3 1 iQE)) (list 'Lsyl 'bkI_sLdC (XA 1))) (iPh (iApp 'bkI_insJ (h 1 2) (iOr 3 3 iQE)) '(La1i bkI_sJmp))) HJ))))))))))
		# Every phase of every node has a 10-octet slot, by the node's kind and shape
		(theorem F bkI_insEx ((L D class) (j M T q set) (bound e set))
			#"bk_layout L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> word_below (bk_size L j M T) q -> E. e (bk_ins L D j M T q e /\ bytes_seq e bk_ten)"
			(mm1-proof
				(let* ((h (lambda (k) (iH 5 k))) (up (lambda (n p) (sUp n p))))
					(let* ((g (lambda (n k) (up n (h k)))) (NODE4 '(Lsyl anr anl)))
						(let*
							((K1 (sElim '(l9) (iApp 'bkI_wImm (g 3 1) (up 1 NODE4) '(Lsyl bkI_immC (orld (Lsyl anll anr))) '(Lsyl bkS_w1W (Lsyl anr anr)) (g 3 5))))
								(K2 (sElim '(l9) (iApp 'bkI_wImm (g 3 1) (up 1 NODE4) '(Lsyl bkI_immC (orrd (Lsyl anll anr))) '(Lsyl bkS_w64W (Lsyl anr anr)) (g 3 5))))
								(BIN (lambda (th) (iApp th (g 5 1) (up 3 NODE4) '(Lsyl anl (Lsyl anr anl)) 'anr (g 5 5))))
								(K4 (sElim '(v9 s9) (iApp 'bkI_wImm (g 3 1) (up 1 NODE4) '(Lsyl bkI_immA (Lsyl anll anr)) (sApp 'bkI_cvW (g 3 1) '(Lsyl anr anr)) (g 3 5))))
								(K5 (sElim '(h9 e9) (iApp 'bkI_wImm (g 3 1) (up 1 NODE4) '(Lsyl bkI_immT (Lsyl anll anr)) (sApp 'bkI_tixW (g 3 1) '(Lsyl anr anr)) (g 3 5))))
								(K6 (iElimN '((e9) (x9 y9)) (iApp 'bkI_wGet (g 4 1) (up 2 NODE4) '(Lsyl anl anr) '(Lsyl anr anl) (g 4 5)))))
							(let*
								((K3 (list 'bkL_cd (list 'exp (sElim '(x9 y9) (list 'Lmpd '(Lsyl anr anl) (list 'eord (list 'eord (list 'eord (list 'exp (BIN 'bkI_wEq)) (list 'exp (BIN 'bkI_wAdd))) (list 'exp (BIN 'bkI_wSub))) (list 'exp (BIN 'bkI_wLt)))))))))
								(let* ((OPK (list 'Lcom12 (sEexs '(f9 a9 k9) (list 'Lcom12 (list 'bkL_cd (list 'exp (list 'bkL_cd (list 'exp (list 'eord (list 'eord (list 'eord (list 'eord (list 'eord K1 K2) K3) K4) K5) K6))))))))) (EFK (iElimN '((f9 a9 k9) (e9) (x9 y9 z9)) (iApp 'bkI_wSet (g 3 1) '(Lsyl anr (Lsyl anl anl)) '(Lsyl anr anl) '(Lsyl anl anr) (g 3 5)))) (CB (list 'bkL_cd (list 'exp (sElim '(x9 b9 c9) (iApp 'bkI_wBr (g 2 1) (g 2 2) (g 2 3) '(Lsyl anr anl) '(Lsyl anl anr) (g 2 5)))))) (CC (list 'syl5 'anl (list 'eord (sElim '(x9) (iApp 'bkI_wExit (g 1 1) '(Lsyl anl anr) (g 1 5))) (sElim '(x9 a9) (iApp 'bkI_wJmp (g 1 1) '(Lsyl anl anr) (g 1 5))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (iExps 5 (list 'Lmpd (iApp 'bk_kind (list 'Lsyl 'anl (h 1)) (h 2) (h 3) (h 4)) (list 'eord (list 'eord (list 'syl5 'anl (list 'eord OPK EFK)) CB) CC)))))))))))
		# Frozen interface: the image
		# Every slot is a 10-octet sequence, fetchable at its address in every memory that keeps the image's code
		(theorem F pub bk_slotAt ((L D class) (m set) (K class))
			#"bk_ok L D -> bk_mem L D m -> pNat K -> paLT K (bk_total L) -> bk_slot m (bk_addr K) (x_at (bk_E L D) K) /\ bytes_seq (x_at (bk_E L D) K) bk_ten"
			(mm1-proof
				(let*
					((c (lambda (k) (list 'Lsyl (iH 4 k) 'anl)))
						(p (lambda (x) (list 'Lsyl x '(Lsyl anr anr)))) (u (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((wj (p 'anll)) (wM (p 'anlr)) (wT (p 'anrl)) (wq (p 'anrr)) (Keq '(Lsyl anl anr))
							(src (list 'Lsyl 'anl (c 1))))
						(let*
							((KE (list 'mEqTrd (list 'Lsyl 'x_atCong (u Keq)) (iApp 'bk_EAt (u src) (u wj) (u wM) (u wT) (u wq) '(Lsyl anl anr)))))
							(let* ((SEQK (list 'mpbird (list 'Lsyl 'wrW_seqCongM KE) '(Lsyl anr anr))))
								(let* ((S9 (iApp 'bkI_slotOct (u (u (c 1))) (u (u (c 2))) (list 'iand 'anrl (list 'mpbird '(Lsyl word_ltCongL anrr) (u (u (c 4))))) (list 'mpbird '(Lsyl wrW_seqCongM (Lsyl x_atCong anrr)) (u SEQK))))) (let* ((B2 (list 'iand (list 'mpbid (list 'bitrd '(Lsyl bkI_slotP (Lsyl bkL_addrCong anrr)) '(Lsyl bkI_slotE (Lsyl x_atCong anrr))) S9) (u SEQK)))) (let* ((B1 (list '!! 'opsUseNat 'k9 (u (c 3)) B2))) (refine (iExps 4 (list '!! 'bkS_idxCases 'j9 'm9 't9 'q9 (iH 4 3) (iH 4 4) (list 'Lmpd (iApp 'bkI_insEx (list 'Lsyl 'bk_okLayout (c 1)) wj wM wT wq) (sElim '(e9) B1))))))))))))))
		# The image is an ELF with one RWX segment; the loaded memory keeps its code; data cell `C` holds its initial value
		(theorem F pub bk_imageMem ((L D class) (m set)) #"bk_ok L D -> m = bk_image L D -> bk_mem L D m"
			(let* ((SQ '(mpbird (Lsyl wrW_seqCongM anr) (Lsyl bkI_seq anl))))
				(list 'exp
					(list 'iand
						(list 'iand (list 'Lsyl 'x_seqView SQ)
							(list 'mEqTrd (list 'Lsyl 'x_seqLength SQ) '(opsSym (Lsyl bkI_len anl))))
						'(!! iald i (exp (exp (Lsyl bkI_atM (Lsyl anr anll)))))))))
		(theorem F pub bk_imageCell ((L D C class))
			#"bk_ok L D -> pNat C -> paLT C (bk_ncells D) -> a64_rd (bk_image L D) (bk_ca L C) (x_at (bk_DV L D) C)"
			(mm1-proof
				(let*
					((ok '(Lsyl anll anl)) (WBC '(iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl anr anl)))))
					(let* ((XW (list 'sylc 'bkS_dvW (list 'Lsyl 'bk_okLayout ok) '(Lsyl indNatCv anrl))))
						(let*
							((R (lambda (k) (iApp 'bkI_cellByte ok WBC XW (list 'La1i (bkM-nat k)) (list 'La1i (bkM-lt k 8))))))
							(let*
								((F% (lambda (k) (list 'Lsyl 'anl (R k)))) (B (lambda (k) (list 'Lsyl 'anr (R k)))))
								(let* ((FETCH (list 'iand (list 'iand (list 'iand (list 'iand (F% 0) (F% 1)) (F% 2)) (F% 3)) (list 'iand (list 'iand (list 'iand (F% 4) (F% 5)) (F% 6)) (F% 7)))) (VAL (list 'opsSym (list 'mEqTrd (list 'x_digitEq (B 0) (list 'x_digitEq (B 1) (list 'x_digitEq (B 2) (list 'x_digitEq (B 3) (list 'x_digitEq (B 4) (list 'x_digitEq (B 5) (list 'x_digitEq (B 6) (B 7)))))))) (list 'Lsyl 'bkI_le64Rd (list 'Lsyl 'anl XW)))))) (refine (iExps 3 (list '!! 'opsUseNat 'c9 'anlr (list 'mpbid '(bkM_rdD (La1i mEqId) (Lsyl bkL_caCong anrr) (Lsyl x_atCong anrr)) (list 'iand FETCH VAL))))))))))))
		# The entry `mov rax, 0` falls into slot 0
		(theorem F pub bk_entryIns ((L D class) (m set) (r N S m2 class))
			#"bk_ok L D -> bk_mem L D m -> a64_ins m x_entry r N S m2 -> (N = bk_addr mz /\ m2 = m) /\ x_movEffect r S x_rax mz"
			(let*
				((EX
						(iApp 'bk_exMovI (iApp 'bkI_entrySlot (iH 3 1) (iH 3 2)) '(La1i pZeroNat)
							(list 'La1i (bkM-lt 0 16)) '(La1i entryZeroWord) '(La1i bkI_entryNat) (iH 3 3))))
				(iExps 3
					(list 'iand
						(list 'iand (list 'mEqTrd (list 'Lsyl 'anll EX) '(La1i (Teqcom bkI_addr0)))
							(list 'Lsyl 'anlr EX)) (list 'Lsyl 'anr EX)))))
		(theorem F pub bk_entryNoSys ((L D class) (m set) (r bit class) (bound n s b z d e set))
			#"bk_ok L D -> bk_mem L D m -> ~ x_exitStep m x_entry r bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m x_entry r n s b z d e"
			(iExps 2
				(iApp 'bk_noSys (iApp 'bkI_entrySlot (iH 2 1) (iH 2 2)) '(La1i bkI_entryNat)
					'(mpbird
						(noteqd
							(La1i
								(ax_mp (ax_mp (ax_mp bkMe_hiNat (ax_mp pZeroNat bkMe_rexNat)) bkMe_movIAt0) Teqeq1)))
						(La1i (ax_mp bkMe_hiNat (ax_mp pZeroNat bkM_rexNe)))))))))
