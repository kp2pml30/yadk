# The octets of a 64-bit word by index
(define-library (backend amd64 layout oct64)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout refMem) F) backend/amd64/layout/refMem:)
		(prefix (only (backend amd64 layout lim64) F) backend/amd64/layout/lim64:)
		(only (backend amd64 block dcell) sApp sElim sExps sH sUp)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/oct64"))
		(import-unit F backend/amd64/layout/refMem:F)
		(import-unit F backend/amd64/layout/lim64:F)
		(define nM '(La1i word_mod8Nat))
		(theorem F p4Q_succAt ((i j y set)) #"j = ms y /\ i = y -> zSucc i j"
			'(!! opsUse k (La1i successorExists)
				(mpbid (Lsyl succEqR (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl mSuccBridge anr) (mEqTrd (anwl (Lsyl Tsuceq anr)) (opsSym anll))))) anr)))
		# A digit in front multiplies the divisor by 256 and keeps the quotient
		(theorem F p4Q_divD
			((G wff) (B Y K Q X class) (nb #"G -> pNat B") (lb #"G -> paLT B word_mod8") (nk #"G -> pNat K")
				(nq #"G -> pNat Q") (e #"G -> X = x_digit B Y") (d #"G -> word_div Y K Q"))
			#"G -> word_div X (pMul K word_mod8) Q"
			(let*
				((nr '(Lsyl indNatCv (Lsyl anll anr))) (lr '(Lsyl anlr anr)) (er '(Lsyl anr anr))
					(b '(anwl nb)) (k '(anwl nk)) (q '(anwl nq)) (Mr `(sylc pMulNat ,nM ,nr)) (qk `(sylc pMulNat ,q ,k))
					(lt
						`(mpbid (Lsyl ordLtCongR (Dmulcom ,nM ,k)) ,(sApp 'bkM_dig nM b '(anwl lb) nr lr)))
					(eq
						`(mEqTrd (Lsyl Taddeq1 (mEqTrd (opsSym (Dmulass ,q ,k ,nM)) (Dmulcom ,qk ,nM)))
							(mEqTrd (opsSym (Daddass (sylc pMulNat ,nM ,qk) ,Mr ,b))
								(mEqTrd (Lsyl Taddeq1 (opsSym (Dmuladd ,nM ,qk ,nr)))
									(mEqTrd (Daddcom (sylc pMulNat ,nM (sylc pAddNat ,qk ,nr)) ,b)
										(mEqTrd (Taddeq2d (Tmuleq2d ,er)) (opsSym (anwl e)))))))))
				`(!! opsUse r d
					(!! opsUseNat s (sylc pAddNat ,Mr ,b)
						(Lsyl (!! iex s)
							(iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl ,lt)))
								(mEqTrd (Lsyl Taddeq2 anrr) (anwl ,eq))))))))
		(theorem F p4Q_divCongK ((X K L Q class)) #"K = L -> (word_div X K Q <-> word_div X L Q)"
			(with-dummies (aux1)
				'(exeqd @ aneqd (aneq2d ordLtCongR) (Lsyl Teqeq1 (Lsyl Taddeq1 Tmuleq2)))))
		(theorem F p4Q_octF ((x i b set)) #"word_octet x i b -> finiteNat x /\ finiteNat i /\ finiteNat b"
			(with-dummies (aux1 aux2) 'anl))
		# Every octet is the remainder of a quotient by a power, also the first
		(theorem F p4Q_octE ((bound k q i set) (y b set))
			#"word_octet y i b -> E. k E. q (finiteNat k /\ finiteNat q /\ word_power word_mod8 i k /\ word_div y k q /\ paRem q word_mod8 b)"
			(let*
				((ny '(Lsyl indNatCv (Lsyl anll (Lsyl p4Q_octF anl)))) (ek '(Lsyl anrr anl)) (nk '(Lsyl indNatCv (Lsyl anrl anl)))
					(nq '(Lsyl indNatCv anrl)))
				`(Lmpd anr
					(eord
						(exp
							(Lmpd (La1i powOneNat)
								(!! eximd k
									(exp
										(Lmpd (anwl ,ny)
											(!! eximd q
												(exp
													(iand
														(iand (iand (iand (Lsyl anrl anl) anrl) (mpbird (Lsyl word_powerZeroEq (Lsyl anrl anll)) ,ek))
															(!! opsUseNat r (La1i pZeroNat)
																(Lsyl (!! iex r)
																	(iand
																		(iand anrl
																			(mpbird (bitrd (Lsyl word_ltCongL anrr) (Lsyl ordLtCongR (anwl ,ek)))
																				(La1i (ordLtSuccSelf pZeroNat))))
																		(mEqTrd (Lsyl Taddeq2 anrr)
																			(mEqTrd (Dadd02 (sylc pMulNat (anwl ,nq) (anwl ,nk)))
																				(mEqTrd (Tmuleq2d (anwl ,ek)) (mEqTrd (Dmul12 (anwl ,nq)) (anwl anrr)))))))))
														(mpbird (Lsyl word_remCongT anrr) (Lsyl anrr anll))))))))))
						(exp anrr)))))
		(theorem F p4Q_oct0 ((B Y class) (bound i set) (x b set))
			#"zEmpty i -> pNat B /\ paLT B word_mod8 -> pNat Y -> x = x_digit B Y -> b = B -> word_octet x i b"
			(let ((nb '(Lsyl anl (Lsyl anllr anl))) (ny '(Lsyl anlr anl)) (z '(Lsyl an3l anl)))
				(with-dummies (aux1 aux2)
				`(exp @ exp @ exp @ exp @ iand
					(iand (iand (Lsyl fer_finOf (mpbird (Lsyl bNatCong anlr) (wrLe_digitNat ,nb ,ny))) (Lsyl finiteZero ,z))
						(Lsyl fer_finOf (mpbird (Lsyl bNatCong anr) ,nb)))
					(orld (iand ,z (iand (mpbird (Lsyl word_ltCongL anr) (Lsyl anr (Lsyl anllr anl)))
						(word_quoI ,ny
							(mEqTrd (Lsyl Taddeq2 anr)
								(mEqTrd (Daddcom (sylc pMulNat ,ny ,nM) ,nb)
									(mEqTrd (Lsyl Taddeq2 (Dmulcom ,ny ,nM)) (opsSym anlr))))))))))))
		(theorem F p4Q_octS ((B class) (bound i j set) (x y b set))
			#"zSucc i j -> word_octet y i b -> pNat B /\ paLT B word_mod8 -> x = x_digit B y -> word_octet x j b"
			(let*
				((oct (sH 4 2)) (of `(Lsyl p4Q_octF ,(sUp 2 (sH 4 2)))) (nb `(Lsyl anl ,(sH 4 3))) (u (lambda (p) (sUp 2 p)))
					(nk '(Lsyl indNatCv (Lsyl an4l anl))) (fq '(Lsyl an3lr anl)))
				(sExps 4
					`(Lmpd (Lsyl (!! p4Q_octE k q) ,oct)
						,(sElim '(k q)
							`(!! opsUseNat m (sylc pMulNat (Lsyl indNatCv (Lsyl an4l anr)) ,nM)
								(iand
									(iand
										(iand
											(Lsyl fer_finOf
												(mpbird (Lsyl bNatCong ,(u (sH 4 4))) (wrLe_digitNat ,(u nb) (Lsyl indNatCv (Lsyl anll ,of)))))
											(sylc finiteStep (Lsyl anlr ,of) ,(u (sH 4 1))))
										(Lsyl anr ,of))
									(orrd
										(iand (Lsyl succNonzero ,(u (sH 4 1)))
											(Lsyl (!! iex m)
												(Lsyl (!! iex q)
													(iand
														(iand (iand (iand anrl (Lsyl an3lr (Lsyl anr anl)))
																,(sApp '(!! word_powerSucc i j k m) '(Lsyl anllr (Lsyl anr anl)) (u (sH 4 1)) 'anrr))
															(mpbird (Lsyl p4Q_divCongK anrr)
																(p4Q_divD ,(u nb) (Lsyl anr ,(u (sH 4 3))) (Lsyl indNatCv (Lsyl an4l (Lsyl anr anl)))
																	(Lsyl indNatCv (Lsyl an3lr (Lsyl anr anl))) ,(u (sH 4 4)) (Lsyl anlr (Lsyl anr anl)))))
														(Lsyl anr (Lsyl anr anl))))))))))))))
		(theorem F p4Q_divUniq ((a x c set) (K class))
			#"pNat K -> pNat x -> pNat c -> word_div a K x -> word_div a K c -> x = c"
			(sExps 5
				`(!! opsUse r ,(sH 5 4)
					(!! opsUse j ,(sUp 1 (sH 5 5))
						(cv_quo ,(sUp 2 (sH 5 2)) ,(sUp 2 (sH 5 3)) (Lsyl indNatCv (Lsyl anll anlr)) (Lsyl indNatCv (Lsyl anll anr))
							,(sUp 2 (sH 5 1)) (Lsyl anlr anlr) (Lsyl anlr anr)
							(mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr))))))))
		(theorem F p4Q_octU ((bound i set) (x b c set)) #"word_octet x i b -> word_octet x i c -> b = c"
			(let*
				((A '(Lsyl anr anl)) (B 'anr) (G 'anll) (nk `(Lsyl indNatCv (Lsyl an4l ,A)))
					(kk (list 'Lsyl '(bi2i mSetEq)
							(sApp 'word_powerUnique `(Lsyl anlr (Lsyl p4Q_octF (Lsyl anl ,G))) `(Lsyl anllr ,A) `(Lsyl anllr ,B))))
					(qq (sApp 'p4Q_divUniq nk `(Lsyl indNatCv (Lsyl an3lr ,A)) `(Lsyl indNatCv (Lsyl an3lr ,B)) `(Lsyl anlr ,A)
							`(mpbird (Lsyl p4Q_divCongK ,kk) (Lsyl anlr ,B)))))
				`(exp @ Lmpd (Lsyl (!! p4Q_octE k q) anl)
					,(sElim '(k q)
						`(Lmpd (Lsyl (!! p4Q_octE k2 q2) (Lsyl anr anl))
							,(sElim '(k2 q2)
								(sApp 'word_remUnique nM `(Lsyl indNatCv (Lsyl anr (Lsyl p4Q_octF (Lsyl anl ,G)))) `(Lsyl indNatCv (Lsyl anr (Lsyl p4Q_octF (Lsyl anr ,G))))
									`(Lsyl anr ,A) `(mpbird (Lsyl word_remCongT ,qq) (Lsyl anr ,B)))))))))
		(theorem F p4Q_octL ((bound i set) (x b set)) #"word_octet x i b -> pNat b /\ paLT b word_mod8"
			'(iand (Lsyl indNatCv (Lsyl anr p4Q_octF)) (Lsyl (!! eex k (!! eex q (Lsyl anl anr))) (!! p4Q_octE k q))))
		# The same for a word, an index and an octet given by classes
		(def F p4Q_o ((X I B class) (dummy b i x set)) wff
			#"E. x E. i E. b (x = X /\ i = I /\ b = B /\ word_octet x i b)")
		(theorem F p4Q_oC ((X I B X2 I2 B2 class))
			#"X = X2 /\ I = I2 /\ B = B2 -> (p4Q_o X I B <-> p4Q_o X2 I2 B2)"
			'(!! exeqd x @ !! exeqd i @ !! exeqd b @ aneq1d
				(aneqd (aneqd (Lsyl Teqeq2 anll) (Lsyl Teqeq2 anlr)) (Lsyl Teqeq2 anr))))
		(theorem F p4Q_oI ((bound x i b set) (X I B class))
			#"x = X -> i = I -> b = B -> word_octet x i b -> p4Q_o X I B"
			'(exp @ exp @ exp @ Lsyl (!! iex x) @ Lsyl (!! iex i) (!! iex b)))
		(theorem F p4Q_oP ((x i b set)) #"word_octet x i b -> p4Q_o x i b"
			'(!! put x2 @ exp @ !! put i2 @ exp @ !! put b2 @ exp @ iand
				(iand (iand (Lsyl (bi2i mSetEq) (Lsyl anrl anr)) (Lsyl (bi2i mSetEq) anrl)) (Lsyl (bi2i mSetEq) anl))
				(mpbird (word_octetCong (Lsyl anrl anr) anrl anl) (Lsyl anrr anr))))
		(theorem F p4Q_oE ((x i b set)) #"p4Q_o x i b -> word_octet x i b"
			'(!! eex x2 @ !! eex i2 @ !! eex b2 @ mpbid
				(word_octetCong (Lsyl (bi1i mSetEq) an3l) (Lsyl (bi1i mSetEq) anllr) (Lsyl (bi1i mSetEq) anlr)) anr))
		(theorem F p4Q_oB ((X I B class)) #"p4Q_o X I B -> pNat B /\ paLT B word_mod8"
			'(!! eex x @ !! eex i @ !! eex b @ mpbid (aneqd (Lsyl bNatCong anlr) (Lsyl word_ltCongL anlr)) (Lsyl p4Q_octL anr)))
		(theorem F p4Q_oU ((X I B C class)) #"p4Q_o X I B -> p4Q_o X I C -> B = C"
			(let ((s (lambda (p) `(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl ,p anlr) (opsSym (Lsyl ,p anr)))))))
				`(exp @ Lmpd anl
					,(sElim '(x i b)
						`(Lmpd (Lsyl anr anl)
							,(sElim '(x2 i2 b2)
								`(mEqTrd (opsSym (Lsyl anlr anlr))
									(mEqTrd
										(sylc p4Q_octU (Lsyl anr anlr)
											(mpbird (word_octetCong ,(s 'an3l) ,(s 'anllr) (La1i eqid)) (Lsyl anr anr)))
										(Lsyl anlr anr)))))))))
		(theorem F p4Q_o0 ((B Y class)) #"pNat B /\ paLT B word_mod8 -> pNat Y -> p4Q_o (x_digit B Y) mz B"
			`(exp @ !! opsUseNat x (wrLe_digitNat (Lsyl anl anl) anr) @ !! opsUseNat i (La1i pZeroNat) @ !! opsUseNat b (Lsyl anl an3l)
				,(sApp '(!! p4Q_oI x i b) '(Lsyl anrr anll) '(Lsyl anrr anl) 'anrr
					(sApp 'p4Q_oct0 '(Lsyl (bi2i ir_emptyCz) (mEqTrd (Lsyl anrr anl) (La1i (Teqcom fe_czMz)))) '(Lsyl anl an3l) '(Lsyl anr an3l) '(Lsyl anrr anll) 'anrr))))
		(theorem F p4Q_oS ((B Y I C class))
			#"p4Q_o Y I C -> pNat B /\ paLT B word_mod8 -> p4Q_o (x_digit B Y) (ms I) C"
			(let*
				((y '(Lsyl an3l anl)) (i '(Lsyl anllr anl)) (o '(Lsyl anr anl)))
				`(!! eex y @ !! eex i @ !! eex b @ exp @ !! opsUseNat x (wrLe_digitNat (Lsyl anl anr) (mpbid (Lsyl bNatCong ,y) (Lsyl indNatCv (Lsyl anll (Lsyl p4Q_octF ,o)))))
					@ !! opsUseNat j (Lsyl pSuccNat (mpbid (Lsyl bNatCong (Lsyl ,i anl)) (Lsyl indNatCv (Lsyl anlr (Lsyl p4Q_octF (Lsyl ,o anl))))))
					,(sApp '(!! p4Q_oI x j b) '(Lsyl anrr anl) 'anrr `(Lsyl anlr (Lsyl anl anll))
						(sApp 'p4Q_octS `(Lsyl p4Q_succAt (iand (mEqTrd anrr (Lsyl Tsuceq (opsSym (Lsyl ,i anll)))) (La1i mEqId))) `(Lsyl ,o anll) '(Lsyl anr anll)
							`(mEqTrd (Lsyl anrr anl) (Lsyl Taddeq2 (Lsyl Tmuleq2 (opsSym (Lsyl ,y anll))))))))))
		(theorem F p4Q_o7 ((Y class)) #"pNat Y /\ paLT Y word_mod8 -> p4Q_o Y mz Y"
			`(!! opsUseNat x anl @ !! opsUseNat i (La1i pZeroNat) @ !! opsUseNat b (Lsyl anl anll)
				,(sApp '(!! p4Q_oI x i b) '(Lsyl anrr anll) '(Lsyl anrr anl) 'anrr
					`(mpbid
						(word_octetCong (La1i eqid) (La1i eqid) (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anrr anll) (opsSym anrr))))
						,(sApp 'word_octetZero '(Lsyl (bi2i ir_emptyCz) (mEqTrd (Lsyl anrr anl) (La1i (Teqcom fe_czMz))))
							'(mpbird (Lsyl fer_belowEq (Lsyl anrr anll)) an3l))))))
		# An index below 8 is one of 0 .. 7
		(theorem F p4Q_case
			((G Q wff) (I class) (n #"G -> pNat I") (lt #"G -> paLT I u8") (h0 #"G -> I = mz -> Q") (h1 #"G -> I = u1 -> Q")
				(h2 #"G -> I = u2 -> Q") (h3 #"G -> I = Tb1 u1 -> Q") (h4 #"G -> I = u4 -> Q")
				(h5 #"G -> I = Tb1 u2 -> Q") (h6 #"G -> I = Tb0 (Tb1 u1) -> Q") (h7 #"G -> I = Tb1 (Tb1 u1) -> Q"))
			#"G -> Q"
			(let step ((k 8) (d 0) (p 'lt))
				(if (= k 0) `(sylc absurd (Lsyl ordZeroLeast ,(sUp d 'n)) ,p)
					`(Lmpd
						(Lmpd (mpbid (Lsyl ordLtCongR (La1i (Teqcom ,(bkM-suc (- k 1))))) ,p)
							(sylc xi_ltSuccOr ,(sUp d 'n) (La1i ,(bkM-nat (- k 1)))))
						(eord ,(sUp d (list-ref '(h0 h1 h2 h3 h4 h5 h6 h7) (- k 1))) (exp ,(step (- k 1) (+ d 1) 'anr)))))))
		# Octet `k` of the little-endian word of the octets with the proofs `bs`, from digit `s`
		(define (le-nat bs s)
			(if (= s 7) `(Lsyl anl ,(list-ref bs 7)) `(wrLe_digitNat (Lsyl anl ,(list-ref bs s)) ,(le-nat bs (+ s 1)))))
		(define (le-oct bs k s)
			(if (= k s)
				(if (= s 7) `(Lsyl p4Q_o7 ,(list-ref bs 7)) `(sylc p4Q_o0 ,(list-ref bs s) ,(le-nat bs (+ s 1))))
				`(mpbid (Lsyl p4Q_oC (iand (iand (La1i mEqId) (La1i ,(bkM-suc (- (- k s) 1)))) (La1i mEqId)))
					(sylc p4Q_oS ,(le-oct bs k (+ s 1)) ,(list-ref bs s)))))
		(theorem F p4Q_le
			((G wff) (A0 A1 A2 A3 A4 A5 A6 A7 I V class) (b0 #"G -> pNat A0 /\ paLT A0 word_mod8")
				(b1 #"G -> pNat A1 /\ paLT A1 word_mod8") (b2 #"G -> pNat A2 /\ paLT A2 word_mod8")
				(b3 #"G -> pNat A3 /\ paLT A3 word_mod8") (b4 #"G -> pNat A4 /\ paLT A4 word_mod8")
				(b5 #"G -> pNat A5 /\ paLT A5 word_mod8") (b6 #"G -> pNat A6 /\ paLT A6 word_mod8")
				(b7 #"G -> pNat A7 /\ paLT A7 word_mod8") (n #"G -> pNat I") (lt #"G -> paLT I u8")
				(e0 #"G -> I = mz -> V = A0") (e1 #"G -> I = u1 -> V = A1") (e2 #"G -> I = u2 -> V = A2")
				(e3 #"G -> I = Tb1 u1 -> V = A3") (e4 #"G -> I = u4 -> V = A4") (e5 #"G -> I = Tb1 u2 -> V = A5")
				(e6 #"G -> I = Tb0 (Tb1 u1) -> V = A6") (e7 #"G -> I = Tb1 (Tb1 u1) -> V = A7"))
			#"G -> p4Q_o (x_le64 A0 A1 A2 A3 A4 A5 A6 A7) I V"
			(append '(p4Q_case n lt)
				(map
					(lambda (k)
						`(exp (mpbird (Lsyl p4Q_oC (iand (iand (La1i mEqId) anr) (imp ,(list-ref '(e0 e1 e2 e3 e4 e5 e6 e7) k))))
							(anwl ,(le-oct '(b0 b1 b2 b3 b4 b5 b6 b7) k 0)))))
					'(0 1 2 3 4 5 6 7))))
		# The octets of a quadword in an image are the image octets
		(theorem F p4Q_rdO ((M A Q X I class))
			#"a64_rd M A X -> A = x_addr Q -> pNat Q -> pNat I -> paLT I u8 -> p4Q_o X I (x_at M (pAdd Q I))"
			(let*
				((ks '(0 1 2 3 4 5 6 7)) (rd (sH 5 1)) (nQ (sUp 1 (sH 5 3)))
					(b
						(lambda (k)
							`(Lsyl x_fetchBound (Lsyl ,(list-ref '(an3l anllr anlr anr) (modulo k 4)) (Lsyl ,(if (< k 4) 'anl 'anr) (Lsyl anl ,rd))))))
					(e
						(lambda (k)
							`(exp
								(mEqTrd (Lsyl x_atCong (Taddeq2d anr))
									(opsSym
										(mEqTrd
											(Lsyl wrW_byteCong
												(mEqTrd (Lsyl Taddeq1 ,(sUp 1 (sH 5 2))) (Daddass (La1i tu400000) ,nQ (La1i ,(bkM-nat k)))))
											(Lsyl x_atMapped (sylc pAddNat ,nQ (La1i ,(bkM-nat k)))))))))))
				(sExps 5
					`(mpbird (Lsyl p4Q_oC (iand (iand (Lsyl anr ,rd) (La1i mEqId)) (La1i mEqId)))
						,(append '(p4Q_le) (map b ks) (list (sH 5 4) (sH 5 5)) (map e ks))))))
		# Two words with the same 8 octets are equal
		(theorem F p4Q_all ((X Y class) (bound i b set) (j set))
			#"A. i (word_below u8 i -> E. b (p4Q_o X i b /\ p4Q_o Y i b)) -> word_below u8 j -> E. b (p4Q_o X j b /\ p4Q_o Y j b)"
			(let ((c '(Lsyl p4Q_oC (iand (iand (La1i mEqId) (bi2i mSetEq)) (La1i mEqId)))))
				`(!! get i (bi1d (imeqd (aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq))) (exeqd (aneqd ,c ,c)))))))
		(theorem F p4Q_meet ((X Y I B C class) (bound b set))
			#"E. b (p4Q_o X I b /\ p4Q_o Y I b) -> p4Q_o X I B -> p4Q_o Y I C -> B = C"
			'(!! eex b @ exp @ exp @ mEqTrd (sylc p4Q_oU anlr (Lsyl anl anll)) (sylc p4Q_oU (Lsyl anr anll) anr)))
		(theorem F p4Q_same ((X Y I B C class) (bound i b set))
			#"p4Q_o X I B -> p4Q_o Y I C -> pNat I -> paLT I u8 -> A. i (word_below u8 i -> E. b (p4Q_o X i b /\ p4Q_o Y i b)) -> B = C"
			(let ((oc (lambda (p) `(mpbird (Lsyl p4Q_oC (iand (iand (La1i mEqId) anrr) (La1i mEqId))) ,(sUp 1 p)))))
				(sExps 5
					`(!! opsUseNat j ,(sH 5 3)
						,(sApp '(!! p4Q_meet b)
							`(Lmpd (mpbird (Lsyl fer_belowEq anrr) (iand ,(sUp 1 (sH 5 3)) ,(sUp 1 (sH 5 4))))
								(Lsyl (!! p4Q_all i b) ,(sUp 1 (sH 5 5))))
							(oc (sH 5 1)) (oc (sH 5 2)))))))
		(theorem F p4Q_ext ((X Y class) (bound i b set))
			#"ws_w64 X -> ws_w64 Y -> A. i (word_below u8 i -> E. b (p4Q_o X i b /\ p4Q_o Y i b)) -> X = Y"
			(let*
				((ks '(0 1 2 3 4 5 6 7)) (sd (lambda (k d) (if (= 0 (modulo (quotient k d) 2)) 'anl 'anr)))
					(by (lambda (w) (map (lambda (k) `(Lsyl ,(sd k 1) (Lsyl ,(sd k 2) (Lsyl ,(sd k 4) (Lsyl (imp wr_le64Bytes) ,w))))) ks)))
					(val (lambda (w) `(Lsyl wr_le64Value (Lsyl anl ,w))))
					(oc
						(lambda (w k)
							`(mpbid (Lsyl p4Q_oC (iand (iand ,(val w) (La1i mEqId)) (La1i mEqId))) ,(le-oct (by w) k 0))))
					(eq
						(lambda (k)
							(sApp '(!! p4Q_same i b) (oc (sH 3 1) k) (oc (sH 3 2) k) `(La1i ,(bkM-nat k)) `(La1i ,(bkM-lt k 8)) 'anr))))
				(sExps 3
					`(mEqTrd (opsSym ,(val (sH 3 1)))
						(mEqTrd ,(let go ((k 0)) (if (= k 7) (eq 7) `(Taddeqd ,(eq k) (Tmuleq2d ,(go (+ k 1)))))) ,(val (sH 3 2)))))))
		# The pair that a store of `x` at `e` writes for the index `i`
		(def F p4Q_em ((e x i t set) (dummy b q set)) wff #"E. q E. b (q = pAdd e i /\ word_octet x i b /\ zOp q b t)")
		(def F p4Q_cov ((N class) (e x set) (dummy i t u set)) wff
			#"E. u A. i A. t (paLT i N /\ p4Q_em e x i t -> t es. u)")
		(theorem F p4Q_emC ((e x i j t set)) #"i =s j -> (p4Q_em e x i t <-> p4Q_em e x j t)"
			'(!! exeqd q @ !! exeqd b @ aneq1d
				(aneqd (Lsyl Teqeq2 (Lsyl Taddeq2 (bi2i mSetEq))) (word_octetCong (La1i eqid) Lid (La1i eqid)))))
		(theorem F p4Q_emE ((bound t set) (e x i s set)) #"p4Q_em e x i s -> E. t p4Q_em e x i t"
			'(!! put t @ exp @ mpbird (Lsyl (!! exeqd q @ !! exeqd b @ aneq2d opCongP) anl) anr))
		(theorem F p4Q_emN((e x i t set)) #"p4Q_em e x i t -> pNat i"
			'(!! eex q @ !! eex b @ Lsyl indNatCv (Lsyl anlr (Lsyl p4Q_octF anlr))))
		(theorem F p4Q_emU ((bound i set) (e x t s set)) #"p4Q_em e x i t -> p4Q_em e x i s -> t =s s"
			`(exp @ Lmpd anl
				,(sElim '(q b)
					`(Lmpd (Lsyl anr anl)
						,(sElim '(q2 b2)
							`(sylc opUnique (Lsyl anr anlr)
								(mpbird
									(bitrd (Lsyl opCongA (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anll anlr) (opsSym (Lsyl anll anr)))))
										(Lsyl opCongB (Lsyl (bi1i mSetEq) (sylc p4Q_octU (Lsyl anlr anlr) (Lsyl anlr anr)))))
									(Lsyl anr anr))))))))
		(theorem F p4Q_cov0 ((e x set)) #"p4Q_cov mz e x"
			'(ax_mp emptySet @ !! eximi u @ La1i @ !! ax_gen i @ !! ax_gen t @ sylc absurd
				(Lsyl ordZeroLeast (Lsyl p4Q_emN anr)) anl))
		(theorem F p4Q_covC ((M N class) (e x set)) #"M = N -> (p4Q_cov M e x <-> p4Q_cov N e x)"
			'(!! exeqd u @ !! aleqd i @ !! aleqd t @ imeq1d @ aneq1d ordLtCongR))
		(theorem F p4Q_covAt ((N class) (bound i t set) (e x u j s set))
			#"A. i A. t (paLT i N /\ p4Q_em e x i t -> t es. u) -> paLT j N /\ p4Q_em e x j s -> s es. u"
			'(Lsyl (!! get t @ bi1d @ imeqd (aneq2d @ !! exeqd q @ !! exeqd b @ aneq2d opCongP) elemEq)
				(!! get i @ bi1d @ !! aleqd t @ imeq1d @ aneqd (Lsyl word_ltCongL (bi2i mSetEq)) p4Q_emC)))
		(theorem F p4Q_covS ((N class) (e x set)) #"pNat N -> p4Q_cov N e x -> p4Q_cov (ms N) e x"
			(let*
				((em '(Lsyl anr anr))
					# the index is the new one, `N`, or an old one; `d` steps lead back to `N`
					(split
						(lambda (d hit old)
							`(!! iald j
								(!! iald s
									(exp
										(Lmpd ,(sApp 'xi_ltSuccOr `(Lsyl p4Q_emN ,em) (sUp d '(Lsyl anl anl)) '(Lsyl anl anr))
											(eord (exp ,hit) (exp ,old))))))))
					(at (lambda (d) `(mpbid (Lsyl p4Q_emC (Lsyl (bi1i mSetEq) (mEqTrd anr (opsSym ,(sUp d 'anrr))))) (anwl ,em))))
					(prev (lambda (d) `(Lmpd (iand anr (anwl ,em)) (Lsyl (!! p4Q_covAt i t) ,(sUp d 'anr))))))
				`(exp @ !! opsUseNat n anl @ Lmpd (Lsyl anr anl)
					,(sElim '(u)
						`(! casesda _ #"E. t p4Q_em e x n t" _
							(Lmpd (Lsyl (!! eex t (!! p4Q_emE p)) anr)
								,(sElim '(p)
									`(Lmpd (La1i (! hullExists u p v))
										(!! eximd v
											(exp
												,(split 5
													`(sylc memberFlip (sylc p4Q_emU ,(at 6) ,(sUp 3 'anr)) ,(sUp 2 'anrr))
													`(sylc inclAt ,(sUp 2 'anrl) ,(prev 5))))))))
							(Lsyl (!! iex u)
								,(split 3 `(sylc absurd ,(sUp 2 'anr) (Lsyl (!! p4Q_emE t) ,(at 4))) (prev 3))))))))
		(theorem F p4Q_cov8 ((e x set)) #"p4Q_cov u8 e x"
			(let go ((k 8))
				(if (= k 0) 'p4Q_cov0
					`(mpbi (p4Q_covC ,(bkM-suc (- k 1))) (ax_mp ,(go (- k 1)) (ax_mp ,(bkM-nat (- k 1)) p4Q_covS))))))))
