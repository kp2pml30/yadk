# Transpiled once from R3.2.1/lower/step.mm1 at 970aedb02225; this is the source
(define-library (example hello lower step)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello lower defs) F) example/hello/lower/defs:)
		(only (logic zf logic) foldl))
	(export F lwS-ap lwS-pj lwS-exp lwS-step lwS-base lwS-tags lwS-lt lwS-natT lwS-ne lwS-or4 lwS-or4%m lwS-and4 lwS-and4%m lwS-up)
	(begin
		(define F (unit "example/hello/lower/step"))
		(import-unit F example/hello/lower/defs:F)
		(define lwS-ap
			(mm1-fix-variadic
				(lambda (lwS-ap %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (lwS-pj i n) (if (= n 1) 'Lid (if (= i n) 'anr (list 'Lsyl (lwS-pj i (- n 1)) 'anl))))
		(define (lwS-exp n e) (if (= n 1) e (list 'exp (lwS-exp (- n 1) e))))
		# Tag literals: syscall 5 < rax 184 < rdx 186 < rsi 190 < rdi 191
		(theorem F lwS_nat1 () #"pNat (Tb1 mz)"
			'(gd1 pZeroNat))
		(theorem F lwS_nat2 () #"pNat (Tb0 (Tb1 mz))"
			'(gd0 lwS_nat1))
		(theorem F lwS_nat3 () #"pNat (Tb1 (Tb1 mz))"
			'(gd1 lwS_nat1))
		(theorem F lwS_nat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'(gd1 lwS_nat2))
		(theorem F lwS_nat11 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd1 lwS_nat5))
		(theorem F lwS_nat22 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd0 lwS_nat11))
		(theorem F lwS_nat44 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd0 lwS_nat22))
		(theorem F lwS_nat89 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 lwS_nat44))
		(theorem F lwS_nat178 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 lwS_nat89))
		(theorem F lwS_ltSys () #"paLT x_syscall x_movRax"
			'(gLt lwS_nat178
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 lwS_nat2) (Tb0eq (Tsucb0 lwS_nat1))))
					(Teqtr (Taddb00 lwS_nat3 lwS_nat89)
						(Tb0eq
							(Teqtr (Taddb11 lwS_nat1 lwS_nat44)
								(Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat lwS_nat22) (Tb1eq (Tadd01 lwS_nat22)))) (Teqtr (Tsucb1 lwS_nat22) (Tb0eq (Tsucb0 lwS_nat11)))))))))))
		(theorem F lwS_natY () #"pNat (Tb1 (Tb1 (Tb1 u2)))"
			'(gd1 @ gd1 @ gd1 tu2))
		(define (lwS-step n s next)
			(list 'ordTrans n (list 'mpbi (list 'ordLtCongR s) (list 'ordLtSuccSelf n)) next))
		(define (lwS-base n s) (list 'mpbi (list 'ordLtCongR s) (list 'ordLtSuccSelf n)))
		(theorem F lwS_ltRaxRdx () #"paLT x_movRax x_movRdx"
			(lwS-step '(gd0 (gd0 (gd0 lwS_natY))) '(Tsucb0 (gd0 (gd0 lwS_natY)))
				(lwS-base '(gd1 (gd0 (gd0 lwS_natY)))
					'(Teqtr (Tsucb1 (gd0 (gd0 lwS_natY))) (Tb0eq (Tsucb0 (gd0 lwS_natY)))))))
		(theorem F lwS_ltRdxRsi () #"paLT x_movRdx x_movRsi"
			(lwS-step '(gd0 (gd1 (gd0 lwS_natY))) '(Tsucb0 (gd1 (gd0 lwS_natY)))
				(lwS-step '(gd1 (gd1 (gd0 lwS_natY)))
					'(Teqtr (Tsucb1 (gd1 (gd0 lwS_natY)))
						(Tb0eq (Teqtr (Tsucb1 (gd0 lwS_natY)) (Tb0eq (Tsucb0 lwS_natY)))))
					(lwS-step '(gd0 (gd0 (gd1 lwS_natY))) '(Tsucb0 (gd0 (gd1 lwS_natY)))
						(lwS-base '(gd1 (gd0 (gd1 lwS_natY)))
							'(Teqtr (Tsucb1 (gd0 (gd1 lwS_natY))) (Tb0eq (Tsucb0 (gd1 lwS_natY)))))))))
		(theorem F lwS_ltRsiRdi () #"paLT x_movRsi x_movRdi"
			(lwS-base '(gd0 (gd1 (gd1 lwS_natY))) '(Tsucb0 (gd1 (gd1 lwS_natY)))))
		(theorem F lwS_natRax () #"pNat x_movRax"
			'(anli wrCode_byteRax))
		(theorem F lwS_natRdx () #"pNat x_movRdx"
			'(anli wrCode_byteRdx))
		(theorem F lwS_natRsi () #"pNat x_movRsi"
			'(anli wrCode_byteRsi))
		(theorem F lwS_ltRaxRsi () #"paLT x_movRax x_movRsi"
			'(ordTrans lwS_natRax lwS_ltRaxRdx lwS_ltRdxRsi))
		(theorem F lwS_ltRaxRdi () #"paLT x_movRax x_movRdi"
			'(ordTrans lwS_natRax lwS_ltRaxRsi lwS_ltRsiRdi))
		(theorem F lwS_ltRdxRdi () #"paLT x_movRdx x_movRdi"
			'(ordTrans lwS_natRdx lwS_ltRdxRsi lwS_ltRsiRdi))
		(theorem F lwS_ltSysRdx () #"paLT x_syscall x_movRdx"
			'(ordTrans lwS_nat5 lwS_ltSys lwS_ltRaxRdx))
		(theorem F lwS_ltSysRsi () #"paLT x_syscall x_movRsi"
			'(ordTrans lwS_nat5 lwS_ltSys lwS_ltRaxRsi))
		(theorem F lwS_ltSysRdi () #"paLT x_syscall x_movRdi"
			'(ordTrans lwS_nat5 lwS_ltSys lwS_ltRaxRdi))
		(theorem F lwS_ne2Mov () #"~ u2 = x_lenMov"
			'(lit_lessNe tu2 wrW_m2))
		(define lwS-tags '(x_movRax x_movRdi x_movRsi x_movRdx))
		(define (lwS-lt k m)
			(let ((%m0 (list k m)))
				(cond
					((and (pair? %m0) (equal? (car %m0) 0) (pair? (cdr %m0)) (equal? (car (cdr %m0)) 1)
							(null? (cdr (cdr %m0)))) 'lwS_ltRaxRdi)
					((and (pair? %m0) (equal? (car %m0) 0) (pair? (cdr %m0)) (equal? (car (cdr %m0)) 2)
							(null? (cdr (cdr %m0)))) 'lwS_ltRaxRsi)
					((and (pair? %m0) (equal? (car %m0) 0) (pair? (cdr %m0)) (equal? (car (cdr %m0)) 3)
							(null? (cdr (cdr %m0)))) 'lwS_ltRaxRdx)
					((and (pair? %m0) (equal? (car %m0) 2) (pair? (cdr %m0)) (equal? (car (cdr %m0)) 1)
							(null? (cdr (cdr %m0)))) 'lwS_ltRsiRdi)
					((and (pair? %m0) (equal? (car %m0) 3) (pair? (cdr %m0)) (equal? (car (cdr %m0)) 1)
							(null? (cdr (cdr %m0)))) 'lwS_ltRdxRdi)
					((and (pair? %m0) (equal? (car %m0) 3) (pair? (cdr %m0)) (equal? (car (cdr %m0)) 2)
							(null? (cdr (cdr %m0)))) 'lwS_ltRdxRsi) (else (error "match: no arm matches" %m0)))))
		(define (lwS-natT k)
			(let ((%m1 k))
				(cond ((equal? %m1 0) 'lwS_natRax) ((equal? %m1 2) 'lwS_natRsi) ((equal? %m1 3) 'lwS_natRdx)
					(else (error "match: no arm matches" %m1)))))
		(define (lwS-ne k m)
			(if
				(let ((%m2 (list k m)))
					(cond
						((and (pair? %m2) (equal? (car %m2) 0) (pair? (cdr %m2)) (equal? (car (cdr %m2)) 1)
								(null? (cdr (cdr %m2)))) #true)
						((and (pair? %m2) (equal? (car %m2) 0) (pair? (cdr %m2)) (equal? (car (cdr %m2)) 2)
								(null? (cdr (cdr %m2)))) #true)
						((and (pair? %m2) (equal? (car %m2) 0) (pair? (cdr %m2)) (equal? (car (cdr %m2)) 3)
								(null? (cdr (cdr %m2)))) #true)
						((and (pair? %m2) (equal? (car %m2) 2) (pair? (cdr %m2)) (equal? (car (cdr %m2)) 1)
								(null? (cdr (cdr %m2)))) #true)
						((and (pair? %m2) (equal? (car %m2) 3) (pair? (cdr %m2)) (equal? (car (cdr %m2)) 1)
								(null? (cdr (cdr %m2)))) #true)
						((and (pair? %m2) (equal? (car %m2) 3) (pair? (cdr %m2)) (equal? (car (cdr %m2)) 2)
								(null? (cdr (cdr %m2)))) #true) (#true #false)
						(else (error "match: no arm matches" %m2))))
				(list 'lit_lessNe (lwS-natT k) (lwS-lt k m))
				(list 'mt 'Teqcom (list 'lit_lessNe (lwS-natT m) (lwS-lt m k)))))
		(define (lwS-or4 f) (list 'eori (list 'eori (f 0) (f 1)) (list 'eori (f 2) (f 3))))
		(define (lwS-or4%m f)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call f 0)
						(lambda (%v4)
							(tac-bind (mm1-call f 1) (lambda (%v5) (tac-return (list 'eori %v4 %v5))))))
					(lambda (%v8)
						(tac-bind
							(tac-bind (mm1-call f 2)
								(lambda (%v6) (tac-bind (mm1-call f 3) (lambda (%v7) (tac-return (list 'eori %v6 %v7))))))
							(lambda (%v9) (tac-return (list 'eori %v8 %v9))))))))
		(define (lwS-and4 f) (list 'iand (list 'iand (f 0) (f 1)) (list 'iand (f 2) (f 3))))
		(define (lwS-and4%m f)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call f 0)
						(lambda (%v10)
							(tac-bind (mm1-call f 1) (lambda (%v11) (tac-return (list 'iand %v10 %v11))))))
					(lambda (%v14)
						(tac-bind
							(tac-bind (mm1-call f 2)
								(lambda (%v12) (tac-bind (mm1-call f 3) (lambda (%v13) (tac-return (list 'iand %v12 %v13))))))
							(lambda (%v15) (tac-return (list 'iand %v14 %v15))))))))
		# The register a `mov` tag loads
		(theorem F lwS_destOf ((I J class))
			#"x_moveDest I J -> ((I = x_movRax -> J = x_rax) /\ (I = x_movRdi -> J = x_rdi)) /\ ((I = x_movRsi -> J = x_rsi) /\ (I = x_movRdx -> J = x_rdx))"
			(lwS-or4
				(lambda (k)
					(lwS-and4
						(lambda (m)
							(if (= k m) '(a1d anr)
								`(exp (Lsyl (absurd ,(lwS-ne k m)) (sylc Teqtr3 (Lsyl anl anl) anr)))))))))
		(theorem F lwS_destU2 ((I J K class))
			#"((I = x_movRax -> J = x_rax) /\ (I = x_movRdi -> J = x_rdi)) /\ ((I = x_movRsi -> J = x_rsi) /\ (I = x_movRdx -> J = x_rdx)) -> x_moveDest I K -> J = K"
			(let*
				((pk
						(lambda (k)
							(let ((%m15 k))
								(cond ((equal? %m15 0) '(Lsyl anl anl)) ((equal? %m15 1) '(Lsyl anr anl)) ((equal? %m15 2) '(Lsyl anl anr)) ((equal? %m15 3) '(Lsyl anr anr)) (else (error "match: no arm matches" %m15))))))
					(c
						(lambda (k)
							`(exp (sylc Teqtr4 (Lmpd (Lsyl anl anr) (Lsyl ,(pk k) anl)) (Lsyl anr anr))))))
				`(eord (eord ,(c 0) ,(c 1)) (eord ,(c 2) ,(c 3)))))
		(theorem F lwS_destUniq ((I J K class)) #"x_moveDest I J -> x_moveDest I K -> J = K"
			'(Lsyl lwS_destU2 lwS_destOf))
		# No `mov` tag is `syscall`
		(theorem F lwS_destSys ((I J class)) #"x_moveDest I J -> ~ I = x_syscall"
			(let*
				((c
						(lambda (k lt)
							`(mtbid (Lsyl Teqeq1 (Lsyl Teqcom anl))
								(La1i (mt Teqcom (lit_lessNe lwS_nat5 ,lt)))))))
				`(eori (eori ,(c 0 'lwS_ltSys) ,(c 1 'lwS_ltSysRdi))
					(eori ,(c 2 'lwS_ltSysRsi) ,(c 3 'lwS_ltSysRdx)))))
		(theorem F lwS_destCong ((I K J L class)) #"I = K -> J = L -> (x_moveDest I J <-> x_moveDest K L)"
			(let* ((e '(aneqd (Lsyl Teqeq1 anl) (Lsyl Teqeq1 anr))))
				`(exp (oreqd (oreqd ,e ,e) (oreqd ,e ,e)))))
		# Congruences of the decoder in the rip
		(theorem F lwS_codeAtP ((M P Q K class)) #"P = Q -> x_codeAt M P K = x_codeAt M Q K"
			'(Lsyl wrW_byteCong Taddeq1))
		(theorem F lwS_fetchAtP ((M P Q K class)) #"P = Q -> (x_fetchAt M P K <-> x_fetchAt M Q K)"
			'(Lsyl wrW_fetchCong Taddeq1))
		(theorem F lwS_immP ((M P Q class)) #"P = Q -> x_imm M P = x_imm M Q"
			'(x_digitEq lwS_codeAtP @ x_digitEq lwS_codeAtP @ x_digitEq lwS_codeAtP @ x_digitEq lwS_codeAtP @
				x_digitEq lwS_codeAtP @ x_digitEq lwS_codeAtP @ x_digitEq lwS_codeAtP lwS_codeAtP))
		(theorem F lwS_fetchTwoP ((M P Q class)) #"P = Q -> (x_fetchTwo M P <-> x_fetchTwo M Q)"
			'(aneqd wrW_fetchCong lwS_fetchAtP))
		(theorem F lwS_movPreP ((M P Q I class)) #"P = Q -> (x_movPrefix M P I <-> x_movPrefix M Q I)"
			(let* ((f 'lwS_fetchAtP) (four `(aneqd (aneqd (aneqd ,f ,f) ,f) ,f)))
				`(aneqd (aneq1d (aneqd lwS_fetchTwoP (aneqd ,four ,four)))
					(aneqd (Lsyl Teqeq1 wrW_byteCong) (Lsyl Teqeq2 lwS_codeAtP)))))
		(theorem F lwS_sysPreP ((M P Q class)) #"P = Q -> (x_sysPrefix M P <-> x_sysPrefix M Q)"
			'(aneqd lwS_fetchTwoP (aneqd (Lsyl Teqeq1 wrW_byteCong) (Lsyl Teqeq2 lwS_codeAtP))))
		(theorem F lwS_decodeP ((M P Q I V L N class))
			#"P = Q -> (x_decode M P I V L N <-> x_decode M Q I V L N)"
			'(oreqd
				(aneqd lwS_movPreP
					(aneqd (aneqd (Lsyl Teqeq2 lwS_codeAtP) (Lsyl Teqeq2 lwS_immP))
						(aneq2d @ Lsyl Teqeq2 Taddeq1)))
				(aneqd lwS_sysPreP (aneq2d @ aneq2d @ Lsyl Teqeq2 Taddeq1))))
		(theorem F lwS_movPreI ((M P I J class)) #"I = J -> (x_movPrefix M P I <-> x_movPrefix M P J)"
			'(aneqd (aneq2d @ oreqd (oreqd Teqeq1 Teqeq1) (oreqd Teqeq1 Teqeq1)) (aneq2d Teqeq1)))
		(theorem F lwS_preNat ((M P I class)) #"x_movPrefix M P I -> pNat I"
			'(mpbird (Lsyl bNatCong @ Lsyl anr anr) (Lsyl anr @ Lsyl anl @ Lsyl anr @ Lsyl anl @ Lsyl anl anl)))
		# The decode of instruction `K` at any rip `P` equal to its address
		(theorem F lwS_dec ((T V F N D K P class))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> P = wr_rip T K -> x_decode (wr_image T V F N D) P (x_at T K) (wr_imm T V F N K) (wr_insLen T K) (wr_rip T (ms K))"
			(lwS-exp 4
				`(mpbird (Lsyl lwS_decodeP anr) ,(lwS-ap 'wr_decode (lwS-pj 1 4) (lwS-pj 2 4) (lwS-pj 3 4)))))
		# Some `mov` prefix is fetched at `P`
		(def F local lwS_movSome ((M P class) (dummy i set)) wff #"E. i x_movPrefix M P i")
		(theorem F lwS_movSomeI ((M P I class)) #"x_movPrefix M P I -> lwS_movSome M P"
			'(!! opsUseNat i lwS_preNat @ Lsyl (!! iex i) @ mpbird (Lsyl lwS_movPreI @ Lsyl anr anr) anl))
		(theorem F lwS_decFault ((M P I V L N class)) #"x_decode M P I V L N -> ~ x_faultStep M P"
			(with-dummies (aux1) '(Lsyl notnot1 @ eori (Lsyl orr @ Lsyl lwS_movSomeI anl) (Lsyl orl anl))))
		# A `syscall` instruction fetches the `syscall` prefix
		(theorem F lwS_sysPre ((T V F N D K P class))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> P = wr_rip T K -> wr_sys T K -> x_sysPrefix (wr_image T V F N D) P"
			(lwS-exp 5
				`(Lmpd ,(lwS-ap 'lwS_dec (lwS-pj 1 5) (lwS-pj 2 5) (lwS-pj 3 5) (lwS-pj 4 5))
					(eord
						(exp
							(Lsyl (absurd lwS_ne2Mov)
								(sylc Teqtr3 (Lsyl wr_insLenSys (Lsyl ,(lwS-pj 5 5) anl)) (Lsyl anl (Lsyl anr (Lsyl anr anr))))))
						(La1i anl)))))
		# Requested data
		(theorem F lwS_extDir ((A B N class) (i b set))
			#"bytes_seq A N -> bytes_seq B N -> (word_below N i -> x_at A i = x_at B i) -> bytes_at A i b -> bytes_at B i b"
			(mm1-proof
				(let*
					((wi `(sylc xSqBound ,(lwS-pj 1 4) ,(lwS-pj 4 4)))
						(xB
							`(mEqTrd (opsSym (Lmpd ,wi ,(lwS-pj 3 4)))
								(sylc x_atRead ,(lwS-pj 1 4) ,(lwS-pj 4 4)))))
					(refine
						(lwS-exp 4
							`(!! opsUse c (Lmpd ,wi (Lsyl (!! xSqTotal c) ,(lwS-pj 2 4)))
								(mpbid (Lsyl edgeR (Lsyl (bi1i mSetEq) (mEqTrd (opsSym (sylc x_atRead (Lsyl ,(lwS-pj 2 4) anl) anr)) (Lsyl ,xB anl)))) anr)))))))
		(theorem F lwS_extAll ((A B N class) (bound i b set))
			#"bytes_seq A N -> bytes_seq B N -> A. i (word_below N i -> x_at A i = x_at B i) -> A. i A. b (bytes_at A i b <-> bytes_at B i b)"
			`(exp @ !! alimd i @ exp @ !! iald b @ ibid
				,(lwS-ap 'lwS_extDir '(Lsyl anl anl) '(Lsyl anr anl) 'anr)
				,(lwS-ap 'lwS_extDir '(Lsyl anr anl) '(Lsyl anl anl) '(Lsyl (imim2i Teqcom) anr))))
		(theorem F lwS_ext ((A B N class) (bound i set))
			#"bytes_seq A N -> bytes_seq B N -> A. i (word_below N i -> x_at A i = x_at B i) -> A = B"
			(lwS-exp 3
				(lwS-ap '(!! bytes_ext i b) (lwS-pj 1 3) (lwS-pj 2 3)
					(lwS-ap '(!! lwS_extAll i b) (lwS-pj 1 3) (lwS-pj 2 3) (lwS-pj 3 3)))))
		# Octet `i` of a request at `S = A + base` is octet `A + i` of the data
		(theorem F lwS_dataAt ((T V F N D A C S class) (i set))
			#"wr_ok T V F N D -> pNat A -> pNat C -> (pAdd A C = x_len D \/ paLT (pAdd A C) (x_len D)) -> S = pAdd A (wr_rip T N) -> word_below C i -> x_rx (wr_image T V F N D) (pAdd S i) /\ x_byte (wr_image T V F N D) (pAdd S i) = x_at (bytes_slice D A C) i"
			(mm1-proof
				(let*
					((nA (lwS-pj 2 6)) (ni `(word_belowNat ,(lwS-pj 6 6)))
						(nR `(Lsyl wr_ripNat (Lsyl anl (Lsyl anl (Lsyl anl ,(lwS-pj 1 6))))))
						(nAi `(sylc pAddNat ,nA ,ni)) (seqD `(Lsyl anl (Lsyl anr ,(lwS-pj 1 6))))
						(addrE
							`(mEqTrd (Lsyl Taddeq1 ,(lwS-pj 5 6))
								(mEqTrd (Daddass ,nA ,nR ,ni) (Daddlass ,nA ,nR ,ni))))
						(wd
							(lwS-ap 'wr_data (lwS-pj 1 6) nAi
								`(spanLtLE ,nAi (bytes_shiftLt ,nA ,ni (Lsyl anr ,(lwS-pj 6 6))) ,(lwS-pj 4 6)))))
					(with-dummies (aux1 aux2 aux3 aux4)
						(lwS-exp 6
							`(iand (mpbird (Lsyl wrW_rxCong ,addrE) (Lsyl anl ,wd))
								(mEqTrd (Lsyl wrW_byteCong ,addrE) (mEqTrd (Lsyl anr ,wd) (opsSym (spanRead ,seqD ,(lwS-ap 'bytes_sliceSeq seqD nA (lwS-pj 3 6) (lwS-pj 4 6)) ,(lwS-pj 6 6)))))))))))
		# Successor banks are sets
		(theorem F lwS_clCong ((a b set) (A class)) #"a =s b -> (a ec. A <-> b ec. A)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F lwS_atPair ((r i c y set)) #"zOp i c y -> bytes_at r i c -> y es. r"
			'(Lcom12 @ !! eex p @ exp @ sylc memberFlip
				(Lsyl (bi1i mSetEq) @ sylc Teqtr4 (Lsyl (bi1i quote_pairOp) anr)
					(Lsyl (bi1i quote_pairOp) @ Lsyl anl anl)) (Lsyl (bi1i mMember) @ Lsyl anr anl)))
		(theorem F lwS_putSub ((r j v k y set)) #"zOp j v k -> y ec. x_put r j v -> y es. r \/ y =s k"
			`(Lcom12 @ Lsyl
				(!! eex i @ !! eex c @ exp @ Lmpd (Lsyl anr anl) @ eord
					(exp @ Lsyl orr @ Lsyl (bi1i mSetEq) @ mEqTrd
						(Lsyl (bi1i quote_pairOp) @ Lsyl anl @ Lsyl anl anl) @ mEqTrd
						(sylc quote_pairEq (Lsyl anl anr) (Lsyl anr anr))
						(opsSym @ Lsyl (bi1i quote_pairOp) @ Lsyl anr anl))
					(exp @ Lsyl orl ,(lwS-ap 'lwS_atPair '(Lsyl anl (Lsyl anl anl)) '(Lsyl anr anr))))
				(bi1i (!! relationBit i c))))
		(theorem F lwS_putSet ((r j v set)) #"quote_isSet (x_put r j v)"
			`(ax_mp tru @ !! opsUse k (La1i (! orderedPairExists j v k)) @ !! opsUse b
				(La1i (! insertExists r k b)) @ !! opsUse x (La1i (! separate b x z #"z ec. x_put r j v"))
				@ Lsyl (!! iex x) @ !! iald y @ bitrd (La1i mMember) @ bitrd
				(Lsyl (!! get z @ bi1d @ bieqd elemEq (aneqd elemEq lwS_clCong)) anr) @ ibid (La1i anr) @
				exp @ iand
				(mpbird (Lsyl insertAt @ Lsyl anr @ Lsyl anl anl)
					,(lwS-ap 'lwS_putSub '(Lsyl anr (Lsyl anl (Lsyl anl anl))) 'anr)) anr))
		(theorem F lwS_putCong ((R J V K W class)) #"J = K -> V = W -> x_put R J V = x_put R K W"
			'(exp @ !! wrCode_relCong aux1 aux2 @ oreqd (aneqd (Lsyl Teqeq2 anl) (Lsyl Teqeq2 anr))
				(aneq1d @ noteqd @ Lsyl Teqeq2 anl)))
		(theorem F lwS_putIs ((r set) (J V class))
			#"quote_isSet J -> quote_isSet V -> quote_isSet (x_put r J V)"
			'(exp @ !! opsUse j anl @ !! opsUse v (Lsyl anr anl) @ sylc (!! x_setTransfer s)
				(sylc lwS_putCong (opsSym @ Lsyl anr anl) (opsSym anr)) (La1i lwS_putSet)))
		# `mov` steps
		(theorem F lwS_atM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! mAbsCond aux1 @ !! exeqd j @ !! exeqd b @ aneq1d @ aneq2d wrW_atCongM))
		(theorem F lwS_effCong ((R S J V R2 S2 J2 V2 class))
			#"R = R2 -> S = S2 -> J = J2 -> V = V2 -> x_movEffect R S J V -> x_movEffect R2 S2 J2 V2"
			(with-dummies (aux1)
				(lwS-exp 5
					`(iand
						(mEqTrd
							(mEqTrd (Lsyl lwS_atM (opsSym ,(lwS-pj 2 5)))
								(Lsyl x_atCong (opsSym ,(lwS-pj 3 5))))
							(mEqTrd (Lsyl anl ,(lwS-pj 5 5)) ,(lwS-pj 4 5)))
						(Lmpd (Lsyl anr ,(lwS-pj 5 5))
							(!! alimd j
								(exp (exp (mEqTrd (Lsyl lwS_atM (opsSym (Lsyl ,(lwS-pj 2 5) (Lsyl anl anl)))) (mEqTrd (Lmpd (mtbid (Lsyl Teqeq2 (opsSym (Lsyl ,(lwS-pj 3 5) (Lsyl anl anl)))) anr) (Lsyl anr anl)) (Lsyl lwS_atM (Lsyl ,(lwS-pj 1 5) (Lsyl anl anl)))))))))))))
		(define (lwS-up e k) (if (= k 0) e (list 'Lsyl (lwS-up e (- k 1)) 'anl)))
		(theorem F lwS_putCongR ((R R2 J V class)) #"R = R2 -> x_put R J V = x_put R2 J V"
			'(!! wrCode_relCong aux1 aux2 @ oreq2d @ aneq2d wrW_atCongM))
		(theorem F lwS_putIsC ((R J V class))
			#"quote_isSet R -> quote_isSet J -> quote_isSet V -> quote_isSet (x_put R J V)"
			`(exp @ exp @ !! opsUse a ,(lwS-pj 1 3) @ sylc (!! x_setTransfer s)
				(Lsyl lwS_putCongR @ opsSym anr)
				,(lwS-ap 'lwS_putIs `(Lsyl ,(lwS-pj 2 3) anl) `(Lsyl ,(lwS-pj 3 3) anl))))
		# Write steps. Register literals: rax 0 < rcx 1 < r11 11 < flags 16
		(theorem F lwS_ltAxCx () #"paLT x_rax x_rcx"
			'(mpbi (ordLtCongR @ Teqcom Tb10) (ordLtSuccSelf pZeroNat)))
		(theorem F lwS_ltCx11 () #"paLT x_rcx x_r11"
			`(ordTrans tu1 wrW_m1 ,(lwS-base '(gd0 (gd1 tu2)) '(Tsucb0 (gd1 tu2)))))
		(theorem F lwS_lt11Fl () #"paLT x_r11 x_flags"
			(lwS-step '(gd1 (gd1 tu2)) '(Teqtr (Tsucb1 (gd1 tu2)) (Tb0eq wrW_s5))
				(lwS-step '(gd0 (gd0 (gd1 tu1))) '(Tsucb0 (gd0 (gd1 tu1)))
					(lwS-step '(gd1 (gd0 (gd1 tu1)))
						'(Teqtr (Tsucb1 (gd0 (gd1 tu1))) (Tb0eq (Tsucb0 (gd1 tu1))))
						(lwS-step '(gd0 (gd1 (gd1 tu1))) '(Tsucb0 (gd1 (gd1 tu1)))
							(lwS-base '(gd1 (gd1 (gd1 tu1))) '(Teqtr (Tsucb1 (gd1 (gd1 tu1))) (Tb0eq wrW_s7))))))))
		(theorem F lwS_ltAx11 () #"paLT x_rax x_r11"
			'(ordTrans pZeroNat lwS_ltAxCx lwS_ltCx11))
		(theorem F lwS_ltCxFl () #"paLT x_rcx x_flags"
			'(ordTrans tu1 lwS_ltCx11 lwS_lt11Fl))
		(theorem F lwS_ltAxFl () #"paLT x_rax x_flags"
			'(ordTrans pZeroNat lwS_ltAxCx lwS_ltCxFl))
		(theorem F lwS_neCxAx () #"~ x_rcx = x_rax"
			'(mt Teqcom @ lit_lessNe pZeroNat lwS_ltAxCx))
		(theorem F lwS_ne11Ax () #"~ x_r11 = x_rax"
			'(mt Teqcom @ lit_lessNe pZeroNat lwS_ltAx11))
		(theorem F lwS_ne11Cx () #"~ x_r11 = x_rcx"
			'(mt Teqcom @ lit_lessNe tu1 lwS_ltCx11))
		(theorem F lwS_neFlAx () #"~ x_flags = x_rax"
			'(mt Teqcom @ lit_lessNe pZeroNat lwS_ltAxFl))
		(theorem F lwS_neFlCx () #"~ x_flags = x_rcx"
			'(mt Teqcom @ lit_lessNe tu1 lwS_ltCxFl))
		(theorem F lwS_neFl11 () #"~ x_flags = x_r11"
			'(mt Teqcom @ lit_lessNe bankR11Nat lwS_lt11Fl))
		(theorem F lwS_frameC ((R J V A class)) #"pNat A -> ~ A = J -> x_at (x_put R J V) A = x_at R A"
			'(exp @ !! opsUseNat a anl @ mEqTrd (Lsyl x_atCong @ opsSym @ Lsyl anr anr) @ mEqTrd
				(Lsyl x_putFrame @ mtbid (Lsyl Teqeq1 @ opsSym @ Lsyl anr anr) (Lsyl anr anl))
				(Lsyl x_atCong @ Lsyl anr anr)))
		# The bank after a `syscall` returning `Z`: `rax` holds `Z`, and the clobbered `rcx`, `r11`, flags hold it too
		(def F local lwS_callBank ((R Z class)) class
			#"x_put (x_put (x_put (x_put R x_flags Z) x_r11 Z) x_rcx Z) x_rax Z")
		(theorem F lwS_callBankIs ((r z set)) #"quote_isSet (lwS_callBank r z)"
			(let* ((n (lambda (pf) `(quote_natIsSet ,pf))))
				`(lwS_putIsC
					(lwS_putIsC
						(lwS_putIsC (lwS_putIsC quote_setIsSet ,(n 'bankFlagsNat) quote_setIsSet)
							,(n 'bankR11Nat) quote_setIsSet) ,(n 'bankRcxNat) quote_setIsSet) ,(n 'pZeroNat)
					quote_setIsSet)))
		(theorem F lwS_callBankEff ((R Z class)) #"x_word Z -> x_callEffect R (lwS_callBank R Z) Z"
			(mm1-proof
				(let*
					((nz '(Lsyl anl Lid)) (val (lambda (j) `(Lsyl (bankValue ,j) ,nz)))
						(fr (lambda (a j ne) `(La1i (lwS_frameC ,a ,ne))))
						(w (lambda (e) `(mpbird (Lsyl hWordCong ,e) Lid))))
					(refine
						`(iand
							(iand
								(iand ,(val 'pZeroNat) ,(w `(mEqTrd ,(fr 'bankRcxNat 0 'lwS_neCxAx) ,(val 'bankRcxNat))))
								(iand ,(w `(mEqTrd ,(fr 'bankR11Nat 0 'lwS_ne11Ax) (mEqTrd ,(fr 'bankR11Nat 0 'lwS_ne11Cx) ,(val 'bankR11Nat)))) ,(w `(mEqTrd ,(fr 'bankFlagsNat 0 'lwS_neFlAx) (mEqTrd ,(fr 'bankFlagsNat 0 'lwS_neFlCx) (mEqTrd ,(fr 'bankFlagsNat 0 'lwS_neFl11) ,(val 'bankFlagsNat)))))))
							(!! iald j
								(exp (mEqTrd (Lsyl x_putFrame (Lsyl anl (Lsyl anl anr))) (mEqTrd (Lsyl x_putFrame (Lsyl anr (Lsyl anl anr))) (mEqTrd (Lsyl x_putFrame (Lsyl anl (Lsyl anr anr))) (Lsyl x_putFrame (Lsyl anr (Lsyl anr anr)))))))))))))
		(theorem F lwS_callS ((R S S2 Z class)) #"S = S2 -> x_callEffect R S Z -> x_callEffect R S2 Z"
			(mm1-proof
				(let*
					((a '(Lsyl lwS_atM (opsSym anl)))
						(w (lambda (e) `(mpbid (Lsyl hWordCong (Lsyl lwS_atM anl)) ,e))))
					(with-dummies (aux1 aux2 aux3 aux4)
						`(exp
							(iand
								(iand (iand (mEqTrd ,a (Lsyl anl (Lsyl anl (Lsyl anl anr)))) ,(w '(Lsyl anr (Lsyl anl (Lsyl anl anr))))) (iand ,(w '(Lsyl anl (Lsyl anr (Lsyl anl anr)))) ,(w '(Lsyl anr (Lsyl anr (Lsyl anl anr))))))
								(Lmpd (Lsyl anr anr) (!! alimd j (imim2d (Lsyl Teqtr ,a))))))))))
		# Some write step with event `e` and successor bank `s`
		(def F local lwS_emits ((M P R N B class) (z d set) (dummy e s set)) wff
			#"E. e E. s x_emitStep M P R N s B z d e")
		(theorem F lwS_emitsI ((M P N B class) (r z d set))
			#"x_trap M P N -> x_request M r B -> sys_response B (x_reg r x_rdx) z d -> lwS_emits M P r N B z d"
			(mm1-proof
				(let* ((h (lambda (i) (lwS-up (lwS-pj i 3) 2))))
					(refine
						(lwS-exp 3
							`(!! opsUse s (La1i lwS_callBankIs)
								(!! opsUse e (Lsyl (!! x_responseEvent e) ,(lwS-up (lwS-pj 3 3) 1)) (Lsyl (!! iex e) (Lsyl (!! iex s) (iand (iand (iand (iand ,(h 1) ,(h 2)) ,(h 3)) ,(lwS-ap 'lwS_callS '(opsSym (Lsyl anr anl)) `(Lsyl lwS_callBankEff (Lsyl x_respWord ,(h 3))))) anr))))))))))
		(theorem F lwS_spanB ((M A C B B2 class)) #"B = B2 -> x_span M A C B -> x_span M A C B2"
			(mm1-proof
				(let* ((seq '(mpbid (Lsyl wrW_seqCongM anl) (Lsyl anl (Lsyl anl anr)))))
					(with-dummies (aux1 aux2 aux3)
						`(exp
							(iand
								(iand (Lsyl x_seqView ,seq) (mEqTrd (Lsyl x_seqLength ,seq) (Lsyl anr (Lsyl anl anr))))
								(Lmpd (Lsyl anr anr) (!! alimd i (imim2d (anim2d (Lsyl Teqtr (Lsyl lwS_atM (opsSym anl)))))))))))))
		(theorem F lwS_reqB ((M R B B2 class)) #"B = B2 -> x_request M R B -> x_request M R B2"
			(lwS-exp 2 `(iand (Lsyl anl anr) ,(lwS-ap 'lwS_spanB 'anl '(Lsyl anr anr)))))
		# Edges of `lw_step`
		# Some `mov` steps `(p, r)` to `(p2, r2)`
		(def F local lwS_mv ((M class) (p r p2 r2 set) (dummy i j l v set)) wff
			#"E. i E. j E. v E. l x_movStep M p r i j v l p2 r2")
		# Some write steps `(p, r)` to `(p2, r2)` whose event heads the trace `t` leaving `t2`
		(def F local lwS_em ((M class) (p r p2 r2 t2 t set) (dummy b d e z set)) wff
			#"E. b E. z E. d E. e (x_emitStep M p r p2 r2 b z d e /\ zOp e t2 t)")
		(theorem F lwS_stepAt ((M class) (u w set) (bound p r t p2 r2 t2 set))
			#"iterEdge u w (lw_step M) <-> E. p E. r E. t E. p2 E. r2 E. t2 ((u = quote_pair p (quote_pair r t) /\ w = quote_pair p2 (quote_pair r2 t2)) /\ ((t2 = t /\ lwS_mv M p r p2 r2) \/ lwS_em M p r p2 r2 t2 t))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				'(relationAt @ exp @ !! exeqd p @ !! exeqd r @ !! exeqd t @ !! exeqd p2 @ !! exeqd r2 @ !!
					exeqd t2 @ aneq1d @ aneqd (Lsyl Teqeq1 @ Lsyl (bi2i mSetEq) anl)
					(Lsyl Teqeq1 @ Lsyl (bi2i mSetEq) anr))))
		(theorem F lwS_cfgInj ((p r t q s u set))
			#"quote_pair p (quote_pair r t) = quote_pair q (quote_pair s u) -> (p = q /\ r = s) /\ t = u"
			'(Lsyl
				(iand (iand anl (Lsyl (bi2i mSetEq) @ Lsyl anl @ Lsyl quote_pairInj anr))
					(Lsyl (bi2i mSetEq) @ Lsyl anr @ Lsyl quote_pairInj anr)) @ quote_pairInjC quote_setIsSet
				(quote_pairIsSet quote_setIsSet quote_setIsSet) quote_setIsSet
				(quote_pairIsSet quote_setIsSet quote_setIsSet)))
		(theorem F lwS_stateP ((M P Q R class)) #"P = Q -> x_state M P R -> x_state M Q R"
			(with-dummies (aux1) '(anim1d @ anim2d @ bi1d hWordCong)))
		(theorem F lwS_stateR ((M P R S class)) #"R = S -> x_state M P R -> x_state M P S"
			'(anim2d @ !! alimd j @ imim2d @ bi1d @ Lsyl hWordCong lwS_atM))
		(theorem F lwS_immWord ((T V F N D K class))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> x_word (wr_imm T V F N K)"
			(mm1-proof
				(let*
					((insOk (lwS-ap 'wr_listAt `(Lsyl anl (Lsyl anl ,(lwS-pj 1 3))) (lwS-pj 2 3) (lwS-pj 3 3))))
					(with-dummies (aux1)
						(lwS-exp 3
							`(iand ,(lwS-ap 'wr_immNat `(Lsyl anl (Lsyl anl (Lsyl anl ,(lwS-pj 1 3)))) insOk)
								(Lsyl anr (Lsyl anl (Lsyl anr ,insOk)))))))))
		(theorem F lwS_trapNot ((M P I V L N J Q class))
			#"x_decode M P I V L N -> x_moveDest I J -> ~ x_trap M P Q"
			'(exp @ mtd (Lsyl lwS_destSys anr)
				(exp @ Lsyl anl @ Lsyl anl @ Lsyl x_decodeUnique @ iand (Lsyl anl anl) anr)))
		(theorem F lwS_emTrap ((M class) (p r p2 r2 t2 t set)) #"lwS_em M p r p2 r2 t2 t -> x_trap M p p2"
			'(!! eex b @ !! eex z @ !! eex d @ !! eex e @ Lsyl anl @ Lsyl anl @ Lsyl anl @ Lsyl anl anl))
		(theorem F lwS_movNotSys ((M P I V L N class) (r p2 r2 i j v l set))
			#"x_decode M P I V L N -> I = x_syscall -> ~ x_movStep M P r i j v l p2 r2"
			'(exp @ inotda @ sylc absurd (Lsyl lwS_destSys @ Lsyl anr @ Lsyl anl anr)
				(mEqTrd
					(Lsyl anl @ Lsyl anl @ Lsyl x_decodeUnique @ iand (Lsyl anl @ Lsyl anl anr) (Lsyl anl anl))
					(Lsyl anr anl))))
		(theorem F lwS_mvNot ((M I V L N class) (p r p2 r2 set))
			#"x_decode M p I V L N -> I = x_syscall -> ~ lwS_mv M p r p2 r2"
			`(exp @ !! nexd i @ !! nexd j @ !! nexd v @ !! nexd l ,(lwS-ap 'lwS_movNotSys 'anl 'anr)))
		(theorem F lwS_movState ((M P R S J V N class))
			#"x_state M P R -> x_word N -> x_word V -> x_movEffect R S J V -> x_state M N S"
			(mm1-proof
				(let* ((e (lambda (k) (lwS-up (lwS-pj 4 4) k))))
					(with-dummies (aux1 aux2)
						(lwS-exp 4
							`(iand (iand (Lsyl anl (Lsyl anl ,(lwS-pj 1 4))) ,(lwS-pj 2 4))
								(Lmpd (Lsyl anr ,(lwS-pj 1 4)) (!! alimd j (imim2d (exp (casesd (exp (mpbird (Lsyl hWordCong (mEqTrd (Lsyl x_atCong anr) (Lsyl anl ,(e 2)))) ,(lwS-up (lwS-pj 3 4) 2))) (exp (mpbird (Lsyl hWordCong (Lmpd anr (Lsyl (!! eal j) (Lsyl anr ,(e 2))))) (Lsyl anr anl))))))))))))))
		# Conclusion of `lw_movAt`
		(def F local lwS_movOut ((M class) (w t r set) (J V Q class) (dummy p2 r2 set)) wff
			#"E. p2 E. r2 ((w = quote_pair p2 (quote_pair r2 t) /\ p2 = Q) /\ (x_movEffect r r2 J V /\ x_state M p2 r2))")
		(theorem F lwS_movAtC ((T V F N D K J class) (u w p r t set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> x_moveDest (x_at T K) J -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> u = quote_pair p (quote_pair r t) -> iterEdge u w (lw_step (wr_image T V F N D)) -> lwS_movOut (wr_image T V F N D) w t r J (wr_imm T V F N K) (wr_rip T (ms K))"
			(mm1-proof
				(let*
					((h (lambda (i k) (lwS-up (lwS-pj i 8) k))) (eqW '(Lsyl anr (Lsyl anl anr)))
						(cfg `(Lsyl lwS_cfgInj (mEqTrd (opsSym ,(h 7 1)) (Lsyl anl (Lsyl anl anr)))))
						(pA `(Lsyl anl (Lsyl anl ,cfg))) (rA `(Lsyl anr (Lsyl anl ,cfg)))
						(tA `(Lsyl anr ,cfg))
						(dec (lwS-ap 'lwS_dec (h 1 1) (h 2 1) (h 3 1) `(mEqTrd (opsSym ,pA) ,(h 5 1))))
						(dm '(Lsyl anl (Lsyl anl anr))) (F% `(Lsyl x_decodeUnique (iand ,dm ,(lwS-up dec 2))))
						(iE `(Lsyl anl (Lsyl anl ,F%))) (vE `(Lsyl anr (Lsyl anl ,F%)))
						(bE `(Lsyl anr (Lsyl anr ,F%)))
						(jE
							(lwS-ap 'lwS_destUniq (h 4 3)
								`(mpbid ,(lwS-ap 'lwS_destCong iE '(La1i mEqId)) (Lsyl anr (Lsyl anl anr)))))
						(st (lwS-ap 'lwS_stateR (lwS-up rA 2) (lwS-ap 'lwS_stateP (lwS-up pA 2) (h 6 3))))
						(wN (lwS-ap 'x_decodeNextWord `(Lsyl wr_imageElf ,(h 1 3)) dm))
						(wV `(mpbird (Lsyl hWordCong ,vE) ,(lwS-ap 'lwS_immWord (h 1 3) (h 2 3) (h 3 3))))
						(body
							`(Lsyl (!! iex b1)
								(Lsyl (!! iex b2) (iand (iand (mEqTrd ,(lwS-up eqW 2) (sylc quote_pairEq (La1i mEqId) (sylc quote_pairEq (La1i mEqId) (mEqTrd (Lsyl anl (Lsyl anr anl)) (opsSym ,(lwS-up tA 2)))))) ,bE) (iand ,(lwS-ap 'lwS_effCong `(opsSym ,(lwS-up rA 2)) '(La1i mEqId) `(opsSym ,jE) vE '(Lsyl anr anr)) ,(lwS-ap 'lwS_movState st wN wV '(Lsyl anr anr))))))))
					(refine
						(lwS-exp 8
							`(!! quote_use6 a1 a2 a3 b1 b2 b3
								(Lsyl (bi1i (!! lwS_stepAt a1 a2 a3 b1 b2 b3)) ,(lwS-pj 8 8))
								(Lmpd (Lsyl anr anr) (eord (exp (Lmpd (Lsyl anr anr) (Lcom12 (!! eex i (!! eex j (!! eex v (!! eex l (Lcom12 (exp ,body))))))))) (exp (sylc absurd ,(lwS-ap 'lwS_trapNot (lwS-up dec 1) (h 4 2)) (Lsyl lwS_emTrap anr)))))))))))
		# Write steps keep the configuration invariants
		(theorem F lwS_respN ((B N K R D class)) #"N = K -> (sys_response B N R D <-> sys_response B K R D)"
			'(aneqd (aneqd quote_seqLen quote_fitsCong)
				(oreq1d @ aneq1d @ aneq2d @ bitrd (oreq1d Teqeq2) (oreq2d ordLtCongR))))
		(theorem F lwS_spanAC ((M A A2 C C2 B class))
			#"A = A2 -> C = C2 -> x_span M A C B -> x_span M A2 C2 B"
			(mm1-proof
				(let* ((t `(Lsyl Taddeq1 ,(lwS-pj 1 3))))
					(with-dummies (aux1 aux2)
						(lwS-exp 3
							`(iand
								(iand (Lsyl anl (Lsyl anl ,(lwS-pj 3 3))) (mEqTrd (Lsyl anr (Lsyl anl ,(lwS-pj 3 3))) ,(lwS-pj 2 3)))
								(Lmpd (Lsyl anr ,(lwS-pj 3 3)) (!! alimd i (imimd (bi2d (Lsyl xBelowBound ,(lwS-pj 2 3))) (bi1d (aneqd (aneqd (Lsyl word_ltCongL ,t) (Lsyl wrW_rxCong ,t)) (Lsyl Teqeq2 (Lsyl wrW_byteCong ,t)))))))))))))
		(theorem F lwS_reqR ((M R R2 B class)) #"R = R2 -> x_request M R B -> x_request M R2 B"
			(let* ((a '(Lsyl lwS_atM anl)))
				(lwS-exp 2
					`(iand
						(iand (mEqTrd (opsSym ,a) (Lsyl anl (Lsyl anl anr)))
							(mEqTrd (opsSym ,a) (Lsyl anr (Lsyl anl anr))))
						,(lwS-ap 'lwS_spanAC a a '(Lsyl anr anr))))))
		(theorem F lwS_callR ((R R2 S Z class)) #"R = R2 -> x_callEffect R S Z -> x_callEffect R2 S Z"
			(with-dummies (aux1)
				'(exp @ iand (Lsyl anl anr) @ Lmpd (Lsyl anr anr) @ !! alimd j @ imim2d @ exp @ mEqTrd anr
					(Lsyl lwS_atM @ Lsyl anl anl))))
		(theorem F lwS_emitPR ((M P R P2 R2 N S B Z D class) (e set))
			#"P = P2 -> R = R2 -> x_emitStep M P R N S B Z D e -> x_emitStep M P2 R2 N S B Z D e"
			(let* ((ws `(Lsyl anl ,(lwS-pj 3 3))))
				(lwS-exp 3
					`(iand
						(iand
							(iand
								(iand (mpbid (Lsyl lwS_decodeP ,(lwS-pj 1 3)) (Lsyl anl (Lsyl anl (Lsyl anl ,ws)))) ,(lwS-ap 'lwS_reqR (lwS-pj 2 3) `(Lsyl anr (Lsyl anl (Lsyl anl ,ws)))))
								(mpbid (Lsyl lwS_respN (Lsyl lwS_atM ,(lwS-pj 2 3))) (Lsyl anr (Lsyl anl ,ws))))
							,(lwS-ap 'lwS_callR (lwS-pj 2 3) `(Lsyl anr ,ws))) (Lsyl anr ,(lwS-pj 3 3))))))
		(theorem F lwS_callState ((M P R S N Z class))
			#"x_state M P R -> x_word N -> x_word Z -> x_callEffect R S Z -> x_state M N S"
			(mm1-proof
				(let*
					((c (lambda (k) (lwS-up (lwS-pj 4 4) k)))
						(hit
							(lambda (k e)
								`(exp (mpbird (Lsyl hWordCong (Lsyl x_atCong anr)) ,(lwS-up e (+ k 1))))))
						(nj (lambda (k) (lwS-up 'anr k))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(lwS-exp 4
							`(iand (iand (Lsyl anl (Lsyl anl ,(lwS-pj 1 4))) ,(lwS-pj 2 4))
								(Lmpd (Lsyl anr ,(lwS-pj 1 4)) (!! alimd j (imim2d (exp (casesd (exp (mpbird (Lsyl hWordCong (mEqTrd (Lsyl x_atCong anr) (Lsyl anl (Lsyl anl (Lsyl anl ,(c 2)))))) ,(lwS-up (lwS-pj 3 4) 2))) (exp (casesd ,(hit 1 `(Lsyl anr (Lsyl anl (Lsyl anl ,(c 1))))) (exp (casesd ,(hit 2 `(Lsyl anl (Lsyl anr (Lsyl anl ,(c 1))))) (exp (casesd ,(hit 3 `(Lsyl anr (Lsyl anr (Lsyl anl ,(c 1))))) (exp (mpbird (Lsyl hWordCong (Lmpd (iand (iand ,(nj 3) ,(nj 2)) (iand ,(nj 1) anr)) (Lsyl (!! eal j) (Lsyl anr ,(c 5))))) ,(lwS-up 'anr 4))))))))))))))))))))
		# Conclusion of `lw_sysAt`
		(def F local lwS_sysOut ((M class) (w p r t set) (Q class) (dummy b d e p2 r2 t2 z set)) wff
			#"E. p2 E. r2 E. t2 E. b E. z E. d E. e (((w = quote_pair p2 (quote_pair r2 t2) /\ p2 = Q) /\ (x_emitStep M p r p2 r2 b z d e /\ zOp e t2 t)) /\ x_state M p2 r2)")
		(theorem F lwS_sysAtC ((T V F N D K class) (u w p r t set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> wr_sys T K -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> u = quote_pair p (quote_pair r t) -> iterEdge u w (lw_step (wr_image T V F N D)) -> lwS_sysOut (wr_image T V F N D) w p r t (wr_rip T (ms K))"
			(mm1-proof
				(let*
					((h (lambda (i k) (lwS-up (lwS-pj i 8) k)))
						(cfg `(Lsyl lwS_cfgInj (mEqTrd (opsSym ,(h 7 1)) (Lsyl anl (Lsyl anl anr)))))
						(pA (lwS-up `(Lsyl anl (Lsyl anl ,cfg)) 2))
						(rA (lwS-up `(Lsyl anr (Lsyl anl ,cfg)) 2)) (tA (lwS-up `(Lsyl anr ,cfg) 2))
						(dec
							(lwS-ap 'lwS_dec (h 1 1) (h 2 1) (h 3 1)
								`(mEqTrd (opsSym (Lsyl anl (Lsyl anl ,cfg))) ,(h 5 1))))
						(emit '(Lsyl anl anr)) (trap `(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl ,emit)))))
						(emit2 (lwS-ap 'lwS_emitPR `(opsSym ,pA) `(opsSym ,rA) emit))
						(st
							(lwS-ap 'lwS_callState (h 6 3)
								(lwS-ap 'x_decodeNextWord `(Lsyl wr_imageElf ,(h 1 3)) trap)
								`(Lsyl x_respWord (Lsyl anr (Lsyl anl (Lsyl anl ,emit))))
								`(Lsyl anr (Lsyl anl ,emit2))))
						(body
							`(Lsyl (!! iex b1)
								(Lsyl (!! iex b2) (Lsyl (!! iex b3) (Lsyl (!! iex b) (Lsyl (!! iex z) (Lsyl (!! iex d) (Lsyl (!! iex e) (iand (iand (iand ,(lwS-up '(Lsyl anr (Lsyl anl anr)) 2) (opsSym (Lsyl anr (Lsyl anr (Lsyl x_decodeUnique (iand ,(lwS-up dec 2) ,trap)))))) (iand ,emit2 (mpbid (Lsyl pairEqOut (Lsyl (bi1i mSetEq) (opsSym ,tA))) (Lsyl anr anr)))) ,st))))))))))
					(refine
						(lwS-exp 8
							`(!! quote_use6 a1 a2 a3 b1 b2 b3
								(Lsyl (bi1i (!! lwS_stepAt a1 a2 a3 b1 b2 b3)) ,(lwS-pj 8 8))
								(Lmpd (Lsyl anr anr) (eord (exp (sylc absurd ,(lwS-ap 'lwS_mvNot (lwS-up dec 1) (h 4 2)) (Lsyl anr anr))) (exp (Lmpd anr (Lcom12 (!! eex b (!! eex z (!! eex d (!! eex e (Lcom12 (exp ,body)))))))))))))))))
		# Target steps of any supported writer image
		(theorem F lw_movAt ((T V F N D K J class) (u w p r t set) (bound p2 r2 set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> x_moveDest (x_at T K) J -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> u = quote_pair p (quote_pair r t) -> iterEdge u w (lw_step (wr_image T V F N D)) -> E. p2 E. r2 ((w = quote_pair p2 (quote_pair r2 t) /\ p2 = wr_rip T (ms K)) /\ (x_movEffect r r2 J (wr_imm T V F N K) /\ x_state (wr_image T V F N D) p2 r2))"
			(lwS-exp 8
				(lwS-ap 'lwS_movAtC (lwS-pj 1 8) (lwS-pj 2 8) (lwS-pj 3 8) (lwS-pj 4 8) (lwS-pj 5 8)
					(lwS-pj 6 8) (lwS-pj 7 8) (lwS-pj 8 8))))
		(theorem F lw_sysAt ((T V F N D K class) (u w p r t set) (bound p2 r2 t2 b z d e set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> wr_sys T K -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> u = quote_pair p (quote_pair r t) -> iterEdge u w (lw_step (wr_image T V F N D)) -> E. p2 E. r2 E. t2 E. b E. z E. d E. e (((w = quote_pair p2 (quote_pair r2 t2) /\ p2 = wr_rip T (ms K)) /\ (x_emitStep (wr_image T V F N D) p r p2 r2 b z d e /\ zOp e t2 t)) /\ x_state (wr_image T V F N D) p2 r2)"
			(lwS-exp 8
				(lwS-ap 'lwS_sysAtC (lwS-pj 1 8) (lwS-pj 2 8) (lwS-pj 3 8) (lwS-pj 4 8) (lwS-pj 5 8)
					(lwS-pj 6 8) (lwS-pj 7 8) (lwS-pj 8 8))))
		(theorem F lw_movLive ((T V F N D K J class) (p r set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> x_moveDest (x_at T K) J -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> lw_movable (wr_image T V F N D) p r"
			(mm1-proof
				(let*
					((insOk (lwS-ap 'wr_listAt `(Lsyl anl (Lsyl anl ,(lwS-pj 1 6))) (lwS-pj 2 6) (lwS-pj 3 6)))
						(nJ `(Lsyl x_destNat ,(lwS-pj 4 6)))
						(nV (lwS-ap 'wr_immNat `(Lsyl anl (Lsyl anl (Lsyl anl ,(lwS-pj 1 6)))) insOk))
						(eq (lambda (k) (lwS-up '(Lsyl anr anr) k))) (sE '(opsSym anr))
						(dec (lwS-ap 'lwS_dec (lwS-pj 1 6) (lwS-pj 2 6) (lwS-pj 3 6) (lwS-pj 5 6))))
					(with-dummies (aux1 aux2 aux3)
						(lwS-exp 6
							`(!! opsUseNat i (Lsyl wrW_tagNat (Lsyl anl (Lsyl anl ,insOk)))
								(!! opsUseNat j ,(lwS-up nJ 1) (!! opsUseNat v ,(lwS-up nV 2) (!! opsUseNat l (La1i wr_insLenNat) (!! opsUseNat q ,(lwS-up `(Lsyl wr_ripNat (Lsyl pSuccNat ,(lwS-pj 2 6))) 4) (!! opsUse s ,(lwS-up (lwS-ap 'lwS_putIs `(Lsyl quote_natIsSet ,nJ) `(Lsyl quote_natIsSet ,nV)) 5) (Lsyl (!! iex i) (Lsyl (!! iex j) (Lsyl (!! iex v) (Lsyl (!! iex l) (Lsyl (!! iex q) (Lsyl (!! iex s) (iand (iand (wrW_decCong (opsSym ,(eq 5)) (opsSym ,(eq 3)) (opsSym ,(eq 2)) (opsSym ,(eq 1)) ,(lwS-up dec 6)) (mpbid ,(lwS-ap 'lwS_destCong `(opsSym ,(eq 5)) `(opsSym ,(eq 4))) ,(lwS-up (lwS-pj 4 6) 6))) ,(lwS-ap 'lwS_effCong '(La1i mEqId) sE `(opsSym ,(eq 4)) `(opsSym ,(eq 3)) (lwS-up (lwS-ap 'x_putMove nJ nV) 6))))))))))))))))))))
		(theorem F lw_sysLive ((T V F N D K B class) (p r set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> wr_sys T K -> p = wr_rip T K -> x_state (wr_image T V F N D) p r -> x_request (wr_image T V F N D) r B -> sys_fits (x_reg r x_rdx) -> lw_writable (wr_image T V F N D) p r"
			(mm1-proof
				(let*
					((trap
							`(Lsyl x_decodeSys
								,(lwS-ap 'lwS_sysPre (lwS-pj 1 8) (lwS-pj 2 8) (lwS-pj 3 8) (lwS-pj 5 8) (lwS-pj 4 8))))
						(req (lwS-ap 'lwS_reqB '(opsSym anr) (lwS-up (lwS-pj 7 8) 1))))
					(with-dummies (aux1 aux2 aux3)
						(lwS-exp 8
							`(!! opsUse b
								(Lsyl (!! bytes_materialize b) (Lsyl anl (Lsyl anl (Lsyl anr ,(lwS-pj 7 8)))))
								(Lsyl (!! iex b) (iand (iand ,(lwS-up trap 1) (iand ,req ,(lwS-up (lwS-pj 8 8) 1))) (!! iald z (!! iald d (exp ,(lwS-ap 'lwS_emitsI (lwS-up trap 2) (lwS-up req 1) 'anr))))))))))))
		(theorem F lw_noFault ((T V F N D K class) (p set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> p = wr_rip T K -> ~ x_faultStep (wr_image T V F N D) p"
			(lwS-exp 4
				`(Lsyl lwS_decFault ,(lwS-ap 'lwS_dec (lwS-pj 1 4) (lwS-pj 2 4) (lwS-pj 3 4) (lwS-pj 4 4)))))
		(theorem F lw_exitSys ((T V F N D K R B class) (p set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> p = wr_rip T K -> x_exitStep (wr_image T V F N D) p R B -> wr_sys T K"
			(lwS-exp 5
				`(Lsyl (Lsyl anl anl)
					(Lsyl x_sysPrefixUnique
						(iand (Lsyl anl (Lsyl anl ,(lwS-pj 5 5)))
							,(lwS-ap 'lwS_dec (lwS-pj 1 5) (lwS-pj 2 5) (lwS-pj 3 5) (lwS-pj 4 5)))))))
		(theorem F lw_exitAt ((T V F N D K R B class) (p set))
			#"wr_ok T V F N D -> pNat K -> paLT K N -> wr_sys T K -> p = wr_rip T K -> x_reg R x_rax = x_exitNr -> x_reg R x_rdi = B -> (B = mz \/ B = u1) -> x_exitStep (wr_image T V F N D) p R B"
			(lwS-exp 8
				`(iand
					(iand
						,(lwS-ap 'lwS_sysPre (lwS-pj 1 8) (lwS-pj 2 8) (lwS-pj 3 8) (lwS-pj 5 8) (lwS-pj 4 8))
						,(lwS-pj 6 8)) (iand ,(lwS-pj 7 8) ,(lwS-pj 8 8)))))
		# The bytes a write requests at `rsi = base + A`, `rdx = C` are the slice `[A, A + C)` of the data `D`
		(theorem F lw_requestData ((T V F N D A C R B class))
			#"wr_ok T V F N D -> pNat A -> pNat C -> (pAdd A C = x_len D \/ paLT (pAdd A C) (x_len D)) -> x_reg R x_rsi = pAdd A (wr_rip T N) -> x_reg R x_rdx = C -> x_request (wr_image T V F N D) R B -> B = bytes_slice D A C"
			(mm1-proof
				(let*
					((sp7 `(Lsyl anr ,(lwS-pj 7 7))) (sp8 `(Lsyl anr ,(lwS-pj 7 8)))
						(seqD `(Lsyl anl (Lsyl anr ,(lwS-pj 1 7))))
						(da
							(lwS-ap 'lwS_dataAt (lwS-pj 1 8) (lwS-pj 2 8) (lwS-pj 3 8) (lwS-pj 4 8)
								(lwS-pj 5 8) (lwS-pj 8 8))))
					(with-dummies (aux1 aux2)
						(lwS-exp 7
							(lwS-ap 'lwS_ext
								`(mpbid (Lsyl xSqCong (mEqTrd (Lsyl anr (Lsyl anl ,sp7)) ,(lwS-pj 6 7))) (Lsyl anl (Lsyl anl ,sp7)))
								(lwS-ap 'bytes_sliceSeq seqD (lwS-pj 2 7) (lwS-pj 3 7) (lwS-pj 4 7))
								`(!! iald i (exp (mEqTrd (Lsyl anr (Lmpd (mpbird (Lsyl xBelowBound ,(lwS-pj 6 8)) ,(lwS-pj 8 8)) (Lsyl (!! eal i) (Lsyl anr ,sp8)))) (Lsyl anr ,da))))))))))
		(theorem F lw_requestOk ((T V F N D A C R class))
			#"wr_ok T V F N D -> pNat A -> pNat C -> (pAdd A C = x_len D \/ paLT (pAdd A C) (x_len D)) -> (x_reg R x_rax = u1 /\ x_reg R x_rdi = u1) -> x_reg R x_rsi = pAdd A (wr_rip T N) -> x_reg R x_rdx = C -> x_request (wr_image T V F N D) R (bytes_slice D A C)"
			(mm1-proof
				(let*
					((seqS
							(lwS-ap 'bytes_sliceSeq `(Lsyl anl (Lsyl anr ,(lwS-pj 1 7))) (lwS-pj 2 7)
								(lwS-pj 3 7) (lwS-pj 4 7)))
						(da
							(lwS-ap 'lwS_dataAt (lwS-pj 1 8) (lwS-pj 2 8) (lwS-pj 3 8) (lwS-pj 4 8)
								(lwS-pj 6 8) `(mpbid (Lsyl xBelowBound ,(lwS-pj 7 8)) ,(lwS-pj 8 8)))))
					(refine
						(lwS-exp 7
							`(iand ,(lwS-pj 5 7)
								(iand (iand (Lsyl x_seqView ,seqS) (mEqTrd (Lsyl x_seqLength ,seqS) (opsSym ,(lwS-pj 7 7)))) (!! iald i (exp (iand (iand (Lsyl anr ,(lwS-ap 'x_rxWord `(Lsyl wr_imageElf ,(lwS-pj 1 8)) `(Lsyl anl ,da))) (Lsyl anl ,da)) (opsSym (Lsyl anr ,da))))))))))))))
