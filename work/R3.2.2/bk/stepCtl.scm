# Transpiled once from R3.2.2/bk/stepCtl.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk stepCtl)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk facts) F) R3.2.2/bk/facts:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 bk enc) bkE_i0 bkE_i1))
	(export F bkK-ap bkK-mp bkK-app bkK-pj bkK-exp bkK-up bkK-nat bkK-suc bkK-add bkK-lt bkK-ne bkK-e1 bkK-w bkK-r3 bkK-exs bkK-al3 bkK-mid bkK-P bkK-exNext bkK-exNext%m bkK-pS bkK-jS bkK-tr bkK-mulc bkK-next bkK-next%m bkK-te bkK-twb bkK-jph)
	(begin
		(define F (unit "R3.2.2/bk/stepCtl"))
		(import-unit F R3.2.2/bk/facts:F)
		(define bkK-ap
			(mm1-fix-variadic
				(lambda (bkK-ap %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define bkK-mp
			(mm1-fix-variadic
				(lambda (bkK-mp %args)
					(let* ((f (list-ref %args 0)) (hs (list-tail %args 1)))
						(foldl hs f (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (bkK-app a b) (if (null? a) b (cons (car a) (bkK-app (cdr a) b))))
		(define (bkK-pj i n) (if (= n 1) 'Lid (if (= i n) 'anr (list 'Lsyl (bkK-pj i (- n 1)) 'anl))))
		(define (bkK-exp n e) (if (= n 1) e (list 'exp (bkK-exp (- n 1) e))))
		(define (bkK-up e k) (if (= k 0) e (list 'Lsyl (bkK-up e (- k 1)) 'anl)))
		(define (bkK-nat n)
			(if (= n 0) 'pZeroNat (list (if (= (modulo n 2) 0) 'gd0 'gd1) (bkK-nat (quotient n 2)))))
		(define (bkK-suc n)
			(if (= n 0) '(Teqcom Tb10)
				(if (= (modulo n 2) 0) (list 'Tsucb0 (bkK-nat (quotient n 2)))
					(list 'Teqtr (list 'Tsucb1 (bkK-nat (quotient n 2)))
						(list 'Tb0eq (bkK-suc (quotient n 2)))))))
		(define (bkK-add a b)
			(if (= a 0) (list 'Tadd01 (bkK-nat b))
				(if (= b 0) (list 'Tadd0 (bkK-nat a))
					(let*
						((x (quotient a 2)) (y (quotient b 2)) (i (modulo a 2)) (j (modulo b 2))
							(nx (bkK-nat (quotient a 2))) (ny (bkK-nat (quotient b 2))))
						(if (= i 0)
							(if (= j 0) (list 'Teqtr (list 'Taddb00 nx ny) (list 'Tb0eq (bkK-add x y)))
								(list 'Teqtr (list 'Taddb01 nx ny) (list 'Tb1eq (bkK-add x y))))
							(if (= j 0) (list 'Teqtr (list 'Taddb10 nx ny) (list 'Tb1eq (bkK-add x y)))
								(list 'Teqtr (list 'Taddb11 nx ny) (list 'Tb0eq (list 'Teqtr (list 'Tsuceq (bkK-add x y)) (bkK-suc (+ x y)))))))))))
		(define (bkK-lt a b)
			(let* ((d (- (- b a) 1)))
				(list 'gLt (bkK-nat d) (list 'Teqtr (list 'Taddeq1 (bkK-suc a)) (bkK-add (+ a 1) d)))))
		(define (bkK-ne a b)
			(if (< a b) (list 'lit_lessNe (bkK-nat a) (bkK-lt a b))
				(list 'mt 'Teqcom (list 'lit_lessNe (bkK-nat b) (bkK-lt b a)))))
		# Glue: slot forms
		(theorem F bkK_atP ((M P Q K B class)) #"P = Q -> (a64_at M P K B <-> a64_at M Q K B)"
			'(aneqd (Lsyl wrW_fetchCong Taddeq1) (Lsyl Teqeq1 @ Lsyl wrW_byteCong Taddeq1)))
		(theorem F bkK_atB ((M P K B C class)) #"B = C -> (a64_at M P K B <-> a64_at M P K C)"
			'(aneq2d Teqeq2))
		(theorem F bkK_atM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! mAbsCond aux1 @ !! exeqd j @ !! exeqd b @ aneq1d @ aneq2d wrW_atCongM))
		# Octet `J` of slot `K` holding the form `E`
		(theorem F bkK_slotAt ((L K J E class))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> x_at (bk_E L) K = E -> bytes_seq E bk_ten -> pNat J -> paLT J bk_ten -> a64_at (bk_image L) (bk_addr K) J (x_at E J)"
			(bkK-exp 7
				`(mpbird (sylc a64_atShift (Lsyl bk_addrNat ,(bkK-pj 2 7)) ,(bkK-pj 6 7))
					(mpbid (Lsyl bkK_atB (Lsyl bkK_atM ,(bkK-pj 4 7)))
						,(bkK-ap 'bk_imageAt (bkK-pj 1 7) (bkK-pj 2 7) (bkK-pj 3 7)
							`(mpbird (Lsyl wrW_seqCongM ,(bkK-pj 4 7)) ,(bkK-pj 5 7)) (bkK-pj 6 7)
							(bkK-pj 7 7))))))
		# A configuration whose first octet is not `0F`, with a successor and only invariant successors, steps correctly
		(theorem F bkK_nextI ((L B class) (c0 tr t p r set) (bound t2 set))
			#"a64_cfg p r tr t -> a64_at (bk_image L) p mz B -> ~ B = x_escape -> E. t2 iterEdge t t2 (a64_step (bk_image L)) -> A. t2 (iterEdge t t2 (a64_step (bk_image L)) -> bk_inv L c0 tr t2) -> bk_next L c0 tr t"
			(bkK-exp 5
				`(iand (iand ,(bkK-pj 5 5) (orld ,(bkK-pj 4 5)))
					(!! iald p2
						(!! iald r2
							(!! iald u (!! iald bit (exp (Lsyl absurd ,(bkK-ap 'a64_notExit `(mpbid (Lsyl bkK_atP (Lsyl anl (sylc a64_cfgInj (Lsyl ,(bkK-pj 1 5) anl) anr))) (Lsyl ,(bkK-pj 2 5) anl)) `(Lsyl ,(bkK-pj 3 5) anl)))))))))))
		(theorem F bkK_addrCong ((K J class)) #"K = J -> bk_addr K = bk_addr J"
			'(Lsyl Taddeq2 Tmuleq2))
		(theorem F bkK_phCong ((L K J class) (c0 r set)) #"K = J -> (bk_ph L c0 K r <-> bk_ph L c0 J r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) '(!! exeqd j @ !! exeqd m @ !! exeqd q @ aneq1d @ aneq1d Teqeq1)))
		# Invariant at the start of slot `K`
		(theorem F bkK_invAt ((L K class) (c0 tr t set) (bound p r set))
			#"pNat K -> a64_cfg p r tr t -> x_state (bk_image L) p r -> p = bk_addr K -> bk_ph L c0 K r -> bk_inv L c0 tr t"
			(with-dummies (aux1 aux2)
				(bkK-exp 5
					`(!! opsUseNat k ,(bkK-pj 1 5)
						(Lsyl (!! iex p)
							(Lsyl (!! iex r)
								(iand (Lsyl ,(bkK-pj 2 5) anl) (iand (Lsyl ,(bkK-pj 3 5) anl) (orld (orrd (Lsyl (!! iex k) (iand (mEqTrd (Lsyl ,(bkK-pj 4 5) anl) (Lsyl bkK_addrCong (opsSym anrr))) (mpbid (Lsyl bkK_phCong (opsSym anrr)) (Lsyl ,(bkK-pj 5 5) anl))))))))))))))
		(theorem F bkK_padCong ((L K J k j class) (c0 p r set) (bound i set))
			#"K = k -> J = j -> ( ((pNat K /\ paLT K (bk_total L)) /\ ((pNat J /\ paLT J bk_ten) /\ (p = pAdd (bk_addr K) J /\ (bytes_seq (x_at (bk_E L) K) bk_ten /\ (A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at (x_at (bk_E L) K) i = bk_nopB) /\ bk_ph L c0 (ms K) r))))) <-> ((pNat k /\ paLT k (bk_total L)) /\ ((pNat j /\ paLT j bk_ten) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (bk_E L) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (bk_E L) k) i = bk_nopB) /\ bk_ph L c0 (ms k) r))))))"
			'(exp @ aneqd (aneqd (Lsyl bNatCong anl) (Lsyl word_ltCongL anl)) @ aneqd
				(aneqd (Lsyl bNatCong anr) (Lsyl word_ltCongL anr)) @ aneqd
				(Lsyl Teqeq2 @ sylc pAddEq (Lsyl bkK_addrCong anl) anr) @ aneqd
				(Lsyl wrW_seqCongM @ Lsyl x_atCong anl) @ aneqd
				(!! aleqd i @ imeq2d @ imeqd (noteqd @ Lsyl ordLtCongR anr) @ imeq2d @ Lsyl Teqeq1 @ Lsyl
					bkK_atM @ Lsyl x_atCong anl) (Lsyl bkK_phCong @ Lsyl Tsuceq anl)))
		# Invariant inside the NOP padding of slot `K` from offset `J`
		(theorem F bkK_invPad ((L K J class) (c0 tr t set) (bound p r i set))
			#"pNat K -> paLT K (bk_total L) -> pNat J -> paLT J bk_ten -> a64_cfg p r tr t -> x_state (bk_image L) p r -> p = pAdd (bk_addr K) J -> bytes_seq (x_at (bk_E L) K) bk_ten -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at (x_at (bk_E L) K) i = bk_nopB) -> bk_ph L c0 (ms K) r -> bk_inv L c0 tr t"
			(bkK-exp 10
				`(!! opsUseNat k ,(bkK-pj 1 10)
					(!! opsUseNat j (Lsyl ,(bkK-pj 3 10) anl)
						(Lsyl (!! iex p)
							(Lsyl (!! iex r) (iand ,(bkK-up (bkK-pj 5 10) 2) (iand ,(bkK-up (bkK-pj 6 10) 2) (orrd (Lsyl (!! iex k) (Lsyl (!! iex j) (mpbid (sylc bkK_padCong (opsSym (Lsyl anrr anl)) (opsSym anrr)) ,(let* ((g (lambda (i) (bkK-up (bkK-pj i 10) 2)))) (list 'iand (list 'iand (g 1) (g 2)) (list 'iand (list 'iand (g 3) (g 4)) (list 'iand (g 7) (list 'iand (g 8) (list 'iand (g 9) (g 10)))))))))))))))))))
		# Octet arithmetic
		(theorem F bkK_ltAddR ((A B X class)) #"pNat A -> paLT A B -> pNat X -> paLT A (pAdd B X)"
			(bkK-exp 3
				`(!! opsUse d ,(bkK-pj 2 3)
					(word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (Lsyl ,(bkK-pj 3 3) anl))
						(mEqTrd
							(opsSym (Daddass (Lsyl pSuccNat (Lsyl ,(bkK-pj 1 3) anl)) (Lsyl indNatCv anrl) (Lsyl ,(bkK-pj 3 3) anl)))
							(Lsyl Taddeq1 anrr))))))
		(theorem F bkK_bitNat ((H class)) #"a64_bit H -> pNat H"
			'(eori (mpbird bNatCong (La1i pZeroNat)) (mpbird bNatCong (La1i tu1))))
		(theorem F bkK_rexNe ((R B class)) #"a64_bit R -> pNat B -> ~ a64_rex R B = x_escape"
			(bkK-exp 2
				`(mtand (La1i (ordIrrefl (anli wrCode_byteEsc)))
					(mpbid (Lsyl ordLtCongR anr)
						(Lsyl
							,(bkK-ap 'bkK_ltAddR '(La1i (anli wrCode_byteEsc)) '(La1i x_prefixLt)
								'(sylc pAddNat (Lsyl (pMulNat tu4) (Lsyl bkK_bitNat anl)) anr)) anl)))))
		(theorem F bkK_geLt ((N M I class)) #"pNat I -> pNat N -> ms N = M -> ~ paLT I M -> paLT N I"
			(bkK-exp 4
				`(Lmpd (sylc word_compare ,(bkK-pj 1 4) (Lsyl pSuccNat ,(bkK-pj 2 4)))
					(eord (exp (!! opsUse k anr (word_ltI (Lsyl indNatCv anrl) anrr)))
						(Lsyl absurd (mtbird (Lsyl ordLtCongR ,(bkK-pj 3 4)) ,(bkK-pj 4 4)))))))
		(theorem F bkK_pad3 ((B C D class) (bound i set))
			#"A. i (pNat i -> ~ paLT i (Tb1 u1) -> paLT i bk_ten -> x_at (bk_e3 B C D) i = bk_nopB)"
			`(ax_gen @ exp @ exp
				,(bkK-ap 'bk_e3Pad '(Lsyl anl anl)
					(bkK-ap 'bkK_geLt '(Lsyl anl anl) '(La1i tu2) '(La1i wrW_s2) '(Lsyl anr anl)) 'anr)))
		(theorem F bkK_pad2 ((B C class) (bound i set))
			#"A. i (pNat i -> ~ paLT i u2 -> paLT i bk_ten -> x_at (bk_e2 B C) i = bk_nopB)"
			`(ax_gen @ exp @ exp
				,(bkK-ap 'bk_e2Pad '(Lsyl anl anl)
					(bkK-ap 'bkK_geLt '(Lsyl anl anl) '(La1i tu1) '(La1i wrW_s1) '(Lsyl anr anl)) 'anr)))
		(theorem F bkK_nopShift ((L K E J class) (bound i set))
			#"x_at (bk_E L) K = E -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at E i = bk_nopB) -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at (x_at (bk_E L) K) i = bk_nopB)"
			'(!! alimd i @ imim2d @ imim2d @ imim2d @ bi2d @ Lsyl Teqeq1 bkK_atM))
		(theorem F bkK_effCong ((R S J V J2 V2 class))
			#"J = J2 -> V = V2 -> (x_movEffect R S J V <-> x_movEffect R S J2 V2)"
			'(exp @ aneqd (Teqeqd (Lsyl x_atCong anl) anr) @ !! aleqd j @ imeq1d @ noteqd @ Lsyl Teqeq2
				anl))
		# The phase predicates only see the bank through its registers
		(theorem F bkK_wrapCong ((X Y class)) #"X = Y -> a64_wrap X = a64_wrap Y"
			'(Lsyl wrCode_theCong @ !! mAbsCond z @ aneq2d word_remCongT))
		(theorem F bkK_regEnvR ((L J M class) (g r r2 set))
			#"r = r2 -> (bk_regEnv L J M g r <-> bk_regEnv L J M g r2)"
			(with-dummies (aux1)
				'(!! aleqd i @ !! aleqd x @ !! aleqd s @ imeq2d @ imeq2d @ imeq2d @ imeq2d @ Lsyl Teqeq1
					bkK_atM)))
		(define bkK-e1 '(Lsyl Teqeq1 bkK_atM))
		(define bkK-w '(Lsyl hWordCong bkK_atM))
		(define bkK-r3 '(Lsyl Teqeq1 (Lsyl bkK_wrapCong (Lsyl Taddeq2 bkK_atM))))
		(define (bkK-exs vs e) (if (null? vs) e (list '!! 'exeqd (car vs) (bkK-exs (cdr vs) e))))
		(define (bkK-al3 e)
			(list '!! 'aleqd 'i2
				(list '!! 'aleqd 'y (list '!! 'aleqd 'u (list 'imeq2d (list 'imeq2d (list 'imeq2d e)))))))
		(theorem F bkK_phOpR ((L J M Q class) (c0 r r2 set))
			#"r = r2 -> (bk_phOp L c0 J M Q r <-> bk_phOp L c0 J M Q r2)"
			(bkK-exs '(f a k g s)
				(list 'aneq2d
					(list 'oreqd '(aneq2d bkK_regEnvR)
						(bkK-exs '(x y va vb)
							(list 'aneqd '(aneq2d bkK_regEnvR) (list 'oreqd (list 'oreqd (list 'oreqd (list 'aneq2d bkK-e1) (list 'aneq2d (list 'oreqd (list 'aneq2d bkK-e1) (list 'aneq2d (list 'aneqd bkK-w bkK-r3))))) (list 'aneq2d (list 'aneq2d (list 'aneqd (list 'aneqd bkK-w bkK-r3) bkK-e1)))) 'biidd)))))))
		(theorem F bkK_phExitR ((L J M Q class) (c0 r r2 set))
			#"r = r2 -> (bk_phExit L c0 J M Q r <-> bk_phExit L c0 J M Q r2)"
			(bkK-exs '(x g s c)
				(list 'aneq2d
					(list 'aneq2d
						(list 'oreqd (list 'oreqd '(aneq2d bkK_regEnvR) (list 'aneq2d bkK-e1))
							(list 'aneq2d (list 'aneqd bkK-e1 bkK-e1)))))))
		(theorem F bkK_phJmpR ((L J M T O Q class) (c0 r r2 set))
			#"r = r2 -> (bk_phJmp L c0 J M T O Q r <-> bk_phJmp L c0 J M T O Q r2)"
			(bkK-exs '(x a g s)
				(list 'aneq2d
					(list 'oreqd
						(list 'oreqd
							(bkK-exs '(i) (list 'aneq2d (list 'aneqd 'bkK_regEnvR (bkK-al3 bkK-e1))))
							(bkK-exs '(i) (list 'aneq2d (list 'aneq2d (bkK-al3 (list 'aneqd (list 'imeq2d bkK-e1) (list 'imeq2d bkK-e1)))))))
						(list 'aneq2d (list 'aneqd bkK-e1 (bkK-al3 bkK-e1)))))))
		(theorem F bkK_phBrR ((L J M Q class) (c0 r r2 set))
			#"r = r2 -> (bk_phBr L c0 J M Q r <-> bk_phBr L c0 J M Q r2)"
			(bkK-exs '(x x1 a1 x2 a2 g s c)
				(list 'aneq2d (list 'aneqd '(aneq2d bkK_regEnvR) (list 'oreq2d (list 'aneq2d bkK-e1))))))
		(theorem F bkK_phR ((L K class) (c0 r r2 set)) #"r = r2 -> (bk_ph L c0 K r <-> bk_ph L c0 K r2)"
			(bkK-exs '(j m q)
				(list 'aneq2d
					(list 'oreqd '(oreqd bkK_phOpR bkK_phExitR)
						(list 'oreqd 'bkK_phJmpR
							(list 'oreqd 'bkK_phBrR (bkK-exs '(x x1 a1 x2 a2) '(aneq2d (oreqd bkK_phJmpR bkK_phJmpR)))))))))
		# Successor shapes and continuations; quantifiers sit inside definitions so that their variables stay hidden
		# Every successor is at offset `J` of the padding of slot `K`, and its bank is in the phase of slot `K + 1`
		(def F local bkK_sPad ((L class) (c0 tr t p set) (J K class) (dummy p2 r2 t2 set)) wff
			#"A. t2 (iterEdge t t2 (a64_step (bk_image L)) -> E. p2 E. r2 (a64_cfg p2 r2 tr t2 /\ (p2 = pAdd p J /\ ((x_word p2 -> x_state (bk_image L) p2 r2) /\ bk_ph L c0 (ms K) r2))))")
		# Every successor is at the start of slot `K` in its phase
		(def F local bkK_sSlot ((L class) (c0 tr t set) (K class) (dummy p2 r2 t2 set)) wff
			#"A. t2 (iterEdge t t2 (a64_step (bk_image L)) -> E. p2 E. r2 (a64_cfg p2 r2 tr t2 /\ ((x_word p2 -> x_state (bk_image L) p2 r2) /\ (p2 = bk_addr K /\ bk_ph L c0 K r2))))")
		# A `mov G, V` from bank `r` enters the phase of slot `K + 1`
		(def F local bkK_kMov ((L class) (c0 r set) (K G V class) (dummy s set)) wff
			#"A. s (x_movEffect r s G V -> bk_ph L c0 (ms K) s)")
		(theorem F bkK_phLt ((L K class) (c0 r set))
			#"bk_src L -> bk_ph L c0 K r -> pNat K /\ paLT K (bk_total L)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				`(exp @ Lmpd anr @ !! opsElim j @ !! opsElim m @ !! opsElim q @ exp @ iand
					(mpbird (Lsyl bNatCong @ Lsyl anl @ Lsyl anl anr) @ Lsyl anl
						,(bkK-ap 'bk_idxLt 'anll '(Lsyl anl (Lsyl anr (Lsyl anl anr)))
							'(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anr))))
							'(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anl anr))))))
					(mpbird (Lsyl word_ltCongL @ Lsyl anl @ Lsyl anl anr) @ Lsyl anr
						,(bkK-ap 'bk_idxLt 'anll '(Lsyl anl (Lsyl anr (Lsyl anl anr)))
							'(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anr))))
							'(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anl anr)))))))))
		# `bk_slotSeq` from `bk_ok` (the only place that sees its first hypothesis)
		(theorem F bkK_slotSeq ((L class) (j m q set))
			#"bk_ok L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bytes_seq (x_at (bk_E L) (bk_idx L j m q)) bk_ten"
			'bk_slotSeq)
		(theorem F bkK_phSeq ((L K class) (c0 r set))
			#"bk_ok L -> bk_ph L c0 K r -> bytes_seq (x_at (bk_E L) K) bk_ten"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				`(exp @ Lmpd anr @ !! opsElim j @ !! opsElim m @ !! opsElim q @ exp @ mpbird
					(Lsyl wrW_seqCongM @ Lsyl x_atCong @ Lsyl anl @ Lsyl anl anr)
					,(bkK-ap 'bkK_slotSeq 'anll '(Lsyl anl (Lsyl anr (Lsyl anl anr)))
						'(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anr))))
						'(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anl anr))))))))
		(theorem F bkK_addrW ((L K class))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> bytes_seq (x_at (bk_E L) K) bk_ten -> x_word (bk_addr K)"
			(bkK-exp 4
				`(mpbid (La1i (hWordCong (bk_addrZero)))
					,(bkK-ap 'bk_addrWord (bkK-pj 1 4) (bkK-pj 2 4) (bkK-pj 3 4) (bkK-pj 4 4) '(La1i pZeroNat)
						'(La1i wrW_m0)))))
		# The start of a phase slot is a word
		(theorem F bkK_addrPh ((L K class) (c0 r set)) #"bk_ok L -> bk_ph L c0 K r -> x_word (bk_addr K)"
			(let* ((lt (bkK-ap 'bkK_phLt '(Lsyl anl anl) 'anr)))
				(bkK-exp 2
					(bkK-ap 'bkK_addrW 'anl (list 'Lsyl 'anl lt) (list 'Lsyl 'anr lt)
						(bkK-ap 'bkK_phSeq 'anl 'anr)))))
		(theorem F bkK_e2At0 ((B C class)) #"pNat B -> x_at (bk_e2 B C) mz = B"
			(bkK-ap '(ax_mp pZeroNat bkE_isAt) 'Lid (list 'La1i (bkE_i0 'bkE_finPad))))
		(theorem F bkK_e2At1 ((B C class)) #"pNat C -> x_at (bk_e2 B C) u1 = C"
			(bkK-ap '(ax_mp tu1 bkE_isAt) 'Lid (list 'La1i (bkE_i1 'bkE_finPad))))
		# Successors in the padding of slot `K` keep the invariant
		(theorem F bkK_padStep ((bound t3 set) (L K J E class) (c0 tr p t set) (bound i set))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> pNat J -> paLT J bk_ten -> x_at (bk_E L) K = E -> bytes_seq E bk_ten -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at E i = bk_nopB) -> p = bk_addr K -> bkK_sPad L c0 tr t p J K -> A. t3 (iterEdge t t3 (a64_step (bk_image L)) -> bk_inv L c0 tr t3)"
			(mm1-proof
				(let*
					((g (lambda (i) (bkK-up (bkK-pj i 10) 2))) (x 'anr)
						(e2 `(mEqTrd (Lsyl anl (Lsyl anr anr)) (Lsyl Taddeq1 ,(bkK-up (bkK-pj 9 10) 2)))))
					(refine
						(bkK-exp 10
							`(!! iald t3
								(exp (Lmpd (Lmpd anr (Lsyl (Lsyl (!! eal t3) ,(bkK-pj 10 10)) anl)) (!! opsElim p3 (!! opsElim r3 (exp ,(bkK-ap 'bkK_invPad (g 2) (g 3) (g 4) (g 5) `(Lsyl anl ,x) (bkK-mp `(Lsyl anl (Lsyl anr (Lsyl anr ,x))) `(mpbird (Lsyl hWordCong ,e2) ,(bkK-ap 'bk_addrWord (g 1) (g 2) (g 3) `(mpbird (Lsyl wrW_seqCongM ,(g 6)) ,(g 7)) (g 4) (g 5)))) e2 `(mpbird (Lsyl wrW_seqCongM ,(g 6)) ,(g 7)) (bkK-ap 'bkK_nopShift (g 6) (g 8)) `(Lsyl anr (Lsyl anr (Lsyl anr ,x)))))))))))))))
		# Successors at the start of slot `K` keep the invariant
		(theorem F bkK_slotStep ((bound t3 set) (L K class) (c0 tr t set))
			#"bk_ok L -> bkK_sSlot L c0 tr t K -> A. t3 (iterEdge t t3 (a64_step (bk_image L)) -> bk_inv L c0 tr t3)"
			(mm1-proof
				(let*
					((x 'anr) (ok '(Lsyl anl (Lsyl anl anl))) (ph `(Lsyl anr (Lsyl anr (Lsyl anr ,x))))
						(lt (bkK-ap 'bkK_phLt '(Lsyl anl (Lsyl anl (Lsyl anl anl))) ph))
						(e `(Lsyl anl (Lsyl anr (Lsyl anr ,x)))))
					(refine
						(bkK-exp 2
							`(!! iald t3
								(exp (Lmpd (Lmpd anr (Lsyl (Lsyl (!! eal t3) ,(bkK-pj 2 2)) anl)) (!! opsElim p3 (!! opsElim r3 (exp ,(bkK-ap 'bkK_invAt (list 'Lsyl 'anl lt) `(Lsyl anl ,x) (bkK-mp `(Lsyl anl (Lsyl anr ,x)) (list 'mpbird (list 'Lsyl 'hWordCong e) (bkK-ap 'bkK_addrPh ok ph))) e ph))))))))))))
		# `mov D, S` in slot `K`
		(theorem F bkK_movR ((L K S D class) (c0 tr p r t set))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> x_at (bk_E L) K = bk_eMovR S D -> pNat S -> paLT S u10 -> pNat D -> paLT D u10 -> p = bk_addr K -> x_state (bk_image L) p r -> a64_cfg p r tr t -> bkK_kMov L c0 r K D (x_reg r S) -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkK-pj i 12))) (hS (bkK-ap 'bk_hiLo (bkK-pj 5 12) (bkK-pj 6 12)))
						(hD (bkK-ap 'bk_hiLo (bkK-pj 7 12) (bkK-pj 8 12)))
						(sq (bkK-ap 'bk_eMovRSeq (bkK-pj 5 12) (bkK-pj 6 12) (bkK-pj 7 12) (bkK-pj 8 12)))
						(at
							(lambda (nj lj oct)
								`(mpbid (Lsyl bkK_atB (La1i ,oct)) (mpbird (Lsyl bkK_atP ,(bkK-pj 9 12)) ,(bkK-ap 'bkK_slotAt (bkK-pj 1 12) (bkK-pj 2 12) (bkK-pj 3 12) (bkK-pj 4 12) sq nj lj)))))
						(a0 (at '(La1i pZeroNat) '(La1i wrW_m0) '(anli bk_eMovRAt)))
						(a1 (at '(La1i tu1) '(La1i wrW_m1) '(anli (anri bk_eMovRAt))))
						(a2 (at '(La1i tu2) '(La1i wrW_m2) '(anri (anri bk_eMovRAt))))
						(bits
							(list (list 'Lsyl 'anl (list 'Lsyl 'anl hS))
								(list 'Lsyl 'anr (list 'Lsyl 'anl hS)) (list 'Lsyl 'anl (list 'Lsyl 'anl hD))
								(list 'Lsyl 'anr (list 'Lsyl 'anl hD)))) (u2 (lambda (e) (bkK-up e 2)))
						(eff '(Lsyl anr (Lsyl anr anr))))
					(with-dummies (aux1 aux2)
						(bkK-exp 12
							(bkK-ap 'bkK_nextI (h 11) a0
								`(sylc bkK_rexNe ,(car bits) (Lsyl bkK_bitNat ,(car (cdr (cdr bits)))))
								(mm1-apply-spread bkK-ap 'a64_movRLive (h 10) (bkK-app bits (list a0 a1 a2 (h 11))))
								(bkK-ap 'bkK_padStep (h 1) (h 2) (h 3) '(La1i (gd1 tu1)) '(La1i wrW_m3) (h 4) sq '(La1i bkK_pad3) (h 9) `(!! iald t3 (exp (Lmpd (Lmpd anr (bi1d ,(bkK-up (mm1-apply-spread bkK-ap 'a64_movRNext (h 10) (bkK-app bits (list a0 a1 a2 (h 11)))) 1))) (!! eximd p3 (!! eximd r3 (exp (iand (Lsyl anl anr) (iand (Lsyl anl (Lsyl anr anr)) (iand ,(mm1-apply-spread bkK-ap 'a64_movRState (u2 (h 10)) (bkK-app (map u2 bits) (list eff))) (Lmpd (mpbid (sylc bkK_effCong ,(u2 (list 'Lsyl 'anr hD)) ,(u2 (list 'Lsyl 'x_atCong (list 'Lsyl 'anr hS)))) ,eff) (Lsyl (!! eal r3) ,(u2 (h 12))))))))))))))))))))
		(theorem F bkK_codeAtP ((M P Q K class)) #"P = Q -> x_codeAt M P K = x_codeAt M Q K"
			'(Lsyl wrW_byteCong Taddeq1))
		(theorem F bkK_fetchAtP ((M P Q K class)) #"P = Q -> (x_fetchAt M P K <-> x_fetchAt M Q K)"
			'(Lsyl wrW_fetchCong Taddeq1))
		(theorem F bkK_fetchImmP ((M P Q class)) #"P = Q -> (x_fetchImm M P <-> x_fetchImm M Q)"
			(let* ((f 'bkK_fetchAtP) (four `(aneqd (aneqd (aneqd ,f ,f) ,f) ,f))) `(aneqd ,four ,four)))
		(theorem F bkK_immP ((M P Q class)) #"P = Q -> x_imm M P = x_imm M Q"
			(let* ((c 'bkK_codeAtP))
				`(Taddeqd ,c
					(Tmuleq2d
						(Taddeqd ,c
							(Tmuleq2d
								(Taddeqd ,c (Tmuleq2d (Taddeqd ,c (Tmuleq2d (Taddeqd ,c (Tmuleq2d (Taddeqd ,c (Tmuleq2d (Taddeqd ,c (Tmuleq2d ,c))))))))))))))))
		# `mov G, X` (immediate) in slot `K`
		(theorem F bkK_movI ((L K G X class) (c0 tr p r t set))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> x_at (bk_E L) K = bk_eMovI G X -> pNat G -> paLT G u10 -> pNat X -> paLT X word_mod64 -> p = bk_addr K -> x_state (bk_image L) p r -> a64_cfg p r tr t -> bkK_kMov L c0 r K G X -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkK-pj i 12))) (hG (bkK-ap 'bk_hiLo (bkK-pj 5 12) (bkK-pj 6 12)))
						(sq (mm1-apply-spread bkK-ap 'bk_eMovISeq (map (lambda (i) (bkK-pj i 12)) '(5 6 7 8))))
						(at
							(lambda (nj lj oct)
								`(mpbid (Lsyl bkK_atB (La1i ,oct)) (mpbird (Lsyl bkK_atP ,(bkK-pj 9 12)) ,(bkK-ap 'bkK_slotAt (bkK-pj 1 12) (bkK-pj 2 12) (bkK-pj 3 12) (bkK-pj 4 12) sq nj lj)))))
						(a0 (at '(La1i pZeroNat) '(La1i wrW_m0) '(anli bk_eMovIAt)))
						(a1 (at '(La1i tu1) '(La1i wrW_m1) '(anri bk_eMovIAt)))
						(im
							(mm1-apply-spread bkK-ap 'bk_imageImm
								(map (lambda (i) (bkK-pj i 12)) '(1 2 3 4 5 6 7 8))))
						(fi (list 'mpbird (list 'Lsyl 'bkK_fetchImmP (bkK-pj 9 12)) (list 'Lsyl 'anl im)))
						(ie (list 'mEqTrd (list 'Lsyl 'bkK_immP (bkK-pj 9 12)) (list 'Lsyl 'anr im)))
						(bH (list 'Lsyl 'anl (list 'Lsyl 'anl hG)))
						(lL (list 'Lsyl 'anr (list 'Lsyl 'anl hG))) (u2 (lambda (e) (bkK-up e 2)))
						(eff '(Lsyl anr (Lsyl anr anr))))
					(with-dummies (aux1)
						(bkK-exp 12
							(bkK-ap 'bkK_nextI (h 11) a0
								(list 'sylc 'bkK_rexNe '(La1i (orl eqcid)) (list 'Lsyl 'bkK_bitNat bH))
								(bkK-ap 'a64_movILive (h 10) bH lL a0 a1 fi (h 11))
								(bkK-ap 'bkK_slotStep (h 1) `(!! iald t3 (exp (Lmpd (Lmpd anr (bi1d ,(bkK-up (bkK-ap 'a64_movINext (h 10) bH lL a0 a1 fi (h 11)) 1))) (!! eximd p3 (!! eximd r3 (exp (iand (Lsyl anl anr) (iand ,(bkK-ap 'a64_movIState (u2 (h 10)) (u2 bH) (u2 lL) (u2 fi) eff) (iand (mEqTrd (Lsyl anl (Lsyl anr anr)) (mEqTrd (Lsyl Taddeq1 ,(u2 (h 9))) (opsSym (Lsyl bk_addrSucc ,(u2 (h 2)))))) (Lmpd (mpbid (sylc bkK_effCong ,(u2 (list 'Lsyl 'anr hG)) ,(u2 ie)) ,eff) (Lsyl (!! eal r3) ,(u2 (h 12))))))))))))))))))))
		(theorem F bkK_stateMv ((M P Q class) (r s set))
			#"s = r -> x_state M P r -> x_word Q -> x_state M Q s"
			(with-dummies (aux1)
				(bkK-exp 3
					`(iand (iand (Lsyl anll ,(bkK-pj 2 3)) ,(bkK-pj 3 3))
						(Lmpd (Lsyl anr ,(bkK-pj 2 3))
							(!! alimd j (imim2d (bi2d (Lsyl hWordCong (Lsyl bkK_atM ,(bkK-pj 1 3)))))))))))
		# `jmp rcx` in slot `K` with rcx holding the address of slot `K2`
		(theorem F bkK_jmpR ((L K K2 class) (c0 tr p r t set))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> x_at (bk_E L) K = bk_eJmp -> p = bk_addr K -> x_state (bk_image L) p r -> a64_cfg p r tr t -> x_reg r x_rcx = bk_addr K2 -> bk_ph L c0 K2 r -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkK-pj i 9)))
						(at
							(lambda (nj lj oct)
								`(mpbid (Lsyl bkK_atB (La1i ,oct)) (mpbird (Lsyl bkK_atP ,(bkK-pj 5 9)) ,(bkK-ap 'bkK_slotAt (bkK-pj 1 9) (bkK-pj 2 9) (bkK-pj 3 9) (bkK-pj 4 9) '(La1i bk_eJmpSeq) nj lj)))))
						(a0
							(at '(La1i pZeroNat) '(La1i wrW_m0)
								(list 'anli (list 'bk_e2At (bkK-nat 255) (bkK-nat 225)))))
						(a1
							(at '(La1i tu1) '(La1i wrW_m1)
								(list 'anri (list 'bk_e2At (bkK-nat 255) (bkK-nat 225)))))
						(u2 (lambda (e) (bkK-up e 2))) (e '(Lsyl anr (Lsyl anr anr))))
					(with-dummies (aux1)
						(bkK-exp 9
							(bkK-ap 'bkK_nextI (h 7) a0 (list 'La1i (bkK-ne 255 15))
								(bkK-ap 'a64_jmpLive (h 6) a0 a1 (h 7))
								(bkK-ap 'bkK_slotStep (h 1) `(!! iald t3 (exp (Lmpd (Lmpd anr (bi1d ,(bkK-up (bkK-ap 'a64_jmpNext (h 6) a0 a1 (h 7)) 1))) (!! eximd p3 (!! eximd r3 (exp (iand (Lsyl anl anr) (iand ,(bkK-ap 'bkK_stateMv '(Lsyl anl (Lsyl anr anr)) (u2 (h 6))) (iand (mEqTrd ,e ,(u2 (h 8))) (mpbid (Lsyl bkK_phR (opsSym (Lsyl anl (Lsyl anr anr)))) ,(u2 (h 9)))))))))))))))))))
		# `jrcxz` in slot `K`: taken to slot `K2`, else into the padding
		(theorem F bkK_jrcxz ((L K B K2 class) (c0 tr p r t set))
			#"bk_ok L -> pNat K -> paLT K (bk_total L) -> x_at (bk_E L) K = bk_eJrcxz B -> pNat B -> paLT B u80 -> p = bk_addr K -> x_state (bk_image L) p r -> a64_cfg p r tr t -> pAdd (pAdd (bk_addr K) u2) B = bk_addr K2 -> (x_reg r x_rcx = mz -> bk_ph L c0 K2 r) -> (~ x_reg r x_rcx = mz -> bk_ph L c0 (ms K) r) -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkK-pj i 12)))
						(sq
							(bkK-ap 'bk_eJrcxzSeq (bkK-pj 5 12)
								(bkK-ap 'ordTrans (bkK-pj 5 12) (bkK-pj 6 12) (list 'La1i (bkK-lt 128 256)))))
						(at
							(lambda (nj lj oct)
								`(mpbid (Lsyl bkK_atB ,oct) (mpbird (Lsyl bkK_atP ,(bkK-pj 7 12)) ,(bkK-ap 'bkK_slotAt (bkK-pj 1 12) (bkK-pj 2 12) (bkK-pj 3 12) (bkK-pj 4 12) sq nj lj)))))
						(a0
							(at '(La1i pZeroNat) '(La1i wrW_m0)
								(list 'La1i (list 'ax_mp (bkK-nat 227) 'bkK_e2At0))))
						(a1 (at '(La1i tu1) '(La1i wrW_m1) (list 'Lsyl 'bkK_e2At1 (bkK-pj 5 12))))
						(g (lambda (i) (bkK-up (bkK-pj i 12) 3))) (x '(Lsyl anr anl)) (y 'anr)
						(r3 (list 'Lsyl 'anl (list 'Lsyl 'anr x))) (ceq (bkK-up (list 'Lsyl 'anr a1) 3))
						(ph
							(lambda (k e)
								(list 'mpbid (list 'Lsyl 'bkK_phR (list 'opsSym r3)) (bkK-mp (g k) e))))
						(phT (ph 11 '(Lsyl anl anr))) (ltT (bkK-ap 'bkK_phLt (list 'Lsyl 'anl (g 1)) phT))
						(xw (bkK-ap 'bkK_addrPh (g 1) phT))
						(sum (list 'mEqTrd (list 'sylc 'pAddEq (list 'Lsyl 'Taddeq1 (g 7)) ceq) (g 10)))
						(pnat (list 'Lsyl 'anl (list 'Lsyl 'anlr (g 8))))
						(rel
							(bkK-ap 'a64_rel8Fwd pnat (list 'mpbird (list 'Lsyl 'bNatCong ceq) (g 5))
								(list 'mpbird (list 'Lsyl 'word_ltCongL ceq) (g 6))
								(list 'mpbird (list 'Lsyl 'word_ltCongL sum) (list 'Lsyl 'anr xw))))
						(eT (list 'mEqTrd (list 'mpbid rel '(Lsyl anr anr)) sum))
						(eN (list 'mEqTrd '(Lsyl anr anr) (list 'Lsyl 'Taddeq1 (g 7)))))
					(with-dummies (aux1 aux2 aux3)
						(bkK-exp 12
							(bkK-ap 'bkK_nextI (h 9) a0 (list 'La1i (bkK-ne 227 15))
								(bkK-ap 'a64_jrcxzLive (h 8) a0 (list 'Lsyl 'anl a1) (h 9))
								`(!! iald t3 (exp (Lmpd (Lmpd anr (bi1d ,(bkK-up (bkK-ap 'a64_jrcxzNext (h 8) a0 (list 'Lsyl 'anl a1) (h 9)) 1))) (!! opsElim p3 (!! opsElim r3 (exp (Lmpd (Lsyl anr (Lsyl anr anr)) (eord (exp ,(bkK-ap 'bkK_invAt (list 'Lsyl 'anl ltT) (list 'Lsyl 'anl x) (bkK-ap 'bkK_stateMv r3 (g 8) (list 'mpbird (list 'Lsyl 'hWordCong eT) xw)) eT phT)) (exp ,(bkK-ap 'bkK_invPad (g 2) (g 3) '(La1i tu2) '(La1i wrW_m2) (list 'Lsyl 'anl x) (bkK-ap 'bkK_stateMv r3 (g 8) (list 'mpbird (list 'Lsyl 'hWordCong eN) (bkK-ap 'bk_addrWord (g 1) (g 2) (g 3) (list 'mpbird (list 'Lsyl 'wrW_seqCongM (g 4)) (bkK-up sq 3)) '(La1i tu2) '(La1i wrW_m2)))) eN (list 'mpbird (list 'Lsyl 'wrW_seqCongM (g 4)) (bkK-up sq 3)) (bkK-ap 'bkK_nopShift (g 4) '(La1i bkK_pad2)) (ph 12 '(Lsyl anl anr))))))))))))))))))
		# Pair projections and congruences of the block accessors
		(def F local bkK_fstEx ((p y set) (dummy c d x set)) wff
			#"E. x E. c E. d ((x = p /\ zOp c d x) /\ y es. c)")
		(def F local bkK_sndEx ((p y set) (dummy c d x set)) wff
			#"E. x E. c E. d ((x = p /\ zOp c d x) /\ y es. d)")
		(define (bkK-mid side)
			`(ibid
				(!! opsElim x0
					(!! opsElim c
						(!! opsElim d
							(exp
								(mpbid (Lsyl elemEq2 (Lsyl ,side (sylc opInject (mpbid (Lsyl opCongP (Lsyl (bi1i mSetEq) (Lsyl anl (Lsyl anl anr)))) (Lsyl anr (Lsyl anl anr))) anl))) (Lsyl anr anr))))))
				(exp
					(!! opsUse x1 (La1i (!! ax_6 x1))
						(Lsyl (!! iex x1)
							(Lsyl (!! iex a)
								(Lsyl (!! iex b) (iand (iand (Lsyl (bi2i mSetEq) anr) (mpbird (Lsyl opCongP anr) (Lsyl anl anl))) (Lsyl anr anl)))))))))
		(theorem F bkK_fstMid ((bound a b p set) (y set)) #"zOp a b p -> (bkK_fstEx p y <-> y es. a)"
			(bkK-mid 'anl))
		(theorem F bkK_sndMid ((bound a b p set) (y set)) #"zOp a b p -> (bkK_sndEx p y <-> y es. b)"
			(bkK-mid 'anr))
		(theorem F bkK_fstOp ((bound a b p set)) #"zOp a b p -> bk_fst p = a"
			'(!! iald y @ bitrd
				(La1i @ !! clabE z @ !! exeqd x0 @ !! exeqd c @ !! exeqd d @ aneq2d elemEq) @ bitr4d
				bkK_fstMid (La1i mMember)))
		(theorem F bkK_sndOp ((bound a b p set)) #"zOp a b p -> bk_snd p = b"
			'(!! iald y @ bitrd
				(La1i @ !! clabE z @ !! exeqd x0 @ !! exeqd c @ !! exeqd d @ aneq2d elemEq) @ bitr4d
				bkK_sndMid (La1i mMember)))
		(theorem F bkK_atJ ((L J K class)) #"J = K -> bk_at L J = bk_at L K"
			'(!! mAbsCond aux1 @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq1d Teqeq2))
		(theorem F bkK_fstC ((X Y class)) #"X = Y -> bk_fst X = bk_fst Y"
			'(!! mAbsCond aux1 @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d Teqeq2))
		(theorem F bkK_sndC ((X Y class)) #"X = Y -> bk_snd X = bk_snd Y"
			'(!! mAbsCond aux1 @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d Teqeq2))
		(theorem F bkK_lenC ((A B class)) #"A = B -> bk_len A = bk_len B"
			'(Lsyl wrCode_theCong @ !! mAbsCond n @ aneq2d @ !! exeqd l @ aneq1d @ !! exeqd z @ !! exeqd j
				@ aneq1d @ aneq1d Teqeq2))
		(theorem F bkK_sumN ((F N P class)) #"N = P -> bk_sum F N = bk_sum F P"
			'(!! mAbsCond aux1 @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @ aneq2d
				@ aneq1d Teqeq2))
		(theorem F bkK_progAt ((L class) (bound n set) (x set))
			#"word_below (bk_nb L) n -> bk_nth L n x -> x ec. bk_prog L"
			'(exp @ mpbird
				(La1i @ !! clabE b0 @ !! exeqd n @ aneq2d @ !! exeqd l @ !! exeqd r @ !! exeqd x2 @ aneq1d
					@ aneq2d @ Lsyl Teqeq2 @ bi2i mSetEq) @ Lsyl (!! iex n) Lid))
		(theorem F bkK_lenCz ((bound n set)) #"zEmpty n -> bk_len cz = mz"
			'(Lsyl bk_listLen @ iand (La1i pZeroNat) @ Lsyl (!! iex n) @ iand
				(Lsyl (bi2i bk_dropZero) (bi1i ir_emptyCz)) Lid))
		# Block 0 entered at the source start: its phase at slot 0 holds for any bank (it has no parameters)
		(theorem F bkK_entryPh ((L class) (c0 w r set)) #"bk_src L -> bk_init L c0 w -> bk_ph L c0 mz r"
			(mm1-proof
				(let*
					((u (lambda (e k) (bkK-up e k))) (srcd (lambda (d) (bkK-up '(Lsyl anl anl) d)))
						(Xd (lambda (d) (bkK-up 'anr d)))
						(znd (lambda (d) (list 'Lsyl 'anl (list 'Lsyl 'anr (Xd d)))))
						(nmzd
							(lambda (d)
								(list 'mEqTrd (list 'Lsyl '(bi1i ir_emptyCz) (znd d)) '(La1i (Teqcom bk_mzcz)))))
						(wbnd
							(lambda (d)
								(list 'iand (list 'Lsyl 'finiteZero (znd d)) (list 'mpbird (list 'Lsyl 'word_ltCongL (nmzd d)) (list 'Lsyl 'anr (list 'Lsyl 'anl (srcd d)))))))
						(src (srcd 3)) (X (Xd 3)) (Y2 (bkK-up 'anr 2)) (nth '(Lsyl anr anl)) (zq 'anr)
						(zn (znd 3)) (veq (list 'Lsyl 'anr (list 'Lsyl 'anr X)))
						(zv (list 'Lsyl 'anl (list 'Lsyl 'anl X))) (zw (list 'Lsyl 'anr (list 'Lsyl 'anl X)))
						(sig0 (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anr (list 'Lsyl 'anr src)))))
						(nmz (nmzd 3)) (wbn (wbnd 3)) (atx (list 'Lsyl 'bk_nthAt nth))
						(qeq (list 'Lsyl '(bi1i ir_pairOp) zq)) (xb (list 'mEqTrd (list 'opsSym atx) Y2))
						(xp (list 'mEqTrd xb (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'opsSym qeq))))
						(zx (list 'Lsyl '(bi2i ir_pairOp) xp))
						(bvn (list 'mEqTrd (list 'Lsyl 'bkK_fstC atx) (list 'Lsyl 'bkK_fstOp zx)))
						(sgn
							(list 'mEqTrd
								(list 'Lsyl 'bkK_fstC (list 'mEqTrd (list 'Lsyl 'bkK_sndC atx) (list 'Lsyl 'bkK_sndOp zx)))
								(list 'Lsyl 'bkK_fstOp zq)))
						(sg0
							(list 'mEqTrd
								(list 'Lsyl 'bkK_fstC (list 'Lsyl 'bkK_sndC (list 'Lsyl 'bkK_atJ nmz))) sig0))
						(s1n
							(list 'mEqTrd (list 'mEqTrd (list 'opsSym sgn) sg0)
								(list 'opsSym (list 'Lsyl '(bi1i ir_emptyCz) zn))))
						(veqn
							(list 'mEqTrd veq (list 'Lsyl 'bkK_fstC (list 'Lsyl 'bkK_atJ (list 'opsSym nmz)))))
						(vv1 (list 'mEqTrd veqn bvn))
						(xblk (list 'mEqTrd xb (list 'sylc 'ir_pairEq (list 'opsSym vv1) '(La1i mEqId))))
						(blk
							(list 'mpbid (list 'Lsyl 'irt_elCong xblk)
								(list 'Lsyl '(bi2i bElCv) (bkK-ap 'bkK_progAt wbn nth))))
						(sns (list 'Lsyl '(bi1i mSetEq) s1n))
						(esb
							(list 'Lsyl '(!! iex s1)
								(list 'Lsyl '(!! iex b1) (list 'iand blk (list 'sylc 'irt_endTyped (list 'mpbird (list 'Lsyl 'emptyCong sns) zn) (list 'mpbird (list 'Lsyl 'opCongB sns) zw))))))
						(last (list 'mpbird (list 'sylc 'ir_lastOne zn zw) '(La1i eqid)))
						(kn (list 'mEqTrd (list 'Lsyl 'bkK_lenC sg0) (list 'Lsyl 'bkK_lenCz zn)))
						(prm
							(list '!! 'iald 'i9
								(list '!! 'iald 'x9 (list '!! 'iald 's9 (list 'exp (list 'Lmpd (list 'mpbid (list 'Lsyl 'ordLtCongR (bkK-up kn 1)) '(Lsyl anr anr)) (list 'Lsyl 'absurd '(Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr))))))))))
						(ent (bkK-ap 'bk_enterBlock src wbn veqn zv '(La1i bk_reachRefl) esb last prm)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23)
						`(exp
							(Lmpd anr
								(!! opsElim v (!! opsElim e (!! opsElim n (exp (Lmpd (Lsyl anl (Lsyl anl (Lmpd ,(wbnd 0) (Lsyl (!! eal n) (Lsyl anl (Lsyl anr ,(srcd 0))))))) (!! opsElim v1 (!! opsElim s1 (!! opsElim b1 (exp (Lmpd ,(bkK-ap 'bk_listNth (list 'Lsyl 'anl (list 'Lsyl 'anl (srcd 1))) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (wbnd 1))) (list 'Lsyl 'anr (wbnd 1))) (!! opsElim x (exp (Lmpd (La1i (!! orderedPairExists q)) (!! opsElim q (exp (mpbid (Lsyl bkK_phCong (mEqTrd (Lsyl bkK_sumN ,nmz) (La1i bk_sumZero))) ,ent))))))))))))))))))))))
		# Registers of arguments
		(theorem F bkK_effOther ((R S J V I class))
			#"x_movEffect R S J V -> pNat I -> ~ I = J -> x_reg S I = x_reg R I"
			(bkK-exp 3
				(list '!! 'opsUseNat 'y (bkK-pj 2 3)
					(list 'mEqTrd '(Lsyl x_atCong (opsSym anrr))
						(list 'mEqTrd
							(bkK-mp (list 'Lsyl '(!! eal y) (list 'Lsyl 'anr (list 'Lsyl (bkK-pj 1 3) 'anl))) (list 'mtbird '(Lsyl Teqeq1 anrr) (list 'Lsyl (bkK-pj 3 3) 'anl)))
							'(Lsyl x_atCong anrr))))))
		(theorem F bkK_natFin ((n set)) #"pNat n -> finiteNat n"
			'(!! eex y @ mpbid (Lsyl bFin @ Lsyl (bi1i mSetEq) anr) anl))
		# Some word type of index `N`
		(def F local bkK_tyW ((L J M N class) (dummy t set)) wff #"E. t (bk_ty L J M N t /\ bk_wordTy t)")
		(theorem F bkK_wordTyC ((T U class)) #"T = U -> (bk_wordTy T <-> bk_wordTy U)"
			'(oreqd Teqeq1 Teqeq1))
		(theorem F bkK_tyWI ((L J M T class) (g set) (bound n set))
			#"bk_tyEnv L J M g -> word_below (pAdd (bk_k L J) M) n -> bk_ty L J M n T -> bk_wordTy T -> pNat M -> bkK_tyW L J M n"
			(mm1-proof
				(let* ((g (lambda (i) (bkK-up (bkK-pj i 5) 2))))
					(refine
						(bkK-exp 5
							(list 'Lmpd (list 'Lmpd (bkK-pj 2 5) (list 'Lsyl '(!! eal n) (bkK-pj 1 5)))
								(list '!! 'opsElim 'x (list 'impd (list 'exp (list '!! 'opsElim 't (list 'exp (list 'Lsyl '(!! iex t) (list 'iand '(Lsyl anl anr) (list 'mpbird (list 'Lsyl 'bkK_wordTyC (bkK-ap 'bk_tyFun (g 5) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g 2))) '(Lsyl anl anr) (g 3))) (g 4)))))))))))))))
		# Index `n` of argument `X` sits in slot `d` (a value register)
		(def F local bkK_slotEx ((L J M X T class) (dummy d n set)) wff
			#"E. n E. d ((X = bk_num n /\ (word_below (pAdd (bk_k L J) M) n /\ bk_ty L J M n T)) /\ (pAdd (pAdd d n) u1 = pAdd (bk_k L J) M /\ (pNat d /\ paLT d (Tb1 (Tb1 (Tb0 u1))))))")
		(theorem F bkK_slotExI ((L class) (j m x set) (T class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_arg L j m x T -> bkK_slotEx L j m x T"
			(mm1-proof
				(let*
					((km `(sylc pAddNat (La1i pTheNat) (Lsyl indNatCv (Lsyl anl ,(bkK-up (bkK-pj 3 4) 3)))))
						(xnum '(Lsyl anl (Lsyl anr (Lsyl anl anl))))
						(lt '(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anl)))))
						(ty '(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anl anl)))))
						(nd '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))) (eqd '(Lsyl anr (Lsyl anr anl)))
						(ne '(Lsyl indNatCv (Lsyl anl anr))) (eqe '(Lsyl anr anr))
						(nn (bkK-ap 'bk_ltNat km lt))
						(s1 (lambda (x) (list 'mEqTrd '(La1i (Taddeq2 Tb10)) (list 'Dadd12 x))))
						(eqS
							(list 'mEqTrd (list 'Daddass nd nn '(La1i tu1))
								(list 'mEqTrd (list 'Lsyl 'Taddeq2 (s1 nn)) (list 'mEqTrd (list 'Daddcom nd (list 'Lsyl 'pSuccNat nn)) eqd))))
						(m1 (list 'mEqTrd (list 'opsSym (s1 (list 'sylc 'pAddNat nd nn))) eqS))
						(ltm
							(list 'word_ltI (list 'sylc 'pAddNat nn ne)
								(list 'mEqTrd (list 'opsSym (list 'Daddass (list 'Lsyl 'pSuccNat (list 'Lsyl 'pSuccNat nd)) nn ne)) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'DaddS1 (list 'Lsyl 'pSuccNat nd) nn)) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tsuceq (list 'DaddS1 nd nn))) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tsuceq m1)) eqe))))))
						(lt11
							(list 'mpbid (list 'sylc 'ordSucc nd (list 'La1i (bkK-nat 11)))
								(list 'mpbird (list 'La1i (list 'ordLtCongR (bkK-suc 11))) ltm))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
						(bkK-exp 4
							(list 'Lmpd (bkK-pj 4 4)
								(list '!! 'opsElim 'n (list 'exp (list 'Lmpd '(Lsyl anl (Lsyl anr anr)) (list '!! 'opsElim 'd (list 'exp (list 'Lmpd (bkK-up (bkK-ap 'bk_fitAt (bkK-pj 1 4) (bkK-pj 2 4) (bkK-pj 3 4)) 2) (list '!! 'opsElim 'e (list 'exp (list 'Lsyl '(!! iex n) (list 'Lsyl '(!! iex d) (list 'iand (list 'iand xnum (list 'iand (list 'iand (list 'Lsyl 'bkK_natFin nn) lt) ty)) (list 'iand eqS (list 'iand nd lt11)))))))))))))))))))
		# The register of a word argument holds its value
		(theorem F bkK_argReg ((L class) (j m x g r set) (T class) (bound c set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_arg L j m x T -> bk_tyEnv L j m g -> bk_regEnv L j m g r -> bk_wordTy T -> ir_look g x c -> (pNat (bk_regOf (bk_k L j) m x) /\ paLT (bk_regOf (bk_k L j) m x) u10) /\ x_reg r (bk_regOf (bk_k L j) m x) = c"
			(mm1-proof
				(let*
					((g (lambda (i) (bkK-up (bkK-pj i 8) 1))) (xnum '(Lsyl anl (Lsyl anl anr)))
						(wbn '(Lsyl anl (Lsyl anr (Lsyl anl anr))))
						(tyn '(Lsyl anr (Lsyl anr (Lsyl anl anr)))) (eqS '(Lsyl anl (Lsyl anr anr)))
						(nd '(Lsyl anl (Lsyl anr (Lsyl anr anr))))
						(lt11 '(Lsyl anr (Lsyl anr (Lsyl anr anr))))
						(nn (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbn)))
						(nm (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (g 3))))
						(reg (bkK-ap 'bk_regOfSlot '(La1i pTheNat) nm xnum nn eqS))
						(range (bkK-ap 'bk_regRange nd lt11))
						(val
							(bkK-mp
								(list 'Lsyl '(!! eal d) (list 'Lsyl '(!! eal c) (list 'Lsyl '(!! eal n) (g 6))))
								wbn (list 'mpbid (list 'sylc 'bk_lookNth nn xnum) (g 8)) eqS
								(bkK-ap 'bkK_tyWI (g 5) wbn tyn (g 7) nm))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						(bkK-exp 8
							(list 'Lmpd
								(bkK-ap 'bkK_slotExI (bkK-pj 1 8) (bkK-pj 2 8) (bkK-pj 3 8) (bkK-pj 4 8))
								(list '!! 'opsElim 'n (list '!! 'opsElim 'd (list 'exp (list 'iand (list 'iand (list 'mpbird (list 'Lsyl 'bNatCong reg) (list 'Lsyl 'anl range)) (list 'mpbird (list 'Lsyl 'word_ltCongL reg) (list 'Lsyl 'anr range))) (list 'mEqTrd (list 'Lsyl 'x_atCong reg) val)))))))))))
		# The entry `mov rax, 0` leads to the first phase of block 0
		(theorem F bk_stepEntry ((L class) (c0 w tr p r t set))
			#"bk_ok L -> bk_init L c0 w -> p = x_entry -> x_state (bk_image L) p r -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkK-pj i 5))) (u2 (lambda (e) (bkK-up e 2)))
						(eff '(Lsyl anr (Lsyl anr anr))) (ie (list 'Lsyl 'bk_imageEntry (bkK-pj 1 5)))
						(a0 (list 'mpbird (list 'Lsyl 'bkK_atP (bkK-pj 3 5)) (list 'Lsyl 'anll ie)))
						(a1 (list 'mpbird (list 'Lsyl 'bkK_atP (bkK-pj 3 5)) (list 'Lsyl 'anlr ie)))
						(fi (list 'mpbird (list 'Lsyl 'bkK_fetchImmP (bkK-pj 3 5)) (list 'Lsyl 'anrl ie)))
						(bH '(La1i (orl eqcid))) (lL (list 'La1i (list 'iani 'pZeroNat (bkK-lt 0 8)))))
					(with-dummies (aux1)
						(bkK-exp 5
							(bkK-ap 'bkK_nextI (h 5) a0 '(La1i (bkK_rexNe (orl eqcid) pZeroNat))
								(bkK-ap 'a64_movILive (h 4) bH lL a0 a1 fi (h 5))
								(bkK-ap 'bkK_slotStep (h 1) `(!! iald t3 (exp (Lmpd (Lmpd anr (bi1d ,(bkK-up (bkK-ap 'a64_movINext (h 4) bH lL a0 a1 fi (h 5)) 1))) (!! eximd p3 (!! eximd r3 (exp (iand (Lsyl anl anr) (iand ,(bkK-ap 'a64_movIState (u2 (h 4)) (u2 bH) (u2 lL) (u2 fi) eff) (iand (mEqTrd (Lsyl anl (Lsyl anr anr)) (mEqTrd (Lsyl Taddeq1 ,(u2 (h 3))) (La1i bk_entryNext))) ,(bkK-ap 'bkK_entryPh (list 'Lsyl 'anl (u2 (h 1))) (u2 (h 2)))))))))))))))))))
		# The padding of slot `K` is NOPs from offset `J` on
		(def F local bkK_nops ((E J class) (dummy i set)) wff
			#"A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at E i = bk_nopB)")
		(theorem F bkK_nopAt ((E J I class))
			#"bkK_nops E J -> pNat I -> ~ paLT I J -> paLT I bk_ten -> x_at E I = bk_nopB"
			(bkK-exp 4
				`(!! opsUseNat x ,(bkK-pj 2 4)
					(mEqTrd (Lsyl x_atCong (opsSym anrr))
						,(bkK-mp `(Lsyl (!! eal x) (Lsyl ,(bkK-pj 1 4) anl)) '(Lsyl indNatCv anrl)
							`(mtbird (Lsyl word_ltCongL anrr) (Lsyl ,(bkK-pj 3 4) anl))
							`(mpbird (Lsyl word_ltCongL anrr) (Lsyl ,(bkK-pj 4 4) anl)))))))
		(theorem F bkK_nopSucc ((E J class) (bound i set))
			#"A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at E i = bk_nopB) -> A. i (pNat i -> ~ paLT i (ms J) -> paLT i bk_ten -> x_at E i = bk_nopB)"
			'(alimi @ exp @ exp @ exp @ Lmpd anr @ Lmpd
				(mtd (Lsyl anr anl) @ exp @ word_cmpLtStep (Lsyl anr @ Lsyl anl @ Lsyl anl anl) anr) @ Lmpd
				(Lsyl anr @ Lsyl anl anl) @ Lsyl anl @ Lsyl anl anl))
		# The NOP padding of slot `k` falls through to slot `k + 1`
		(theorem F bk_stepPad ((L class) (c0 w tr p r t k j set) (bound i set))
			#"bk_ok L -> bk_init L c0 w -> pNat k -> paLT k (bk_total L) -> pNat j -> paLT j bk_ten -> p = pAdd (bk_addr k) j -> bytes_seq (x_at (bk_E L) k) bk_ten -> A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (bk_E L) k) i = bk_nopB) -> bk_ph L c0 (ms k) r -> x_state (bk_image L) p r -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkK-pj i 12)))
						(oct
							(bkK-ap 'bkK_nopAt (bkK-pj 9 12) (bkK-pj 5 12)
								(list 'Lsyl 'ordIrrefl (bkK-pj 5 12)) (bkK-pj 6 12)))
						(a0
							`(mpbid (Lsyl bkK_atB ,oct)
								(mpbird (Lsyl bkK_atP ,(bkK-pj 7 12)) ,(bkK-ap 'bk_imageAt (bkK-pj 1 12) (bkK-pj 3 12) (bkK-pj 4 12) (bkK-pj 8 12) (bkK-pj 5 12) (bkK-pj 6 12)))))
						(g (lambda (i) (bkK-up (bkK-pj i 12) 3))) (x '(Lsyl anr anl))
						(r3 (list 'Lsyl 'anl (list 'Lsyl 'anr x)))
						(sj (list 'mEqTrd '(La1i (Taddeq2 Tb10)) (list 'Dadd12 (g 5))))
						(eqP
							(list 'mEqTrd
								(list 'mEqTrd (list 'Lsyl 'anr (list 'Lsyl 'anr x)) (list 'Lsyl 'Taddeq1 (g 7)))
								(list 'mEqTrd (list 'Daddass (list 'Lsyl 'bk_addrNat (g 3)) (g 5) '(La1i tu1)) (list 'Lsyl 'Taddeq2 sj))))
						(ph (list 'mpbid (list 'Lsyl 'bkK_phR (list 'opsSym r3)) (g 10)))
						(eT
							(list 'mEqTrd eqP
								(list 'mEqTrd '(Lsyl Taddeq2 anr) (list 'opsSym (list 'Lsyl 'bk_addrSucc (g 3))))))
						(ltT (bkK-ap 'bkK_phLt (list 'Lsyl 'anl (g 1)) (g 10)))
						(st
							(lambda (e w)
								(bkK-ap 'bkK_stateMv r3 (g 11) (list 'mpbird (list 'Lsyl 'hWordCong e) w)))))
					(refine
						(bkK-exp 12
							(bkK-ap 'bkK_nextI (h 12) a0 (list 'La1i (bkK-ne 144 15))
								(bkK-ap 'a64_nopLive (h 11) a0 (h 12))
								`(!! iald t3 (exp (Lmpd (Lmpd anr (bi1d ,(bkK-up (bkK-ap 'a64_nopNext (h 11) a0 (h 12)) 1))) (!! opsElim p3 (!! opsElim r3 (exp (Lmpd ,(bkK-ap 'ordSuccBound (bkK-up (h 5) 2) (bkK-up (h 6) 2)) (eord (exp ,(bkK-ap 'bkK_invAt (list 'Lsyl 'pSuccNat (g 3)) (list 'Lsyl 'anl x) (st eT (bkK-ap 'bkK_addrPh (g 1) (g 10))) eT ph)) (exp ,(bkK-ap 'bkK_invPad (g 3) (g 4) (list 'Lsyl 'pSuccNat (g 5)) 'anr (list 'Lsyl 'anl x) (st eqP (bkK-ap 'bk_addrWord (g 1) (g 3) (g 4) (g 8) (list 'Lsyl 'pSuccNat (g 5)) 'anr)) eqP (g 8) (list 'Lsyl 'bkK_nopSucc (g 9)) ph))))))))))))))))
		# Phase construction
		(define bkK-P
			(mm1-fix-variadic
				(lambda (bkK-P %args)
					(let* ((path (list-tail %args 0)))
						(foldl path 'Lid (lambda (acc d) (list 'Lsyl (if (equal? d 'l) 'anl 'anr) acc)))))))
		(theorem F bkK_add1 ((X class)) #"pNat X -> pAdd X u1 = ms X"
			'(mEqTrd (La1i (ax_mp (ax_mp wrW_s0 Teqcom) Taddeq2))
				(mEqTrd (sylc pAddS Lid (La1i pZeroNat)) (Lsyl Tsuceq pAdd0))))
		(theorem F bkK_idxCong ((L J M Q R class)) #"Q = R -> bk_idx L J M Q = bk_idx L J M R"
			'(Lsyl Taddeq2 Taddeq2))
		# The slot of phase `q + D`
		(theorem F bkK_idxAdd
			((G wff) (L class) (j m q set) (D Q class) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> pNat q") (hD #"G -> pNat D") (he #"G -> pAdd q D = Q"))
			#"G -> bk_idx L j m Q = pAdd (bk_idx L j m q) D"
			(mm1-proof
				(let* ((u (lambda (h) (list 'Lsyl h 'anl))))
					(refine
						`(!! opsUseNat d hD
							(mEqTrd (Lsyl bkK_idxCong (mEqTrd (opsSym ,(u 'he)) (Lsyl Taddeq2 (opsSym anrr))))
								(mEqTrd ,(bkK-ap 'bk_idxPlus (u 'hsrc) (u 'hj) (u 'hm) (u 'hq) '(Lsyl indNatCv anrl)) (Lsyl Taddeq2 anrr))))))))
		# Bank `r` in phase `q` of node `m` of block `j`
		(theorem F bkK_phI
			((bound j m q x x1 a1 x2 a2 set) (G (wff j m q x x1 a1 x2 a2)) (L class) (c0 r set)
				(hk #"G -> pNat (bk_idx L j m q)") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hph
					#"G -> (bk_phOp L c0 j m q r \/ bk_phExit L c0 j m q r) \/ (bk_phJmp L c0 j m (bk_node L j m) mz q r \/ (bk_phBr L c0 j m q r \/ E. x E. x1 E. a1 E. x2 E. a2 (bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ (bk_phJmp L c0 j m (ir_jmp x1 a1) u2 q r \/ bk_phJmp L c0 j m (ir_jmp x2 a2) (pAdd u2 (bk_jsz a1)) q r))))"))
			#"G -> bk_ph L c0 (bk_idx L j m q) r"
			'(!! opsUseNat k hk @ mpbid (Lsyl bkK_phCong anrr) @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
				(iand anrr @ iand (Lsyl hj anl) @ iand (Lsyl hm anl) (Lsyl hq anl)) (Lsyl hph anl)))
		# Exit: the source side
		(theorem F bkK_upCong ((a b u set)) #"a =s b -> (upair a a u <-> upair b b u)"
			'(!! aleqd aux1 @ bieq2d @ oreqd eqeq2 eqeq2))
		(theorem F bkK_xCong ((o r u set)) #"r =s u -> (yX o r <-> yX o u)"
			'(!! exeqd aux1 @ aneq2d @ !! exeqd aux2 @ aneq1d bkK_upCong))
		(theorem F bkK_exitCong ((V class) (o r u set)) #"r =s u -> (yExit V o r <-> yExit V o u)"
			'(oreqd (oreqd (aneqd wNumCong bkK_xCong) (aneqd wNumCong bkK_xCong))
				(aneq1d @ aneqd (noteqd wNumCong) (noteqd wNumCong))))
		(theorem F bkK_exitsCong ((L class) (c0 a b set)) #"a =s b -> (bk_exits L c0 a <-> bk_exits L c0 b)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ aneq2d bkK_exitCong))
		# A run of block `j` entered at `c` is the outcome of its start state
		(theorem F bkK_runBlk
			((G wff) (L class) (j v e c S b s o set) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hv #"G -> v = bk_bv L j") (hS #"G -> S = bk_sig L j")
				(hb #"G -> b = bk_body L j") (hc #"G -> zOp v e c")
				(ht #"G -> ir_typed word_V (bk_prog L) e S") (hs #"G -> ir_start b e s")
				(ho #"G -> ir_out word_V (bk_prog L) s o"))
			#"G -> yRun (bk_mach L) c o"
			(mm1-proof
				(let*
					((bi (bkK-ap 'bk_blockIn 'hsrc 'hj))
						(mem
							`(mpbird (Lsyl irt_elCong (sylc ir_pairEq hv (sylc ir_pairEq hS hb)))
								(Lsyl anl ,bi)))
						(u
							`(Lmpd (mpbid (Lsyl irt_elCong (sylc ir_pairEq (Lsyl hv anl) (La1i mEqId))) anr)
								(Lsyl eal (Lsyl eal (Lsyl anr (Lsyl ,bi anl))))))
						(uniq
							`(!! iald S2
								(!! iald b2 (exp (iand (mEqTrd (Lsyl anl ,u) (opsSym (Lsyl hS anl))) (mEqTrd (Lsyl anr ,u) (opsSym (Lsyl hb anl))))))))
						(valid '(Lsyl anr (Lsyl anr (Lsyl anr hsrc)))))
					(with-dummies (aux1 aux2 aux3 aux4) `(mpbird ,(bkK-ap 'bk_runIff valid mem uniq 'hc 'ht 'hs) ho)))))
		# The source at `exit x` with the value `c` of `x` exits with status `c`
		(theorem F bkK_srcExit
			((G wff) (L T class) (c0 j g s x c set) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hat #"G -> bk_srcAt L c0 j T g s")
				(hT #"G -> T = ir_exit x") (hlk #"G -> ir_look g x c"))
			#"G -> bk_exits L c0 c"
			(mm1-proof
				(let*
					((P (lambda (path) (mm1-apply-spread bkK-P path)))
						(gh (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l 'l))))
						(x1 (lambda (path) (mm1-apply-spread bkK-P (bkK-app '(l l l l r) path))))
						(x2 (lambda (path) (mm1-apply-spread bkK-P (bkK-app '(l l l r) path))))
						(in (lambda (path) (mm1-apply-spread bkK-P (bkK-app '(r) path))))
						(outS
							(list 'mpbird
								(bkK-ap 'bk_srcExit (in '(l l)) (in '(l r)) (gh 'hlk) (list 'mEqTrd (in '(r l)) (gh 'hT)) (in '(r r)))
								(bkK-P 'l 'l 'l 'l 'l 'r)))
						(out0 (list 'Lmpd outS (list 'Lsyl 'eal (bkK-P 'l 'r))))
						(run
							(list 'bkK_runBlk (gh 'hsrc) (gh 'hj) (x1 '(l l)) (x2 '(l l)) (x2 '(r l))
								(x1 '(l r)) (x2 '(l r)) (x2 '(r r)) out0)))
					(refine
						`(Lmpd (La1i progress_exit)
							(!! opsElim o1
								(exp (Lmpd (Lsyl hat anl) (!! opsElim v (!! opsElim e (!! opsElim cb (!! opsElim S (!! opsElim b (!! opsElim s0 (!! opsElim w0 (impd (exp (impd (exp (impd (exp (impd (com23 (exp (!! opsElim z (!! opsElim n (!! opsElim t (exp (Lsyl iex (Lsyl iex (iand (iand ,(x1 '(r)) ,run) ,(bkK-P 'l 'l 'l 'l 'l 'r))))))))))))))))))))))))))))))))
		# A one-bit argument value is 0 or 1
		(theorem F bkK_valW1
			((G wff) (L J M class) (g x c set) (harg #"G -> bk_arg L J M x (ir_tWord ir_w1)")
				(hty #"G -> bk_tyEnv L J M g") (hlk #"G -> ir_look g x c") (hK #"G -> pNat (bk_k L J)")
				(hM #"G -> pNat M"))
			#"G -> word_below word_mod1 c"
			(mm1-proof
				(let*
					((pKM '(sylc pAddNat (Lsyl hK anl) (Lsyl hM anl))) (nlt (bkK-P 'r 'r 'l))
						(nty (bkK-P 'r 'r 'r)) (xn (bkK-P 'r 'l)) (pn (bkK-ap 'bk_ltNat pKM nlt))
						(tyAt
							(list 'Lmpd (list 'iand (list 'Lsyl 'bkK_natFin pn) nlt)
								'(Lsyl (!! eal n) (Lsyl hty anl)))) (c1 (lambda (h) (list 'Lsyl h 'anll)))
						(teq (bkK-ap 'bk_tyFun (c1 '(Lsyl hM anl)) (c1 pn) '(Lsyl anl anr) (c1 nty)))
						(wbx (list 'mpbid (list 'Lsyl 'bk_valW1 teq) '(Lsyl anr anr)))
						(nthc (list 'mpbid (c1 (bkK-ap 'bk_lookNth pn xn)) '(Lsyl hlk an3l)))
						(eq (list 'sylc 'bk_nthFun (bkK-P 'l 'r) nthc)))
					(refine
						`(!! opsUse n harg
							(Lmpd ,tyAt
								(!! opsElim x2 (impd (exp (!! opsElim t (exp (iand (mpbid (Lsyl finiteCEq (Lsyl (bi1i mSetEq) ,eq)) (Lsyl anl ,wbx)) (mpbid (Lsyl word_ltCongL ,eq) (Lsyl anr ,wbx))))))))))))))
		(theorem F bkK_bit01 ((c set)) #"word_below word_mod1 c -> c = mz \/ c = u1"
			(let* ((pc '(Lsyl indNatCv anl)))
				`(Lmpd (sylc ordSuccBound ,pc anr)
					(eord
						(exp
							(orrd
								(mpbid (sylc pPeano2 (Lsyl ,pc anl) (La1i tu1)) (mEqTrd anr (La1i (ax_mp wrW_s1 Teqcom))))))
						(exp
							(orld
								(sylc ordLtOne (Lsyl ,pc anl) (mpbird (La1i (ax_mp wrW_s0 ordLtCongR)) (mpbid (sylc ordSucc (Lsyl ,pc anl) (La1i tu1)) (mpbird (La1i (ax_mp wrW_s1 ordLtCongR)) anr))))))))))
		(theorem F bkK_exitStepC ((M P Q R S B C class))
			#"P = Q -> R = S -> B = C -> (x_exitStep M P R B <-> x_exitStep M Q S C)"
			'(exp @ exp @ aneqd
				(aneqd
					(aneqd (aneqd (Lsyl wrW_fetchCong anll) (Lsyl bkK_fetchAtP anll))
						(aneqd (Lsyl Teqeq1 @ Lsyl wrW_byteCong anll) (Lsyl Teqeq2 @ Lsyl bkK_codeAtP anll)))
					(Lsyl Teqeq1 @ Lsyl bkK_atM anlr))
				(aneqd (Teqeqd (Lsyl bkK_atM anlr) anr) (oreqd (Lsyl Teqeq1 anr) (Lsyl Teqeq1 anr)))))
		# Some configuration of `t` makes the Linux `exit` call
		(def F local bkK_exs ((M class) (tr t set) (dummy b p r set)) wff
			#"E. p E. r E. b (a64_cfg p r tr t /\ x_exitStep M p r b)")
		(theorem F bkK_exEx ((M class) (p r c tr t set))
			#"a64_cfg p r tr t /\ x_exitStep M p r c -> bkK_exs M tr t"
			(mm1-proof
				(let*
					((ep '(Lsyl eqcom (Lsyl anr anll))) (er '(Lsyl eqcom (Lsyl anr anl)))
						(eb '(Lsyl eqcom anr)) (h 'an3l))
					(refine
						`(!! opsUse p1 (La1i (!! ax_6 p1))
							(!! opsUse r1 (La1i (!! ax_6 r1))
								(!! opsUse b1 (La1i (!! ax_6 b1)) (Lsyl iex (Lsyl iex (Lsyl iex (iand (mpbid (Lsyl a64c_cfgR ,er) (mpbid (Lsyl a64c_cfgP ,ep) (Lsyl anl ,h))) (mpbid ,(bkK-ap 'bkK_exitStepC `(Lsyl (bi2i mSetEq) ,ep) `(Lsyl (bi2i mSetEq) ,er) `(Lsyl (bi2i mSetEq) ,eb)) (Lsyl anr ,h)))))))))))))
		# Exit: the phases
		(theorem F bkK_insX0 ((L J M Q class) (bound x set))
			#"bk_node L J M = ir_exit x -> Q = mz -> bk_ins L J M Q (bk_eMovR (bk_regOf (bk_k L J) M x) x_rdi)"
			(mm1-proof
				(let* ((xe '(Lsyl (bi2i mSetEq) (Lsyl eqcom anr))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
						`(exp
							(!! opsUse x9 (La1i (!! ax_6 x9))
								(Lsyl orl (Lsyl orl (Lsyl orr (Lsyl iex (iand (mEqTrd (Lsyl anl anl) (sylc ir_pairEq (La1i mEqId) ,xe)) (Lsyl orl (Lsyl orl (iand (Lsyl anr anl) (bkC_movR (bkC_regOf ,xe) (La1i mEqId))))))))))))))))
		(theorem F bkK_insX1 ((L J M Q class) (bound x set))
			#"bk_node L J M = ir_exit x -> Q = u1 -> bk_ins L J M Q (bk_eMovI x_rax x_exitNr)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				'(exp @ Lsyl orl @ Lsyl orl @ Lsyl orr @ Lsyl iex @ iand anl @ Lsyl orl @ Lsyl orr @ iand anr
					(La1i mEqId))))
		(theorem F bkK_insX2 ((L J M Q class) (bound x set))
			#"bk_node L J M = ir_exit x -> Q = u2 -> bk_ins L J M Q bk_eSys"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				'(exp @ Lsyl orl @ Lsyl orl @ Lsyl orr @ Lsyl iex @ iand anl @ Lsyl orr @ iand anr
					(La1i mEqId))))
		# The `syscall` slot `K` at rip `p`
		(theorem F bkK_sysAt
			((G wff) (L K class) (p set) (hok #"G -> bk_ok L") (hk #"G -> pNat K")
				(hkl #"G -> paLT K (bk_total L)") (hE #"G -> x_at (bk_E L) K = bk_eSys")
				(hp #"G -> p = bk_addr K"))
			#"G -> x_sysPrefix (bk_image L) p"
			(let*
				((at (lambda (nj lj) (bkK-ap 'bkK_slotAt 'hok 'hk 'hkl 'hE '(La1i bk_eSysSeq) nj lj)))
					(vals (list 'bk_e2At '(anli wrCode_byteEsc) (bkK-nat 5)))
					(a0 (at '(La1i pZeroNat) '(La1i wrW_m0))) (a1 (at '(La1i tu1) '(La1i wrW_m1)))
					(e0 '(mEqTrd (La1i bk_addrZero) (opsSym hp))) (e1 '(Lsyl Taddeq1 (opsSym hp))))
				(list 'iand
					(list 'iand (list 'mpbid `(Lsyl wrW_fetchCong ,e0) (list 'Lsyl 'anl a0))
						(list 'mpbid `(Lsyl wrW_fetchCong ,e1) (list 'Lsyl 'anl a1)))
					(list 'iand
						(list 'mEqTrd `(Lsyl wrW_byteCong (opsSym ,e0))
							(list 'mEqTrd (list 'Lsyl 'anr a0) (list 'La1i (list 'anli vals))))
						(list 'opsSym
							(list 'mEqTrd `(Lsyl wrW_byteCong (opsSym ,e1))
								(list 'mEqTrd (list 'Lsyl 'anr a1) (list 'La1i (list 'anri vals)))))))))
		(define (bkK-exNext Q2 qv lt cases)
			(let*
				((g (lambda (h) (list 'Lsyl h 'anll))) (pq '(Lsyl indNatCv (Lsyl anl hq)))
					(src '(Lsyl anl hok)) (pidx `(Lsyl anl ,(bkK-ap 'bk_idxLt src 'hj 'hm 'hq)))
					(q2v (list 'mEqTrd 'anrr (list 'mEqTrd (list 'Lsyl 'Tsuceq (g qv)) (list 'La1i Q2))))
					(idxEq
						(list 'bkK_idxAdd (g src) (g 'hj) (g 'hm) (g pq) '(La1i tu1)
							(list 'mEqTrd (list 'Lsyl 'bkK_add1 (g pq)) '(opsSym anrr))))
					(msEq (list 'mEqTrd (list 'opsSym (list 'Lsyl 'bkK_add1 (g pidx))) (list 'opsSym idxEq)))
					(pidx2
						(list 'mpbird (list 'Lsyl 'bNatCong idxEq) (list 'sylc 'pAddNat (g pidx) '(La1i tu1))))
					(hq2
						(list 'iand 'anrl
							(list 'mpbird (list 'Lsyl 'word_ltCongL q2v)
								(list 'mpbird (list 'Lsyl 'ordLtCongR (g '(Lsyl bk_sizeExit hnode))) (list 'La1i lt)))))
					(phx
						(list 'Lsyl 'iex
							(list 'Lsyl 'iex
								(list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (list 'iand (g 'hnode) (g 'henv)) (list 'iand (g 'hlk) (cases q2v)))))))))
				(list '!! 'opsUseNat 'q2 (list 'Lsyl 'pSuccNat (list 'Lsyl pq 'anl))
					(list 'mpbird (list 'Lsyl 'bkK_phCong msEq)
						(list 'bkK_phI pidx2 (g 'hj) (g 'hm) hq2 (list 'orld (list 'orrd phx)))))))
		(define (bkK-exNext%m Q2 qv lt cases)
			(mm1-lazy
				(let ((g (lambda (h) (list 'Lsyl h 'anll))))
					(let ((pq '(Lsyl indNatCv (Lsyl anl hq))))
						(let ((src '(Lsyl anl hok)))
							(let ((pidx `(Lsyl anl ,(bkK-ap 'bk_idxLt src 'hj 'hm 'hq))))
								(let ((q2v (list 'mEqTrd 'anrr (list 'mEqTrd (list 'Lsyl 'Tsuceq (g qv)) (list 'La1i Q2))))) (let ((idxEq (list 'bkK_idxAdd (g src) (g 'hj) (g 'hm) (g pq) '(La1i tu1) (list 'mEqTrd (list 'Lsyl 'bkK_add1 (g pq)) '(opsSym anrr))))) (let ((msEq (list 'mEqTrd (list 'opsSym (list 'Lsyl 'bkK_add1 (g pidx))) (list 'opsSym idxEq)))) (let ((pidx2 (list 'mpbird (list 'Lsyl 'bNatCong idxEq) (list 'sylc 'pAddNat (g pidx) '(La1i tu1))))) (let ((hq2 (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL q2v) (list 'mpbird (list 'Lsyl 'ordLtCongR (g '(Lsyl bk_sizeExit hnode))) (list 'La1i lt)))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call cases q2v) (lambda (%v1) (tac-return (list 'iand (g 'hlk) %v1)))) (lambda (%v2) (tac-return (list 'iand (list 'iand (g 'hnode) (g 'henv)) %v2)))) (lambda (%v3) (tac-return (list 'Lsyl 'iex %v3)))) (lambda (%v4) (tac-return (list 'Lsyl 'iex %v4)))) (lambda (%v5) (tac-return (list 'Lsyl 'iex %v5)))) (lambda (%v6) (tac-return (list 'Lsyl 'iex %v6)))) (lambda (phx) (tac-return (list '!! 'opsUseNat 'q2 (list 'Lsyl 'pSuccNat (list 'Lsyl pq 'anl)) (list 'mpbird (list 'Lsyl 'bkK_phCong msEq) (list 'bkK_phI pidx2 (g 'hj) (g 'hm) hq2 (list 'orld (list 'orrd phx)))))))))))))))))))
		(theorem F bkK_exit0
			((bound j m q x g s c set) (G (wff j m q x g s c)) (L class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hnode #"G -> bk_node L j m = ir_exit x") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hlk #"G -> ir_look g x c") (hqv #"G -> q = mz") (hre #"G -> bk_regEnv L j m g r")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(hE (bkK-ap 'bk_EAt src 'hj 'hm 'hq '(sylc bkK_insX0 hnode hqv)))
						(ar
							(bkK-ap 'bkK_argReg src 'hj 'hm (bkK-ap 'bk_exitArg src 'hj 'hm 'hnode)
								'(Lsyl anl (Lsyl anr henv)) 'hre '(La1i (ax_mp eqcid orl)) 'hlk))
						(cases
							(lambda (q2v)
								(list 'Lsyl 'orl (list 'Lsyl 'orr (list 'iand q2v (list 'mEqTrd '(Lsyl anl (Lsyl anr anl)) (list 'Lsyl 'anr (list 'Lsyl ar 'anll))))))))
						(kmov (list '!! 'iald 'r2 (list 'exp (bkK-exNext 'wrW_s0 'hqv (bkK-lt 1 3) cases)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						(bkK-ap 'bkK_movR 'hok (list 'Lsyl 'anl il) (list 'Lsyl 'anr il) hE
							(list 'Lsyl 'anl (list 'Lsyl 'anl ar)) (list 'Lsyl 'anr (list 'Lsyl 'anl ar))
							(list 'La1i (bkK-nat 7)) (list 'La1i (bkK-lt 7 16)) 'hp 'hst 'hcfg kmov)))))
		(theorem F bkK_exit1
			((bound j m q x g s c set) (G (wff j m q x g s c)) (L class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hnode #"G -> bk_node L j m = ir_exit x") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hlk #"G -> ir_look g x c") (hqv #"G -> q = u1") (hdi #"G -> x_reg r x_rdi = c")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(hE (bkK-ap 'bk_EAt src 'hj 'hm 'hq '(sylc bkK_insX1 hnode hqv)))
						(eff '(Lsyl anr anl))
						(cases
							(lambda (q2v)
								(list 'Lsyl 'orr (list 'iand q2v (list 'iand (list 'mEqTrd (bkK-ap 'bkK_effOther eff (list 'La1i (bkK-nat 7)) (list 'La1i (bkK-ne 7 0))) '(Lsyl hdi anll)) (list 'Lsyl 'anl eff))))))
						(kmov (list '!! 'iald 'r2 (list 'exp (bkK-exNext 'wrW_s1 'hqv (bkK-lt 2 3) cases))))
						(lt60
							(list 'ax_mp 'word_bound256w64
								(list 'ax_mp (bkK-lt 60 256) (list 'ax_mp (bkK-nat 60) 'ordTrans)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						(bkK-ap 'bkK_movI 'hok (list 'Lsyl 'anl il) (list 'Lsyl 'anr il) hE '(La1i pZeroNat)
							(list 'La1i (bkK-lt 0 16)) (list 'La1i (bkK-nat 60)) (list 'La1i lt60) 'hp 'hst
							'hcfg kmov)))))
		(theorem F bkK_exit2
			((bound j m q x g s c set) (G (wff j m q x g s c)) (L class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hnode #"G -> bk_node L j m = ir_exit x") (henv #"G -> bk_env L c0 j m (bk_node L j m) g s")
				(hlk #"G -> ir_look g x c") (hqv #"G -> q = u2") (hdi #"G -> x_reg r x_rdi = c")
				(hax #"G -> x_reg r x_rax = x_exitNr") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(hE (bkK-ap 'bk_EAt src 'hj 'hm 'hq '(sylc bkK_insX2 hnode hqv)))
						(sys (list 'bkK_sysAt 'hok (list 'Lsyl 'anl il) (list 'Lsyl 'anr il) hE 'hp))
						(wb
							(list 'bkK_valW1 (bkK-ap 'bk_exitArg src 'hj 'hm 'hnode)
								'(Lsyl anl (Lsyl anr henv)) 'hlk '(La1i pTheNat)
								'(Lsyl indNatCv (Lsyl anl hm))))
						(xs (list 'iand (list 'iand sys 'hax) (list 'iand 'hdi (list 'Lsyl 'bkK_bit01 wb))))
						(noE (bkK-ap 'a64_exitNoNext sys 'hax 'hcfg)) (g3 (lambda (h) (list 'Lsyl h 'anll)))
						(inj (list 'sylc 'a64_cfgInj (g3 'hcfg) '(Lsyl anr anl)))
						(beq
							(list 'mEqTrd '(opsSym (Lsyl anl (Lsyl anr anr)))
								(list 'mEqTrd (list 'Lsyl 'bkK_atM (list 'opsSym (list 'Lsyl 'anrl inj))) (g3 'hdi))))
						(ex (list 'bkK_srcExit (g3 src) (g3 'hj) (g3 '(Lsyl anl henv)) (g3 'hnode) (g3 'hlk))))
					(with-dummies (aux1 aux2)
						`(iand
							(iand (!! iald t2 (exp (sylc absurd (Lsyl ,noE anl) anr)))
								(orrd (Lsyl bkK_exEx (iand hcfg ,xs))))
							(!! iald p2
								(!! iald r2 (!! iald u (!! iald b2 (exp (exp (mpbird (Lsyl bkK_exitsCong (Lsyl (bi1i mSetEq) ,beq)) ,ex))))))))))))
		# `exit x`: rdi gets the value, rax 60, then the Linux `exit` with the source's exit status
		(theorem F bk_stepExit ((L class) (c0 w tr p r t set) (bound j m q set))
			#"bk_ok L -> bk_init L c0 w -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_phExit L c0 j m q r -> x_state (bk_image L) p r -> p = bk_addr (bk_idx L j m q) -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (list 'Lsyl (bkK-pj i 9) '(Lsyl anl anl))))
						(b (lambda (path) (list 'Lsyl (mm1-apply-spread bkK-P (bkK-app '(r) path)) 'anl)))
						(com (lambda (th) (list th (h 1) (h 3) (h 4) (h 5) (b '(l l)) (b '(l r)) (b '(r l))))))
					(refine
						(bkK-exp 9
							`(Lmpd ,(bkK-pj 6 9)
								(!! opsElim x (!! opsElim g (!! opsElim s (!! opsElim c (exp (Lmpd ,(bkK-P 'r 'r 'r) (eord (eord (exp ,(bkK-app (com 'bkK_exit0) (list '(Lsyl anl anr) '(Lsyl anr anr) (h 7) (h 8) (h 9)))) (exp ,(bkK-app (com 'bkK_exit1) (list '(Lsyl anl anr) '(Lsyl anr anr) (h 7) (h 8) (h 9))))) (exp ,(bkK-app (com 'bkK_exit2) (list '(Lsyl anl anr) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr)) (h 8) (h 9)))))))))))))))))
		# Registers outside the value slots keep the register environment
		(theorem F bkK_slotEq ((D I N class))
			#"pNat D -> pNat I -> pAdd (ms I) D = N -> pAdd (pAdd D I) u1 = N"
			'(exp @ exp @ mEqTrd (Lsyl bkK_add1 @ sylc pAddNat anll anlr) @ mEqTrd
				(opsSym @ sylc pAddS anll anlr) @ mEqTrd (Daddcom anll (Lsyl pSuccNat anlr)) anr))
		(theorem F bkK_slotLt ((D I N class)) #"pNat D -> pNat I -> pAdd (pAdd D I) u1 = N -> paLT D N"
			'(exp @ exp @ word_ltI anlr @ mEqTrd (DaddSass anll anlr) @ mEqTrd (sylc pAddS anll anlr) @ mEqTrd
				(opsSym @ Lsyl bkK_add1 @ sylc pAddNat anll anlr) anr))
		(theorem F bkK_regKeep
			((bound i set) (G wff) (L J M class) (g r r2 set) (hK #"G -> pNat (bk_k L J)") (hM #"G -> pNat M")
				(hkeep
					#"G -> A. i (pNat i -> paLT i (pAdd (bk_k L J) M) -> x_reg r2 (bk_reg i) = x_reg r (bk_reg i))")
				(hre #"G -> bk_regEnv L J M g r"))
			#"G -> bk_regEnv L J M g r2"
			(mm1-proof
				(let*
					((C (bkK-pj 1 5)) (c (lambda (h) (list 'Lsyl h (bkK-pj 1 5)))) (wb (bkK-pj 2 5))
						(nth (bkK-pj 3 5)) (es (bkK-pj 4 5)) (wt (bkK-pj 5 5))
						(dn (lambda (e) (list 'Lsyl e 'anl))) (pi `(Lsyl bNatCv (Lsyl anl ,wb)))
						(pd '(Lsyl bNatCv anrl)) (eqd (bkK-ap 'bkK_slotEq pd (dn pi) 'anrr))
						(rs
							`(mEqTrd
								(opsSym ,(bkK-ap 'bk_regOfSlot (dn (c 'hK)) (dn (c 'hM)) '(La1i mEqId) (dn pi) (dn es)))
								,(bkK-ap 'bk_regOfSlot (dn (c 'hK)) (dn (c 'hM)) '(La1i mEqId) (dn pi) eqd))))
					(with-dummies (aux1)
						`(!! iald i0
							(!! iald x
								(!! iald s (exp (exp (exp (exp (!! opsUse i (Lsyl anr ,wb) (mEqTrd (Lsyl x_atCong ,rs) (mEqTrd (Lmpd ,(bkK-ap 'bkK_slotLt pd (dn pi) eqd) (Lmpd ,pd (Lsyl eal (Lsyl hkeep (Lsyl ,C anl))))) (mEqTrd (Lsyl x_atCong (opsSym ,rs)) ,(dn `(Lmpd ,wt (Lmpd ,es (Lmpd ,nth (Lmpd ,wb (Lsyl eal (Lsyl eal (Lsyl eal ,(c 'hre))))))))))))))))))))))))
		# A `mov` into a register that is no value register keeps the register environment
		(theorem F bkK_regKeepMov
			((bound i set) (G wff) (L J M class) (g r r2 set) (D V class) (hK #"G -> pNat (bk_k L J)")
				(hM #"G -> pNat M") (hE #"G -> x_movEffect r r2 D V")
				(hD #"G -> A. i (pNat i -> ~ bk_reg i = D)") (hre #"G -> bk_regEnv L J M g r"))
			#"G -> bk_regEnv L J M g r2"
			`(bkK_regKeep hK hM
				(!! iald i @ exp @ exp
					,(bkK-ap 'bkK_effOther '(Lsyl hE anll) '(sylc pAddNat (La1i (gd1 tu2)) anlr)
						'(Lmpd anlr (Lsyl eal (Lsyl hD anll))))) hre))
		# Branch: the source moves into the taken jump
		(theorem F bkK_srcAtT ((L J T U class) (c0 g s set))
			#"T = U -> (bk_srcAt L c0 J T g s <-> bk_srcAt L c0 J U g s)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				'(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq2d @ aneq2d @ aneq2d @ aneq1d @
					exeqd @ exeqd @ exeqd @ aneq2d @ aneq1d Teqeq2)))
		# Some source state on term `T`
		(def F local bkK_srcEx ((L class) (c0 set) (J T class) (g set) (dummy s set)) wff
			#"E. s bk_srcAt L c0 J T g s")
		(theorem F bkK_srcExT ((L J T U class) (c0 g set))
			#"T = U -> (bkK_srcEx L c0 J T g <-> bkK_srcEx L c0 J U g)"
			'(!! exeqd aux1 bkK_srcAtT))
		(define (bkK-pS a b) (list 'ax_mp b (list 'ax_mp a 'ir_pairIsSet)))
		(define bkK-jS (bkK-pS 'ir_n3IsSet (bkK-pS 'ir_setIsSet 'ir_setIsSet)))
		(theorem F bkK_srcBr
			((G wff) (L T class) (c0 j g s x c x1 a1 x2 a2 set) (hat #"G -> bk_srcAt L c0 j T g s")
				(hT #"G -> T = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)") (hlk #"G -> ir_look g x c")
				(hc #"G -> word_below word_mod1 c"))
			#"G -> (c = c1 -> bkK_srcEx L c0 j (ir_jmp x1 a1) g) /\ (c = cz -> bkK_srcEx L c0 j (ir_jmp x2 a2) g)"
			(mm1-proof
				(let*
					((brS (bkK-pS 'ir_n2IsSet (bkK-pS 'ir_setIsSet (bkK-pS bkK-jS bkK-jS))))
						(d (lambda (h) (bkK-up h 3))) (e1 '(Lsyl anr (Lsyl anl anl))) (e2 '(Lsyl anr anl))
						(e0 'anr) (hat0 (list 'mpbird (list 'Lsyl 'bkK_srcAtT e0) (d 'hat)))
						(tbr
							(list 'mEqTrd e0
								(list 'mEqTrd (d 'hT) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'opsSym e1) (list 'opsSym e2)))))))
						(br
							(lambda (sel ek)
								(let* ((e (lambda (h) (bkK-up h 4))) (sb (bkK-ap 'bk_srcBr '(Lsyl anr anll) '(Lsyl anr anl) (e (d 'hlk)) (e (d 'hc)) (e tbr) 'anr)) (hall (list '!! 'iald 'w (list '!! 'iald 'z (list '!! 'iald 'n (list 'exp (list 'exp (list 'exp (list 'Lmpd (list 'Lmpd (bkK-up 'anr 3) (list 'Lsyl sel sb)) '(!! eximd s3 (exp (iand (Lsyl anl anr) (Lsyl (alimi Lbi2) (Lsyl anr anr))))))))))))) (adv (bkK-ap 'bk_srcAdv (list 'Lsyl hat0 'anl) hall))) (list 'exp (list 'mpbid (list 'Lsyl 'bkK_srcExT (list 'Lsyl ek 'anl)) adv))))))
					(with-dummies (aux1 aux2)
						`(!! opsUse t1 (La1i ,bkK-jS)
							(!! opsUse t2 (La1i ,bkK-jS)
								(!! opsUse t0 (sylc x_setTransfer (Lsyl hT anll) (La1i ,brS)) (iand ,(br 'anl e1) ,(br 'anr e2)))))))))
		# Entering a jump at its first phase `Q = O`
		(theorem F bkK_jEnter
			((bound g set) (G (wff g)) (L class) (c0 j m r x a set) (O Q class)
				(hat #"G -> bkK_srcEx L c0 j (ir_jmp x a) g") (hty #"G -> bk_tyEnv L j m g")
				(had #"G -> bk_addrEnv L j m g") (hre #"G -> bk_regEnv L j m g r") (hO #"G -> pNat O")
				(hQ #"G -> Q = O"))
			#"G -> bk_phJmp L c0 j m (ir_jmp x a) O Q r"
			(mm1-proof
				(let*
					((g1 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l))))
						(g2 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l))))
						(xe (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom (bkK-P 'l 'l 'r))))
						(ae (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom (bkK-P 'l 'r))))
						(i0 '(Lsyl anrr anl))
						(sumz `(mEqTrd (sylc pAddEq anr ,i0) (La1i (ax_mp pZeroNat pAdd0))))
						(qo (list 'mEqTrd (g2 'hQ) (list 'opsSym (list 'Lsyl 'pAdd0 (g2 'hO)))))
						(vac
							(lambda (zl)
								(list '!! 'iald 'i2 (list '!! 'iald 'y (list '!! 'iald 'u (list 'exp (list 'sylc 'absurd '(Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anr))) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Lsyl zl 'anl)) '(Lsyl anr anr)))))))))
						(r2
							(list 'exp
								(list 'orld (list 'orrd (list 'Lsyl 'iex (list 'iand (list 'iand '(Lsyl indNatCv (Lsyl anrl anl)) (list 'orrd (list 'mEqTrd i0 '(opsSym anr)))) (list 'iand (list 'mEqTrd qo (list 'Lsyl 'Taddeq2 (list 'opsSym sumz))) (vac 'anr))))))))
						(r1
							(list 'exp
								(list 'orld (list 'orld (list 'Lsyl 'iex (list 'iand (list 'iand (list 'iand '(Lsyl anrl anl) (list 'mpbird (list 'Lsyl 'word_ltCongL i0) '(sylc ordNonzero (La1i pTheNat) anr))) (list 'mEqTrd qo (list 'Lsyl 'Taddeq2 (list 'opsSym i0)))) (list 'iand (g2 'hre) (vac i0)))))))))
					(with-dummies (aux1 aux2)
						`(Lmpd hat
							(!! opsElim s
								(exp (!! opsUse x8 (La1i (!! ax_6 x8)) (!! opsUse a8 (La1i (!! ax_6 a8)) (!! opsUseNat i9 (La1i pZeroNat) (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,xe ,ae)) (iand ,(bkK-P 'l 'l 'l 'r) (iand ,(g1 'hty) ,(g1 'had)))) (casesd ,r2 ,r1))))))))))))))))
		# Branch arithmetic: slot counts and the `jrcxz` displacement `20 k + 28`
		(define (bkK-tr a b) (list 'ax_mp b (list 'ax_mp a 'Teqtr)))
		(define (bkK-mulc m k)
			(if (= k 0) (list 'Tmul02 (bkK-nat m))
				(bkK-tr (list 'ax_mp (list 'ax_mp (bkK-suc (- k 1)) 'Teqcom) 'Tmuleq2)
					(bkK-tr (list 'TmulS2 (bkK-nat m) (bkK-nat (- k 1)))
						(bkK-tr (list 'ax_mp (bkK-mulc m (- k 1)) 'Taddeq1) (bkK-add (* m (- k 1)) m))))))
		(theorem F bkK_ltPlus ((A Y class)) #"pNat A -> pNat Y -> paLT A (pAdd A (ms Y))"
			'(exp @ word_ltI anr (DaddSass anl anr)))
		(theorem F bkK_jszS ((A class)) #"bk_jsz A = ms (ms (Tb0 (bk_len A)))"
			(with-dummies (aux1 aux2)
				'(ax_mp tru @ mEqTrd
					(Lsyl Taddeq2 @ opsSym @ mEqTrd (Lsyl Tsuceq @ La1i wrW_s0) (La1i wrW_s1))
					(Dadd22 (La1i @ gd0 pTheNat)))))
		(theorem F bkK_jszNat ((A class)) #"pNat (bk_jsz A)"
			(with-dummies (aux1 aux2) '(ax_mp tu2 @ ax_mp (gd0 pTheNat) pAddNat)))
		# The phases `2` and `2 + jsz a1` of a branch node are slots of it
		(theorem F bkK_brLts
			((G wff) (L J M class) (x x1 a1 x2 a2 set)
				(h #"G -> bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)"))
			#"G -> paLT u2 (bk_size L J M) /\ paLT (pAdd u2 (bk_jsz a1)) (bk_size L J M)"
			(mm1-proof
				(let*
					((sz '(Lsyl bk_sizeBr h)) (nY '(La1i (pSuccNat (gd0 pTheNat)))) (nJ '(La1i bkK_jszNat))
						(e12 (list 'mEqTrd '(Lsyl Taddeq2 (La1i bkK_jszS)) (list 'sylc 'pAddS nJ nY))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						(list 'iand
							(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd sz (list 'Lsyl 'Taddeq2 e12)))
								(bkK-ap 'bkK_ltPlus '(La1i tu2) (list 'sylc 'pAddNat nJ nY)))
							(list 'mpbird
								(list 'Lsyl 'ordLtCongR (list 'mEqTrd sz (list 'mEqTrd (list 'opsSym (list 'Daddass '(La1i tu2) nJ nJ)) '(Lsyl Taddeq2 (La1i bkK_jszS)))))
								(bkK-ap 'bkK_ltPlus (list 'sylc 'pAddNat '(La1i tu2) nJ) nY)))))))
		# `2 + (20 n + 28) = 10 (1 + (2 n + 2))`
		(theorem F bkK_brAr ((n class))
			#"pNat n -> pAdd u2 (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb0 u1)))) n) (Tb0 (Tb0 (Tb1 (Tb1 u1))))) = pMul bk_ten (pAdd u1 (pAdd (Tb0 n) u2))"
			(let*
				((n10 (list 'La1i (bkK-nat 10))) (n20 (list 'La1i (bkK-nat 20))) (hn 'Lid)
					(Y `(sylc pMulNat (La1i ,(bkK-nat 20)) Lid))
					(nW '(sylc pAddNat (sylc pAddNat Lid Lid) (La1i tu2)))
					(e20
						(list 'mEqTrd
							(list 'La1i (list 'ax_mp (list 'ax_mp (bkK-add 10 10) 'Teqcom) 'Tmuleq1))
							(list 'mEqTrd (list 'Daddmul n10 n10 hn) (list 'opsSym (list 'Dmuladd n10 hn hn)))))
					(m1 (list 'mEqTrd '(La1i (ax_mp (ax_mp wrW_s0 Teqcom) Tmuleq2)) (list 'Dmul12 n10)))
					(m2
						(list 'mEqTrd '(La1i (ax_mp (ax_mp wrW_s1 Teqcom) Tmuleq2))
							(list 'mEqTrd (list 'DmulS2 n10 '(La1i tu1))
								(list 'mEqTrd (list 'Lsyl 'Taddeq1 m1) (list 'La1i (bkK-add 10 10))))))
					(mw
						(list 'mEqTrd (list 'Dmuladd n10 '(sylc pAddNat Lid Lid) '(La1i tu2))
							(list 'sylc 'pAddEq (list 'opsSym e20) m2)))
					(rhs
						(list 'mEqTrd (list 'Dmuladd n10 '(La1i tu1) nW)
							(list 'mEqTrd (list 'sylc 'pAddEq m1 mw)
								(list 'mEqTrd (list 'Daddlass n10 Y n20) (list 'La1i (list 'ax_mp (bkK-add 10 20) 'Taddeq2))))))
					(lhs
						(list 'mEqTrd (list 'Daddlass '(La1i tu2) Y (list 'La1i (bkK-nat 28)))
							(list 'La1i (list 'ax_mp (bkK-add 2 28) 'Taddeq2)))))
				(list 'mEqTrd lhs (list 'opsSym rhs))))
		(theorem F bkK_brAddr ((K n class))
			#"pNat K -> pNat n -> pAdd (pAdd (bk_addr K) u2) (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb0 u1)))) n) (Tb0 (Tb0 (Tb1 (Tb1 u1))))) = bk_addr (pAdd K (pAdd u1 (pAdd (Tb0 n) u2)))"
			(let*
				((nK 'anl) (nn 'anr) (nT (list 'La1i (bkK-nat 10))) (nB '(La1i bkE_baseNat))
					(nD '(sylc pAddNat (La1i tu1) (sylc pAddNat (sylc pAddNat anr anr) (La1i tu2))))
					(nB2
						(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'La1i (bkK-nat 20)) 'anr)
							(list 'La1i (bkK-nat 28)))))
				(list 'exp
					(list 'mEqTrd (list 'Daddass '(Lsyl bk_addrNat anl) '(La1i tu2) nB2)
						(list 'mEqTrd (list 'Lsyl 'Taddeq2 '(Lsyl bkK_brAr anr))
							(list 'mEqTrd
								(list 'Daddass nB (list 'sylc 'pMulNat nT nK) (list 'sylc 'pMulNat nT nD))
								(list 'Lsyl 'Taddeq2 (list 'opsSym (list 'Dmuladd nT nK nD)))))))))
		# The displacement is a forward `rel8`
		(theorem F bkK_brB ((n class))
			#"pNat n -> paLT n (Tb1 u2) -> paLT (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb0 u1)))) n) (Tb0 (Tb0 (Tb1 (Tb1 u1))))) u80"
			(let*
				((n20 (list 'La1i (bkK-nat 20))) (hn 'anl)
					(sn
						(list 'mpbid (list 'La1i (list 'ax_mp (bkK-suc 5) 'ordLtCongR))
							(list 'mpbird (list 'sylc 'ordSucc hn (list 'La1i (bkK-nat 5))) 'anr)))
					(dig
						(bkK-ap 'bkE_dig n20 (list 'La1i (bkK-nat 8)) (list 'La1i (bkK-lt 8 20))
							'(Lsyl pSuccNat anl) sn))
					(lt120 (list 'mpbid (list 'La1i (list 'ax_mp (bkK-mulc 20 6) 'ordLtCongR)) dig))
					(eq
						(list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'DmulS2 n20 hn))
							(list 'mEqTrd
								(list 'Daddass (list 'sylc 'pMulNat n20 hn) n20 (list 'La1i (bkK-nat 8)))
								(list 'La1i (list 'ax_mp (bkK-add 20 8) 'Taddeq2))))))
				(list 'exp
					(bkK-ap 'ordTrans
						`(sylc pAddNat (sylc pMulNat (La1i ,(bkK-nat 20)) anl) (La1i ,(bkK-nat 28)))
						(list 'mpbid (list 'Lsyl 'word_ltCongL eq) lt120) (list 'La1i (bkK-lt 120 128))))))
		# Branch: the phases
		(theorem F bkK_insB0 ((L J M Q class) (bound x x1 a1 x2 a2 set))
			#"bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> Q = mz -> bk_ins L J M Q (bk_eMovR (bk_regOf (bk_k L J) M x) x_rcx)"
			(mm1-proof
				(let* ((xe '(Lsyl (bi2i mSetEq) (Lsyl eqcom anr))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						`(exp
							(!! opsUse x9 (La1i (!! ax_6 x9))
								(Lsyl orr (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (mEqTrd (Lsyl anl anl) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,xe (La1i mEqId)))) (Lsyl orl (Lsyl orl (Lsyl orl (iand (Lsyl anr anl) (bkC_movR (bkC_regOf ,xe) (La1i mEqId)))))))))))))))))))
		(theorem F bkK_insB1 ((L J M Q class) (bound x x1 a1 x2 a2 set))
			#"bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> Q = u1 -> bk_ins L J M Q (bk_eJrcxz (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb0 u1)))) (bk_len a1)) (Tb0 (Tb0 (Tb1 (Tb1 u1))))))"
			(mm1-proof
				(let*
					((ae '(Lsyl (bi2i mSetEq) (Lsyl eqcom anr)))
						(j1 (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) ae))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						`(exp
							(!! opsUse a9 (La1i (!! ax_6 a9))
								(Lsyl orr (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (mEqTrd (Lsyl anl anl) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,j1 (La1i mEqId))))) (Lsyl orl (Lsyl orl (Lsyl orr (iand (Lsyl anr anl) (bkC_jrcxz (Lsyl Taddeq1 (Lsyl Tmuleq2 (Lsyl bkK_lenC ,ae)))))))))))))))))))))
		(define (bkK-next Q2 qv lt ph)
			(let*
				((g (lambda (h) (list 'Lsyl h 'anll))) (pq '(Lsyl indNatCv (Lsyl anl hq)))
					(src '(Lsyl anl hok)) (pidx `(Lsyl anl ,(bkK-ap 'bk_idxLt src 'hj 'hm 'hq)))
					(q2v (list 'mEqTrd 'anrr (list 'mEqTrd (list 'Lsyl 'Tsuceq (g qv)) (list 'La1i Q2))))
					(idxEq
						(list 'bkK_idxAdd (g src) (g 'hj) (g 'hm) (g pq) '(La1i tu1)
							(list 'mEqTrd (list 'Lsyl 'bkK_add1 (g pq)) '(opsSym anrr))))
					(msEq (list 'mEqTrd (list 'opsSym (list 'Lsyl 'bkK_add1 (g pidx))) (list 'opsSym idxEq)))
					(pidx2
						(list 'mpbird (list 'Lsyl 'bNatCong idxEq) (list 'sylc 'pAddNat (g pidx) '(La1i tu1))))
					(hq2 (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL q2v) (g lt)))))
				(list '!! 'opsUseNat 'q2 (list 'Lsyl 'pSuccNat (list 'Lsyl pq 'anl))
					(list 'mpbird (list 'Lsyl 'bkK_phCong msEq)
						(list 'bkK_phI pidx2 (g 'hj) (g 'hm) hq2 (ph q2v))))))
		(define (bkK-next%m Q2 qv lt ph)
			(mm1-lazy
				(let*
					((g (lambda (h) (list 'Lsyl h 'anll))) (pq '(Lsyl indNatCv (Lsyl anl hq)))
						(src '(Lsyl anl hok)) (pidx `(Lsyl anl ,(bkK-ap 'bk_idxLt src 'hj 'hm 'hq)))
						(q2v (list 'mEqTrd 'anrr (list 'mEqTrd (list 'Lsyl 'Tsuceq (g qv)) (list 'La1i Q2))))
						(idxEq
							(list 'bkK_idxAdd (g src) (g 'hj) (g 'hm) (g pq) '(La1i tu1)
								(list 'mEqTrd (list 'Lsyl 'bkK_add1 (g pq)) '(opsSym anrr))))
						(msEq
							(list 'mEqTrd (list 'opsSym (list 'Lsyl 'bkK_add1 (g pidx))) (list 'opsSym idxEq)))
						(pidx2
							(list 'mpbird (list 'Lsyl 'bNatCong idxEq)
								(list 'sylc 'pAddNat (g pidx) '(La1i tu1))))
						(hq2 (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL q2v) (g lt)))))
					(tac-bind
						(tac-bind
							(tac-bind (mm1-call ph q2v)
								(lambda (%v7) (tac-return (list 'bkK_phI pidx2 (g 'hj) (g 'hm) hq2 %v7))))
							(lambda (%v8) (tac-return (list 'mpbird (list 'Lsyl 'bkK_phCong msEq) %v8))))
						(lambda (%v9)
							(tac-return
								(list '!! 'opsUseNat 'q2 (list 'Lsyl 'pSuccNat (list 'Lsyl pq 'anl)) %v9)))))))
		(theorem F bkK_br0
			((bound j m q x x1 a1 x2 a2 g s c set) (G (wff j m q x x1 a1 x2 a2 g s c)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hnode #"G -> bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hlk #"G -> ir_look g x c")
				(hre #"G -> bk_regEnv L j m g r") (hqv #"G -> q = mz") (hst #"G -> x_state (bk_image L) p r")
				(hp #"G -> p = bk_addr (bk_idx L j m q)") (hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(hE (bkK-ap 'bk_EAt src 'hj 'hm 'hq '(sylc bkK_insB0 hnode hqv)))
						(arg (list 'Lsyl 'anl (bkK-ap 'bk_brArgs src 'hj 'hm 'hnode)))
						(ar
							(bkK-ap 'bkK_argReg src 'hj 'hm arg '(Lsyl anl (Lsyl anr henv)) 'hre
								'(La1i (ax_mp eqcid orl)) 'hlk))
						(lt (bkK-ap 'ordTrans '(La1i tu1) '(La1i wrW_y1) '(Lsyl anl (bkK_brLts hnode))))
						(g (lambda (h) (list 'Lsyl h 'anll))) (eff '(Lsyl anr anl))
						(re
							(list 'bkK_regKeepMov '(La1i pTheNat) (g '(Lsyl indNatCv (Lsyl anl hm))) eff
								'(La1i (ax_gen bk_regNeRcx)) (g 'hre)))
						(ph
							(lambda (q2v)
								(list 'orrd (list 'orrd (list 'orld (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (list 'iand (g 'hnode) (g 'henv)) (list 'iand (list 'iand (g 'hlk) re) (list 'orrd (list 'iand q2v (list 'mEqTrd (list 'Lsyl 'anl eff) (list 'Lsyl 'anr (g ar))))))))))))))))))))
						(kmov (list '!! 'iald 'r2 (list 'exp (bkK-next 'wrW_s0 'hqv lt ph)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
						(bkK-ap 'bkK_movR 'hok (list 'Lsyl 'anl il) (list 'Lsyl 'anr il) hE
							(list 'Lsyl 'anl (list 'Lsyl 'anl ar)) (list 'Lsyl 'anr (list 'Lsyl 'anl ar))
							'(La1i tu1) (list 'La1i (bkK-lt 1 16)) 'hp 'hst 'hcfg kmov)))))
		(theorem F bkK_br1
			((bound j m q x x1 a1 x2 a2 g s c set) (G (wff j m q x x1 a1 x2 a2 g s c)) (L class)
				(c0 tr p r t set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hnode #"G -> bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)")
				(henv #"G -> bk_env L c0 j m (bk_node L j m) g s") (hlk #"G -> ir_look g x c")
				(hre #"G -> bk_regEnv L j m g r") (hqv #"G -> q = u1") (hrc #"G -> x_reg r x_rcx = c")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(pK `(Lsyl anl ,il)) (pq '(Lsyl indNatCv (Lsyl anl hq)))
						(pm '(Lsyl indNatCv (Lsyl anl hm)))
						(hE (bkK-ap 'bk_EAt src 'hj 'hm 'hq '(sylc bkK_insB1 hnode hqv)))
						(args (bkK-ap 'bk_brArgs src 'hj 'hm 'hnode))
						(lt5 (list 'Lsyl (bkK-P 'l 'r 'r 'l) (list 'Lsyl 'anl (list 'Lsyl 'anr args))))
						(nB
							(list 'sylc 'pAddNat
								(list 'sylc 'pMulNat (list 'La1i (bkK-nat 20)) '(La1i pTheNat))
								(list 'La1i (bkK-nat 28)))) (ltB (bkK-ap 'bkK_brB '(La1i pTheNat) lt5))
						(nD '(sylc pAddNat (La1i tu1) (La1i bkK_jszNat)))
						(eD
							(list 'mEqTrd '(Lsyl Taddeq1 hqv)
								(list 'mEqTrd (list 'opsSym (list 'Daddass '(La1i tu1) '(La1i tu1) '(La1i bkK_jszNat))) (list 'La1i (list 'ax_mp (bkK-add 1 1) 'Taddeq1)))))
						(idx2 (list 'bkK_idxAdd src 'hj 'hm pq nD eD))
						(addr
							(list 'mEqTrd (bkK-ap 'bkK_brAddr pK '(La1i pTheNat))
								(list 'Lsyl 'bkK_addrCong (list 'opsSym idx2)))) (lts '(bkK_brLts hnode))
						(wb
							(list 'bkK_valW1 (list 'Lsyl 'anl args) '(Lsyl anl (Lsyl anr henv)) 'hlk
								'(La1i pTheNat) pm)) (SB `(bkK_srcBr (Lsyl anl henv) hnode hlk ,wb))
						(u (lambda (h) (list 'Lsyl h 'anl))) (w (lambda (h) (list 'Lsyl h 'anll)))
						(enter
							(lambda (sel O hO)
								(list 'bkK_jEnter (w (list 'Lmpd 'anr (list 'Lsyl sel SB))) (w '(Lsyl anl (Lsyl anr henv))) (w '(Lsyl anr (Lsyl anr henv))) (w 'hre) hO (list 'Lsyl 'anrr 'Lid))))
						(ebr
							(lambda (sel jp)
								(list 'orrd (list 'orrd (list 'orrd (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (w 'hnode) (list sel jp))))))))))))
						(ccz (list 'mEqTrd (list 'mEqTrd (list 'opsSym (u 'hrc)) 'anr) '(La1i bk_mzcz)))
						(taken
							(list '!! 'opsUseNat 'q2 (list 'sylc 'pAddNat '(La1i tu2) '(La1i bkK_jszNat))
								(list 'mpbid (list 'Lsyl 'bkK_phCong (list 'Lsyl 'bkK_idxCong 'anrr)) (list 'bkK_phI (list 'mpbird (list 'Lsyl 'bNatCong (list 'mEqTrd (list 'Lsyl 'bkK_idxCong 'anrr) (w idx2))) (list 'sylc 'pAddNat (w pK) (w nD))) (w 'hj) (w 'hm) (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL 'anrr) (w (list 'Lsyl 'anr lts)))) (ebr 'orrd (list 'bkK_jEnter (list 'Lsyl (list 'Lmpd ccz (list 'Lsyl 'anr (u SB))) 'anl) (w '(Lsyl anl (Lsyl anr henv))) (w '(Lsyl anr (Lsyl anr henv))) (w 'hre) '(La1i (ax_mp bkK_jszNat (ax_mp tu2 pAddNat))) 'anrr))))))
						(ne (list 'mpbid (list 'noteqd (list 'Lsyl 'Teqeq1 (u 'hrc))) 'anr))
						(c1
							(list 'mEqTrd
								(list 'Lmpd (list 'Lsyl 'bkK_bit01 (u wb)) (list 'eord (list 'exp (list 'sylc 'absurd (list 'Lsyl ne 'anl) 'anr)) '(exp anr)))
								'(La1i bk_u1c1)))
						(msq
							(list 'mEqTrd (list 'opsSym (list 'Lsyl 'bkK_add1 (w pK)))
								(list 'opsSym (list 'bkK_idxAdd (w src) (w 'hj) (w 'hm) (w pq) '(La1i tu1) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (w 'hqv)) (list 'mEqTrd (list 'La1i (bkK-add 1 1)) '(opsSym anrr)))))))
						(fall
							(list '!! 'opsUseNat 'q2 '(La1i tu2)
								(list 'mpbird (list 'Lsyl 'bkK_phCong msq) (list 'bkK_phI (list 'mpbird (list 'Lsyl 'bNatCong (list 'opsSym msq)) (list 'Lsyl 'pSuccNat (w pK))) (w 'hj) (w 'hm) (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL 'anrr) (w (list 'Lsyl 'anl lts)))) (ebr 'orld (list 'bkK_jEnter (list 'Lsyl (list 'Lmpd c1 (list 'Lsyl 'anl (u SB))) 'anl) (w '(Lsyl anl (Lsyl anr henv))) (w '(Lsyl anr (Lsyl anr henv))) (w 'hre) '(La1i tu2) 'anrr)))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
						(bkK-ap 'bkK_jrcxz 'hok pK (list 'Lsyl 'anr il) hE nB ltB 'hp 'hst 'hcfg addr
							(list 'exp taken) (list 'exp fall))))))
		# Jump: slots of the layout
		(theorem F bkK_lenNat ((A class)) #"pNat (bk_len A)"
			(with-dummies (aux1 aux2) 'pTheNat))
		(theorem F bkK_kNat ((L J class)) #"pNat (bk_k L J)"
			(with-dummies (aux1 aux2) 'pTheNat))
		(theorem F bkK_ltSuccE ((A B class)) #"pNat A -> pNat B -> paLT A (ms B) -> paLT A B \/ A = B"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
				(exp @ orrd @ mpbid (sylc pPeano2 (Lsyl anll anl) (Lsyl anlr anl)) anr)
				(exp @ orld @ mpbid (sylc ordSucc (Lsyl anll anl) (Lsyl anlr anl)) anr)))
		(theorem F bkK_jcodeE ((L J M X A O Q E F class))
			#"E = F -> (bk_jcode L J M X A O Q E <-> bk_jcode L J M X A O Q F)"
			'(oreqd (oreqd (oreqd (!! exeqd aux1 @ aneq2d Teqeq1) (exeqd @ aneq2d Teqeq1)) (aneq2d Teqeq1))
				(aneq2d Teqeq1)))
		# The slot of a layout phase, through the hypothesis that layout slots are table slots
		(def F local bkK_insAll ((L J M X A O Q class) (dummy e set)) wff
			#"A. e (bk_jcode L J M X A O Q e -> bk_ins L J M Q e)")
		(theorem F bkK_jIns
			((G wff) (L class) (j m q set) (X A O E class) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (hins #"G -> bkK_insAll L j m X A O q")
				(hjc #"G -> bk_jcode L j m X A O q E"))
			#"G -> x_at (bk_E L) (bk_idx L j m q) = E"
			(mm1-proof
				(let* ((u (lambda (h) (list 'Lsyl h 'anl))))
					(refine
						`(!! opsUse r9 (Lsyl bkV_jcode hjc)
							(mEqTrd
								,(bkK-ap 'bk_EAt (u 'hsrc) (u 'hj) (u 'hm) (u 'hq) '(Lmpd (mpbird (Lsyl bkK_jcodeE anr) (Lsyl hjc anl)) (Lsyl eal (Lsyl hins anl))))
								anr))))))
		(define bkK-te '(Lsyl (bi2i mSetEq) (Lsyl eqcom anr)))
		(define bkK-twb
			`(iand (mpbid (Lsyl finiteCEq (Lsyl eqcom anr)) (Lsyl anl (Lsyl anl anl)))
				(mpbid (Lsyl word_ltCongL ,bkK-te) (Lsyl anr (Lsyl anl anl)))))
		(theorem F bkK_jc1 ((L J M X A O Q class) (bound i set))
			#"word_below (bk_len A) i -> Q = pAdd O i -> bk_jcode L J M X A O Q (bk_eMovR (bk_regOf (bk_k L J) M (bk_at A i)) (bk_reg (pAdd (pAdd (bk_k L J) M) i)))"
			`(exp @ !! opsUse t9 (La1i @ !! ax_6 t9) @ Lsyl orl @ Lsyl orl @ Lsyl orl @ Lsyl iex @ iand
				(iand ,bkK-twb (mEqTrd (Lsyl anr anl) (Lsyl Taddeq2 ,bkK-te)))
				(bkC_movR (bkC_regOf @ Lsyl bkK_atJ ,bkK-te) (Lsyl Taddeq2 @ Lsyl Taddeq2 ,bkK-te))))
		(theorem F bkK_jc2 ((L J M X A O Q class) (bound i set))
			#"word_below (bk_len A) i -> Q = pAdd O (pAdd (bk_len A) i) -> bk_jcode L J M X A O Q (bk_eMovR (bk_reg (pAdd (pAdd (bk_k L J) M) i)) (bk_reg i))"
			`(exp @ !! opsUse t9 (La1i @ !! ax_6 t9) @ Lsyl orl @ Lsyl orl @ Lsyl orr @ Lsyl iex @ iand
				(iand ,bkK-twb (mEqTrd (Lsyl anr anl) (Lsyl Taddeq2 @ Lsyl Taddeq2 ,bkK-te)))
				(bkC_movR (Lsyl Taddeq2 @ Lsyl Taddeq2 ,bkK-te) (Lsyl Taddeq2 ,bkK-te))))
		(theorem F bkK_jc3 ((L J M X A O Q class))
			#"Q = pAdd O (Tb0 (bk_len A)) -> bk_jcode L J M X A O Q (bk_eMovI x_rcx (bk_addr (bk_bs L (bk_tgt L J M X))))"
			(with-dummies (aux1) '(Lsyl orl @ Lsyl orr @ iand Lid (La1i mEqId))))
		(theorem F bkK_jc4 ((L J M X A O Q class))
			#"Q = pAdd O (pAdd (Tb0 (bk_len A)) u1) -> bk_jcode L J M X A O Q bk_eJmp"
			(with-dummies (aux1) '(Lsyl orr @ iand Lid (La1i mEqId))))
		# The register of jump argument `i` is a GPR
		(theorem F bkK_argRng
			((bound i set) (G (wff i)) (L class) (j m x a set) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (ms (bk_n L j)) m")
				(hok #"G -> bk_jmpOk L j m x a") (hi #"G -> word_below (bk_len a) i"))
			#"G -> pNat (bk_regOf (bk_k L j) m (bk_at a i)) /\ paLT (bk_regOf (bk_k L j) m (bk_at a i)) u10"
			(mm1-proof
				(let*
					((g2 (lambda (h) (list 'Lsyl h 'anll))) (g3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l))))
						(eq (list 'Lsyl 'bk_nthAt (bkK-P 'l 'r 'l)))
						(se (bkK-ap 'bkK_slotExI (g2 'hsrc) (g2 'hj) (g2 'hm) (bkK-P 'r 'r)))
						(nn (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (bkK-P 'r 'l 'r 'l))))
						(reg
							(bkK-ap 'bk_regOfSlot '(La1i pTheNat) (g3 '(Lsyl indNatCv (Lsyl anl hm)))
								(bkK-P 'r 'l 'l) nn (bkK-P 'r 'r 'l)))
						(range (bkK-ap 'bk_regRange (bkK-P 'r 'r 'r 'l) (bkK-P 'r 'r 'r 'r)))
						(eqR (list 'mEqTrd (list 'bkC_regOf (list 'Lsyl eq 'anl)) reg)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						`(!! opsUse y (Lmpd hi (Lsyl eal (Lsyl anr hok)))
							(!! opsUse w (Lsyl anr anr)
								(Lmpd ,se (!! opsElim n (!! opsElim d (exp (iand (mpbird (Lsyl bNatCong ,eqR) (Lsyl anl ,range)) (mpbird (Lsyl word_ltCongL ,eqR) (Lsyl anr ,range)))))))))))))
		# The register of jump argument `i` holds its value
		(theorem F bkK_argVal
			((bound i u set) (G (wff i u)) (L class) (j m x a y g r set) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (ms (bk_n L j)) m")
				(hok #"G -> bk_jmpOk L j m x a") (hi #"G -> word_below (bk_len a) i")
				(hny #"G -> bk_nth a i y") (hlk #"G -> ir_look g y u") (hty #"G -> bk_tyEnv L j m g")
				(hre #"G -> bk_regEnv L j m g r"))
			#"G -> x_reg r (bk_regOf (bk_k L j) m (bk_at a i)) = u"
			(mm1-proof
				(let*
					((g2 (lambda (h) (list 'Lsyl h 'anll)))
						(yy (list 'sylc 'bk_nthFun (bkK-P 'l 'r 'l) (g2 'hny)))
						(arg (list 'mpbid (list 'bkF_cArg '(La1i mEqId) '(La1i mEqId) yy) (bkK-P 'r 'r)))
						(ar
							(bkK-ap 'bkK_argReg (g2 'hsrc) (g2 'hj) (g2 'hm) arg (g2 'hty) (g2 'hre)
								(bkK-P 'r 'l) (g2 'hlk))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						`(!! opsUse y2 (Lmpd hi (Lsyl eal (Lsyl anr hok)))
							(!! opsUse w (Lsyl anr anr)
								(mEqTrd (Lsyl x_atCong (bkC_regOf (Lsyl bk_nthAt ,(g2 'hny)))) (Lsyl anr ,ar))))))))
		# Jump: register bookkeeping of the argument copies
		# Temporaries `D + i2` for `i2 < I` hold the argument values
		(def F local bkK_t1 ((L J M A class) (g r set) (I class) (dummy i2 u y set)) wff
			#"A. i2 A. y A. u (word_below I i2 -> bk_nth A i2 y -> ir_look g y u -> x_reg r (bk_reg (pAdd (pAdd (bk_k L J) M) i2)) = u)")
		# Parameter slots `i2 < I` hold the argument values, temporaries the rest
		(def F local bkK_t2 ((L J M A class) (g r set) (I class) (dummy i2 u y set)) wff
			#"A. i2 A. y A. u (word_below (bk_len A) i2 -> bk_nth A i2 y -> ir_look g y u -> ((paLT i2 I -> x_reg r (bk_reg i2) = u) /\ (~ paLT i2 I -> x_reg r (bk_reg (pAdd (pAdd (bk_k L J) M) i2)) = u)))")
		# All parameter slots hold the argument values
		(def F local bkK_t3 ((A class) (g r set) (dummy i2 u y set)) wff
			#"A. i2 A. y A. u (word_below (bk_len A) i2 -> bk_nth A i2 y -> ir_look g y u -> x_reg r (bk_reg i2) = u)")
		(theorem F bkK_t1C ((L J M A I I2 class) (g r set))
			#"I = I2 -> (bkK_t1 L J M A g r I <-> bkK_t1 L J M A g r I2)"
			'(!! aleqd aux1 @ !! aleqd aux2 @ !! aleqd aux3 @ imeq1d @ aneq2d ordLtCongR))
		(theorem F bkK_t2C ((L J M A I I2 class) (g r set))
			#"I = I2 -> (bkK_t2 L J M A g r I <-> bkK_t2 L J M A g r I2)"
			'(!! aleqd aux1 @ !! aleqd aux2 @ !! aleqd aux3 @ imeq2d @ imeq2d @ imeq2d @ aneqd (imeq1d ordLtCongR)
				(imeq1d @ noteqd ordLtCongR)))
		(theorem F bkK_ltNe ((A B class)) #"pNat A -> paLT A B -> ~ A = B"
			'(exp @ mtd (Lsyl ordIrrefl anl) (exp @ mpbid (Lsyl ordLtCongR @ Lsyl Teqcom anr) anlr)))
		# A `mov` to temporary `D + Z` keeps the value slots
		(theorem F bkK_keepHi
			((G wff) (L J M class) (g r r2 set) (Z V class) (hM #"G -> pNat M") (hZ #"G -> pNat Z")
				(hE #"G -> x_movEffect r r2 (bk_reg (pAdd (pAdd (bk_k L J) M) Z)) V")
				(hre #"G -> bk_regEnv L J M g r"))
			#"G -> bk_regEnv L J M g r2"
			(mm1-proof
				(let*
					((pKM '(sylc pAddNat (La1i pTheNat) hM)) (u (lambda (h) (list 'Lsyl h 'anll)))
						(pi '(Lsyl indNatCv (Lsyl anl anlr))))
					(with-dummies (aux1 aux2 aux3 aux4)
						`(bkK_regKeep (La1i pTheNat) hM
							(!! iald i5
								(exp (exp ,(bkK-ap 'bkK_effOther (u 'hE) '(sylc pAddNat (La1i (gd1 tu2)) anlr) (list 'mtd (bkK-ap 'bkK_ltNe 'anlr (bkK-ap 'bkK_ltAddR 'anlr 'anr (u 'hZ))) (list 'exp (bkK-ap 'bk_regInj '(Lsyl anlr anl) (list 'Lsyl (list 'sylc 'pAddNat pKM 'hZ) 'an3l) 'anr)))))))
							hre)))))
		# After the copy of argument `i` to its temporary, temporaries below `i + 1` hold the argument values
		(theorem F bkK_tmp1
			((bound i set) (G (wff i)) (L class) (j m x a g r r2 set) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (ms (bk_n L j)) m")
				(hok #"G -> bk_jmpOk L j m x a") (hi #"G -> word_below (bk_len a) i")
				(hty #"G -> bk_tyEnv L j m g") (hre #"G -> bk_regEnv L j m g r")
				(hE
					#"G -> x_movEffect r r2 (bk_reg (pAdd (pAdd (bk_k L j) m) i)) (x_reg r (bk_regOf (bk_k L j) m (bk_at a i)))")
				(ht #"G -> bkK_t1 L j m a g r i"))
			#"G -> bkK_t1 L j m a g r2 (ms i)"
			(mm1-proof
				(let*
					((h3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l))))
						(h4 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l))))
						(h5 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l)))) (wb2 (bkK-P 'l 'l 'r))
						(nth (bkK-P 'l 'r)) (lk 'anr) (pi '(Lsyl indNatCv (Lsyl anl hi)))
						(pKM '(sylc pAddNat (La1i pTheNat) (Lsyl indNatCv (Lsyl anl hm))))
						(pi2 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wb2)))
						(old
							(list 'Lmpd (list 'Lsyl lk 'anl)
								(list 'Lmpd (list 'Lsyl nth 'anl) (list 'Lmpd (list 'iand (list 'Lsyl 'anl (list 'Lsyl wb2 'anl)) 'anr) `(Lsyl eal (Lsyl eal (Lsyl eal ,(h4 'ht))))))))
						(ne
							(list 'mtd (bkK-ap 'bkK_ltNe (list 'Lsyl pi2 'anl) 'anr)
								(list 'exp (bkK-ap 'word_cancel (list 'Lsyl pi2 'anll) (h5 pi) (h5 pKM) (bkK-ap 'bk_regInj (list 'sylc 'pAddNat (h5 pKM) (list 'Lsyl pi2 'anll)) (list 'sylc 'pAddNat (h5 pKM) (h5 pi)) 'anr)))))
						(lt
							(list 'mEqTrd
								(bkK-ap 'bkK_effOther (h4 'hE) (list 'sylc 'pAddNat '(La1i (gd1 tu2)) (list 'sylc 'pAddNat (h4 pKM) (list 'Lsyl pi2 'anl))) ne)
								old))
						(eq
							(list 'mEqTrd
								(list 'Lsyl 'x_atCong (list 'Lsyl 'Taddeq2 (list 'Lsyl 'Taddeq2 'anr)))
								(list 'mEqTrd (list 'Lsyl 'anl (h4 'hE)) (list 'bkK_argVal (h4 'hsrc) (h4 'hj) (h4 'hm) (h4 'hok) (h4 'hi) (list 'mpbid (list 'bkF_cNth '(La1i mEqId) 'anr '(La1i mEqId)) (list 'Lsyl nth 'anl)) (list 'Lsyl lk 'anl) (h4 'hty) (h4 'hre))))))
					(with-dummies (aux1 aux2 aux3)
						`(!! iald i2
							(!! iald y
								(!! iald u (exp (exp (exp (Lmpd ,(bkK-ap 'bkK_ltSuccE pi2 (h3 pi) (list 'Lsyl 'anr wb2)) (eord (exp ,lt) (exp ,eq)))))))))))))
		# After the copy of temporary `i` to parameter slot `i`, parameter slots below `i + 1` hold the argument values
		(theorem F bkK_tmp2
			((bound i set) (G (wff i)) (L class) (j m a g r r2 set) (hm #"G -> word_below (ms (bk_n L j)) m")
				(hi #"G -> word_below (bk_len a) i")
				(hE #"G -> x_movEffect r r2 (bk_reg i) (x_reg r (bk_reg (pAdd (pAdd (bk_k L j) m) i)))")
				(ht #"G -> bkK_t2 L j m a g r i"))
			#"G -> bkK_t2 L j m a g r2 (ms i)"
			(mm1-proof
				(let*
					((h3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l))))
						(h4 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l))))
						(h5 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l))))
						(h6 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l 'l)))) (wbl (bkK-P 'l 'l 'r))
						(nth (bkK-P 'l 'r)) (lk 'anr) (pi '(Lsyl indNatCv (Lsyl anl hi)))
						(pKM '(sylc pAddNat (La1i pTheNat) (Lsyl indNatCv (Lsyl anl hm))))
						(pi2 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbl)))
						(r5 '(sylc pAddNat (La1i (gd1 tu2))))
						(old
							(list 'Lmpd lk
								(list 'Lmpd nth (list 'Lmpd wbl `(Lsyl eal (Lsyl eal (Lsyl eal ,(h3 'ht))))))))
						(ne1
							(list 'mtd (bkK-ap 'bkK_ltNe (list 'Lsyl pi2 'anll) 'anr)
								(list 'exp (bkK-ap 'bk_regInj (list 'Lsyl pi2 'an3l) (h6 pi) 'anr))))
						(pa1
							(list 'mEqTrd
								(bkK-ap 'bkK_effOther (h5 'hE) (bkK-app r5 (list (list 'Lsyl pi2 'anll))) ne1)
								(list 'Lmpd 'anr (list 'Lsyl 'anl (list 'Lsyl old 'anll)))))
						(notlt
							(list 'mpbird (list 'noteqd (list 'Lsyl 'word_ltCongL 'anr))
								(list 'Lsyl 'ordIrrefl (h5 pi))))
						(pa2
							(list 'mEqTrd '(Lsyl x_atCong (Lsyl Taddeq2 anr))
								(list 'mEqTrd (list 'Lsyl 'anl (h5 'hE)) (list 'mEqTrd '(Lsyl x_atCong (Lsyl Taddeq2 (Lsyl Taddeq2 (opsSym anr)))) (list 'Lmpd notlt (list 'Lsyl 'anr (list 'Lsyl old 'anll)))))))
						(pa
							(list 'Lmpd (bkK-ap 'bkK_ltSuccE (list 'Lsyl pi2 'anl) (h4 pi) 'anr)
								(list 'eord (list 'exp pa1) (list 'exp pa2))))
						(ilt (bkK-ap 'bkK_geLt (list 'Lsyl pi2 'anl) (h4 pi) '(La1i mEqId) 'anr))
						(nlt
							(list 'mtd (list 'Lsyl 'ordIrrefl (h4 pi))
								(list 'exp (bkK-ap 'ordTrans (h5 pi) (list 'Lsyl ilt 'anl) 'anr))))
						(lt2
							(list 'mpbid
								(list 'Lsyl 'ordLtCongR (list 'Daddcom (list 'Lsyl pi2 'anl) (h4 pKM)))
								(bkK-ap 'bkK_ltAddR (h4 pi) ilt (h4 pKM))))
						(ne2
							(list 'mtd (bkK-ap 'bkK_ltNe (h4 pi) lt2)
								(list 'exp (list 'opsSym (bkK-ap 'bk_regInj (list 'sylc 'pAddNat (h5 pKM) (list 'Lsyl pi2 'anll)) (h5 pi) 'anr)))))
						(pb
							(list 'mEqTrd
								(bkK-ap 'bkK_effOther (h4 'hE) (bkK-app r5 (list (list 'sylc 'pAddNat (h4 pKM) (list 'Lsyl pi2 'anl)))) ne2)
								(list 'Lmpd nlt (list 'Lsyl 'anr (list 'Lsyl old 'anl))))))
					(with-dummies (aux1 aux2 aux3) `(!! iald i2 (!! iald y (!! iald u (exp (exp (exp (iand (exp ,pa) (exp ,pb))))))))))))
		# After `mov rcx, imm`, all parameter slots still hold the argument values
		(theorem F bkK_tmp3
			((G wff) (L class) (j m a g r r2 set) (V class) (hE #"G -> x_movEffect r r2 x_rcx V")
				(ht #"G -> bkK_t2 L j m a g r (bk_len a)"))
			#"G -> bkK_t3 a g r2"
			(mm1-proof
				(let*
					((h3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l)))) (wbl (bkK-P 'l 'l 'r))
						(pi2 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbl))))
					(refine
						`(!! iald i2
							(!! iald y
								(!! iald u (exp (exp (exp (mEqTrd ,(bkK-ap 'bkK_effOther (h3 'hE) (list 'sylc 'pAddNat '(La1i (gd1 tu2)) pi2) (list 'Lsyl 'bk_regNeRcx pi2)) (Lmpd (Lsyl anr ,wbl) (Lsyl anl (Lmpd anr (Lmpd ,(bkK-P 'l 'r) (Lmpd ,wbl (Lsyl eal (Lsyl eal (Lsyl eal ,(h3 'ht))))))))))))))))))))
		# Jump: phase bounds
		(theorem F bkK_leJsz ((Z A class))
			#"pNat Z -> (paLT Z (bk_len A) \/ Z = bk_len A) -> paLT Z (bk_jsz A)"
			(mm1-proof
				(let*
					((pl '(La1i pTheNat))
						(eq
							(list 'mEqTrd (list 'Daddass pl pl '(La1i tu2))
								(list 'mEqTrd '(Lsyl Taddeq2 (Lsyl Taddeq2 (La1i (ax_mp wrW_s1 Teqcom)))) (list 'Lsyl 'Taddeq2 (list 'sylc 'pAddS pl '(La1i tu1))))))
						(lj
							(list 'mpbird (list 'Lsyl 'ordLtCongR eq)
								(bkK-ap 'bkK_ltPlus pl (list 'sylc 'pAddNat pl '(La1i tu1))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
						(list 'exp
							(list 'Lmpd 'anr
								(list 'eord (list 'exp (bkK-ap 'ordTrans '(Lsyl anl anl) 'anr (list 'Lsyl lj 'anl))) (list 'exp (list 'mpbird (list 'Lsyl 'word_ltCongL 'anr) (list 'Lsyl lj 'anl))))))))))
		(theorem F bkK_jLt
			((G wff) (O Z S A class) (hO #"G -> pNat O") (hZ #"G -> pNat Z") (hlt #"G -> paLT Z (bk_jsz A)")
				(hfit #"G -> paLT (pAdd O (bk_jsz A)) S \/ pAdd O (bk_jsz A) = S"))
			#"G -> paLT (pAdd O Z) S"
			`(Lmpd hfit @ eord
				(exp
					,(bkK-ap 'ordTrans '(Lsyl (sylc pAddNat hO hZ) anl) '(Lsyl (bytes_shiftLt hO hZ hlt) anl)
						'anr)) (exp @ mpbid (Lsyl ordLtCongR anr) (Lsyl (bytes_shiftLt hO hZ hlt) anl))))
		# Jump: the steps
		# Below a slot count `B < 12`
		(theorem F bkK_lt11 ((A B class))
			#"pNat A -> paLT A B -> paLT B (Tb0 (Tb0 (Tb1 u1))) -> paLT A (Tb1 (Tb1 (Tb0 u1)))"
			(let*
				((pA '(Lsyl anll anl))
					(fin
						(lambda (x)
							(list 'mpbid (list 'sylc 'ordSucc pA (list 'La1i (bkK-nat 11)))
								(list 'mpbid (list 'La1i (list 'ax_mp (list 'ax_mp (bkK-suc 11) 'Teqcom) 'ordLtCongR)) x)))))
				(list 'exp
					(list 'exp
						(list 'Lmpd '(sylc ordSuccBound anll anlr)
							(list 'eord (list 'exp (fin '(mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))))
								(list 'exp (fin (bkK-ap 'ordTrans (list 'Lsyl 'pSuccNat pA) 'anr '(Lsyl anr anl))))))))))
		# The layout phases are table phases
		(def F local bkK_nxAll ((L class) (c0 set) (J M T O class) (dummy q2 r2 set)) wff
			#"A. r2 A. q2 (word_below (bk_size L J M) q2 -> bk_phJmp L c0 J M T O q2 r2 -> bk_ph L c0 (bk_idx L J M q2) r2)")
		(theorem F bkK_jNext
			((bound r2 q2 set) (G (wff r2 q2)) (L T O class) (c0 j m q set) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (ms (bk_n L j)) m")
				(hq #"G -> word_below (bk_size L j m) q") (he #"G -> q2 = ms q")
				(hwb #"G -> word_below (bk_size L j m) q2") (hph #"G -> bk_phJmp L c0 j m T O q2 r2")
				(hnx #"G -> bkK_nxAll L c0 j m T O"))
			#"G -> bk_ph L c0 (ms (bk_idx L j m q)) r2"
			(let*
				((pq '(Lsyl indNatCv (Lsyl anl hq))) (pidx `(Lsyl anl ,(bkK-ap 'bk_idxLt 'hsrc 'hj 'hm 'hq)))
					(idxEq
						(list 'bkK_idxAdd 'hsrc 'hj 'hm pq '(La1i tu1)
							(list 'mEqTrd (list 'Lsyl 'bkK_add1 pq) '(opsSym he)))))
				`(mpbird (Lsyl bkK_phCong (mEqTrd (opsSym (Lsyl bkK_add1 ,pidx)) (opsSym ,idxEq)))
					(Lmpd hph (Lmpd hwb (Lsyl eal (Lsyl eal hnx)))))))
		(define (bkK-jph hT henv reg)
			(list 'Lsyl 'iex
				(list 'Lsyl 'iex (list 'Lsyl 'iex (list 'Lsyl 'iex (list 'iand (list 'iand hT henv) reg))))))
		# Copy of argument `i` to its temporary
		(theorem F bkK_j1
			((bound j m q x a g s i set) (G (wff j m q x a g s i)) (L T O class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hO #"G -> pNat O")
				(hfit #"G -> paLT (pAdd O (bk_jsz a)) (bk_size L j m) \/ pAdd O (bk_jsz a) = bk_size L j m")
				(hins #"G -> bkK_insAll L j m x a O q") (hjok #"G -> bk_jmpOk L j m x a")
				(hnx #"G -> bkK_nxAll L c0 j m T O") (hT #"G -> T = ir_jmp x a")
				(henv #"G -> bk_env L c0 j m T g s") (hi #"G -> word_below (bk_len a) i")
				(hqi #"G -> q = pAdd O i") (hre #"G -> bk_regEnv L j m g r") (ht #"G -> bkK_t1 L j m a g r i")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(pq '(Lsyl indNatCv (Lsyl anl hq))) (pm '(Lsyl indNatCv (Lsyl anl hm)))
						(pi '(Lsyl indNatCv (Lsyl anl hi)))
						(pKM '(sylc pAddNat (La1i pTheNat) (Lsyl indNatCv (Lsyl anl hm))))
						(rng (list 'bkK_argRng src 'hj 'hm 'hjok 'hi))
						(hE (list 'bkK_jIns src 'hj 'hm 'hq 'hins '(sylc bkK_jc1 hi hqi)))
						(pD (list 'sylc 'pAddNat pKM pi))
						(rD
							(bkK-ap 'bk_regRange pD
								(bkK-ap 'bkK_lt11 pD (list 'bytes_shiftLt pKM pi '(Lsyl anr hi)) (list 'Lsyl (bkK-P 'l 'r 'r 'r) 'hjok))))
						(tye '(Lsyl anl (Lsyl anr henv))) (g3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l))))
						(g4 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l))))
						(c3 (lambda (h) (list 'Lsyl h 'anl))) (eff (bkK-P 'l 'l 'r)) (fq2 (bkK-P 'l 'r 'l))
						(eq2 (bkK-P 'l 'r 'r))
						(q2eq
							(list 'mEqTrd eq2
								(list 'mEqTrd (list 'Lsyl 'Tsuceq (g3 'hqi)) (list 'opsSym (list 'sylc 'pAddS (g3 'hO) (g3 pi))))))
						(tmp
							(list 'bkK_tmp1 (g3 src) (g3 'hj) (g3 'hm) (g3 'hjok) (g3 'hi) (g3 tye) (g3 'hre)
								eff (g3 'ht))) (re (list 'bkK_keepHi (g3 pm) (g3 pi) eff (g3 'hre)))
						(wb
							(lambda (dj)
								(list 'iand (c3 fq2) (list 'mpbird (list 'Lsyl 'word_ltCongL (c3 q2eq)) (list 'bkK_jLt (g4 'hO) (list 'Lsyl 'pSuccNat (g4 pi)) (bkK-ap 'bkK_leJsz (list 'Lsyl 'pSuccNat (g4 pi)) (list dj (c3 'anr))) (g4 'hfit))))))
						(jn
							(lambda (dj reg)
								(list 'bkK_jNext (g4 src) (g4 'hj) (g4 'hm) (g4 'hq) (c3 eq2) (wb dj) (bkK-jph (g4 'hT) (g4 'henv) reg) (g4 'hnx))))
						(ylt
							(list '!! 'opsUseNat 'i3 (list 'Lsyl 'pSuccNat (g3 pi))
								(jn 'orld (list 'orld (list 'orld (list 'Lsyl 'iex (list 'iand (list 'iand (list 'iand 'anrl (list 'mpbird '(Lsyl word_ltCongL anrr) (c3 'anr))) (list 'mEqTrd (c3 q2eq) '(Lsyl Taddeq2 (opsSym anrr)))) (list 'iand (c3 re) (list 'mpbid '(Lsyl bkK_t1C (opsSym anrr)) (c3 tmp))))))))))
						(u4 (lambda (h) (bkK-up h 4))) (u3 (lambda (h) (bkK-up h 3)))
						(t2
							(list '!! 'iald 'i2
								(list '!! 'iald 'y (list '!! 'iald 'u (list 'exp (list 'exp (list 'exp (list 'iand (list 'exp (list 'sylc 'absurd (list 'Lsyl 'ordZeroLeast (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (bkK-P 'l 'l 'l 'r)))) (list 'mpbid (list 'Lsyl 'ordLtCongR (u4 'anrr)) 'anr))) (list 'exp (list 'Lmpd (bkK-P 'l 'r) (list 'Lmpd (bkK-P 'l 'l 'r) (list 'Lmpd (list 'iand (bkK-P 'l 'l 'l 'r 'l) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'opsSym (bkK-up (c3 'anr) 4))) (bkK-P 'l 'l 'l 'r 'r))) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'eal (bkK-up (c3 tmp) 4))))))))))))))))
						(yeq
							(list '!! 'opsUseNat 'i3 '(La1i pZeroNat)
								(jn 'orrd (list 'orld (list 'orrd (list 'Lsyl 'iex (list 'iand (list 'iand '(Lsyl indNatCv anrl) (list 'orld (list 'mpbird '(Lsyl word_ltCongL anrr) (list 'mpbid (list 'Lsyl 'ordLtCongR (c3 'anr)) (list 'Lsyl 'bkT_posS (g4 pi)))))) (list 'iand (list 'mEqTrd (c3 q2eq) (list 'Lsyl 'Taddeq2 (list 'opsSym (list 'mEqTrd '(Lsyl Taddeq2 anrr) (list 'mEqTrd '(La1i (ax_mp pTheNat pAdd0)) (list 'opsSym (c3 'anr))))))) t2))))))))
						(kmov
							(list '!! 'iald 'r2
								(list 'exp (list '!! 'opsUseNat 'q2 (list 'Lsyl 'pSuccNat (list 'Lsyl pq 'anl)) (list 'Lmpd (bkK-ap 'ordSuccBound (list 'Lsyl pi 'anll) '(Lsyl anr (Lsyl hi anll))) (list 'eord (list 'exp yeq) (list 'exp ylt))))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25)
						(bkK-ap 'bkK_movR 'hok (list 'Lsyl 'anl il) (list 'Lsyl 'anr il) hE
							(list 'Lsyl 'anl rng) (list 'Lsyl 'anr rng) (list 'Lsyl 'anl rD)
							(list 'Lsyl 'anr rD) 'hp 'hst 'hcfg kmov)))))
		(theorem F bkK_jszLt2 ((Z A class))
			#"pNat Z -> (paLT Z (bk_len A) \/ Z = bk_len A) -> paLT (pAdd (bk_len A) Z) (bk_jsz A)"
			(mm1-proof
				(let*
					((pl '(La1i pTheNat))
						(ll
							(list 'mpbird
								(list 'Lsyl 'ordLtCongR '(Lsyl Taddeq2 (La1i (ax_mp wrW_s1 Teqcom))))
								(bkK-ap 'bkK_ltPlus (list 'sylc 'pAddNat pl pl) '(La1i tu1)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						(list 'exp
							(list 'Lmpd 'anr
								(list 'eord (list 'exp (bkK-ap 'ordTrans (list 'sylc 'pAddNat pl '(Lsyl anl anl)) (list 'bytes_shiftLt pl '(Lsyl anl anl) 'anr) ll)) (list 'exp (list 'mpbird '(Lsyl word_ltCongL (Lsyl Taddeq2 anr)) ll)))))))))
		# Jump phases of the second and third kind
		(theorem F bkK_jphR2
			((bound x a g s i set) (G (wff x a g s i)) (L T O Q class) (c0 j m r set)
				(hT #"G -> T = ir_jmp x a") (henv #"G -> bk_env L c0 j m T g s")
				(hi #"G -> pNat i /\ (paLT i (bk_len a) \/ i = bk_len a)")
				(hq #"G -> Q = pAdd O (pAdd (bk_len a) i)") (ht #"G -> bkK_t2 L j m a g r i"))
			#"G -> bk_phJmp L c0 j m T O Q r"
			(with-dummies (aux1 aux2 aux3) (bkK-jph 'hT 'henv '(orld (orrd (Lsyl iex (iand hi (iand hq ht))))))))
		(theorem F bkK_jphR3
			((bound x a g s set) (G (wff x a g s)) (L T O Q class) (c0 j m r set) (hT #"G -> T = ir_jmp x a")
				(henv #"G -> bk_env L c0 j m T g s") (hq #"G -> Q = pAdd O (pAdd (Tb0 (bk_len a)) u1)")
				(hc #"G -> x_reg r x_rcx = bk_addr (bk_bs L (bk_tgt L j m x))") (ht #"G -> bkK_t3 a g r"))
			#"G -> bk_phJmp L c0 j m T O Q r"
			(with-dummies (aux1 aux2 aux3 aux4) (bkK-jph 'hT 'henv '(orrd (iand hq (iand hc ht))))))
		# Copy of temporary `i` to parameter slot `i`
		(theorem F bkK_j2
			((bound j m q x a g s i set) (G (wff j m q x a g s i)) (L T O class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hO #"G -> pNat O")
				(hfit #"G -> paLT (pAdd O (bk_jsz a)) (bk_size L j m) \/ pAdd O (bk_jsz a) = bk_size L j m")
				(hins #"G -> bkK_insAll L j m x a O q") (hjok #"G -> bk_jmpOk L j m x a")
				(hnx #"G -> bkK_nxAll L c0 j m T O") (hT #"G -> T = ir_jmp x a")
				(henv #"G -> bk_env L c0 j m T g s") (hi #"G -> word_below (bk_len a) i")
				(hqi #"G -> q = pAdd O (pAdd (bk_len a) i)") (ht #"G -> bkK_t2 L j m a g r i")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(pq '(Lsyl indNatCv (Lsyl anl hq))) (pi '(Lsyl indNatCv (Lsyl anl hi)))
						(pl '(La1i bkK_lenNat))
						(pKM '(sylc pAddNat (La1i bkK_kNat) (Lsyl indNatCv (Lsyl anl hm))))
						(hE (list 'bkK_jIns src 'hj 'hm 'hq 'hins '(sylc bkK_jc2 hi hqi)))
						(fit (list 'Lsyl (bkK-P 'l 'r 'r 'r) 'hjok)) (pD (list 'sylc 'pAddNat pKM pi))
						(rS
							(bkK-ap 'bk_regRange pD
								(bkK-ap 'bkK_lt11 pD (list 'bytes_shiftLt pKM pi '(Lsyl anr hi)) fit)))
						(rD
							(bkK-ap 'bk_regRange pi
								(bkK-ap 'bkK_lt11 pi (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Daddcom pl pKM)) (bkK-ap 'bkK_ltAddR pi '(Lsyl anr hi) pKM)) fit)))
						(g3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l))))
						(g4 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l))))
						(c3 (lambda (h) (list 'Lsyl h 'anl))) (eff (bkK-P 'l 'l 'r))
						(g2 (lambda (h) (list 'Lsyl h 'anll))) (eff2 '(Lsyl anr anl))
						(q2a
							(list 'mEqTrd 'anrr
								(list 'mEqTrd (list 'Lsyl 'Tsuceq (g2 'hqi)) (list 'mEqTrd (list 'opsSym (list 'sylc 'pAddS (g2 'hO) (list 'sylc 'pAddNat (g2 pl) (g2 pi)))) (list 'Lsyl 'Taddeq2 (list 'opsSym (list 'sylc 'pAddS (g2 pl) (g2 pi))))))))
						(le
							(list 'Lmpd (bkK-ap 'ordSuccBound (g2 pi) (g2 '(Lsyl anr hi)))
								'(eord (exp (orrd anr)) (exp (orld anr)))))
						(le3
							(list 'Lmpd (c3 le)
								(list 'eord '(exp (orld (mpbird (Lsyl word_ltCongL (Lsyl anrr anl)) anr))) '(exp (orrd (mEqTrd (Lsyl anrr anl) anr))))))
						(wb
							(list 'iand 'anrl
								(list 'mpbird (list 'Lsyl 'word_ltCongL q2a) (list 'bkK_jLt (g2 'hO) (list 'sylc 'pAddNat (g2 pl) (list 'Lsyl 'pSuccNat (g2 pi))) (bkK-ap 'bkK_jszLt2 (list 'Lsyl 'pSuccNat (g2 pi)) le) (g2 'hfit)))))
						(ph
							(list 'bkK_jphR2 (g3 'hT) (g3 'henv) (list 'iand '(Lsyl indNatCv anrl) le3)
								(list 'mEqTrd (c3 q2a) '(Lsyl Taddeq2 (Lsyl Taddeq2 (opsSym anrr))))
								(list 'mpbid '(Lsyl bkK_t2C (opsSym anrr)) (c3 (list 'bkK_tmp2 (g2 'hm) (g2 'hi) eff2 (g2 'ht))))))
						(kmov
							(list '!! 'iald 'r2
								(list 'exp (list '!! 'opsUseNat 'q2 (list 'Lsyl 'pSuccNat (list 'Lsyl pq 'anl)) (list '!! 'opsUseNat 'i3 (list 'Lsyl 'pSuccNat (g2 pi)) (list 'bkK_jNext (g3 src) (g3 'hj) (g3 'hm) (g3 'hq) (c3 'anrr) (c3 wb) ph (g3 'hnx))))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32)
						(bkK-ap 'bkK_movR 'hok (list 'Lsyl 'anl il) (list 'Lsyl 'anr il) hE
							(list 'Lsyl 'anl rS) (list 'Lsyl 'anr rS) (list 'Lsyl 'anl rD)
							(list 'Lsyl 'anr rD) 'hp 'hst 'hcfg kmov)))))
		# Operations form a prefix of the body: below a non-operation node there is no operation
		(theorem F bkK_notOpJ ((T class) (x a set)) #"T = ir_jmp x a -> ~ bk_isOp T"
			'(Lcon2 @ !! eex f @ !! eex b @ !! eex k @ Lsyl inot @ bkF_eqNe sem_neOJ))
		(theorem F bkK_opNz ((T class)) #"bk_isOp T -> ~ T = mz"
			'(!! eex f @ !! eex a @ !! eex k @ mtd (La1i @ bkT_pairNeMz ir_czIsSet)
				(exp @ mEqTrd (opsSym anl) anr)))
		(theorem F bkK_opPred ((L J class) (bound n set))
			#"finiteNat n -> bk_isOp (bk_node L J (ms n)) -> bk_isOp (bk_node L J n)"
			(mm1-proof
				(let*
					((msm '(Lsyl mSuccBridge anr))
						(opm
							(list 'mpbird (list 'Lsyl 'bkN_isOpCong (list 'Lsyl 'bkN_cong msm))
								'(Lsyl anr anl)))
						(ex (list 'Lsyl 'dne (list 'Lsyl '(con3 bkN_none) (list 'Lsyl 'bkK_opNz opm))))
						(fvm (list 'mpbid `(Lsyl foldL (Lsyl (bi1i mSetEq) ,(bkK-P 'r 'l 'r))) (bkK-P 'r 'r)))
						(pred (list 'mpbid '(Lsyl foldSuccEq (Lsyl anr anl)) fvm))
						(nv
							(list 'Lsyl 'bkN_val
								(list 'iand (list 'iand (bkK-P 'l 'l 'l 'r 'l 'l) `(Lsyl (bi2i mSetEq) ,(bkK-P 'l 'r))) (list 'mpbid `(Lsyl foldL (Lsyl eqcom ,(bkK-P 'l 'r))) (bkK-P 'l 'l 'r 'l))))))
					(refine
						`(exp
							(!! opsUse m (La1i successorExists)
								(Lmpd ,ex (!! opsElim b (!! opsElim m2 (!! opsElim t (exp (Lmpd ,pred (!! opsElim v (exp (!! opsUse n2 (La1i (!! ax_6 n2)) (Lmpd (Lsyl (bi1i bkN_edge) (Lsyl anrr anl)) (!! eximd f (!! eximd a (exp (Lsyl iex (mEqTrd ,nv anr)))))))))))))))))))))
		(theorem F bkK_opPredC ((L J M class))
			#"pNat M -> bk_isOp (bk_node L J (ms M)) -> bk_isOp (bk_node L J M)"
			'(exp @ !! opsUseNat n anl @ mpbid (Lsyl bkN_isOpCong @ Lsyl bkN_cong anrr) @ sylc bkK_opPred
				anrl (mpbird (Lsyl bkN_isOpCong @ Lsyl bkN_cong @ Lsyl Tsuceq anrr) (Lsyl anr anl))))
		(def F local bkK_pdP ((L J N class) (dummy d set)) class
			#"{d | finiteNat d /\ (pNat N -> bk_isOp (bk_node L J (pAdd N d)) -> bk_isOp (bk_node L J N))}")
		(theorem F bkK_pdAt ((L J N class) (t set))
			#"t ec. bkK_pdP L J N <-> finiteNat t /\ (pNat N -> bk_isOp (bk_node L J (pAdd N t)) -> bk_isOp (bk_node L J N))"
			'(!! mBeta d @ aneqd bFin @ imeq2d @ imeq1d @ Lsyl bkN_isOpCong @ Lsyl bkN_cong @ Lsyl Taddeq2
				@ bi2i mSetEq))
		(theorem F bkK_pdInd ((L J N class)) #"zIndC (bkK_pdP L J N)"
			(mm1-proof
				(let*
					((ih '(Lsyl (bi1i bkK_pdAt) (Lsyl anl anll)))
						(pa (list 'Lsyl 'indNatCv (list 'Lsyl 'anl ih)))
						(eqb
							(list 'mEqTrd '(Lsyl Taddeq2 (Lsyl mSuccBridge (Lsyl anr anll)))
								(list 'sylc 'pAddS 'anlr pa)))
						(op1
							(bkK-ap 'bkK_opPredC (list 'sylc 'pAddNat 'anlr pa)
								(list 'mpbid (list 'Lsyl 'bkN_isOpCong (list 'Lsyl 'bkN_cong eqb)) 'anr))))
					(refine
						(list 'iani
							'(!! ax_gen z
								(Lsyl (bi2i bkK_pdAt) (iand finiteZero (exp (exp (mpbid (Lsyl bkN_isOpCong (Lsyl bkN_cong (mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anll)) (Lsyl pAdd0 anlr)))) anr))))))
							(list '!! 'ax_gen 'a
								(list '!! 'ax_gen 'b (list 'exp (list 'Lsyl '(bi2i bkK_pdAt) (list 'iand '(sylc finiteStep (Lsyl anl (Lsyl (bi1i bkK_pdAt) anl)) anr) (list 'exp (list 'exp (list 'Lmpd op1 (list 'Lmpd 'anlr (list 'Lsyl 'anr ih)))))))))))))))
		(theorem F bkK_opDown ((L J N class) (bound d set))
			#"pNat N -> finiteNat d -> bk_isOp (bk_node L J (pAdd N d)) -> bk_isOp (bk_node L J N)"
			'(exp @ exp @ Lmpd anr @ Lmpd anll @ Lsyl anr @ Lsyl (bi1i bkK_pdAt) @ Lsyl
				(finiteInduction bkK_pdInd) anlr))
		# An operation node lies below a non-operation node
		(theorem F bkK_opLt ((L J M I class))
			#"pNat M -> ~ bk_isOp (bk_node L J M) -> bk_isOp (bk_node L J I) -> paLT I M"
			(mm1-proof
				(let*
					((pI '(Lsyl fw_nodeNat (mpbid (noteqd (Lsyl Teqeq2 (La1i bkT_mzCz))) (Lsyl bkK_opNz anr)))))
					(refine
						(list 'exp
							(list 'exp
								(list 'Lmpd (list 'sylc 'word_compare pI 'anll) (list 'eord '(exp (Lmpd anr (!! opsElim k9 (exp (sylc absurd (Lsyl anlr anll) (Lmpd (mpbird (Lsyl bkN_isOpCong (Lsyl bkN_cong anrr)) (Lsyl anr anll)) (Lmpd anrl (Lsyl bkK_opDown (Lsyl anll anll))))))))) '(exp anr)))))))))
		(theorem F bkK_numC ((M N class)) #"M = N -> bk_num M = bk_num N"
			'(!! mAbsCond y @ !! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ aneq2d Teqeq2))
		(theorem F bkK_isOpI ((T F A class) (bound k set) (hf #"ir_isSet F") (ha #"ir_isSet A"))
			#"T = ir_op F A k -> bk_isOp T"
			'(!! opsUse f9 (La1i hf) @ !! opsUse a9 (La1i ha) @ Lsyl iex @ Lsyl iex @ Lsyl iex @ mEqTrd
				anll @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (opsSym @ Lsyl anr anl) @ sylc
				ir_pairEq (opsSym anr) (La1i mEqId)))
		# An `addr` witness of `x` gives the value of `x` (an infinite index forces node 0)
		(theorem F bkK_addrLook
			((bound n i v s k set) (G (wff n i v s k)) (L class) (j m x g set)
				(had #"G -> bk_addrEnv L j m g") (hm #"G -> pNat m") (hnop #"G -> ~ bk_isOp (bk_node L j m)")
				(hx #"G -> x = bk_num n") (hn #"G -> pAdd (pAdd i n) u1 = m")
				(hnode #"G -> bk_node L j i = ir_op (ir_fAddr v s) cz k"))
			#"G -> ir_look g x v"
			(mm1-proof
				(let ((u (lambda (h) (list 'Lsyl h 'anl))))
					(let ((u2 (lambda (h) (list 'Lsyl h 'anll))))
						(let
							((inst (mm1-efn (lambda (up pz hsum) (mm1-lazy (tac-bind (mm1-call up 'hnode) (lambda (%v17) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call up 'had) (lambda (%v10) (tac-return (list 'Lsyl 'eal %v10)))) (lambda (%v11) (tac-return (list 'Lsyl 'eal %v11)))) (lambda (%v12) (tac-return (list 'Lsyl 'eal %v12)))) (lambda (%v13) (tac-return (list 'Lsyl 'eal %v13)))) (lambda (%v14) (tac-return (list 'Lsyl 'eal %v14)))) (lambda (%v15) (tac-return (list 'Lmpd pz %v15)))) (lambda (%v16) (tac-return (list 'Lmpd hsum %v16)))) (lambda (%v18) (tac-return (list 'Lmpd %v17 %v18)))))))))))
							(tac-bind
								(tac-bind (tac-bind (mm1-call inst u '(Lsyl indNatCv anr) (u 'hn)) (lambda (%v19) (tac-return (list 'mpbird (bkK-ap 'bk_lookNth '(Lsyl indNatCv anr) (u 'hx)) %v19)))) (lambda (%v20) (tac-return (list 'exp %v20))))
								(lambda (fin) (let ((numx (list 'mEqTrd (u2 'hx) (list 'mEqTrd '(Lsyl fw_numInf (Lsyl anr anl)) '(opsSym (mEqTrd (Lsyl bkK_numC anrr) (La1i bk_numZero))))))) (let ((m1 (list 'mEqTrd (list 'opsSym (u2 'hn)) (list 'mEqTrd '(Lsyl Taddeq1 (Lsyl fw_addInf (Lsyl anr anl))) '(La1i (Tadd01 tu1)))))) (let ((isop (list 'Lsyl (list 'bkK_isOpI (bkK-pS 'ir_n8IsSet (bkK-pS 'ir_setIsSet 'ir_setIsSet)) 'ir_czIsSet) (u2 'hnode)))) (let ((ilt (bkK-ap 'bkK_opLt (u2 'hm) (u2 'hnop) isop))) (let ((ieq (bkK-ap 'ordLtOne (bkK-ap 'bk_ltNat (u2 'hm) ilt) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'mEqTrd m1 '(La1i (ax_mp wrW_s0 Teqcom)))) ilt)))) (let ((sum (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'mEqTrd (list 'sylc 'pAddEq ieq 'anrr) '(La1i (ax_mp pZeroNat pAdd0)))) (list 'mEqTrd '(La1i (Tadd01 tu1)) (list 'opsSym m1))))) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call inst u2 '(Lsyl indNatCv anrl) sum) (lambda (%v21) (tac-return (list 'mpbird (bkK-ap 'bk_lookNth '(Lsyl indNatCv anrl) numx) %v21)))) (lambda (%v22) (tac-return (list '!! 'opsUseNat 'z0 '(La1i pZeroNat) %v22)))) (lambda (%v23) (tac-return (list 'exp %v23)))) (lambda (inf) (refine (list 'casesd fin inf)))))))))))))))))
		# Jump: the target block
		(theorem F bkK_dropFin ((L class) (n l set)) #"bk_drop L n l -> finiteNat n"
			'(!! eex z @ !! eex j @ mpbid (Lsyl finiteCEq @ Lsyl (bi1i mSetEq) anlr)
				(Lsyl bkT_foldFin anr)))
		(theorem F bkK_nthFin ((L X class) (n set)) #"bk_nth L n X -> finiteNat n"
			'(!! eex l @ !! eex r @ !! eex x @ Lsyl bkK_dropFin anll))
		# Membership in `bk_addrOf`
		(def F local bkK_aoK ((L J M X class) (z set) (dummy i k n s v set)) wff
			#"E. n E. i E. v E. s E. k ((((X = bk_num n /\ pAdd (pAdd i n) u1 = M) /\ bk_node L J i = ir_op (ir_fAddr v s) cz k)) /\ z es. v)")
		(theorem F bkK_aoMem ((L J M X class) (z set)) #"z ec. bk_addrOf L J M X <-> bkK_aoK L J M X z"
			'(!! clabE w @ !! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux5 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq2d elemEq))
		# The code value named by an `addr` result is its value in the environment
		(theorem F bkK_addrOfV
			((bound n0 i0 v s0 k0 set) (G (wff n0 i0 v s0 k0)) (L class) (j m x g set)
				(had #"G -> bk_addrEnv L j m g") (hm #"G -> pNat m") (hnop #"G -> ~ bk_isOp (bk_node L j m)")
				(hlk #"G -> ir_look g x v") (hx #"G -> x = bk_num n0") (hn #"G -> pAdd (pAdd i0 n0) u1 = m")
				(hnode #"G -> bk_node L j i0 = ir_op (ir_fAddr v s0) cz k0"))
			#"G -> bk_addrOf L j m x = v"
			(mm1-proof
				(let*
					((u (lambda (h) (list 'Lsyl h 'anl)))
						(lk1
							(list 'bkK_addrLook (u 'had) (u 'hm) (u 'hnop) (bkK-P 'r 'l 'l 'l)
								(bkK-P 'r 'l 'l 'r) (bkK-P 'r 'l 'r)))
						(veq (list 'sylc 'ir_lookFun lk1 (u 'hlk))))
					(refine
						`(!! iald z
							(bitrd (La1i bkK_aoMem)
								(bitr4d (ibid (!! opsElim n1 (!! opsElim i1 (!! opsElim v1 (!! opsElim s1 (!! opsElim k1 (exp (mpbid (Lsyl elemEq2 ,veq) ,(bkK-P 'r 'r)))))))) (exp (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (Lsyl hx anl) (Lsyl hn anl)) (Lsyl hnode anl)) anr)))))))) (La1i mMember))))))))
		(theorem F bkK_tgtAt ((L J M X class) (y set) (bound j set))
			#"finiteNat y -> (pEl y (pAb j (word_below (bk_nb L) j /\ bk_bv L j = bk_addrOf L J M X)) <-> word_below (bk_nb L) y /\ bk_bv L y = bk_addrOf L J M X)"
			'(syl5bb
				(bitr bElCv
					(!! mBeta j @ aneqd bFin @ aneqd (aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq)))
						(Lsyl Teqeq1 @ bkF_cFst @ bkF_cAt (bi2i mSetEq)))) bian1))
		# The jump target is the block with the named code value
		(theorem F bkK_tgtEq
			((bound j set) (G (wff j)) (L J M X class) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hv #"G -> bk_bv L j = bk_addrOf L J M X"))
			#"G -> bk_tgt L J M X = j"
			(mm1-proof
				(let* ((u (lambda (h) (list 'Lsyl h 'anll))) (dist '(Lsyl anll (Lsyl anr (Lsyl anr hsrc)))))
					(refine
						`(sylc (!! pTheid x) (Lsyl indNatCv (Lsyl anl hj))
							(!! iald y
								(exp (bitrd (Lsyl (!! bkK_tgtAt aux1) anr) (bitrd (ibid (exp (Lmpd (mEqTrd (Lsyl anr anr) (opsSym ,(u 'hv))) (Lmpd ,(u 'hj) (Lmpd (Lsyl anl anr) (Lsyl eal (Lsyl eal ,(u dist))))))) (exp (iand (iand (Lsyl anr anl) (mpbird (Lsyl word_ltCongL anr) (Lsyl anr ,(u 'hj)))) (mEqTrd (bkF_cFst (bkF_cAt anr)) ,(u 'hv))))) (bicomd (Lsyl bSingleAt anr)))))))))))
		# The jump target `j2` and the code value `v` of `x`
		(theorem F bkK_tgtUse
			((bound j2 v set) (G Q wff) (L class) (j m x a g set) (hsrc #"G -> bk_src L")
				(hjok #"G -> bk_jmpOk L j m x a") (had #"G -> bk_addrEnv L j m g") (hm #"G -> pNat m")
				(hnop #"G -> ~ bk_isOp (bk_node L j m)")
				(h
					#"G /\ (word_below (bk_nb L) j2 /\ (bk_tgt L j m x = j2 /\ (bk_bv L j2 = v /\ ir_look g x v))) -> Q"))
			#"G -> Q"
			(mm1-proof
				(let*
					((c (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l)))) (xn (bkK-P 'l 'l 'r 'l))
						(eqm (bkK-P 'l 'l 'r 'r)) (nd (bkK-P 'l 'r))
						(lk (list 'bkK_addrLook (c 'had) (c 'hm) (c 'hnop) xn eqm nd))
						(ao (list 'bkK_addrOfV (c 'had) (c 'hm) (c 'hnop) lk xn eqm nd)))
					(with-dummies (aux1 aux2)
						`(Lmpd (Lsyl anll hjok)
							(!! opsElim n0
								(!! opsElim i0 (!! opsElim v (!! opsElim s0 (!! opsElim k0 (impd (exp (impd (exp (!! opsElim j2 (exp (Lsyl h (iand ,(c 'Lid) (iand (Lsyl anl anr) (iand ,(list 'bkK_tgtEq (c 'hsrc) '(Lsyl anl anr) (list 'mEqTrd '(Lsyl anr anr) (list 'opsSym ao))) (iand (Lsyl anr anr) ,lk)))))))))))))))))))))
		(theorem F bkK_idxCongM ((L J M N Q R class)) #"M = N -> Q = R -> bk_idx L J M Q = bk_idx L J N R"
			'(exp @ Lsyl Taddeq2 @ sylc pAddEq (Lsyl bkK_sumN anl) anr))
		# The start of a block is a word slot
		(theorem F bkK_bsSlot
			((G wff) (L class) (j set) (hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j"))
			#"G -> (pNat (bk_bs L j) /\ paLT (bk_bs L j) (bk_total L)) /\ bytes_seq (x_at (bk_E L) (bk_bs L j)) bk_ten"
			(mm1-proof
				(let*
					((u (lambda (h) (bkK-up h 2))) (src '(Lsyl anl hok))
						(wm
							'(iand (Lsyl anrl anl)
								(mpbird (Lsyl word_ltCongL (Lsyl anrr anl)) (La1i (ax_mp pTheNat bkT_posS)))))
						(wq
							(list 'iand 'anrl
								(list 'mpbird '(Lsyl word_ltCongL anrr) (list 'Lsyl 'anr (bkK-ap 'bk_sizePos (u src) (u 'hj) wm)))))
						(e
							'(mEqTrd (opsSym (La1i bk_idxStart))
								(sylc bkK_idxCongM (opsSym (Lsyl anrr anl)) (opsSym anrr)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						`(!! opsUseNat m0 (La1i pZeroNat)
							(!! opsUseNat q0 (La1i pZeroNat)
								(iand (iand (mpbird (Lsyl bNatCong ,e) (Lsyl anl ,(bkK-ap 'bk_idxLt (u src) (u 'hj) wm wq))) (mpbird (Lsyl word_ltCongL ,e) (Lsyl anr ,(bkK-ap 'bk_idxLt (u src) (u 'hj) wm wq)))) (mpbird (Lsyl wrW_seqCongM (Lsyl x_atCong ,e)) ,(bkK-ap 'bkK_slotSeq (u 'hok) (u 'hj) wm wq)))))))))
		# Every jump argument has a value
		(def F local bkK_argsEx ((A class) (g set) (dummy i u y set)) wff
			#"A. i (word_below (bk_len A) i -> E. y E. u (bk_nth A i y /\ ir_look g y u))")
		(def F local bkK_ex1 ((A I class) (g set) (dummy u y set)) wff
			#"E. y E. u (bk_nth A I y /\ ir_look g y u)")
		(theorem F bkK_argEx1
			((bound i set) (G (wff i)) (L class) (j m x a g set) (hm #"G -> word_below (ms (bk_n L j)) m")
				(hjok #"G -> bk_jmpOk L j m x a") (hty #"G -> bk_tyEnv L j m g")
				(hi #"G -> word_below (bk_len a) i"))
			#"G -> bkK_ex1 a i g"
			(mm1-proof
				(let*
					((u3 (lambda (h) (bkK-up h 3)))
						(pKM '(sylc pAddNat (La1i bkK_kNat) (Lsyl indNatCv (Lsyl anl hm))))
						(nlt (bkK-P 'r 'r 'l)) (pn (bkK-ap 'bk_ltNat (u3 pKM) nlt))
						(ty (list 'Lmpd (list 'iand (list 'Lsyl 'bkK_natFin pn) nlt) `(Lsyl eal ,(u3 'hty)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						`(Lmpd (Lmpd hi (Lsyl eal (Lsyl anr hjok)))
							(!! opsElim y
								(impd (exp (!! opsElim t (impd (exp (!! opsElim n (exp (Lmpd ,ty (!! opsElim x2 (exp (Lsyl iex (Lsyl iex (iand ,(bkK-P 'l 'l 'l 'r) (mpbird ,(bkK-ap 'bk_lookNth (list 'Lsyl pn 'anl) (bkK-P 'l 'r 'l)) (Lsyl anl anr)))))))))))))))))))))
		(theorem F bkK_argEx
			((G wff) (L class) (j m x a g set) (hm #"G -> word_below (ms (bk_n L j)) m")
				(hjok #"G -> bk_jmpOk L j m x a") (hty #"G -> bk_tyEnv L j m g"))
			#"G -> bkK_argsEx a g"
			(with-dummies (aux1 aux2) '(!! iald i @ exp @ bkK_argEx1 (Lsyl hm anl) (Lsyl hjok anl) (Lsyl hty anl) anr)))
		# The target address to rcx
		(theorem F bkK_j2e
			((bound j m q x a g s set) (G (wff j m q x a g s)) (L T O class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hO #"G -> pNat O")
				(hfit #"G -> paLT (pAdd O (bk_jsz a)) (bk_size L j m) \/ pAdd O (bk_jsz a) = bk_size L j m")
				(hins #"G -> bkK_insAll L j m x a O q") (hjok #"G -> bk_jmpOk L j m x a")
				(hnx #"G -> bkK_nxAll L c0 j m T O") (hT #"G -> T = ir_jmp x a")
				(henv #"G -> bk_env L c0 j m T g s") (hqi #"G -> q = pAdd O (Tb0 (bk_len a))")
				(ht #"G -> bkK_t2 L j m a g r (bk_len a)") (hst #"G -> x_state (bk_image L) p r")
				(hp #"G -> p = bk_addr (bk_idx L j m q)") (hcfg #"G -> a64_cfg p r tr t")
				(hnop #"G -> ~ bk_isOp (bk_node L j m)"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(pq '(Lsyl indNatCv (Lsyl anl hq))) (pl '(La1i bkK_lenNat))
						(tb '(sylc pAddNat (La1i bkK_lenNat) (La1i bkK_lenNat)))
						(hE (list 'bkK_jIns src 'hj 'hm 'hq 'hins '(Lsyl bkK_jc3 hqi)))
						(bs '(bkK_bsSlot (Lsyl hok anl) (Lsyl anl anr)))
						(xw
							(list 'bkK_tgtUse src 'hjok '(Lsyl anr (Lsyl anr henv))
								'(Lsyl indNatCv (Lsyl anl hm)) 'hnop
								(list 'mpbird (list 'Lsyl 'hWordCong (list 'Lsyl 'bkK_addrCong (list 'Lsyl 'bkK_sumN (bkK-P 'r 'r 'l)))) (bkK-ap 'bkK_addrW '(Lsyl hok anl) (list 'Lsyl 'anl (list 'Lsyl 'anl bs)) (list 'Lsyl 'anr (list 'Lsyl 'anl bs)) (list 'Lsyl 'anr bs)))))
						(g (lambda (h) (list 'Lsyl h 'anll))) (eff '(Lsyl anr anl))
						(q2eq
							(list 'mEqTrd 'anrr
								(list 'mEqTrd (list 'Lsyl 'Tsuceq (g 'hqi)) (list 'mEqTrd (list 'opsSym (list 'sylc 'pAddS (g 'hO) (g tb))) (list 'Lsyl 'Taddeq2 (list 'opsSym (list 'Lsyl 'bkK_add1 (g tb))))))))
						(lt (list 'bytes_shiftLt tb '(La1i tu1) '(La1i wrW_y1)))
						(wb
							(list 'iand 'anrl
								(list 'mpbird (list 'Lsyl 'word_ltCongL q2eq) (list 'bkK_jLt (g 'hO) (g (list 'sylc 'pAddNat tb '(La1i tu1))) (g lt) (g 'hfit)))))
						(ph
							(list 'bkK_jphR3 (g 'hT) (g 'henv) q2eq (list 'Lsyl 'anl eff)
								(list 'bkK_tmp3 eff (g 'ht))))
						(kmov
							(list '!! 'iald 'r2
								(list 'exp (list '!! 'opsUseNat 'q2 (list 'Lsyl 'pSuccNat (list 'Lsyl pq 'anl)) (list 'bkK_jNext (g src) (g 'hj) (g 'hm) (g 'hq) 'anrr wb ph (g 'hnx)))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(bkK-ap 'bkK_movI 'hok (list 'Lsyl 'anl il) (list 'Lsyl 'anr il) hE '(La1i tu1)
							(list 'La1i (bkK-lt 1 16)) (list 'Lsyl 'anl xw) (list 'Lsyl 'anr xw) 'hp 'hst
							'hcfg kmov)))))
		# Jump: the source side of `jmp rcx`; outcome binders stay inside local definitions
		(def F local bkK_outSub ((L class) (s s0 set) (dummy o set)) wff
			#"A. o (ir_out word_V (bk_prog L) s o -> ir_out word_V (bk_prog L) s0 o)")
		(def F local bkK_outJ ((L class) (s v q set) (dummy o set)) wff
			#"A. o (ir_out word_V (bk_prog L) s o <-> yJmp o v q)")
		(def F local bkK_runOf ((L class) (c s0 set) (dummy o set)) wff
			#"A. o (ir_out word_V (bk_prog L) s0 o -> yRun (bk_mach L) c o)")
		(def F local bkK_regsE ((r e set) (K class) (dummy i s x set)) wff
			#"A. i A. x A. s (word_below K i -> bk_nth e i x -> pAdd (pAdd s i) u1 = K -> x_reg r (bk_reg s) = x)")
		(theorem F bkK_runOfI
			((G wff) (L class) (j v e c S b s set) (hsrc #"G -> bk_src L") (hj #"G -> word_below (bk_nb L) j")
				(hv #"G -> v = bk_bv L j") (hS #"G -> S = bk_sig L j") (hb #"G -> b = bk_body L j")
				(hc #"G -> zOp v e c") (ht #"G -> ir_typed word_V (bk_prog L) e S")
				(hs #"G -> ir_start b e s"))
			#"G -> bkK_runOf L c s"
			(mm1-proof
				(let* ((u (lambda (h) (list 'Lsyl h 'anl))))
					(refine
						(list '!! 'iald 'o7
							(list 'exp
								(list 'bkK_runBlk (u 'hsrc) (u 'hj) (u 'hv) (u 'hS) (u 'hb) (u 'hc) (u 'ht) (u 'hs) 'anr)))))))
		# The parameter registers hold the entry of the jump
		(theorem F bkK_regs
			((G wff) (e q a g r w set) (K class) (he #"G -> e = q") (hk #"G -> K = bk_len a")
				(hargv #"G -> bk_argv g a w q") (ht #"G -> bkK_t3 a g r"))
			#"G -> bkK_regsE r e K"
			(mm1-proof
				(let*
					((g3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l))))
						(g6 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l 'l))))
						(u3 (lambda (h) (bkK-up h 3))) (pl '(La1i bkK_lenNat))
						(eqs (list 'mEqTrd 'anr (g3 'hk))) (fi `(Lsyl anl ,(bkK-P 'l 'l 'r)))
						(pi (list 'Lsyl 'indNatCv fi)) (fs (bkK-ap 'fw_slotFin fi eqs pl))
						(ps (list 'Lsyl 'indNatCv fs)) (slt (bkK-ap 'bkK_slotLt ps pi eqs))
						(wbs (list 'iand fs slt))
						(inst (list 'Lmpd wbs (list 'Lsyl 'eal (list 'Lsyl 'anl (g3 'hargv)))))
						(r2 (lambda (h) (list 'Lsyl h 'anll))) (e8 (bkK-P 'r 'l)) (n8 (bkK-P 'r 'r))
						(fi8 (bkK-ap 'fw_slotFin (r2 fs) e8 pl)) (pi8 (list 'Lsyl 'indNatCv fi8))
						(b2 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Daddcom (r2 pi) (r2 ps))) (r2 eqs)))
						(e1 (list 'mEqTrd e8 (list 'opsSym b2)))
						(e2
							(list 'mpbid
								(list 'sylc 'pPeano2 (list 'sylc 'pAddNat pi8 (r2 ps)) (list 'sylc 'pAddNat (r2 pi) (r2 ps)))
								(list 'mEqTrd (list 'opsSym (list 'Lsyl 'bkK_add1 (list 'sylc 'pAddNat pi8 (r2 ps)))) (list 'mEqTrd e1 (list 'Lsyl 'bkK_add1 (list 'sylc 'pAddNat (r2 pi) (r2 ps)))))))
						(e3
							(list 'mEqTrd (list 'Daddcom (r2 ps) pi8)
								(list 'mEqTrd e2 (list 'Daddcom (r2 pi) (r2 ps)))))
						(ii (bkK-ap 'word_cancel pi8 (r2 pi) (r2 ps) e3))
						(nthq
							(list 'mpbid (list 'bkF_cNth (r2 (g3 'he)) (list 'opsSym ii) '(La1i mEqId))
								(r2 (bkK-P 'l 'r)))) (xu (list 'sylc 'bk_nthFun nthq n8))
						(reg
							(list 'Lmpd (bkK-P 'l 'r 'r)
								(list 'Lmpd (bkK-P 'l 'r 'l) (list 'Lmpd (r2 wbs) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'ht (bkK-P 'l 'l 'l 'l 'l))))))))))
					(with-dummies (aux1 aux2)
						(list '!! 'iald 'i7
							(list '!! 'iald 'x7
								(list '!! 'iald 's7 (list 'exp (list 'exp (list 'exp (list 'Lmpd inst (list '!! 'opsElim 'y (list '!! 'opsElim 'u (list 'impd (list 'exp (list '!! 'opsElim 'i8 (list 'exp (list 'mEqTrd reg (list 'opsSym xu)))))))))))))))))))
		# The jump enters its target block with its parameters in their slots
		(theorem F bkK_jEnt
			((G wff) (L class) (c0 j2 v q cb s s0 r a g w0 set) (hsrc #"G -> bk_src L")
				(hj2 #"G -> word_below (bk_nb L) j2") (hbv #"G -> bk_bv L j2 = v")
				(hreach #"G -> yReach (bk_mach L) c0 cb") (hrun #"G -> bkK_runOf L cb s0")
				(hall #"G -> bkK_outSub L s s0") (hJ #"G -> bkK_outJ L s v q")
				(hargv #"G -> bk_argv g a w0 q") (hlist #"G -> bk_list a (bk_len a)")
				(ht #"G -> bkK_t3 a g r"))
			#"G -> bk_ph L c0 (bk_bs L j2) r"
			(mm1-proof
				(let*
					((gD (lambda (h) (list 'Lsyl h 'anll))) (yj '(Lsyl iex (iand (Lsyl anr anl) anr)))
						(run
							(list 'Lmpd
								(list 'Lmpd (list 'mpbird (list 'Lsyl 'eal (gD 'hJ)) yj) (list 'Lsyl 'eal (gD 'hall)))
								(list 'Lsyl 'eal (gD 'hrun))))
						(reach2 (bkK-ap 'bk_reachJump (gD 'hreach) run yj '(Lsyl anr anl)))
						(ent (list 'Lsyl '(bi1i ir_entMem) (list 'sylc 'ir_machineJumps run 'anr)))
						(d3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l))))
						(g3 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l))))
						(inj (list 'sylc 'opInject (bkK-P 'l 'l 'r) (bkK-P 'l 'l 'l 'l 'r)))
						(ve
							(list 'mEqTrd (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl inj))
								(list 'opsSym (g3 'hbv))))
						(eq8 (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anr inj))) (blk (bkK-P 'l 'r 'l))
						(typ (bkK-P 'l 'r 'r)) (bi (bkK-ap 'bk_blockIn (g3 'hsrc) (g3 'hj2)))
						(mem8
							(list 'mpbid (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq ve '(La1i mEqId))) blk))
						(s8
							(list 'Lsyl 'anl
								(list 'Lmpd mem8 (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'anr bi))))))
						(tq (list 'mpbid (bkK-ap 'ir_typedCong (list 'Lsyl 'anr inj) '(La1i eqid)) typ))
						(len8 (bkK-ap 'bk_argvLen (g3 'hlist) (g3 'hargv) tq))
						(hk (list 'mEqTrd (list 'Lsyl 'bkK_lenC (list 'opsSym s8)) len8))
						(regs (list 'bkK_regs eq8 hk (g3 'hargv) (g3 'ht))))
					(with-dummies (aux1 aux2 aux3)
						`(Lmpd (La1i orderedPairExists)
							(!! opsElim c2
								(exp (Lmpd (La1i progress_jc) (!! opsElim o1 (exp (Lmpd ,ent (!! opsElim v8 (!! opsElim e8 (impd (exp (!! opsElim S8 (!! opsElim b8 (exp (Lmpd (Lsyl bk_typedLast (Lsyl anr anr)) (!! opsElim w8 (exp ,(bkK-ap 'bk_enterBlock (g3 'hsrc) (g3 'hj2) ve (bkK-P 'l 'l 'r) (d3 reach2) '(Lsyl iex (Lsyl iex (Lsyl anr anl))) 'anr regs))))))))))))))))))))))
		# Jump: the main step
		(theorem F bkK_fitC ((O A B S class))
			#"A = B -> ((paLT (pAdd O (bk_jsz A)) S \/ pAdd O (bk_jsz A) = S) <-> (paLT (pAdd O (bk_jsz B)) S \/ pAdd O (bk_jsz B) = S))"
			(let* ((x '(Lsyl Taddeq2 (Lsyl Taddeq1 (sylc pAddEq (Lsyl bkK_lenC Lid) (Lsyl bkK_lenC Lid))))))
				(list 'oreqd (list 'Lsyl 'word_ltCongL x) (list 'Lsyl 'Teqeq1 x))))
		(theorem F bkK_insConv
			((G wff) (L class) (j m q set) (X A X2 A2 O class) (hx #"G -> X2 = X") (ha #"G -> A2 = A")
				(h #"G -> bkK_insAll L j m X A O q"))
			#"G -> bkK_insAll L j m X2 A2 O q"
			'(Lmpd h @ !! alimd e9 @ exp @ exp @ Lmpd
				(mpbid (bkC_jcode (Lsyl hx anll) (Lsyl ha anll) (La1i mEqId)) anr) (Lsyl anr anl)))
		# The source jumps along `jmp x a` into block `j2`
		(theorem F bkK_jSrc
			((G wff) (L T class) (c0 j m g s x a v j2 r set) (hsrc #"G -> bk_src L")
				(hj #"G -> word_below (bk_nb L) j") (hm #"G -> word_below (ms (bk_n L j)) m")
				(hjok #"G -> bk_jmpOk L j m x a") (hat #"G -> bk_srcAt L c0 j T g s")
				(hT #"G -> T = ir_jmp x a") (hty #"G -> bk_tyEnv L j m g") (hlk #"G -> ir_look g x v")
				(hj2 #"G -> word_below (bk_nb L) j2") (hbv #"G -> bk_bv L j2 = v") (ht #"G -> bkK_t3 a g r"))
			#"G -> bk_ph L c0 (bk_bs L j2) r"
			(mm1-proof
				(let*
					((gh (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l))))
						(in (lambda (path) (mm1-apply-spread bkK-P (bkK-app '(r) path))))
						(lst (list 'Lsyl (bkK-P 'l 'r 'l) 'hjok))
						(sj
							(bkK-ap 'bk_srcJmp (in '(l l)) (in '(l r)) (gh 'hlk) (gh lst)
								(gh '(bkK_argEx hm hjok hty)) (list 'mEqTrd (in '(r l)) (gh 'hT)) (in '(r r))))
						(g5 (lambda (h) (list 'Lsyl h (bkK-P 'l 'l 'l 'l 'l 'l))))
						(x1 (lambda (path) (mm1-apply-spread bkK-P (bkK-app '(l l l l l r) path))))
						(x2 (lambda (path) (mm1-apply-spread bkK-P (bkK-app '(l l l l r) path))))
						(run
							(list 'bkK_runOfI (g5 'hsrc) (g5 'hj) (x1 '(l l)) (x2 '(l l)) (x2 '(r l))
								(x1 '(l r)) (x2 '(l r)) (x2 '(r r))))
						(ent
							(list 'bkK_jEnt (g5 'hsrc) (g5 'hj2) (g5 'hbv) (x1 '(r)) run (bkK-P 'l 'l 'r)
								(bkK-P 'r 'r) (bkK-P 'r 'l) (g5 lst) (g5 'ht))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
						`(Lmpd hat
							(!! opsElim v1
								(!! opsElim e (!! opsElim cb (!! opsElim S (!! opsElim b (!! opsElim s0 (!! opsElim w0 (impd (exp (impd (exp (impd (exp (impd (com23 (exp (!! opsElim z (!! opsElim n (!! opsElim t (exp (Lmpd ,sj (!! opsElim q (exp ,ent))))))))))))))))))))))))))))
		# `jmp rcx` into the target block
		(theorem F bkK_j3
			((bound j m q x a g s set) (G (wff j m q x a g s)) (L T O class) (c0 tr p r t set)
				(hok #"G -> bk_ok L") (hj #"G -> word_below (bk_nb L) j")
				(hm #"G -> word_below (ms (bk_n L j)) m") (hq #"G -> word_below (bk_size L j m) q")
				(hins #"G -> bkK_insAll L j m x a O q") (hjok #"G -> bk_jmpOk L j m x a")
				(hT #"G -> T = ir_jmp x a") (henv #"G -> bk_env L c0 j m T g s")
				(hqi #"G -> q = pAdd O (pAdd (Tb0 (bk_len a)) u1)")
				(hrc #"G -> x_reg r x_rcx = bk_addr (bk_bs L (bk_tgt L j m x))") (ht #"G -> bkK_t3 a g r")
				(hst #"G -> x_state (bk_image L) p r") (hp #"G -> p = bk_addr (bk_idx L j m q)")
				(hcfg #"G -> a64_cfg p r tr t") (hnop #"G -> ~ bk_isOp (bk_node L j m)"))
			#"G -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((src '(Lsyl anl hok)) (il (bkK-ap 'bk_idxLt '(Lsyl anl hok) 'hj 'hm 'hq))
						(hE (list 'bkK_jIns src 'hj 'hm 'hq 'hins '(Lsyl bkK_jc4 hqi)))
						(u (lambda (h) (list 'Lsyl h 'anl)))
						(ph
							(list 'bkK_tgtUse src 'hjok '(Lsyl anr (Lsyl anr henv))
								'(Lsyl indNatCv (Lsyl anl hm)) 'hnop
								(list 'mpbird (list 'Lsyl 'bkK_phCong (list 'Lsyl 'bkK_sumN (bkK-P 'r 'r 'l))) (list 'bkK_jSrc (u src) (u 'hj) (u 'hm) (u 'hjok) (u '(Lsyl anl henv)) (u 'hT) (u '(Lsyl anl (Lsyl anr henv))) (bkK-P 'r 'r 'r 'r) (bkK-P 'r 'l) (bkK-P 'r 'r 'r 'l) (u 'ht))))))
					(with-dummies (aux1 aux2)
						(bkK-ap 'bkK_jmpR 'hok (list 'Lsyl 'anl il) (list 'Lsyl 'anr il) hE 'hp 'hst 'hcfg
							'hrc ph)))))
		# A jump laid out at phase offset `O` of node `m`; the phases of that layout are phases of the slot table
		(theorem F bk_stepJmp ((L O class) (c0 w tr p r t x a set) (bound j m q e r2 q2 set))
			#"bk_ok L -> bk_init L c0 w -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> pNat O -> (paLT (pAdd O (bk_jsz a)) (bk_size L j m) \/ pAdd O (bk_jsz a) = bk_size L j m) -> A. e (bk_jcode L j m x a O q e -> bk_ins L j m q e) -> bk_jmpOk L j m x a -> ~ bk_isOp (bk_node L j m) -> A. r2 A. q2 (word_below (bk_size L j m) q2 -> bk_phJmp L c0 j m (ir_jmp x a) O q2 r2 -> bk_ph L c0 (bk_idx L j m q2) r2) -> bk_phJmp L c0 j m (ir_jmp x a) O q r -> x_state (bk_image L) p r -> p = bk_addr (bk_idx L j m q) -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(mm1-proof
				(let ((h (lambda (i) (list 'Lsyl (bkK-pj i 15) 'anl))))
					(let ((tq (bkK-P 'r 'l)))
						(let ((env (bkK-P 'r 'r)))
							(let ((ji (list 'Lsyl 'bkF_jmpInj tq)))
								(let ((fit (list 'mpbid (bkK-ap 'bkK_fitC (list 'Lsyl 'anr ji)) (h 7)))) (let ((ins (list 'bkK_insConv (list 'opsSym (list 'Lsyl 'anl ji)) (list 'opsSym (list 'Lsyl 'anr ji)) (h 8)))) (let ((jok (list 'mpbid (list 'bkF_cJmpOk '(La1i mEqId) '(La1i mEqId) (list 'Lsyl 'anl ji) (list 'Lsyl 'anr ji)) (h 9)))) (let ((l1 (lambda (x) (list 'Lsyl x 'anl)))) (let ((l2 (lambda (x) (list 'Lsyl x 'anll)))) (let ((com (mm1-efn (lambda (u) (mm1-lazy (mm1-map u (list (h 1) (h 3) (h 4) (h 5) (h 6) fit ins jok (h 11) tq env))))))) (let ((tail (mm1-efn (lambda (u) (mm1-lazy (mm1-map u (list (h 13) (h 14) (h 15)))))))) (let ((tailn (mm1-efn (lambda (u) (mm1-lazy (mm1-map u (list (h 13) (h 14) (h 15) (h 10)))))))) (tac-bind (tac-bind (tac-bind (mm1-call com l1) (lambda (%v25) (tac-bind (tac-bind (mm1-call tail l1) (lambda (%v24) (tac-return (bkK-app (list '(Lsyl anl (Lsyl anl anr)) '(Lsyl anr (Lsyl anl anr)) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))) %v24)))) (lambda (%v26) (tac-return (bkK-app %v25 %v26)))))) (lambda (%v27) (tac-return (cons 'bkK_j1 %v27)))) (lambda (j1) (tac-bind (tac-bind (tac-bind (mm1-call com l2) (lambda (%v29) (tac-bind (tac-bind (mm1-call tail l2) (lambda (%v28) (tac-return (bkK-app (list '(iand (Lsyl bkK_natFin (Lsyl anl (Lsyl anl (Lsyl anr anl)))) anr) '(Lsyl anl (Lsyl anr (Lsyl anr anl))) '(Lsyl anr (Lsyl anr (Lsyl anr anl)))) %v28)))) (lambda (%v30) (tac-return (bkK-app %v29 %v30)))))) (lambda (%v31) (tac-return (cons 'bkK_j2 %v31)))) (lambda (j2) (tac-bind (tac-bind (tac-bind (mm1-call com l2) (lambda (%v33) (tac-bind (tac-bind (mm1-call tailn l2) (lambda (%v32) (tac-return (bkK-app (list '(mEqTrd (Lsyl anl (Lsyl anr (Lsyl anr anl))) (Lsyl Taddeq2 (Lsyl Taddeq2 anr))) '(mpbid (Lsyl bkK_t2C anr) (Lsyl anr (Lsyl anr (Lsyl anr anl))))) %v32)))) (lambda (%v34) (tac-return (bkK-app %v33 %v34)))))) (lambda (%v35) (tac-return (cons 'bkK_j2e %v35)))) (lambda (j2e) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call tailn l1) (lambda (%v36) (tac-return (bkK-app (list '(Lsyl anl anr) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))) %v36)))) (lambda (%v37) (tac-return (bkK-app (map l1 (list (h 1) (h 3) (h 4) (h 5) ins jok tq env)) %v37)))) (lambda (%v38) (tac-return (cons 'bkK_j3 %v38)))) (lambda (j3) (with-dummies (aux1 aux2 aux3) (bkK-exp 15 `(Lmpd ,(bkK-pj 12 15) (!! opsElim x8 (!! opsElim a8 (!! opsElim g8 (!! opsElim s8 (impd (exp (eord (eord (!! opsElim i9 (exp ,j1)) (!! opsElim i9 (exp (Lmpd (Lsyl anr (Lsyl anl anr)) (eord (exp ,j2) (exp ,j2e)))))) (exp ,j3)))))))))))))))))))))))))))))))))
		# The first two phases of a branch: the condition to rcx, then `jrcxz` to the else jump or fall into the then jump
		(theorem F bk_stepBr ((L class) (c0 w tr p r t set) (bound j m q set))
			#"bk_ok L -> bk_init L c0 w -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_phBr L c0 j m q r -> x_state (bk_image L) p r -> p = bk_addr (bk_idx L j m q) -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (list 'Lsyl (bkK-pj i 9) '(Lsyl anl anl))))
						(b (lambda (path) (list 'Lsyl (mm1-apply-spread bkK-P (bkK-app '(r) path)) 'anl)))
						(com
							(lambda (th)
								(list th (h 1) (h 3) (h 4) (h 5) (b '(l l)) (b '(l r)) (b '(r l l)) (b '(r l r))))))
					(refine
						(bkK-exp 9
							`(Lmpd ,(bkK-pj 6 9)
								(!! opsElim x (!! opsElim x1 (!! opsElim a1 (!! opsElim x2 (!! opsElim a2 (!! opsElim g (!! opsElim s (!! opsElim c (exp (Lmpd ,(bkK-P 'r 'r 'r) (eord (exp ,(bkK-app (com 'bkK_br0) (list 'anr (h 7) (h 8) (h 9)))) (exp ,(bkK-app (com 'bkK_br1) (list '(Lsyl anl anr) '(Lsyl anr anr) (h 7) (h 8) (h 9)))))))))))))))))))))))
