# What a store outside of the objects keeps, and windows word by word
(define-library (backend collector proof clear)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend object proof counts) F) backend/object/proof/counts:)
		(prefix (only (backend object proof zeros) F) backend/object/proof/zeros:)
		(prefix (only (backend collector proof copy) F) backend/collector/proof/copy:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/clear"))
		(import-unit F backend/collector/proof/copy:F)
		(import-unit F backend/object/proof/counts:F)
		(import-unit F backend/object/proof/zeros:F)
		(define str string-append)
		(define n8 `(La1i ,(bkM-nat 8)))
		(define n0 '(La1i pZeroNat))

		# --2 windows next to each other
		(theorem F cgc_left ((J I class) (bound d set)) #"pNat J /\ pNat I -> ~ paLT I J -> E. d (finiteNat d /\ pAdd J d = I)"
			`(exp (Lmpd ,(mps 'word_compare 'anlr 'anll) (eord (exp anr) (exp (sylc absurd anlr anr))))))
		(theorem F cgc_leftLt ((J K D I class)) #"((pNat J /\ pNat K) /\ pNat D) /\ pAdd J D = I -> paLT I (pAdd J K) -> paLT D K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgc_leftAt ((Q J D I T class)) #"((pNat Q /\ pNat J) /\ pNat D) /\ pAdd J D = I -> pAdd Q I = T -> pAdd (pAdd Q J) D = T" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgc_atC ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)" (proof (by congr)))
		# octets of windows that are the same
		(theorem F cgc_same ((U V Q D K class) (i b set) (bound j l set))
			#"bytes_slice U Q K = bytes_slice V D K /\ (word_below K i /\ (pAdd Q i = j /\ pAdd D i = l)) -> (bytes_at U j b <-> bytes_at V l b)"
			(let ((below (pth 'anr 'anl)))
				`(bitrd (Lsyl bicom (abp_ix ,below ,(pth 'anr 'anr 'anl))) (bitrd (Lsyl cgc_atC anl) (abp_ix ,below ,(pth 'anr 'anr 'anr))))))
		(theorem F cgc_join ((U V Q D J K class))
			#"((pNat Q /\ pNat D) /\ (pNat J /\ pNat K)) /\ (bytes_slice U Q J = bytes_slice V D J /\ bytes_slice U (pAdd Q J) K = bytes_slice V (pAdd D J) K) -> bytes_slice U Q (pAdd J K) = bytes_slice V D (pAdd J K)"
			(let* ((guard '(La1i (Lsyl anl (bi1i (!! bytes_sliceAt q))))) (nat (λ (d . path) (apply pth (cons (up d) (cons 'anl path)))))
					(i-nat (λ (d) `(word_belowNat ,(at d 1)))) (is (λ (d k) `(opsSym (Lsyl anr ,(at d k)))))
					(low `(Lsyl (!! cgc_same j l) (iand ,(pth (up 4) 'anr 'anl) (iand (iand (Lsyl anl ,(at 4 1)) anr) (iand ,(is 4 2) ,(is 4 3))))))
					(sum (λ (x y) `(iand (iand (iand ,x ,y) (Lsyl indNatCv anrl)) anrr)))
					(high `(Lsyl (!! cgc_same j l) (iand ,(pth (up 5) 'anr 'anr) (iand
						(iand anrl ,(mps 'cgc_leftLt (sum (nat 5 'anr 'anl) (nat 5 'anr 'anr)) `(Lsyl anr ,(at 5 1))))
						(iand ,(mps 'cgc_leftAt (sum (nat 5 'anl 'anl) (nat 5 'anr 'anl)) (is 5 2)) ,(mps 'cgc_leftAt (sum (nat 5 'anl 'anr) (nat 5 'anr 'anl)) (is 5 3))))))))
				`(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt q))) @ bitrd
					(seq_guardIff ,guard ,guard (exp
						(!! opsUseNat j (sylc pAddNat ,(nat 1 'anl 'anl) ,(i-nat 1)) (!! opsUseNat l (sylc pAddNat ,(nat 2 'anl 'anr) ,(i-nat 2))
							(bitrd (abp_ix ,(at 3 1) ,(is 3 2)) (bitrd
								(casesd (exp ,low) (exp (Lmpd ,(mps '(!! cgc_left d) `(iand ,(nat 4 'anr 'anl) ,(i-nat 4)) 'anr) ,(elim '(d) high))))
								(Lsyl bicom (abp_ix ,(at 3 1) ,(is 3 3)))))))))
					(La1i (!! bytes_sliceAt q)))))

		# --Stores
		(theorem F cgc_storeSlice ((W A K X W2 B L class))
			#"mem_raw_storeRel W A K X W2 /\ ((pNat A /\ pNat B) /\ obl_clear A K B L) -> bytes_slice W2 B L = bytes_slice W B L"
			`(mEqTrd ,(congr 'congr_bytes_slice (pth 'anl 'anr 'anr) same same) ,(mps 'abp_sliceKeep (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr) (pth 'anr 'anr))))
		(theorem F cgc_storedSlice ((W A K X W2 class)) #"pNat A /\ mem_raw_storeRel W A K X W2 -> bytes_slice W2 A K = mem_raw_le K X"
			'(Lsyl anr (Lsyl anr (sylc mem_raw_storeLoad anl anr))))
		(theorem F cgc_past_ ((Q J K class)) #"(pNat Q /\ pNat J) /\ pNat K -> ~ paLT (pAdd Q J) (pAdd Q J)" (proof (by lia)))
		(theorem F cgc_past ((Q J K class)) #"(pNat Q /\ pNat J) /\ pNat K -> obl_clear (pAdd Q J) K Q J" '(orrd cgc_past_))
		(theorem F cgc_fit1 ((J class)) #"pNat J -> ~ paLT (pAdd J u8) (pAdd mz J)" (proof (by lia)))
		(theorem F cgc_fit2 ((J class)) #"pNat J -> ~ paLT (pAdd J u8) (pAdd (pAdd mz J) u8)" (proof (by lia)))
		(theorem F cgc_fit3 ((J class)) #"pNat J -> ~ paLT (pAdd J u8) (pAdd mz (pAdd J u8))" (proof (by lia)))
		(theorem F cgc_zeroNext1 ((U Q J U2 class))
			#"(pNat Q /\ pNat J) /\ (bytes_slice U Q J = seq_rep mz J /\ mem_raw_storeRel U (pAdd Q J) u8 mz U2) -> bytes_slice U2 Q (pAdd J u8) = seq_rep mz (pAdd J u8)"
			(let* ((nq 'anll) (nj 'anlr) (sum `(sylc pAddNat ,nj ,n8)) (at `(sylc pAddNat ,nq ,nj)) (st 'anrr)
					(zeros (λ (p k fit) `(Lsyl obl_repSlice (iand (iand ,p (iand ,k ,sum)) (Lsyl ,fit ,nj))))))
				`(mEqTrd
					(Lsyl cgc_join (iand (iand (iand ,nq ,n0) (iand ,nj ,n8)) (iand
						(mEqTrd (Lsyl cgc_storeSlice (iand ,st (iand (iand ,at ,nq) (Lsyl cgc_past (iand anl ,n8)))))
							(mEqTrd anrl (opsSym ,(zeros n0 nj 'cgc_fit1))))
						(mEqTrd (Lsyl cgc_storedSlice (iand ,at ,st))
							(mEqTrd (Lsyl obl_leZero (La1i tru)) (opsSym ,(zeros `(sylc pAddNat ,n0 ,nj) n8 'cgc_fit2)))))))
					,(zeros n0 sum 'cgc_fit3))))
		(theorem F pub cgc_zeroNext ((U Q J U2 class))
			#"obl_space U Q J -> mem_raw_storeRel U (pAdd Q J) u8 mz U2 -> obl_space U2 Q (pAdd J u8)"
			(let ((sum `(sylc pAddNat ,(pth 'anl 'anl 'anr) ,n8)) (zero `(Lsyl cgc_zeroNext1 (iand (Lsyl anl anl) (iand ,(pth 'anl 'anr 'anr) anr)))))
				(named `(exp (iand (iand ,(pth 'anl 'anl 'anl) ,sum)
					(iand (mpbird ,(congr 'congr_bytes_seq zero same) (Lsyl (!! obl_repOct z) ,sum)) ,zero))))))

		# --A window outside of the half of the objects has nothing of them
		(theorem F cgc_roundLe ((B K R class)) #"(pNat B /\ pNat K) /\ pNat R -> pAdd (pMul u8 K) R = pAdd B (Tb1 (Tb1 u1)) -> paLT R u8 -> ~ paLT (pMul u8 K) B" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F cgc_roundLt ((B K R class)) #"(pNat B /\ pNat K) /\ pNat R -> pAdd (pMul u8 K) R = pAdd B (Tb1 (Tb1 u1)) -> paLT (pMul u8 K) (pAdd B u8)" (proof (by lia :cert ((0 1)))))
		(theorem F cgc_roundOf ((B class) (bound c k r set)) #"pNat B -> E. c cgc_round B c"
			(let* ((nats '(Lsyl (iand (iand ,(up 2) (Lsyl indNatCv anl)) (Lsyl indNatCv anr)) idk)) (is (λ (p) `(mpbird ,p))))
				`(Lmpd (Lsyl (!! obl_quo k r) (iand (sylc pAddNat Lid (La1i ,(bkM-nat 7))) (La1i (iani ,(bkM-nat 8) ,(bkM-lt 0 8))))) ,(elim '(k r)
					(let* ((nk '(Lsyl indNatCv (Lsyl anl (Lsyl anl anr)))) (nr '(Lsyl indNatCv (Lsyl anr (Lsyl anl anr)))) (nats `(iand (iand anl ,nk) ,nr))
							(eq (pth 'anr 'anr 'anr)) (lt (pth 'anr 'anr 'anl)) (c-is '(mEqTrd anr (Lsyl anrr anl))))
						`(!! opsUseNat q (sylc pMulNat ,n8 ,nk) (!! xPut c ,V (iand
							(Lsyl (!! iex k) (iand (Lsyl ,nk anll) ,c-is))
							(iand (mpbird (noteqd ,(congr 'congr_paLT c-is same)) (Lsyl ,(mps 'cgc_roundLe nats eq lt) anll))
								(mpbird ,(congr 'congr_paLT c-is same) (Lsyl ,(mps 'cgc_roundLt nats eq) anll)))))))))))
		(theorem F cgc_tileOff1 ((V R B U N C M Q P class))
			#"obl_region V R B U N -> obl_region V R C U M -> ~ paLT C B -> ~ paLT P (pAdd U M) -> pNat Q /\ pNat P -> ~ paLT Q P -> ~ paLT Q (pAdd U N)" (proof (by lia :cert ((1 1) (3 -1) (5 1) (4 1) (6 1)))))
		(theorem F cgc_tileOff2 ((U O Q class)) #"(pNat U /\ pNat Q) /\ pNat O -> ~ paLT U O -> ~ paLT O (pAdd Q u8) -> ~ paLT U (pAdd Q u8)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgc_regionTo_ ((V R B U N C class))
			#"obl_region V R B U N -> pNat C -> ((pNat V /\ pNat R) /\ (pNat C /\ (pNat U /\ pNat (pAdd (pAdd (pMul u8 R) u8) C)))) /\ (pAdd (pAdd U (pMul u8 R)) u8 = V /\ pAdd U (pAdd (pAdd (pMul u8 R) u8) C) = pAdd V C)" (proof (by lia :cert (#false (((0 1)) ((0 1)))))))
		(theorem F cgc_regionTo ((V R B U N C class)) #"obl_region V R B U N -> pNat C -> obl_region V R C U (pAdd (pAdd (pMul u8 R) u8) C)" 'cgc_regionTo_)
		(theorem F cgc_roundNat ((B C class)) #"cgc_round B C -> pNat C"
			`(Lsyl (!! eex k (mpbird (Lsyl obl_natC anr) (sylc pMulNat ,n8 anl))) anl))
		(theorem F cgc_apartAt ((I O P class) (bound v r b s d q n set))
			#"cgc_apart I O P -> cgc_obj I v r b s d /\ cgc_tile v r b q n -> ~ paLT q O /\ ~ paLT P (pAdd q n)"
			(named `(exp (Lsyl anl (Lmpd anr (Lsyl ,(inst '(v r b s d q n)) anl))))))
		(theorem F cgc_offObj ((I O P Q class) (bound v r b s d set))
			#"cgc_apart I O P -> cgc_obj I v r b s d -> (pNat Q /\ (pNat O /\ pNat P)) /\ cgc_off Q u8 O P -> obl_off v r b Q u8"
			(let* ((reg (λ (d) (at d 3))) (nats (λ (d . path) (apply pth (append (list (reg d) 'anl) path))))
					(nc '(Lsyl cgc_roundNat anr))
					(to `(mpbird ,(congr 'congr_obl_region same same same same '(Lsyl anr anr)) ,(mps 'cgc_regionTo (reg 5) `(Lsyl cgc_roundNat ,(at 5 4)))))
					(in (mps '(!! cgc_apartAt v r b s d u m) (up 5) `(iand ,(at 5 1) (Lsyl (!! iex c) (iand ,(at 5 4) ,to))))))
				(named `(exp (exp ,(all '(u n) `(exp (Lmpd (Lsyl (!! cgc_roundOf c k t) ,(nats 3 'anr 'anl)) ,(elim '(c)
					`(!! opsUseNat m (sylc pAddNat (sylc pAddNat (sylc pMulNat ,n8 ,(nats 4 'anl 'anr)) ,n8) ,nc) (Lmpd ,(pth (at 5 2) 'anr) (eord
						(exp (orld ,(let ((d (λ (p) `(Lsyl ,p anl)))) (mps 'cgc_tileOff1 (d (reg 5)) (d to) (d (pth (at 5 4) 'anr 'anl)) (d (snd in)) `(iand ,(d (pth (at 5 2) 'anl 'anl)) ,(d (pth (at 5 2) 'anl 'anr 'anr))) 'anr))))
						(exp (orrd ,(let ((d (λ (p) `(Lsyl ,p anl)))) (mps 'cgc_tileOff2 `(iand (iand ,(d (nats 5 'anr 'anr 'anl)) ,(d (pth (at 5 2) 'anl 'anl))) ,(d (pth (at 5 2) 'anl 'anr 'anl))) (d (fst in)) 'anr))))))))))))))))

		# --What the store of the program needs of a memory
		(theorem F cgc_oldsAt ((U L A I F class) (bound v r b s d h n set))
			#"cgc_olds U L A I F -> cgc_obj I v r b s d -> obl_body U L A v r b s d /\ E. h (cgc_headAt U v h /\ (pr v h e. F \/ ~ E. n pr v n e. F /\ cgc_head r b h))"
			(named (inst '(v r b s d))))
		(theorem F cgc_headIn_ ((V R B U N Q class)) #"obl_region V R B U N -> pNat Q /\ pAdd Q u8 = V -> (pNat Q /\ pNat u8) /\ (~ paLT Q U /\ ~ paLT (pAdd U N) (pAdd Q u8))" (proof (by lia :cert (#false (((0 1) (2 -1)) ((2 1) (1 -1)))))))
		(theorem F cgc_headIn ((V R B U N Q class)) #"obl_region V R B U N -> pNat Q /\ pAdd Q u8 = V -> obl_within Q u8 U N" 'cgc_headIn_)
		(theorem F cgc_headNat ((V Q class)) #"pNat V /\ ~ V = mz -> pAdd Q u8 = V -> pNat Q"
			`(exp ,(mps 'pAddNatL '(mpbird (noteqd (Lsyl Teqeq1 anr)) anlr) n8 '(mpbird (Lsyl obl_natC anr) anll))))
		(theorem F cgc_headKeep ((U L A V R B S D Q X H U2 class))
			#"(obl_body U L A V R B S D /\ ~ V = mz) /\ (pNat Q /\ obl_off V R B Q u8) -> mem_raw_storeRel U Q u8 X U2 -> cgc_headAt U V H -> cgc_headAt U2 V H"
			(let* ((base (λ path (apply pth (cons (up 4) path)))) (reg (fst (at 4 2)))
					(nq (mps 'cgc_headNat `(iand (Lsyl (Lsyl anl (Lsyl anl anl)) ,reg) ,(base 'anl 'anr)) '(Lsyl anl anr))))
				`(exp (Lmpd ,(pth 'anl 'anl 'anl 'anl) ,(elim '(u n) `(exp (Lmpd anr (!! eximd q (exp (iand (Lsyl anl anr)
					,(mps 'abp_loadKeep (base 'anr 'anl) nq
						(mps 'obl_offIn `(iand ,reg ,(mps 'cgc_headIn reg `(iand ,nq (Lsyl anl anr)))) `(iand (iand ,(base 'anr 'anl) ,n8) ,(mps '(!! obl_offAt u n) (base 'anr 'anr) reg)))
						(snd (up 3)) '(Lsyl anr anr))))))))))))
		(theorem F pub cgc_restStore ((U L C A I T G Q H U2 class))
			#"cgc_rest U L C A I T G -> (pNat Q /\ (pNat T /\ pNat G)) /\ cgc_off Q u8 T G -> mem_raw_storeRel U Q u8 H U2 -> cgc_rest U2 L C A I T G"
			(let* ((facts (λ (d . path) (apply pth (cons (up d) (cons 'anl path))))) (olds (mps '(!! cgc_oldsAt v r b s d h n) (pth (up 3) 'anr) 'anr))
					(off (mps '(!! cgc_offObj v r b s d) (facts 3 'anr 'anl) 'anr (at 3 1))) (nq (pth (at 3 1) 'anl 'anl)) (st (at 3 2)))
				(named `(exp (exp (iand
					(iand ,(facts 2 'anl) (iand ,(facts 2 'anr 'anl) ,(mps 'obl_underStore (facts 2 'anr 'anr) `(iand ,(pth (at 2 1) 'anl 'anl) anr))))
					,(all '(v r b s d) `(exp (iand
						,(mps 'obl_bodyKeep (fst olds) `(iand (iand ,nq ,n8) (iand ,off ,st)))
						(Lmpd ,(snd olds) (!! eximd h (anim1d ,(mps 'cgc_headKeep `(iand (iand ,(fst olds) (Lsyl anl anr)) (iand ,nq ,off)) st)))))))))))))
		))
