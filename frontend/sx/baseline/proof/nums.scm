# The values for numbers and for lists of them, and the octets of a buffer 1 by 1
(define-library (frontend sx baseline proof nums)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx source machine) F) frontend/sx/source/machine:)
		(prefix (only (frontend sx baseline proof read) F) frontend/sx/baseline/proof/read:)
		(prefix (only (frontend sx baseline proof fresh) F) frontend/sx/baseline/proof/fresh:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/nums"))
		(import-unit F frontend/sx/baseline/proof/fresh:F)
		(import-unit F frontend/sx/baseline/proof/read:F)
		(import-unit F frontend/sx/source/machine:F)
		(define V 'xSetS)
		(define MZ (num 0))
		(define F (congr-lemmas F '((Tb0 1 #f) (Tb1 1 #f) (sxm_B0 1 #f) (sxm_B1 1 #f) (sxm_Cons 2 #f) (seq_cons 2 #f) (sxm_nat 2 #t))))
		(define y-is '(Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))
		(define in '(Lsyl sktElC (Lsyl (bi2i mSetEq) anl)))
		(define (all names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))
		# the names N1 .. for the names N .. of the context, which has D parts
		(define (put-same names olds d body)
			(let ((k (length names)))
				(foldr (λ (n p) (put-as n V p)) (renamed (zip (λ (n i) (cons n (at (+ d k) (+ d i)))) names (iota 1 1 (+ k 1))) body) names)))

		(theorem F sknNatAt ((bound n1 v1 set) (i y set))
			#"iterEdge i y sxm_natRule <-> y = pr mz sxm_Z \/ E. n1 E. v1 (pr n1 v1 e. i /\ (y = pr (Tb1 n1) (sxm_B1 v1) \/ ~ n1 = mz /\ y = pr (Tb0 n1) (sxm_B0 v1)))"
			`(!! relationAt i2 y2 @ exp @ oreqd ,y-is ,(all '(n1 v1) `(aneqd ,in (oreqd ,y-is (aneq2d ,y-is))))))
		(define nat-at '(!! sknNatAt n1 v1))
		(theorem F sknLt01 () #"paLT mz u1" (proof (by lia)))
		(theorem F sknOdd ((N class)) #"pNat N -> pNat (Tb1 N)" (proof (by lia)))
		(theorem F sknEven ((N class)) #"pNat N -> pNat (Tb0 N)" (proof (by lia)))
		(theorem F sknB0Set ((v set)) #"xSet (sxm_B0 v)" (pS (num 1) V MZ))
		(theorem F sknB1Set ((v set)) #"xSet (sxm_B1 v)" (pS (num 2) V MZ))
		(theorem F sknConsSet ((v w set)) #"xSet (sxm_Cons w v)" (pS (num 4) V V MZ))
		(theorem F sknPairC((A B C class)) #"A = B -> pr A C = pr B C" (proof (by congr)))
		(theorem F pub skn_zero ()#"sxm_nat mz sxm_Z"
			(named `(ax_mp (xSetP ,MZ ,(pS (num 0) (num 0))) (ax_mp tru (!! sx_indI0c y @ exp @ !! iald i @ Lsyl (bi2i ,nat-at) (orld anr))))))
		(define (nat-step set case)
			(named `(Lmpd ,set (Lmpd anr (!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp @ Lsyl (bi2i ,nat-at) @ orrd
				,(put-same '(n1 v1) '(n v) 4 (λ (lf rl eq)
					`(iand (mpbid (Lsyl sktInC ,(eq '(pr n1 v1))) (Lsyl sktMem (iand ,(at 6 2) ,(at 6 4)))) ,(case lf rl eq)))))))))
		(theorem F pub skn_one ((n v set)) #"pNat n /\ sxm_nat n v -> sxm_nat (Tb1 n) (sxm_B1 v)"
			(nat-step `(Lsyl abpD_prSetS (iand (Lsyl abpD_natSet (Lsyl sknOdd anl)) (La1i (! sknB1Set v))))
				(λ (lf rl eq) `(orld (mEqTrd ,(at 6 3) ,(eq '(pr (Tb1 n1) (sxm_B1 v1))))))))
		(theorem F pub skn_two ((n v set)) #"(pNat n /\ ~ n = mz) /\ sxm_nat n v -> sxm_nat (Tb0 n) (sxm_B0 v)"
			(nat-step `(Lsyl abpD_prSetS (iand (Lsyl abpD_natSet (Lsyl sknEven ,(fst 'anl))) (La1i (! sknB0Set v))))
				(λ (lf rl eq) `(orrd (iand ,(rl '(not (= n1 mz)) `(Lsyl ,(pth 'anl 'anr) ,(up 5))) (mEqTrd ,(at 6 3) ,(eq '(pr (Tb0 n1) (sxm_B0 v1)))))))))

		(theorem F sknNatsAt ((bound s1 v1 n1 w1 set) (i y set))
			#"iterEdge i y sxm_natsRule <-> y = pr bytes_empty sxm_Nil \/ E. s1 E. v1 E. n1 E. w1 ((pr s1 v1 e. i /\ sxm_nat n1 w1) /\ y = pr (seq_cons n1 s1) (sxm_Cons w1 v1))"
			`(!! relationAt i2 y2 @ exp @ oreqd ,y-is ,(all '(s1 v1 n1 w1) `(aneqd (aneq1d ,in) ,y-is))))
		(define nats-at '(!! sknNatsAt s1 v1 n1 w1))
		(theorem F pub skn_nil () #"sxm_nats bytes_empty sxm_Nil"
			(named `(ax_mp (xSetP ,MZ (xSetP ,(num 3) ,MZ)) (ax_mp tru (!! sx_indI0c y @ exp @ !! iald i @ Lsyl (bi2i ,nats-at) (orld anr))))))
		(theorem F pub skn_cons ((S class) (s v n w set)) #"S = seq_cons n s /\ (sxm_nats s v /\ sxm_nat n w) /\ xSet S -> sxm_nats S (sxm_Cons w v)"
			(named `(Lmpd (Lsyl abpD_prSetS (iand anr (La1i (! sknConsSet v w)))) (Lmpd ,(pth 'anl 'anr 'anl) (!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp @ Lsyl (bi2i ,nats-at) @ orrd
				,(put-same '(s1 v1 n1 w1) '(s v n w) 4 (λ (lf rl eq)
					`(iand (iand (mpbid (Lsyl sktInC ,(eq '(pr s1 v1))) (Lsyl sktMem (iand ,(at 8 2) ,(at 8 4)))) ,(rl '(sxm_nat n1 w1) `(Lsyl ,(pth 'anl 'anr 'anr) ,(up 7))))
						(mEqTrd ,(at 8 3) (mEqTrd (Lsyl sknPairC (Lsyl ,(pth 'anl 'anl) ,(up 7))) ,(eq '(pr (seq_cons n1 s1) (sxm_Cons w1 v1)))))))))))))

		# 1 octet
		(theorem F sknNoPos ((I class)) #"pNat I /\ paLT I u1 -> ~ paLT mz I" (proof (by lia :cert ((0 1)))))
		(theorem F sknEmpty ((i set)) #"i = mz -> zEmpty i"
			(named '(!! opsUseZero e (mpbird (Lsyl emptyArg (Lsyl (bi1i mSetEq) (mEqTrd anl (opsSym (Lsyl mZeroBridge anr))))) anr))))
		(theorem F sknFirst ((i set)) #"word_below u1 i -> i = mz"
			(let ((nat '(word_belowNat anl)))
				`(casesd (exp anr) (exp (sylc absurd (Lsyl sknNoPos (iand ,nat (Lsyl anr anl))) (Lsyl sklPos (iand ,nat anr)))))))
		(theorem F sknFin ((i set)) #"i = mz -> finiteNat i" '(Lsyl lit_fin (mpbird bNatCong (La1i pZeroNat))))
		(theorem F sknZeroLt ((I class)) #"I = mz -> paLT I u1" `(mpbird (Lsyl word_ltCongL Lid) (La1i sknLt01)))
		(theorem F sknLeAt ((x set) (bound i b set))
			#"word_below word_mod8 x -> (iterEdge i b (mem_raw_le u1 x) <-> bytes_at (bytes_one x) i b)"
			(let ((octet (λ (z) `(sylc word_octetZero (Lsyl sknEmpty ,z) anl))))
				`(bitrd (La1i (ax_mp mEqId xLeAt)) (bitrd (ibid
						(exp (iand (Lsyl sknFirst ,(fst 'anr)) (Lsyl (bi2i mSetEq) (Lsyl xOctetOne (iand ,(snd 'anr) ,(octet `(Lsyl sknFirst ,(fst 'anr))))))))
						(exp (iand (iand (Lsyl sknFin ,(fst 'anr)) (Lsyl sknZeroLt ,(fst 'anr)))
							(mpbird (word_octetCong (La1i eqid) (La1i eqid) (Lsyl (bi1i mSetEq) ,(snd 'anr))) ,(octet (fst 'anr))))))
					(La1i (bicom bytes_oneAt))))))
		(theorem F sknLe1 ((x set)) #"word_below word_mod8 x -> mem_raw_le u1 x = bytes_one x"
			(named '(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d (bitrd (La1i (bicom (!! xLeRaw y))) (bitrd (!! sknLeAt i b) (La1i bytes_oneAt))))))
		(define (pow-double n p)
			`(Teqtr (word_powAdd ,(bkM-nat 2) ,(bkM-nat n) ,(bkM-nat n)) (Teqtr (Tmuleq1 ,p) (Teqtr (Tmuleq2 ,p) ,(bkM-mul (expt 2 n) (expt 2 n))))))
		(theorem F pub skn_pow8 () #"pow2 u8 = u100" (fold (λ (p n) (pow-double n p)) 'abp_pow1 '(1 2 4)))
		(theorem F sknWidth8 () #"(pNat u8 /\ paLT mz u8) /\ ~ paLT u40 u8" (proof (by lia)))
		(theorem F pub skn_bits8 ((X class)) #"pNat X /\ paLT X u100 -> yb_bits u8 X"
			'(iand (La1i sknWidth8) (iand anl (mpbird (La1i (ordLtCongR skn_pow8)) anr))))
		(theorem F skn8Is () #"pMul u8 u1 = u8" (bkM-mul 8 1))
		(theorem F sknPlus0 ((I J class)) #"pNat I /\ J = mz -> pAdd I J = I" (proof (by lia :cert ((0 1)))))
		(theorem F sknBelow0 ((i set)) #"i = mz -> word_below u1 i" '(iand sknFin sknZeroLt))
		(theorem F sknBound ((D N class) (i x set)) #"bytes_seq D N /\ bytes_at D i x -> word_below N i /\ word_below word_mod8 x"
			(let ((b '(sylc seq_bound (Lsyl (bi1i seq_bytes) anl) anr))) `(iand (Lsyl anl ,b) (Lsyl (bi1i seq_octetsAt) (Lsyl anr ,b)))))
		(theorem F sknSlice1 ((D N class) (i x set) (bound j c k l set)) #"bytes_seq D N /\ bytes_at D i x -> bytes_slice D i u1 = bytes_one x"
			`(!! opsUse l (La1i xSetS) @ !! mAbsCond t @ !! exeqd j @ !! exeqd c @ aneq2d (bitrd (La1i (bicom (!! bytes_sliceAt k))) (seq_guardIff
					(La1i (Lsyl anl (bi1i (!! bytes_sliceAt k)))) (exp (Lsyl sknBelow0 (Lsyl anl anr)))
					(exp (bitrd (abp_ix anr (mEqTrd (Lsyl sknPlus0 (iand (Lsyl indNatCv (Lsyl anl (Lsyl anl (Lsyl sknBound ,(up 2))))) (Lsyl sknFirst anr))) (opsSym ,(snd (up 1)))))
						(bitrd (bitrd (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(snd (up 1)))) (seq_atIff (Lsyl (bi1i seq_bytes) (Lsyl anl ,(up 2))) (Lsyl anr ,(up 2)))) (Lsyl bicom (Lsyl bian1 (Lsyl sknFirst anr))))))))))
		(theorem F sknBufNats ((A N L I class)) #"(pNat A /\ pNat N) /\ (~ paLT N L /\ (pNat L /\ (pNat I /\ paLT I L))) -> (pNat A /\ ((pNat I /\ pNat u1) /\ (pNat N /\ ~ paLT N (pAdd I u1)))) /\ (pNat A /\ ((pNat I /\ pNat u1) /\ (pNat L /\ ~ paLT L (pAdd I u1))))" (proof (by lia :cert ((#false (#false (#false ((1 1) (0 1))))) (#false (#false (#false ((1 1)))))))))
		(theorem F pub skn_load ((M A N D class) (i b set)) #"skm_buf M A N D /\ bytes_at D i b -> mem_raw_loadRel M (pAdd A i) u1 b"
			(named (let* ((seq (pth 'anl 'anl 'anr 'anl)) (bound `(Lsyl sknBound (iand ,seq anr))) (len `(Lsyl skmLen ,seq))
						(nats `(Lsyl sknBufNats (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anr) (iand ,len (iand (word_belowNat (Lsyl anl ,bound)) (Lsyl anr (Lsyl anl ,bound)))))))))
				`(iand (iand (La1i (orl mEqId)) (Lsyl (!! skmReadPart q1 q2 q3 q4 q5 q6) (iand (Lsyl anl ,nats) ,(pth 'anl 'anr 'anl))))
					(iand (mpbird (La1i (ax_mp skn8Is skvBitsC)) (Lsyl skn_bits8 (iand (word_belowNat (Lsyl anr ,bound)) (Lsyl anr (Lsyl anr ,bound)))))
						(mEqTrd (opsSym (Lsyl (!! skmSliceSlice q1 q2 q3 q4 q5 q6) (Lsyl anr ,nats)))
							(mEqTrd (Lsyl xSliceC ,(pth 'anl 'anr 'anr))
								(mEqTrd (Lsyl (!! sknSlice1 q1 q2 q3 q4) (iand ,seq anr)) (opsSym (Lsyl sknLe1 (Lsyl anr ,bound)))))))))))

		(theorem F sknSuc ((K class) (i j set)) #"pNat K /\ (finiteNat i /\ j = pAdd (ms mz) i) -> pAdd (ms K) i = pAdd K j" (proof (by lia :cert ((0 -1)))))
		(theorem F sknDropAt ((S class) (k set) (bound i b set)) #"finiteNat k /\ finiteNat i -> (bytes_at (seq_drop (seq_drop S k) (ms mz)) i b <-> bytes_at (seq_drop S (ms k)) i b)"
			(named `(!! opsUseNat q1 (sylc pAddNat (La1i (pSuccNat pZeroNat)) (Lsyl indNatCv anr)) @ !! opsUseNat q2 (sylc pAddNat (Lsyl indNatCv ,(fst (up 1))) (Lsyl indNatCv ,(fst 'anr)))
				(bitrd (sylc seq_dropIndex ,(snd (up 2)) (opsSym ,(snd (at 2 1)))) (bitrd (sylc seq_dropIndex ,(fst (at 2 1)) (opsSym ,(snd 'anr)))
					(Lsyl bicom (sylc seq_dropIndex ,(snd (up 2)) (mEqTrd (Lsyl sknSuc (iand (Lsyl indNatCv ,(fst (up 2))) (iand ,(snd (up 2)) ,(snd (at 2 1))))) (opsSym ,(snd 'anr))))))))))
		(theorem F sknDropDrop ((S class) (k set)) #"finiteNat k -> seq_drop (seq_drop S k) (ms mz) = seq_drop S (ms k)"
			(named `(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d (bitrd (La1i (bicom (!! seq_dropAt j))) (bitrd (seq_guardIff
				(La1i (Lsyl anl (bi1i (!! seq_dropAt j)))) (La1i (Lsyl anl (bi1i (!! seq_dropAt j)))) (exp (!! sknDropAt i b))) (La1i (!! seq_dropAt j)))))))
		(theorem F sknRest ((K N class) (m set)) #"pNat K /\ (finiteNat m /\ pAdd (ms K) m = N) -> (pNat (ms m) /\ pAdd K (ms m) = N) /\ pAdd K mz = K" (proof (by lia :cert ((#false ((0 1))) #false))))
		(theorem F sknConsC ((X S T class)) #"S = T -> seq_cons X S = seq_cons X T" (proof (by congr)))
		(theorem F skn_dropE ((S N V class) (k x set) (bound m z set)) #"seq_of S N V /\ bytes_at S k x -> seq_drop S k = seq_cons x (seq_drop S (ms k))"
			(let* ((bound '(Lsyl anl (sylc seq_bound anl anr))))
				(uses '(m) `(Lsyl anr ,bound)
					(let* ((q (λ (p) `(Lsyl ,p ,(up 2)))) (k-nat `(Lsyl indNatCv ,(q (fst bound)))) (rest (fst `(Lsyl sknRest (iand ,k-nat ,(snd (up 1)))))))
						`(!! opsUse z (La1i ,MZ) (mEqTrd
							(Lmpd (mpbird (sylc seq_dropIndex (Lsyl sknFin anr) (Lsyl sknPlus0 (iand ,k-nat anr))) ,(q 'anr))
								(Lmpd anr (Lmpd (Lmpd ,(snd rest) (Lmpd ,(fst rest) (Lmpd ,k-nat (Lsyl seq_dropSeq ,(q 'anl)))))
									(Lsyl seq_split (Lsyl indNatCv ,(fst (snd (up 1))))))))
							(Lsyl sknConsC (Lsyl sknDropDrop ,(q (fst bound))))))))))
		(theorem F pub skn_drop ((S N V class) (k x set)) #"seq_of S N V /\ bytes_at S k x -> seq_drop S k = seq_cons x (seq_drop S (ms k))" (named 'skn_dropE))
))
