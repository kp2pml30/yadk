# The octets of a word one by one, and the word of 8 octets
(define-library (backend object proof leword)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(backend object proof tac)
		(only (model yair link tac) note uses split split-ex wits)
		(prefix (only (backend object proof zeros) F) backend/object/proof/zeros:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/leword"))
		(import-unit F backend/object/proof/zeros:F)
		(define V 'xSetS)
		(define str string-append)
		(define (sylc3 rule a b c) `(Lmpd ,c (sylc ,rule ,a ,b)))
		(define (map-ex names p body) `(Lmpd ,p ,(foldr (λ (x k) `(!! eximd ,x ,k)) `(exp ,body) names)))

		# --Octet j + 1 of 256 q + r is octet j of q
		(theorem F obl_lowSum ((X Q R class)) #"(pNat Q /\ pNat R) /\ X = pAdd (pMul u100 Q) R -> pAdd (pMul Q u100) R = X" (proof (by lia :cert ((0 -1)))))
		(theorem F obl_highSum ((A S R Q T X class))
			#"((pNat A /\ pNat S) /\ (pNat R /\ pNat Q)) /\ ((pAdd A S = Q /\ T = pAdd (pMul u100 S) R) /\ X = pAdd (pMul u100 Q) R) -> pAdd (pMul A u100) T = X"
			(proof (by lia :cert ((2 -1) (1 1) (0 256)))))
		(theorem F obl_highLt ((S K R T W class))
			#"((pNat S /\ pNat K) /\ (pNat R /\ paLT S K)) /\ ((paLT R u100 /\ T = pAdd (pMul u100 S) R) /\ W = pMul K u100) -> paLT T W"
			(proof (by lia :cert ((0 1) (2 256) (3 1) (1 -1)))))
		(theorem F obl_succC ((j u i set)) #"u = i -> (zSucc j u <-> zSucc j i)" '(Lsyl succEqR (bi1i mSetEq)))
		(theorem F obl_succOf ((j i set) (bound u set)) #"i = ms j -> zSucc j i"
			(uses '(u) '(La1i (!! successorExists u)) `(mpbid (Lsyl obl_succC (mEqTrd (Lsyl mSuccBridge anr) (opsSym anl))) anr)))
		(theorem F obl_predPos ((I class)) #"pNat I /\ paLT mz I -> paLT u1 (ms I)" (proof (by lia :cert ((0 1)))))
		(theorem F obl_predIs ((I J class)) #"(pNat I /\ pNat J) /\ pAdd (ms u1) J = ms I -> I = ms J" (proof (by lia :cert ((0 -1)))))
		(theorem F obl_pred ((i set) (bound j u set)) #"finiteNat i /\ ~ i = mz -> E. j ((finiteNat j /\ i = ms j) /\ zSucc j i)"
			(let ((ni '(Lsyl indNatCv anl)))
				(map-ex '(j) `(Lsyl obl_predPos (iand ,ni (sylc ordNonzero ,ni anr)))
					(note `(Lsyl obl_predIs (iand (iand (Lsyl indNatCv ,(fst 'anl)) (Lsyl indNatCv ,(fst 'anr))) ,(snd 'anr)))
						`(iand (iand ,(fst (at 2 1)) anr) (Lsyl (!! obl_succOf u) anr))))))
		(theorem F obl_isEmpty ((i set)) #"i = mz -> zEmpty i"
			(named '(!! opsUseZero e (mpbird (Lsyl emptyArg (Lsyl (bi1i mSetEq) (mEqTrd anl (opsSym (Lsyl mZeroBridge anr))))) anr))))
		(theorem F obl_oneIs () #"ms mz = u1" (proof (by lia)))
		(theorem F obl_octNat ((x i b set)) #"word_octet x i b -> (finiteNat x /\ finiteNat i) /\ finiteNat b" (named 'anl))
		(theorem F obl_octAlt ((x i b set) (bound k p set))
			#"word_octet x i b -> zEmpty i /\ paRem x word_mod8 b \/ E. k E. p ((((finiteNat k /\ finiteNat p) /\ word_power word_mod8 i k) /\ word_div x k p) /\ paRem p word_mod8 b)"
			(split 'anr '(orld anr) `(orrd ,(snd 'anr))))
		(define tail-ctx "(((finiteNat q /\\ word_below word_mod8 r) /\\ (finiteNat x /\\ x = pAdd (pMul u100 q) r)) /\\ ((finiteNat i /\\ (i = ms j /\\ zSucc j i)) /\\ word_octet q j b))")
		(theorem F obl_divI ((X K Q class) (bound t set)) #"(finiteNat t /\ paLT t K) /\ pAdd (pMul Q K) t = X -> word_div X K Q" (ex '(t) 'Lid))
		(theorem F obl_octI ((x i b set) (bound w p set))
			#"(((finiteNat x /\ finiteNat i) /\ finiteNat b) /\ ~ zEmpty i) /\ ((((finiteNat w /\ finiteNat p) /\ word_power word_mod8 i w) /\ word_div x w p) /\ paRem p word_mod8 b) -> word_octet x i b"
			`(iand ,(pth 'anl 'anl) (orrd (iand ,(pth 'anl 'anr) ,(ex '(w p) 'anr)))))
		(theorem F obl_tailOf ((x b set) (bound q r i j k p s u w t c1 c2 c3 set)) (str tail-ctx " -> word_octet x i b")
			(let*
				((q (λ (d . steps) (apply pth (cons (up d) steps))))
					(fq (λ (d) (q d 'anl 'anl 'anl))) (nq (λ (d) `(Lsyl indNatCv ,(fq d)))) (rb (λ (d) (q d 'anl 'anl 'anr)))
					(nr (λ (d) `(Lsyl indNatCv ,(fst (rb d))))) (x-is (λ (d) (q d 'anl 'anr 'anr)))
					(succ (λ (d) (q d 'anr 'anl 'anr 'anr)))
					(oct (λ (d) (q d 'anr 'anr)))
					(not-first (λ (d) `(Lsyl (con3 mZeroBridge) (mpbird (noteqd (Lsyl Teqeq1 ,(q d 'anr 'anl 'anr 'anl))) (Lsyl pPeano1 (Lsyl indNatCv (Lsyl ,(pth 'anl 'anr) (Lsyl obl_octNat ,(oct d))))))))))
				(define (made d p)
					`(Lsyl (!! obl_octI w p) (iand (iand (iand (iand ,(q d 'anl 'anr 'anl) ,(q d 'anr 'anl 'anl)) (Lsyl anr (Lsyl obl_octNat ,(oct d)))) ,(not-first d)) ,p)))
				(split-ex `(Lsyl (!! obl_octAlt k p) ,(oct 0))
					# j is 0: the quotient is q itself
					(wits `((u ,(num 1)) (w ,(num 256)) (p ,V))
						(made 4
							`(iand
								(iand
									(iand (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong ,(at 4 3)) (La1i ,(bkM-nat 256)))) (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(nq 4))))
										,(sylc3 '(!! word_powerSucc j i u w) `(sylc (!! word_powerZero j u) ,(fst (at 4 1)) (mEqTrd ,(at 4 2) (La1i (Teqcom obl_oneIs)))) (succ 4)
											`(mEqTrd ,(at 4 3) (opsSym (mEqTrd (Lsyl Tmuleq1 ,(at 4 2)) (La1i ,(bkM-mul 1 256)))))))
									(Lsyl (!! obl_divI r) (iand (iand ,(fst (rb 4)) (mpbird (Lsyl ordLtCongR ,(at 4 3)) ,(snd (rb 4))))
										(mEqTrd (Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq1 anr) (Lsyl Tmuleq2 ,(at 4 3)))) (Lsyl obl_lowSum (iand (iand ,(nq 4) ,(nr 4)) ,(x-is 4)))))))
								(mpbird (Lsyl word_remCongT anr) ,(snd (at 4 1))))))
					'(k p) (uses '(s) (pth 'anr 'anl 'anr)
						(let*
							((has (λ (d . steps) (apply pth (cons (at (+ d 2) 1) steps)))) (rest (λ (d . steps) (apply pth (cons (at (+ d 2) 2) steps))))
								(nk (λ (d) `(Lsyl indNatCv ,(has d 'anl 'anl 'anl 'anl)))) (np (λ (d) `(Lsyl indNatCv ,(has d 'anl 'anl 'anl 'anr))))
								(ns (λ (d) `(Lsyl indNatCv ,(rest d 'anl 'anl)))) (c8 `(La1i ,(bkM-nat 256))))
							`(!! opsUseNat w (sylc pMulNat ,(nk 0) ,c8)
								(!! opsUseNat t (sylc pAddNat (sylc pMulNat ,c8 ,(ns 1)) ,(nr 3))
									,(made 4
										`(iand
											(iand
												(iand (iand ,(fst (at 4 3)) ,(has 2 'anl 'anl 'anl 'anr))
													,(sylc3 '(!! word_powerSucc j i k w) (has 2 'anl 'anl 'anr) (succ 4) (snd (at 4 3))))
												(Lsyl (!! obl_divI t) (iand
													(iand ,(fst 'anr) (Lsyl obl_highLt (iand (iand (iand ,(ns 2) ,(nk 2)) (iand ,(nr 4) ,(rest 2 'anl 'anr)))
														(iand (iand ,(snd (rb 4)) ,(snd 'anr)) ,(snd (at 4 3))))))
													(mEqTrd (Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq2 ,(snd (at 4 3))) (opsSym (Dmulass ,(np 2) ,(nk 2) ,c8))))
														(Lsyl obl_highSum (iand (iand (iand (sylc pMulNat ,(np 2) ,(nk 2)) ,(ns 2)) (iand ,(nr 4) ,(nq 4)))
															(iand (iand ,(rest 2 'anr) ,(snd 'anr)) ,(x-is 4))))))))
											,(has 2 'anr))))))))))

		# --The same for all octets
		(define word-ctx "((pNat K /\\ (finiteNat q /\\ word_below word_mod8 r)) /\\ (finiteNat x /\\ x = pAdd (pMul u100 q) r))")
		(theorem F obl_leSeq ((K class) (q set)) #"pNat K /\ finiteNat q -> bytes_seq (mem_raw_le K q) K" `(Lsyl xLeSeq (iand Lid ,same)))
		(theorem F obl_consSeq ((K class) (q r set)) #"pNat K /\ (finiteNat q /\ word_below word_mod8 r) -> seq_of (seq_cons r (mem_raw_le K q)) (ms K) seq_octets"
			`(sylc seq_consSeq (Lsyl (bi1i seq_bytes) (Lsyl obl_leSeq (iand anl ,(fst 'anr)))) (Lsyl (bi2i seq_octetsAt) ,(snd 'anr))))
		(theorem F obl_octFirst ((Q wff) (x i b set) (bound k q set) (h #"Q -> zEmpty i /\ paRem x word_mod8 b"))
			#"Q -> zEmpty i /\ paRem x word_mod8 b \/ (~ zEmpty i /\ E. k E. q (((finiteNat k /\ finiteNat q) /\ word_power word_mod8 i k) /\ word_div x k q /\ paRem q word_mod8 b))" '(orld h))
		(theorem F obl_leHas ((K class) (x b set) (bound q r i j k p s u w t c1 c2 c3 d1 d2 set))
			(str word-ctx #" /\ bytes_at (seq_cons r (mem_raw_le K q)) i b -> bytes_at (mem_raw_le (ms K) x) i b")
			(let*
				((q (λ (d . steps) (apply pth (cons (up d) steps)))) (nats (λ (d) (q d 'anl 'anl)))
					(tail-seq (λ (d) `(Lsyl (bi1i seq_bytes) (Lsyl obl_leSeq (iand (Lsyl anl ,(nats d)) (Lsyl ,(pth 'anr 'anl) ,(nats d)))))))
					(nq `(Lsyl indNatCv (Lsyl ,(pth 'anr 'anl) ,(nats 2)))))
				(note `(sylc seq_bound (Lsyl obl_consSeq ,(nats 0)) anr)
					`(mpbird (Lsyl xLeAt ,same) (iand ,(fst 'anr) (casesd
						(exp (mpbird (word_octetCong (La1i eqid) (La1i eqid) (Lsyl (bi1i mSetEq) (mpbid (sylc seq_consHead ,(tail-seq 2) anr) ,(q 2 'anr))))
							(iand (iand (iand ,(q 2 'anl 'anr 'anl) ,(fst (fst (at 2 1)))) (Lsyl ,(pth 'anr 'anr 'anl) ,(nats 2)))
								(!! obl_octFirst d1 d2 (iand (Lsyl obl_isEmpty anr) (iand (Lsyl ,(pth 'anr 'anr 'anr) ,(nats 2))
									(word_quoI ,nq (Lsyl obl_lowSum (iand (iand ,nq (Lsyl indNatCv (Lsyl ,(pth 'anr 'anr 'anl) ,(nats 2)))) ,(q 2 'anl 'anr 'anr))))))))))
						(exp ,(uses '(j) `(Lsyl (!! obl_pred j u) (iand ,(fst (fst (at 2 1))) anr))
							`(Lsyl (!! obl_tailOf q r i j k p s u w t c1 c2 c3)
								(iand (iand (Lsyl anr ,(nats 3)) ,(q 3 'anl 'anr))
									(iand (iand ,(fst (fst (at 3 1))) (iand ,(pth 'anr 'anl 'anr) ,(snd 'anr)))
										(Lsyl anr (mpbid (Lsyl xLeAt ,same)
											(mpbid ,(sylc3 'seq_consTail (tail-seq 3) (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr)) ,(q 3 'anr)))))))))))))))
		(theorem F obl_octetC ((C class) (i b d set)) #"b = d -> (bytes_at C i b <-> bytes_at C i d)" '(Lsyl edgeR (bi1i mSetEq)))
		# 2 sequences of 1 length, of which one has all octets of the other
		(def F local obl_octetsOf ((A B class) (dummy i b set)) wff #"A. i A. b (bytes_at A i b -> bytes_at B i b)")
		(theorem F obl_sameSeq ((A B N class) (bound i b c set)) #"obl_octetsOf A B /\ (bytes_seq A N /\ bytes_seq B N) -> A = B"
			`(Lmpd (!! iald i (!! iald b (iand (Lsyl (!! eal b) (Lsyl (!! eal i) anl))
					(exp ,(uses '(c) `(sylc bytes_total ,(pth 'anl 'anr 'anl) ,(fst `(sylc bytes_bound ,(pth 'anl 'anr 'anr) anr)))
						`(mpbird (Lsyl obl_octetC (Lsyl (bi2i mSetEq)
								(Lmpd (Lmpd anr (Lsyl (!! eal c) (Lsyl (!! eal i) ,(pth (up 2) 'anl)))) (sylc bytes_unique ,(pth (up 2) 'anr 'anr) ,(at 2 1)))))
							anr))))))
				(sylc bytes_ext ,(pth 'anr 'anl) ,(pth 'anr 'anr))))
		(theorem F obl_leSets ((K class) (x set) (bound q r i b j k p s u w t c1 c2 c3 d1 d2 set)) (str word-ctx #" -> mem_raw_le (ms K) x = seq_cons r (mem_raw_le K q)")
			`(opsSym (Lsyl (!! obl_sameSeq i b c1) (iand (!! iald i (!! iald b (exp (!! obl_leHas q r i j k p s u w t c1 c2 c3 d1 d2))))
				(iand (Lsyl (bi2i seq_bytes) (Lsyl obl_consSeq anl)) (Lsyl obl_leSeq (iand (Lsyl pSuccNat ,(pth 'anl 'anl)) ,(pth 'anr 'anl))))))))
		(theorem F obl_leConsC ((K X Q R class) (x q r set)) #"(x = X /\ q = Q) /\ r = R -> (mem_raw_le (ms K) x = seq_cons r (mem_raw_le K q) <-> mem_raw_le (ms K) X = seq_cons R (mem_raw_le K Q))" (proof (by congr)))
		(theorem F obl_leSumC ((Q R class) (q r set)) #"q = Q /\ r = R -> pAdd (pMul u100 q) r = pAdd (pMul u100 Q) R" (proof (by congr)))
		(theorem F obl_leWordD ((K X Q R class) (bound x q r i b j k p s u w t c1 c2 c3 d1 d2 set))
			#"(pNat K /\ pNat Q) /\ ((pNat R /\ paLT R u100) /\ X = pAdd (pMul u100 Q) R) -> mem_raw_le (ms K) X = seq_cons R (mem_raw_le K Q)"
			(let* ((nq (pth 'anl 'anr)) (nr (pth 'anr 'anl 'anl)) (is (pth 'anr 'anr)))
				`(!! opsUseNat q ,nq (!! opsUseNat r (Lsyl ,nr anl)
					(!! opsUseNat x (Lsyl (mpbird (Lsyl bNatCong ,is) (sylc pAddNat (sylc pMulNat (La1i ,(bkM-nat 256)) ,nq) ,nr)) ,(up 2))
						(mpbid (Lsyl obl_leConsC (iand (iand ,(snd (at 3 3)) ,(snd (at 3 1))) ,(snd (at 3 2))))
							(Lsyl (!! obl_leSets q r i b j k p s u w t c1 c2 c3 d1 d2)
								(iand
									(iand ,(pth (up 3) 'anl 'anl) (iand ,(fst (at 3 1))
										(iand ,(fst (at 3 2)) (mpbird (Lsyl word_ltCongL ,(snd (at 3 2))) ,(pth (up 3) 'anr 'anl 'anr)))))
									(iand ,(fst (at 3 3)) (mEqTrd ,(snd (at 3 3)) (mEqTrd ,(pth (up 3) 'anr 'anr)
										(opsSym (Lsyl obl_leSumC (iand ,(snd (at 3 1)) ,(snd (at 3 2))))))))))))))))
		(theorem F pub obl_leWord ((K X Q R class))
			#"(pNat K /\ pNat Q) /\ ((pNat R /\ paLT R u100) /\ X = pAdd (pMul u100 Q) R) -> mem_raw_le (ms K) X = seq_cons R (mem_raw_le K Q)"
			'(!! obl_leWordD x q r i b j k p s u w t c1 c2 c3 d1 d2))

		# --The word of K octets, for K up to 8
		(define (is-word s k n x) (str "bytes_seq " s " (" k ") -> E. " x " ((finiteNat " x " /\\ paLT " x " (" n ")) /\\ " s " = mem_raw_le (" k ") " x ")"))
		(theorem F obl_seqC ((A B M N class)) #"A = B /\ M = N -> (bytes_seq A M <-> bytes_seq B N)" (proof (by congr)))
		(theorem F obl_leLen ((M N X class)) #"M = N -> mem_raw_le M X = mem_raw_le N X" (proof (by congr)))
		(theorem F obl_wordLt ((B Y X N class)) #"((pNat B /\ pNat Y) /\ pNat N) /\ ((paLT B u100 /\ paLT Y N) /\ X = pAdd (pMul u100 Y) B) -> paLT X (pMul u100 N)"
			(proof (by lia :cert ((0 1) (2 256) (1 1)))))
		(theorem F obl_wordNone ((s set) (bound x i b c set)) (is-word "s" "mz" "u1" "x")
			`(!! xPut x ,(num 0)
				(iand (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i pZeroNat))) (mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt 0 1))))
					(Lsyl (!! obl_sameSeq i b c) (iand
						(!! iald i (!! iald b (exp (sylc absurd (La1i bytes_noZeroIndex) ,(fst '(sylc bytes_bound (Lsyl anl anl) anr))))))
						(iand anl (Lsyl obl_leSeq (iand (La1i pZeroNat) (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i pZeroNat)))))))))))
		(theorem F obl_wordPut ((B Y K N M S class) (bound x y set))
			#"((pNat B /\ pNat Y) /\ (pNat K /\ pNat N)) /\ ((paLT B u100 /\ paLT Y N) /\ (pMul u100 N = M /\ S = seq_cons B (mem_raw_le K Y))) -> E. x ((finiteNat x /\ paLT x M) /\ S = mem_raw_le (ms K) x)"
			(let*
				((q (λ steps (apply pth (cons (up 2) steps)))) (nat (λ (d) `(sylc pAddNat (sylc pMulNat (La1i ,(bkM-nat 256)) ,(pth (up d) 'anl 'anl 'anr)) ,(pth (up d) 'anl 'anl 'anl))))
					(is `(mEqTrd anr ,(snd (at 2 1)))))
				`(!! opsUseNat y ,(nat 0) (!! xPut x ,V (iand
					(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong ,is) ,(nat 2)))
						(mpbid (Lsyl ordLtCongR ,(q 'anr 'anr 'anl))
							(Lsyl obl_wordLt (iand (iand ,(q 'anl 'anl) ,(q 'anl 'anr 'anr)) (iand ,(q 'anr 'anl) ,is)))))
					(mEqTrd ,(q 'anr 'anr 'anr) (opsSym (Lsyl obl_leWord (iand
						(iand ,(q 'anl 'anr 'anl) ,(q 'anl 'anl 'anr)) (iand (iand ,(q 'anl 'anl 'anl) ,(q 'anr 'anl 'anl)) ,is))))))))))
		(theorem F obl_wordStep
			((K N M class) (s set) (bound x t y b n m u set) (hK #"pNat K") (hN #"pNat N") (hM #"pMul u100 N = M")
				(h #"bytes_seq t K -> E. y ((finiteNat y /\ paLT y N) /\ t = mem_raw_le K y)"))
			(is-word "s" "ms K" "M" "x")
			(let*
				((n-is (λ (d) (snd (at d 1)))) (seq-len (λ (eq) `(Lsyl seq_lenCong ,eq)))
					(cut (λ (d) (at d 3))) (oct `(Lsyl (bi1i seq_octetsAt) ,(pth (cut 4) 'anl 'anr))))
				`(!! opsUseNat n (La1i hK) (!! opsUseNat m (La1i (pSuccNat hK))
					,(uses '(t b)
						(sylc3 '(!! seq_indSplit t b) (fst (at 2 1)) `(mpbird ,(seq-len (snd 'anr)) (Lsyl (bi1i seq_bytes) ,(up 2)))
							`(Lsyl (!! obl_succOf u) (mEqTrd ,(snd 'anr) (opsSym (Lsyl Tsuceq ,(n-is 2))))))
						(uses '(y) `(Lsyl h (Lsyl (bi2i seq_bytes) (mpbid ,(seq-len (n-is 3)) ,(pth 'anr 'anl 'anl))))
							`(Lsyl (!! obl_wordPut x n) (iand
								(iand (iand (Lsyl indNatCv ,(fst oct)) (Lsyl indNatCv ,(pth 'anr 'anl 'anl))) (iand (La1i hK) (La1i hN)))
								(iand (iand ,(snd oct) ,(pth 'anr 'anl 'anr)) (iand (La1i hM)
									(mEqTrd ,(snd (cut 4)) (Lsyl seq_consCong ,(snd 'anr)))))))))))))
		(define (nested f k x) (if (= k 0) x (nested f (- k 1) (f x))))
		(define eight (nested (λ (t) (str "ms (" t ")")) 8 "mz"))
		(theorem F obl_eightIs () (str eight " = u8") (proof (by lia)))
		# the names of the word and of its octets change places from 1 level to the next
		(define (word-of k s x t y t2 y2)
			(if (= k 0) `(!! obl_wordNone ,x i b c)
				(let ((below (expt 256 (- k 1))))
					`(!! obl_wordStep ,x ,t ,y b n m u ,(nested (λ (p) (list 'pSuccNat p)) (- k 1) 'pZeroNat) ,(bkM-nat below) ,(bkM-mul 256 below)
						,(word-of (- k 1) t y t2 y2 t y)))))
		(theorem F obl_wordEight ((s set) (bound x t y t2 y2 b n m u i c set)) (is-word "s" eight "word_mod64" "x") (word-of 8 's 'x 't 'y 't2 'y2))
		(theorem F obl_wordOfD ((S class) (bound x s t y t2 y2 b n m u i c set)) #"bytes_seq S u8 -> E. x (yb_bits u40 x /\ S = mem_raw_le u8 x)"
			(uses '(s) '(Lsyl (!! seq_materialize s) (bi1i seq_bytes))
				(map-ex '(x) `(Lsyl (!! obl_wordEight x t y t2 y2 b n m u i c) (mpbird (Lsyl obl_seqC (iand anr (La1i obl_eightIs))) anl))
					`(iand
						(iand (La1i (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64))))
							(iand (Lsyl indNatCv ,(pth 'anr 'anl 'anl)) (mpbird (La1i (ordLtCongR abp_pow64)) ,(pth 'anr 'anl 'anr))))
						(mEqTrd (opsSym (Lsyl anr anl)) (mEqTrd ,(snd 'anr) (Lsyl obl_leLen (La1i obl_eightIs))))))))
		(theorem F pub obl_wordOf ((S class) (bound x set)) #"bytes_seq S u8 -> E. x (yb_bits u40 x /\ S = mem_raw_le u8 x)"
			'(!! obl_wordOfD x s t y t2 y2 b n m u i c))))
