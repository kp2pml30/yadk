# What the stores of the runtime leave in its buffer
(define-library (frontend lisp lower proof stored)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof writes) F) frontend/lisp/lower/proof/writes:)
		(prefix (only (frontend sx baseline proof write) F) frontend/sx/baseline/proof/write:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/stored"))
		(import-unit F frontend/lisp/lower/proof/writes:F)
		(import-unit F frontend/sx/baseline/proof/write:F)
		(define V 'xSetS)
		(define (sylc3 rule a b c) `(Lmpd ,c (sylc ,rule ,a ,b)))

		# -- The octets of a word: octet j + 1 of 256 q + r is octet j of q

		(theorem F lzLowSum ((X Q R class)) #"(pNat Q /\ pNat R) /\ X = pAdd (pMul u100 Q) R -> pAdd (pMul Q u100) R = X" (proof (by lia :cert ((0 -1)))))
		(theorem F lzOctetUpSum ((A S R Q T X class))
			#"((pNat A /\ pNat S) /\ (pNat R /\ pNat Q)) /\ ((pAdd A S = Q /\ T = pAdd (pMul u100 S) R) /\ X = pAdd (pMul u100 Q) R) -> pAdd (pMul A u100) T = X"
			(proof (by lia :cert ((2 -1) (1 1) (0 256)))))
		(theorem F lzHighLt ((S K R T W class))
			#"((pNat S /\ pNat K) /\ (pNat R /\ paLT S K)) /\ ((paLT R u100 /\ T = pAdd (pMul u100 S) R) /\ W = pMul K u100) -> paLT T W"
			(proof (by lia :cert ((0 1) (2 256) (3 1) (1 -1)))))
		(theorem F lzSuccC ((j u i set)) #"u = i -> (zSucc j u <-> zSucc j i)" '(Lsyl succEqR (bi1i mSetEq)))
		(theorem F lzPredLt ((I class)) #"pNat I /\ paLT mz I -> ~ paLT I u1" (proof (by lia :cert ((0 1)))))
		(theorem F lzPredIs ((I J class)) #"pNat J /\ pAdd u1 J = I -> I = ms J" (proof (by lia :cert ((0 -1)))))
		(theorem F lzPred ((i set) (bound j u set)) #"finiteNat i /\ ~ i = mz -> E. j ((finiteNat j /\ i = ms j) /\ zSucc j i)"
			(let ((ni '(Lsyl indNatCv anl)))
				(map-ex '(j) `(Lsyl (!! skmGap j) (iand (iand (La1i ,(bkM-nat 1)) ,ni) (Lsyl lzPredLt (iand ,ni (Lsyl sklPos (iand ,ni anr))))))
					(note `(Lsyl lzPredIs (iand (Lsyl indNatCv ,(fst 'anr)) ,(snd 'anr)))
						`(iand (iand ,(fst (at 2 1)) anr)
							,(uses '(u) '(La1i (!! successorExists u))
								`(mpbid (Lsyl lzSuccC (mEqTrd (Lsyl mSuccBridge anr) (opsSym ,(at 2 1)))) anr)))))))
		(theorem F lzOctNat ((x i b set)) #"word_octet x i b -> (finiteNat x /\ finiteNat i) /\ finiteNat b" (named 'anl))
		(theorem F lzOctAlt ((x i b set) (bound k p set))
			#"word_octet x i b -> zEmpty i /\ paRem x word_mod8 b \/ E. k E. p ((((finiteNat k /\ finiteNat p) /\ word_power word_mod8 i k) /\ word_div x k p) /\ paRem p word_mod8 b)"
			(split 'anr '(orld anr) `(orrd ,(snd 'anr))))
		(define tail-ctx "(((finiteNat q /\\ word_below word_mod8 r) /\\ (finiteNat x /\\ x = pAdd (pMul u100 q) r)) /\\ ((finiteNat i /\\ (i = ms j /\\ zSucc j i)) /\\ word_octet q j b))")
		(theorem F lzDivI ((X K Q class) (bound t set)) #"(finiteNat t /\ paLT t K) /\ pAdd (pMul Q K) t = X -> word_div X K Q" (ex '(t) 'Lid))
		(theorem F lzOctI ((x i b set) (bound w p set))
			#"(((finiteNat x /\ finiteNat i) /\ finiteNat b) /\ ~ zEmpty i) /\ ((((finiteNat w /\ finiteNat p) /\ word_power word_mod8 i w) /\ word_div x w p) /\ paRem p word_mod8 b) -> word_octet x i b"
			`(iand ,(pth 'anl 'anl) (orrd (iand ,(pth 'anl 'anr) ,(ex '(w p) 'anr)))))
		(theorem F lzTailOf ((x b set) (bound q r i j k p s u w t c1 c2 c3 set)) (str tail-ctx " -> word_octet x i b")
			(let*
				((q (λ (d . steps) (apply pth (cons (up d) steps))))
					(fq (λ (d) (q d 'anl 'anl 'anl))) (nq (λ (d) `(Lsyl indNatCv ,(fq d)))) (rb (λ (d) (q d 'anl 'anl 'anr)))
					(nr (λ (d) `(Lsyl indNatCv ,(fst (rb d))))) (x-is (λ (d) (q d 'anl 'anr 'anr)))
					(succ (λ (d) (q d 'anr 'anl 'anr 'anr)))
					(oct (λ (d) (q d 'anr 'anr)))
					(not-first (λ (d) `(Lsyl (con3 mZeroBridge) (mpbird (noteqd (Lsyl Teqeq1 ,(q d 'anr 'anl 'anr 'anl))) (Lsyl pPeano1 (Lsyl indNatCv (Lsyl ,(pth 'anl 'anr) (Lsyl lzOctNat ,(oct d))))))))))
				(define (made d p)
					`(Lsyl (!! lzOctI w p) (iand (iand (iand (iand ,(q d 'anl 'anr 'anl) ,(q d 'anr 'anl 'anl)) (Lsyl anr (Lsyl lzOctNat ,(oct d)))) ,(not-first d)) ,p)))
				(split-ex `(Lsyl (!! lzOctAlt k p) ,(oct 0))
							# j is 0: the quotient is q itself
							(wits `((u ,(num 1)) (w ,(num 256)) (p ,V))
								(made 4
									`(iand (iand (iand (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong ,(at 4 3)) (La1i ,(bkM-nat 256)))) (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(nq 4))))
											,(sylc3 '(!! word_powerSucc j i u w) `(sylc (!! word_powerZero j u) ,(fst (at 4 1)) (mEqTrd ,(at 4 2) (La1i (Teqcom skxOne)))) (succ 4)
												`(mEqTrd ,(at 4 3) (opsSym (mEqTrd (Lsyl Tmuleq1 ,(at 4 2)) (La1i ,(bkM-mul 1 256)))))))
											(Lsyl (!! lzDivI r) (iand (iand ,(fst (rb 4)) (mpbird (Lsyl ordLtCongR ,(at 4 3)) ,(snd (rb 4))))
												(mEqTrd (Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq1 anr) (Lsyl Tmuleq2 ,(at 4 3)))) (Lsyl lzLowSum (iand (iand ,(nq 4) ,(nr 4)) ,(x-is 4)))))))
										(mpbird (Lsyl word_remCongT anr) ,(snd (at 4 1))))))
							'(k p) (uses '(s) (pth 'anr 'anl 'anr)
									(let*
										((has (λ (d . steps) (apply pth (cons (at (+ d 2) 1) steps)))) (rest (λ (d . steps) (apply pth (cons (at (+ d 2) 2) steps))))
											(nk (λ (d) `(Lsyl indNatCv ,(has d 'anl 'anl 'anl 'anl)))) (np (λ (d) `(Lsyl indNatCv ,(has d 'anl 'anl 'anl 'anr))))
											(ns (λ (d) `(Lsyl indNatCv ,(rest d 'anl 'anl)))) (c8 `(La1i ,(bkM-nat 256))))
										`(!! opsUseNat w (sylc pMulNat ,(nk 0) ,c8)
											(!! opsUseNat t (sylc pAddNat (sylc pMulNat ,c8 ,(ns 1)) ,(nr 3))
												,(made 4
													`(iand (iand (iand (iand ,(fst (at 4 3)) ,(has 2 'anl 'anl 'anl 'anr))
															,(sylc3 '(!! word_powerSucc j i k w) (has 2 'anl 'anl 'anr) (succ 4) (snd (at 4 3))))
															(Lsyl (!! lzDivI t) (iand
																(iand ,(fst 'anr) (Lsyl lzHighLt (iand (iand (iand ,(ns 2) ,(nk 2)) (iand ,(nr 4) ,(rest 2 'anl 'anr)))
																	(iand (iand ,(snd (rb 4)) ,(snd 'anr)) ,(snd (at 4 3))))))
																(mEqTrd (Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq2 ,(snd (at 4 3))) (opsSym (Dmulass ,(np 2) ,(nk 2) ,c8))))
																	(Lsyl lzOctetUpSum (iand (iand (iand (sylc pMulNat ,(np 2) ,(nk 2)) ,(ns 2)) (iand ,(nr 4) ,(nq 4)))
																		(iand (iand ,(rest 2 'anr) ,(snd 'anr)) ,(x-is 4))))))))
														,(has 2 'anr))))))))))

		# -- The same for all octets

		(define word-ctx "((pNat K /\\ (finiteNat q /\\ word_below word_mod8 r)) /\\ (finiteNat x /\\ x = pAdd (pMul u100 q) r))")
		(theorem F lzLeSeq ((K class) (q set)) #"pNat K /\ finiteNat q -> bytes_seq (mem_raw_le K q) K" '(Lsyl xLeSeq (iand Lid (La1i mEqId))))
		(theorem F lzConsSeq ((K class) (q r set)) #"pNat K /\ (finiteNat q /\ word_below word_mod8 r) -> seq_of (seq_cons r (mem_raw_le K q)) (ms K) seq_octets"
			`(sylc seq_consSeq (Lsyl (bi1i seq_bytes) (Lsyl lzLeSeq (iand anl ,(fst 'anr)))) (Lsyl (bi2i seq_octetsAt) ,(snd 'anr))))
		(theorem F lzOctFirst ((Q wff) (x i b set) (bound k q set) (h #"Q -> zEmpty i /\ paRem x word_mod8 b"))
			#"Q -> zEmpty i /\ paRem x word_mod8 b \/ (~ zEmpty i /\ E. k E. q (((finiteNat k /\ finiteNat q) /\ word_power word_mod8 i k) /\ word_div x k q /\ paRem q word_mod8 b))" '(orld h))
		(theorem F lzLeHas ((K class) (x b set) (bound q r i j k p s u w t c1 c2 c3 d1 d2 set))
			(str word-ctx #" /\ bytes_at (seq_cons r (mem_raw_le K q)) i b -> bytes_at (mem_raw_le (ms K) x) i b")
			(let*
				((q (λ (d . steps) (apply pth (cons (up d) steps)))) (nats (λ (d) (q d 'anl 'anl)))
					(tail-seq (λ (d) `(Lsyl (bi1i seq_bytes) (Lsyl lzLeSeq (iand (Lsyl anl ,(nats d)) (Lsyl ,(pth 'anr 'anl) ,(nats d)))))))
					(fx (λ (d) (q d 'anl 'anr 'anl))))
				(note `(sylc seq_bound (Lsyl lzConsSeq ,(nats 0)) anr)
					`(mpbird (Lsyl xLeAt (La1i mEqId)) (iand ,(fst 'anr) (casesd
						(exp (mpbird (word_octetCong (La1i eqid) (La1i eqid) (Lsyl (bi1i mSetEq) (mpbid (sylc seq_consHead ,(tail-seq 2) anr) ,(q 2 'anr))))
							(iand (iand (iand ,(fx 2) ,(fst (fst (at 2 1)))) (Lsyl ,(pth 'anr 'anr 'anl) ,(nats 2)))
								(!! lzOctFirst d1 d2 (iand (Lsyl sknEmpty anr) (iand (Lsyl ,(pth 'anr 'anr 'anr) ,(nats 2))
									(word_quoI (Lsyl indNatCv (Lsyl ,(pth 'anr 'anl) ,(nats 2)))
										(Lsyl lzLowSum (iand (iand (Lsyl indNatCv (Lsyl ,(pth 'anr 'anl) ,(nats 2))) (Lsyl indNatCv (Lsyl ,(pth 'anr 'anr 'anl) ,(nats 2)))) ,(q 2 'anl 'anr 'anr))))))))))
						(exp ,(uses '(j) `(Lsyl (!! lzPred j u) (iand ,(fst (fst (at 2 1))) anr))
							`(Lsyl (!! lzTailOf q r i j k p s u w t c1 c2 c3)
								(iand (iand (Lsyl anr ,(nats 3)) ,(q 3 'anl 'anr))
									(iand (iand ,(fst (fst (at 3 1))) (iand ,(pth 'anr 'anl 'anr) ,(snd 'anr)))
										(Lsyl anr (mpbid (Lsyl xLeAt (La1i mEqId))
											(mpbid ,(sylc3 'seq_consTail (tail-seq 3) (pth 'anr 'anl 'anl) (pth 'anr 'anl 'anr)),(q 3 'anr)))))))))))))))
		(theorem F lzNotSelf ((L N class)) #"pNat N /\ L = N -> ~ paLT L N" (proof (by lia :cert ((0 -1)))))
		(theorem F lzLeSets ((K class) (x set) (bound q r a i b j k p s u w t c1 c2 c3 d1 d2 set)) (str word-ctx #" -> mem_raw_le (ms K) x = seq_cons r (mem_raw_le K q)")
			(let ((nk '(Lsyl pSuccNat (Lsyl anl anl))))
				`(!! opsUse a (Lsyl lzSet (Lsyl x_seqView (Lsyl (bi2i seq_bytes) (Lsyl lzConsSeq anl))))
					,(note `(mpbird (Lsyl xSeqC anr) (Lsyl (bi2i seq_bytes) (Lsyl lzConsSeq (Lsyl anl anl))))
						`(opsSym (mEqTrd (opsSym ,(at 2 1)) (Lsyl lzEnd (iand
							(iand
								(iand (Lsyl x_seqView anr) (!! iald i (!! iald b (exp (Lsyl (!! lzLeHas q r i j k p s u w t c1 c2 c3 d1 d2)
									(iand ,(up 3) (mpbid (Lsyl xEdgeC ,(at 3 1)) anr)))))))
								(Lsyl xLeSeq (iand (iand (Lsyl ,nk ,(up 2)) (Lsyl ,(pth 'anr 'anl) ,(up 2))) (La1i mEqId))))
							(Lsyl lzNotSelf (iand (Lsyl ,nk ,(up 2)) (Lsyl x_seqLength anr)))))))))))
		(theorem F lzLeConsC ((K X Q R class) (x q r set)) #"(x = X /\ q = Q) /\ r = R -> (mem_raw_le (ms K) x = seq_cons r (mem_raw_le K q) <-> mem_raw_le (ms K) X = seq_cons R (mem_raw_le K Q))" (proof (by congr)))
		(theorem F lzSumC ((Q R class) (q r set)) #"q = Q /\ r = R -> pAdd (pMul u100 q) r = pAdd (pMul u100 Q) R" (proof (by congr)))
		(theorem F lzLeWordD ((K X Q R class) (bound x q r a i b j k p s u w t c1 c2 c3 d1 d2 set))
			#"(pNat K /\ pNat Q) /\ ((pNat R /\ paLT R u100) /\ X = pAdd (pMul u100 Q) R) -> mem_raw_le (ms K) X = seq_cons R (mem_raw_le K Q)"
			(let* ((nq (pth 'anl 'anr)) (nr (pth 'anr 'anl 'anl)) (is (pth 'anr 'anr)))
				`(!! opsUseNat q ,nq (!! opsUseNat r (Lsyl ,nr anl)
					(!! opsUseNat x (Lsyl (mpbird (Lsyl bNatCong ,is) (sylc pAddNat (sylc pMulNat (La1i ,(bkM-nat 256)) ,nq) ,nr)) ,(up 2))
						(mpbid (Lsyl lzLeConsC (iand (iand ,(snd (at 3 3)) ,(snd (at 3 1))) ,(snd (at 3 2))))
							(Lsyl (!! lzLeSets q r a i b j k p s u w t c1 c2 c3 d1 d2)
								(iand
									(iand ,(pth (up 3) 'anl 'anl) (iand ,(fst (at 3 1))
										(iand ,(fst (at 3 2)) (mpbird (Lsyl word_ltCongL ,(snd (at 3 2))) ,(pth (up 3) 'anr 'anl 'anr)))))
									(iand ,(fst (at 3 3)) (mEqTrd ,(snd (at 3 3)) (mEqTrd ,(pth (up 3) 'anr 'anr)
										(opsSym (Lsyl lzSumC (iand ,(snd (at 3 1)) ,(snd (at 3 2))))))))))))))))
		(theorem F pub lz_leWord ((K X Q R class))
			#"(pNat K /\ pNat Q) /\ ((pNat R /\ paLT R u100) /\ X = pAdd (pMul u100 Q) R) -> mem_raw_le (ms K) X = seq_cons R (mem_raw_le K Q)"
			'(!! lzLeWordD x q r a i b j k p s u w t c1 c2 c3 d1 d2))

		(theorem F pub lz_consCat ((X S T N K class)) #"(pNat X /\ paLT X u100) /\ (bytes_seq S N /\ bytes_seq T K) -> io_cat (seq_cons X S) T = seq_cons X (io_cat S T)"
			(let* ((one `(sylc bytes_oneSeqC ,(pth 'anl 'anl) ,(pth 'anl 'anr))) (len `(Lsyl lzCatLenC (Lsyl x_seqLength ,one))))
				`(mEqTrd (Lsyl ioCatC (iand (opsSym ,len) ,refl))
					(mEqTrd (Lsyl lz_catAssoc (iand (iand (Lsyl x_seqView ,one) ,(fst 'anr)) ,(snd 'anr))) ,len))))

		# -- The buffer

		(theorem F lzNotOver1 ((K class)) #"pNat K -> pNat K /\ ~ paLT K K" (proof (by lia)))
		(theorem F lzTakeAll ((W K class) (bound i b set)) #"bytes_seq W K -> bytes_slice W mz K = W"
			`(Lmpd (!! iald i (!! iald b (bitrd (La1i seq_takeAt) (ibid (exp ,(snd 'anr)) (exp (iand ,(fst '(sylc bytes_bound anl anr)) anr))))))
				(sylc bytes_ext (Lsyl skmTakeSeq (iand Lid (Lsyl lzNotOver1 bytes_nat))) Lid)))
		(theorem F lzAddOver ((L K class)) #"pNat L /\ pNat K -> pNat L /\ ~ paLT (pAdd L K) L" (proof (by lia)))
		(theorem F lzCatHead ((D W K class) (bound i b set)) #"x_seq D /\ bytes_seq W K -> bytes_slice (io_cat D W) mz (x_len D) = D"
			(let ((left (λ (below) `(sylc bytes_catLeftAt (Lsyl anr anl) ,below))) (below (fst '(sylc bytes_bound (Lsyl anl anl) anr))))
				`(Lmpd (!! iald i (!! iald b (bitrd (La1i seq_takeAt)
						(ibid (exp (mpbid ,(left (fst 'anr)) ,(snd 'anr))) (exp (iand ,below (mpbird ,(left below) anr)))))))
					(sylc bytes_ext
						(Lsyl skmTakeSeq (iand (sylc bytes_catSeq anl anr) (Lsyl lzAddOver (iand (Lsyl bytes_nat anl) (Lsyl bytes_nat anr)))))
						anl))))
		(theorem F lzAddOver3 ((L K N class)) #"(pNat L /\ pNat K) /\ (pNat N /\ ~ paLT N (pAdd L K)) -> ~ paLT N L" (proof (by lia :cert ((0 1)))))
		(define buf-a (pth 'anl 'anl 'anl))
		(define buf-n (pth 'anl 'anl 'anr))
		(define buf-seq (pth 'anl 'anr 'anl))
		(define buf-fit (pth 'anl 'anr 'anr))
		(define buf-read (pth 'anr 'anl))
		(define buf-is (pth 'anr 'anr))
		(define qs '(i b t j k q))
		(theorem F lzBufStart ((M A N D W K class) (bound i b t j k q set)) #"skm_buf M A N (io_cat D W) /\ (x_seq D /\ bytes_seq W K) -> skm_buf M A N D"
			(let*
				((at-buf (λ (p) `(Lsyl ,p anl))) (nl `(Lsyl bytes_nat ,(fst 'anr))) (nk `(Lsyl bytes_nat ,(snd 'anr)))
					(len '(Lsyl x_seqLength (sylc bytes_catSeq (Lsyl anl anr) (Lsyl anr anr))))
					(fit `(mpbid (noteqd (Lsyl ordLtCongR ,len)) ,(at-buf buf-fit))))
				`(iand
					(iand ,(at-buf '(Lsyl anl anl)) (iand ,(fst 'anr) (Lsyl lzAddOver3 (iand (iand ,nl ,nk) (iand ,(at-buf buf-n) ,fit)))))
					(iand ,(at-buf buf-read)
						(mEqTrd
							(opsSym (Lsyl (!! skmSliceHead ,@qs) (iand ,(at-buf buf-a) (iand (iand ,nl (sylc pAddNat ,nl ,nk)) (Lsyl anr (Lsyl lzAddOver (iand ,nl ,nk)))))))
							(mEqTrd (Lsyl xSliceC (mEqTrd (Lsyl skmSliceLenC (opsSym ,len)) ,(at-buf buf-is))) (Lsyl (!! lzCatHead i b) anr)))))))
		(theorem F pub lz_bufStart ((M A N D W K class)) #"skm_buf M A N (io_cat D W) /\ (x_seq D /\ bytes_seq W K) -> skm_buf M A N D" `(!! lzBufStart ,@qs))
		(theorem F lzWroteRead ((M A N U W K class)) #"mem_raw_readable M A N /\ (pNat U /\ bytes_seq W K) -> mem_raw_readable (seq_write M U W K) A N"
			`(Lsyl (bi2i seq_bytes) (Lmpd (Lsyl (bi1i seq_bytes) anl) (Lmpd (Lsyl (bi1i seq_bytes) ,(snd 'anr)) (Lsyl abp_sliceSeq ,(fst 'anr))))))
		(theorem F lzWholeC ((M A N D X W K class)) #"X = W -> (skm_buf M A N (io_cat D X) /\ x_len (io_cat D X) = K <-> skm_buf M A N (io_cat D W) /\ x_len (io_cat D W) = K)" (proof (by congr)))
		(theorem F lzBufPut ((M A N D W K class) (bound i b t j k q set)) #"skm_buf M A N D /\ (bytes_seq W K /\ ~ paLT N (pAdd (x_len D) K)) -> skm_buf (seq_write M (pAdd A (x_len D)) W K) A N (io_cat D W) /\ x_len (io_cat D W) = pAdd (x_len D) K"
			(let*
				((at-buf (λ (d p) `(Lsyl ,p (Lsyl anl ,(up d))))) (seq (λ (d) (pth (up d) 'anr 'anl))) (fit (λ (d) (pth (up d) 'anr 'anr)))
					(nl (λ (d) `(Lsyl bytes_nat ,(at-buf d buf-seq)))) (nk (λ (d) `(Lsyl bytes_nat ,(seq d)))) (sum (λ (d) `(sylc pAddNat ,(nl d) ,(nk d)))))
				(note `(iand (iand (iand ,(at-buf 0 buf-a) ,(sum 0)) (iand ,(at-buf 0 buf-seq) (Lsyl anr (Lsyl lzAddOver (iand ,(nl 0) ,(nk 0))))))
						(iand (Lsyl (!! skmReadHead ,@qs) (iand (iand ,(at-buf 0 buf-a) (iand (iand ,(sum 0) ,(at-buf 0 buf-n)) ,(fit 0))) ,(at-buf 0 buf-read))) ,(at-buf 0 buf-is)))
					(note `(mpbid (Lsyl lzWholeC (Lsyl (!! lzTakeAll i b) ,(seq 1)))
							(Lsyl (!! skm_bufRead ,@qs)
								(iand (iand (iand anr (iand ,(nk 1) ,refl)) (iand ,(seq 1) (Lsyl lzNotOver1 ,(nk 1)))) ,refl)))
						`(iand
							(iand
								(iand (iand ,(at-buf 2 buf-a) ,(at-buf 2 buf-n)) (iand ,(pth 'anr 'anl 'anl 'anr 'anl) (mpbird (noteqd (Lsyl ordLtCongR ,(snd 'anr))) ,(fit 2))))
								(iand (Lsyl lzWroteRead (iand ,(at-buf 2 buf-read) (iand (sylc pAddNat ,(at-buf 2 buf-a) ,(nl 2)) ,(seq 2)))) ,(pth 'anr 'anl 'anr 'anr)))
							,(snd 'anr))))))
		(theorem F pub lz_bufPut ((M A N D W K class)) #"skm_buf M A N D /\ (bytes_seq W K /\ ~ paLT N (pAdd (x_len D) K)) -> skm_buf (seq_write M (pAdd A (x_len D)) W K) A N (io_cat D W) /\ x_len (io_cat D W) = pAdd (x_len D) K"
			`(!! lzBufPut ,@qs))
		(theorem F lzSizeNat ((K class)) #"mem_raw_size K -> pNat K"
			`(eori (mpbird bNatCong (La1i ,(bkM-nat 1))) (mpbird bNatCong (La1i ,(bkM-nat 8)))))
		(theorem F lzBitsNat ((N X class)) #"yb_bits N X -> pNat X" (pth 'anr 'anl))
		(theorem F lzStoredSeq ((K X class) (bound y set)) #"mem_raw_size K /\ yb_bits (pMul u8 K) X -> bytes_seq (mem_raw_le K X) K"
			`(!! opsUseNat y (Lsyl lzBitsNat anr) (Lsyl xLeSeq (iand (iand (Lsyl lzSizeNat (Lsyl anl anl)) ,(fst 'anr)) ,(snd 'anr)))))
		(define stored #"(mem_raw_storeRel M W K X e /\ (skm_buf e A N (io_cat D (mem_raw_le K X)) /\ x_len (io_cat D (mem_raw_le K X)) = pAdd L K))")
		(theorem F lzStoreSome ((M A K X class) (bound m e set)) #"(xSet M /\ pNat A) /\ (mem_raw_writable M A K /\ (mem_raw_size K /\ yb_bits (pMul u8 K) X)) -> E. e mem_raw_storeRel M A K X e"
			(let ((names '((m . (Lsyl anr anl)))))
				`(!! opsUse m (Lsyl anl anl) ,(map-ex '(e)
					`(Lmpd (iand (iand ,(pth (up 1) 'anr 'anr 'anl) ,(renamed '((m . anr)) (λ (lf rl eq) (rl '(mem_raw_writable m A K) (pth (up 1) 'anr 'anl)))))
							,(pth (up 1) 'anr 'anr 'anr))
						(Lsyl (!! abp_storeSet e ,V) ,(pth (up 1) 'anl 'anr)))
					(renamed names (λ (lf rl eq) (lf '(mem_raw_storeRel m A K X e) 'anr)))))))
		(theorem F lzReadAtC ((M A B K class)) #"A = B -> (mem_raw_readable M A K <-> mem_raw_readable M B K)" (proof (by congr)))
		(theorem F lzWriteAtC ((M A B S K class)) #"A = B -> seq_write M A S K = seq_write M B S K" (proof (by congr)))
		(theorem F lzFitC ((N L K J class)) #"L = J -> (paLT N (pAdd L K) <-> paLT N (pAdd J K))" (proof (by congr)))
		(theorem F lzEndC2 ((A L J class)) #"L = J -> pAdd A L = pAdd A J" (proof (by congr)))
		(theorem F lzBufStore ((M A N D L W K X class) (bound e m i b t j k q y set))
			(str #"((xSet M /\ skm_buf M A N D) /\ (x_len D = L /\ W = pAdd A L)) /\ ((mem_raw_size K /\ yb_bits (pMul u8 K) X) /\ ~ paLT N (pAdd L K)) -> E. e " stored)
			(let*
				((q (λ (d . steps) (apply pth (cons (up d) steps)))) (buf (λ (d p) `(Lsyl ,p ,(q d 'anl 'anl 'anr)))) (len (λ (d) (q d 'anl 'anr 'anl))))
				(note `(mEqTrd ,(q 0 'anl 'anr 'anr) (Lsyl lzEndC2 (opsSym ,(len 0)))) (note `(mpbird (noteqd (Lsyl lzFitC ,(len 1))) ,(q 1 'anr 'anr))
					(map-ex '(e)
						`(Lsyl (!! lzStoreSome m e) (iand
							(iand ,(q 2 'anl 'anl 'anl) (mpbird (Lsyl bNatCong ,(at 2 1)) (sylc pAddNat ,(buf 2 buf-a) (Lsyl bytes_nat ,(buf 2 buf-seq)))))
							(iand
								(mpbird (Lsyl lzReadAtC ,(at 2 1)) (Lsyl (!! skmReadPart ,@qs)
									(iand (iand ,(buf 2 buf-a) (iand (iand (Lsyl bytes_nat ,(buf 2 buf-seq)) (Lsyl lzSizeNat ,(q 2 'anr 'anl 'anl))) (iand ,(buf 2 buf-n) anr))) ,(buf 2 buf-read))))
								,(q 2 'anr 'anl))))
						(let ((put `(Lsyl lz_bufPut (iand ,(q 3 'anl 'anl 'anr) (iand (Lsyl (!! lzStoredSeq y) ,(q 3 'anr 'anl)) ,(at 3 2))))))
							`(iand anr (iand
								(mpbird (Lsyl skmBufC (mEqTrd ,(pth 'anr 'anr 'anr) (Lsyl lzWriteAtC ,(at 3 1)))) ,(fst put))
								(mEqTrd ,(snd put) (Lsyl Taddeq1 ,(q 3 'anl 'anr 'anl)))))))))))
		(theorem F pub lz_bufStore ((M A N D L W K X class) (bound e set))
			(str #"((xSet M /\ skm_buf M A N D) /\ (x_len D = L /\ W = pAdd A L)) /\ ((mem_raw_size K /\ yb_bits (pMul u8 K) X) /\ ~ paLT N (pAdd L K)) -> E. e " stored)
			`(!! lzBufStore e m ,@qs y))
		))
