# The messages of the runtime, as octets of words
(define-library (frontend lisp lower proof said)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul bkM-add bkM-suc)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) number-text)
		(prefix (only (frontend lisp lower proof stored) F) frontend/lisp/lower/proof/stored:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/said"))
		(import-unit F frontend/lisp/lower/proof/stored:F)
		(define V 'xSetS)
		(def F lz_head () class #"seq_cons sxt_e (seq_cons lt_r (seq_cons lt_r (seq_cons sxt_o (seq_cons lt_r (seq_cons lr_colon (bytes_one sxt_space))))))")
		(def F lz_headWord () class (number-text #x203a726f727265))
		(def F lz_endsLine ((X L class) (dummy s w n set)) wff
			#"E. s E. w E. n ((bytes_seq s L /\ bytes_seq w n) /\ mem_raw_le u8 X = io_cat s (io_cat (bytes_one sxt_lf) w))")

		(theorem F lzLeK ((K J X class)) #"K = J -> mem_raw_le K X = mem_raw_le J X" (proof (by congr)))
		(theorem F lzConsT ((X S T class)) #"S = T -> seq_cons X S = seq_cons X T" (proof (by congr)))
		(theorem F lzCatT ((A S T class)) #"S = T -> io_cat A S = io_cat A T" (proof (by congr)))
		(theorem F lzSeqLenC ((A N K class)) #"N = K -> (bytes_seq A N <-> bytes_seq A K)" (proof (by congr)))
		(theorem F lzConsSeqN ((R T N class)) #"(pNat R /\ paLT R u100) /\ bytes_seq T N -> bytes_seq (seq_cons R T) (ms N)"
			'(Lsyl (bi2i seq_bytes) (Lsyl lzConsN (iand anl (Lsyl (bi1i seq_bytes) anr)))))
		# 1 octet more before those of a word
		(theorem F lzWordCons ((K J X Q R T W N I M class))
			#"(((pNat K /\ pNat Q) /\ (J = ms K /\ M = ms N)) /\ ((pNat R /\ paLT R u100) /\ X = pAdd (pMul u100 Q) R)) /\ ((mem_raw_le K Q = io_cat T W /\ bytes_seq T N) /\ bytes_seq W I) -> (mem_raw_le J X = io_cat (seq_cons R T) W /\ bytes_seq (seq_cons R T) M) /\ bytes_seq W I"
			`(iand (iand
					(mEqTrd (Lsyl lzLeK ,(pth 'anl 'anl 'anr 'anl)) (mEqTrd (Lsyl lz_leWord (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr)))
						(mEqTrd (Lsyl lzConsT ,(pth 'anr 'anl 'anl)) (opsSym (Lsyl lz_consCat (iand ,(pth 'anl 'anr 'anl) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr))))))))
					(mpbird (Lsyl lzSeqLenC ,(pth 'anl 'anl 'anr 'anr)) (Lsyl lzConsSeqN (iand ,(pth 'anl 'anr 'anl) ,(pth 'anr 'anl 'anr)))))
				,(pth 'anr 'anr)))
		(define (word-cons k x n h)
			(let ((q (quotient x 256)) (r (modulo x 256)))
				`(ax_mp (iani
						(iani (iani (iani ,(bkM-nat (- k 1)) ,(bkM-nat q)) (iani (Teqcom ,(bkM-suc (- k 1))) (Teqcom ,(bkM-suc (- n 1)))))
							(iani (iani ,(bkM-nat r) ,(bkM-lt r 256)) (Teqcom (Teqtr (ax_mp ,(bkM-mul 256 q) Taddeq1) ,(bkM-add (* 256 q) r)))))
						,h)
					lzWordCons)))
		# N octets of the word X of K octets before what H says of the word that is left, M octets with those of H
		(define (word-head x n k m h)
			(if (= n 0) h (word-cons k x m (word-head (quotient x 256) (- n 1) (- k 1) (- m 1) h))))
		(theorem F lzLeSeqZ ((K class) (bound y set)) #"pNat K -> bytes_seq (mem_raw_le K mz) K"
			`(!! opsUse y (La1i ,(num 0)) (Lsyl xLeSeq (iand (iand anl (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i pZeroNat)))) anr))))
		(define le-seq '(!! lzLeSeqZ y))
		# the word of the octet R alone is that and K octets 0
		(theorem F lzLastWord ((K J R class) (bound y set))
			#"(pNat K /\ J = ms K) /\ ((pNat R /\ paLT R u100) /\ R = pAdd (pMul u100 mz) R) -> mem_raw_le J R = io_cat (bytes_one R) (mem_raw_le K mz)"
			`(mEqTrd (Lsyl lzLeK ,(pth 'anl 'anr)) (mEqTrd (Lsyl lz_leWord (iand (iand ,(pth 'anl 'anl) (La1i pZeroNat)) anr))
				(opsSym (Lsyl lzCatLenC (Lsyl x_seqLength (sylc bytes_oneSeqC ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr))))))))
		(define (last-word k r)
			`(ax_mp (iani (iani ,(bkM-nat k) (Teqcom ,(bkM-suc k))) (iani (iani ,(bkM-nat r) ,(bkM-lt r 256)) (Teqcom (Teqtr (ax_mp ,(bkM-mul 256 0) Taddeq1) ,(bkM-add 0 r)))))
				(!! lzLastWord y)))
		(theorem F lzOneSeq ((R class)) #"pNat R /\ paLT R u100 -> bytes_seq (bytes_one R) u1" '(mpbird (La1i (ax_mp Tb10 lzSeqLenC)) (sylc bytes_oneSeqC anl anr)))
		(define (one-of n) `(ax_mp (iani ,(bkM-nat n) ,(bkM-lt n 256)) lzOneSeq))
		(theorem F lzHeadIs ((bound y set)) #"(mem_raw_le u8 lz_headWord = io_cat lz_head (mem_raw_le u1 mz) /\ bytes_seq lz_head (Tb1 (Tb1 u1))) /\ bytes_seq (mem_raw_le u1 mz) u1"
			(word-head #x203a726f727265 6 8 7 `(iani (iani ,(last-word 1 32) ,(one-of 32)) (ax_mp ,(bkM-nat 1) ,le-seq))))
		(theorem F pub lz_headIs () #"mem_raw_le u8 lz_headWord = io_cat lz_head (mem_raw_le u1 mz) /\ bytes_seq lz_head (Tb1 (Tb1 u1))" '(ax_mp (!! lzHeadIs y) anl))

		# -- The ends of the lines

		(theorem F lzEndsC ((X S W class) (s w set)) #"s = S /\ w = W -> (mem_raw_le u8 X = io_cat s (io_cat (bytes_one sxt_lf) w) <-> mem_raw_le u8 X = io_cat S (io_cat (bytes_one sxt_lf) W))" (proof (by congr)))
		(theorem F lzEndsI ((X L S W I class) (bound s w n set))
			#"(mem_raw_le u8 X = io_cat S (io_cat (bytes_one sxt_lf) W) /\ bytes_seq S L) /\ bytes_seq W I -> lz_endsLine X L"
			`(!! opsUse s (Lsyl lzSet (Lsyl x_seqView ,(pth 'anl 'anr))) (!! opsUse w (Lsyl lzSet (Lsyl x_seqView ,(pth 'anl 'anr)))
				(!! opsUse n (Lsyl abpD_natSet (Lsyl bytes_nat ,(pth 'anl 'anl 'anr)))
					,(ex '(s w n) `(iand
						(iand (mpbird (Lsyl xSeqC ,(at 3 1)) ,(pth (up 3) 'anl 'anr)) (mpbird (Lsyl lzSeqC (iand ,(at 3 2) ,(at 3 3))) ,(pth (up 3) 'anr)))
						(mpbird (Lsyl lzEndsC (iand ,(at 3 1) ,(at 3 2))) ,(pth (up 3) 'anl 'anl))))))))
		(theorem F lzLastLine ((K J class) (bound y set))
			#"(pNat K /\ J = ms K) /\ (mem_raw_le J sxt_lf = io_cat (bytes_one sxt_lf) (mem_raw_le K mz) /\ bytes_seq (bytes_one sxt_lf) u1) -> ((mem_raw_le J sxt_lf = io_cat mz (io_cat (bytes_one sxt_lf) (mem_raw_le K mz)) /\ bytes_seq mz mz) /\ bytes_seq (io_cat (bytes_one sxt_lf) (mem_raw_le K mz)) (pAdd u1 K)) /\ bytes_seq (mem_raw_le K mz) K"
			(let ((both `(mpbid (Lsyl xSeqC (Lsyl lzCatLenC (opsSym (Lsyl x_seqLength ,(pth 'anr 'anr))))) (sylc bytes_catSeq ,(pth 'anr 'anr) (Lsyl ,le-seq ,(pth 'anl 'anl))))))
				`(iand (iand (iand (mEqTrd ,(pth 'anr 'anl) (opsSym (Lsyl ioCatNilL ,both))) (La1i bytes_emptySeq)) ,both) (Lsyl ,le-seq ,(pth 'anl 'anl)))))
		(define (ends x l)
			(let* ((k (- 7 l)) (base `(ax_mp (iani (iani ,(bkM-nat k) (Teqcom ,(bkM-suc k))) (iani ,(last-word k 10) ,(one-of 10))) (!! lzLastLine y))))
				`(ax_mp (iani (ax_mp ,(word-head x l 8 l `(ax_mp ,base anl)) anl) (ax_mp (ax_mp ,(bkM-nat k) ,le-seq) Lid)) (!! lzEndsI s w n))))
		(define (ends-text x l) (str "lz_endsLine " (number-text x) " " (number-text l)))
		(theorem F lzEndsDure ((bound y s w n set)) (ends-text #x0a65727564 4) (ends #x0a65727564 4))
		(theorem F lzEndsUnt ((bound y s w n set)) (ends-text #x0a746e75 3) (ends #x0a746e75 3))
		(theorem F lzEndsLue ((bound y s w n set)) (ends-text #x0a65756c 3) (ends #x0a65756c 3))
		(theorem F pub lz_endsDure () (ends-text #x0a65727564 4) '(!! lzEndsDure y s w n))
		(theorem F pub lz_endsUnt () (ends-text #x0a746e75 3) '(!! lzEndsUnt y s w n))
		(theorem F pub lz_endsLue () (ends-text #x0a65756c 3) '(!! lzEndsLue y s w n))

		# -- The whole message
		(theorem F lzCatBytes ((A B N K class)) #"bytes_seq A N /\ bytes_seq B K -> bytes_seq (io_cat A B) (pAdd N K)"
			'(mpbird (Lsyl xSeqC (Lsyl lzCatLenC (Lsyl x_seqLength anl))) (sylc bytes_catSeq anl anr)))
		(define head-seq '(ax_mp lz_headIs anr))
		(define lf-seq (one-of 10))
		(theorem F pub lz_saidSeq ((C L class)) #"bytes_seq C L -> bytes_seq (lk_said C) (pAdd (pAdd (Tb1 (Tb1 u1)) L) u1)"
			`(Lsyl lzCatBytes (iand (Lsyl lzCatBytes (iand (La1i ,head-seq) Lid)) (La1i ,lf-seq))))
		(theorem F lzSaidCat ((A S W X L I class))
			#"bytes_seq A u8 /\ ((bytes_seq S L /\ bytes_seq W I) /\ X = io_cat S (io_cat (bytes_one sxt_lf) W)) -> io_cat (io_cat lz_head A) X = io_cat (lk_said (io_cat A S)) W"
			(let* ((ns (pth 'anr 'anl 'anl)) (nw (pth 'anr 'anl 'anr)) (h `(La1i ,head-seq)) (hv `(Lsyl x_seqView ,h)) (lf `(La1i ,lf-seq))
						(ha `(Lsyl lzCatBytes (iand ,h anl))) (has `(Lsyl lzCatBytes (iand ,ha ,ns))))
				`(mEqTrd (Lsyl lzCatT ,(pth 'anr 'anr))
					(mEqTrd (opsSym (Lsyl lz_catAssoc (iand (iand (Lsyl x_seqView ,ha) ,ns) (Lsyl lzCatBytes (iand ,lf ,nw)))))
						(mEqTrd (opsSym (Lsyl lz_catAssoc (iand (iand (Lsyl x_seqView ,has) ,lf) ,nw)))
							(Lsyl ioCatC (iand (Lsyl ioCatC (iand (Lsyl lz_catAssoc (iand (iand ,hv anl) ,ns)) ,refl)) ,refl)))))))
		(theorem F lzSaidC2 ((X C W class) (c w set)) #"c = C /\ w = W -> (X = io_cat (lk_said c) w <-> X = io_cat (lk_said C) W)" (proof (by congr)))
		(def F local lzSomeSaid ((A X L class) (dummy c w n set)) wff
			#"E. c E. w E. n ((bytes_seq c (pAdd u8 L) /\ bytes_seq w n) /\ io_cat (io_cat lz_head A) (mem_raw_le u8 X) = io_cat (lk_said c) w)")
		(theorem F lzSaidD ((A X L class) (bound c w n s u k set)) #"bytes_seq A u8 /\ lz_endsLine X L -> lzSomeSaid A X L"
			(uses '(s u k) 'anr
				(let ((all (λ (d) `(Lsyl lzCatBytes (iand (Lsyl anl ,(up (+ d 1))) ,(pth (up d) 'anr 'anl 'anl))))))
					`(!! opsUse c (Lsyl lzSet (Lsyl x_seqView ,(all 0)))
						,(wits `((w ,V) (n ,V)) (ex '(c w n) `(iand
							(iand (mpbird (Lsyl xSeqC ,(at 3 1)) ,(all 3)) (mpbird (Lsyl lzSeqC (iand ,(at 3 2) ,(at 3 3))) ,(pth (up 3) 'anr 'anl 'anr)))
							(mEqTrd (Lsyl lzSaidCat (iand (Lsyl anl ,(up 4)) ,(pth (up 3) 'anr)))
								(Lsyl ioCatC (iand (Lsyl lzSaidC (opsSym ,(at 3 1))) (opsSym ,(at 3 2))))))))))))
		(theorem F pub lz_said ((A X L class) (bound c w n set))
			#"bytes_seq A u8 /\ lz_endsLine X L -> E. c E. w E. n ((bytes_seq c (pAdd u8 L) /\ bytes_seq w n) /\ io_cat (io_cat lz_head A) (mem_raw_le u8 X) = io_cat (lk_said c) w)"
			'(!! lzSaidD c w n s u k))
		))
