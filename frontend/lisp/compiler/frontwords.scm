# Octets written word by word, and the records that are read from them on the way from the front to the end
(define-library (frontend lisp compiler frontwords)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul bkM-suc)
		(only (model yair link tac) uses)
		(only (frontend lisp source fine) add-theorem)
		(backend object proof tac)
		(prefix (only (backend baseline proof spelt) F) backend/baseline/proof/spelt:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/frontwords"))
		(import-unit F backend/baseline/proof/spelt:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# -- Words. From word `J` behind the place `P` on, the octets `O` are `R`
		(def F pub lct_word ((X R class)) class "bytes_cat (mem_raw_le u8 X) u8 R")
		(def F local lct_at ((O P J R class) (dummy i b k set)) wff
			#"(pNat P /\ pNat J) /\ A. i A. b (finiteNat i /\ bytes_at R i b -> E. k (pAdd (pAdd P (pMul u8 J)) i = k /\ bytes_at O k b))")
		(define has #"E. k (pAdd (pAdd P (pMul u8 J)) i = k /\ bytes_at O k b)")
		(define at-word #"lct_at O P J (lct_word X R)")
		(theorem F lctAll ((O P J R class) (bound i b k set)) (str #"lct_at O P J R /\ (finiteNat i /\ bytes_at R i b) -> " has)
			(named '(Lmpd anr (Lsyl (Lsyl (!! eal b) (!! eal i)) (Lsyl anr anl)))))
		(theorem F lctLeSeq ((X class) (bound y set)) "pNat X -> bytes_seq (mem_raw_le u8 X) u8"
			`(!! opsUseNat y Lid (Lsyl xLeSeq (iand (iand (La1i ,(bkM-nat 8)) (Lsyl anl anr)) (Lsyl anr anr)))))
		(theorem F lctHere ((O P J X R class) (bound i b k j set)) (str at-word #" /\ (finiteNat i /\ bytes_at (mem_raw_le u8 X) i b) -> " has)
			`(Lsyl (!! lctAll i b k) (iand anl (iand (Lsyl anl anr) (Lsyl (bi2i (!! bytes_catAt j)) (orld (Lsyl anr anr)))))))
		(define window "(bytes_slice O (pAdd P (pMul u8 J)) u8)")
		(define below-fin '(Lsyl powFin (word_belowNat Lid)))
		(theorem F lctInto ((O P J X R class) (bound i b k j y set)) (str "(" at-word #" /\ pNat X) /\ bytes_at (mem_raw_le u8 X) i b -> bytes_at " window " i b")
			(let ((below '(Lsyl anl (sylc bytes_bound (Lsyl (!! lctLeSeq y) (Lsyl anr anl)) anr))))
				`(Lsyl (bi2i (!! bytes_sliceAt k)) (iand ,below (Lsyl (!! lctHere i b k j) (iand (Lsyl anl anl) (iand (Lsyl powFin (word_belowNat ,below)) anr)))))))
		(theorem F lctOnto ((O N P J X R class) (bound i b c k j l y set) (hO "bytes_seq O N"))
			(str "(" at-word #" /\ pNat X) /\ bytes_at " window " i b -> bytes_at (mem_raw_le u8 X) i b")
			(let ((cut (λ (p) `(Lsyl (bi1i (!! bytes_sliceAt j)) ,p))))
				(uses '(c) `(sylc (!! bytes_total i c) (Lsyl (!! lctLeSeq y) (Lsyl anr anl)) (Lsyl anl ,(cut 'anr)))
					(uses '(j) `(Lsyl anr ,(cut (on 'anl 'anr)))
						(uses '(k) `(Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt k)) (Lsyl (!! lctInto i c k l y) (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr)))))
							`(mpbird (Lsyl edgeR (sylc (ax_mp hO bytes_unique) (Lsyl anr ,(at 2 1))
									(mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) (mEqTrd (opsSym (Lsyl anl ,(at 2 1))) (Lsyl anl ,(at 2 2))))) (Lsyl anr ,(at 2 2)))))
								,(on 'anl 'anl 'anr)))))))
		(theorem F lctSlice ((O N P J X R class) (hO "bytes_seq O N")) (str at-word " /\\ pNat X -> " window " = mem_raw_le u8 X")
			(named '(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j)))
				(bitrd (ibid (exp (!! lctOnto i b c k j l y hO)) (exp (!! lctInto i b k j y))) (La1i (!! xLeRaw x))))))
		(theorem F lctRead ((O N P J X R class) (hO "bytes_seq O N")) (str at-word " /\\ yb_bits u40 X -> blv_word O P J X")
			(let* ((nat '(iand anl (Lsyl anl (Lsyl anr anr)))) (is `(Lsyl (lctSlice hO) ,nat)))
				(named `(iand (iand (orrd ,same) (mpbird (Lsyl blsSeqC ,is) (Lsyl (!! lctLeSeq y) (Lsyl anr ,nat)))) (iand (mpbird (Lsyl blsBitsC (iand (La1i ,(bkM-mul 8 8)) ,same)) anr) ,is)))))
		(theorem F lctNextIs ((P J K I M Y class))
			#"((pNat P /\ pNat J) /\ pNat I) /\ ((ms J = K /\ M = pAdd u8 I) /\ pAdd (pAdd P (pMul u8 J)) M = Y) -> pAdd (pAdd P (pMul u8 K)) I = Y" (proof (by lia :cert ((2 1) (0 -8) (1 -1)))))
		(theorem F lctNatSuc ((J class)) "pNat J -> pNat (ms J)" (proof (by lia)))
		(theorem F lctNats ((O P J R class)) #"lct_at O P J R -> pNat P /\ pNat J" (named 'anl))
		(theorem F lctNatC ((A B class)) "A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F lctNext ((O P J K X R class) (bound i b m j k set) (hk "ms J = K")) (str at-word " -> lct_at O P K R")
			(let ((nats `(Lsyl lctNats ,(on 'anl 'anl 'anl))))
				`(iand (iand (Lsyl anl lctNats) (mpbid (La1i (ax_mp hk lctNatC)) (Lsyl lctNatSuc (Lsyl anr lctNats))))
					(!! iald i (!! iald b (exp (!! opsUseNat m (sylc pAddNat (La1i ,(bkM-nat 8)) (Lsyl indNatCv (Lsyl anl anr)))
						(Lmpd (Lsyl (!! lctAll m b k) (iand ,(on 'anl 'anl) (iand ,(on 'anr 'anl) (Lsyl (bi2i (!! bytes_catAt j)) (orrd
								(!! xPut j xSetS (iand (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) ,(on 'anl 'anl 'anr 'anr))
									(mEqTrd (Lsyl Taddeq2 anr) (opsSym ,(on 'anl 'anr 'anr))))))))))
							(!! eximd k (exp (iand
								(Lsyl lctNextIs (iand (iand ,nats(Lsyl indNatCv ,(on 'anl 'anl 'anr 'anl))) (iand (iand (La1i hk) ,(on 'anl 'anr 'anr)) ,(on 'anr 'anl))))
								,(on 'anr 'anr))))))))))))
		(theorem F lctMoveIs ((P J Q I Y class)) #"((pNat P /\ pNat J) /\ pNat I) /\ (pAdd P (pMul u8 J) = Q /\ pAdd (pAdd P (pMul u8 J)) I = Y) -> pAdd (pAdd Q (pMul u8 mz)) I = Y" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lctMove ((O P J Q R class) (bound i b k set) (hq "pAdd P (pMul u8 J) = Q")) "lct_at O P J R -> lct_at O Q mz R"
			`(iand (iand (mpbid (La1i (ax_mp hq lctNatC)) (sylc pAddNat (Lsyl anl lctNats) (sylc pMulNat (La1i ,(bkM-nat 8)) (Lsyl anr lctNats)))) (La1i pZeroNat))
				(!! iald i (!! iald b (exp (Lmpd (!! lctAll i b k) (!! eximd k (exp (iand
					(Lsyl lctMoveIs (iand (iand (Lsyl lctNats ,(on 'anl 'anl)) (Lsyl indNatCv ,(on 'anl 'anr 'anl))) (iand (La1i hq) ,(on 'anr 'anl)))) ,(on 'anr 'anr))))))))))
		(theorem F lctStartIs ((I Y class)) #"pNat I /\ Y = I -> pAdd (pAdd mz (pMul u8 mz)) I = Y" (proof (by lia :cert ((0 -1)))))
		(theorem F lctStart ((O class) (bound i b k set)) "lct_at O mz mz O"
			`(iani (iani pZeroNat pZeroNat) (ax_mp tru (!! iald i (!! iald b (La1i (!! xPut k xSetS
				(iand (Lsyl lctStartIs (iand (Lsyl indNatCv (Lsyl anl anl)) anr)) (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anl))))))))))
		(theorem F lctSeqC ((B N M class)) "N = M -> (bytes_seq B N <-> bytes_seq B M)" (proof (by congr)))
		(theorem F lctNatSet ((A class)) "pNat A -> xSet A" '(!! eximi a anr))
		(theorem F lctNatOf ((X class) (h "yb_bits u40 X")) "pNat X" '(ax_mp (ax_mp h anr) anl))
		(theorem F lctSetOf ((X class) (h "yb_bits u40 X")) "xSet X" '(xSetN (lctNatOf h)))
		(theorem F lctSeq ((X R N M class) (hx "yb_bits u40 X") (hm "pAdd u8 N = M") (h "bytes_seq R N")) "bytes_seq (lct_word X R) M"
			(named '(mpbi (ax_mp hm lctSeqC) (ax_mp h (ax_mp (ax_mp (lctNatOf hx) (!! lctLeSeq y)) bytes_catSeq)))))

		# -- Records
		(define rec-names '("I" "N" "E" "A" "B" "C" "D" "V"))
		(define (nest names r) (foldr (λ (x r) (str "(lct_word " x " " r ")")) r names))
		(def F pub lct_record ((I N E A B C D V R class)) class (nest rec-names "R"))
		(define (is k n) `(opsSym ,(at n k)))
		(define V 'xSetS)
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(theorem F lctRecordOf
			((G wff) (O P T Q S E I N A B C D V class) (hP "G -> xSet P") (hT "G -> xSet T") (hI "xSet I") (hN "xSet N") (hA "xSet A") (hB "xSet B") (hC "xSet C")
				(hD "xSet D") (hV "xSet V") (hq "pAdd (pAdd P u40) (pMul u8 E) = Q") (hs "pAdd T (ms E) = S")
				(w0 "G -> blv_word O P mz I") (w1 "G -> blv_word O P u1 N") (w2 "G -> blv_word O P u2 E") (w3 "G -> blv_word O P (Tb1 u1) A") (w4 "G -> blv_word O P u4 B")
				(w5 "G -> blv_word O P (Tb1 u2) C") (w6 "G -> blv_word O P (Tb0 (Tb1 u1)) D") (w7 "G -> blv_word O P (Tb1 (Tb1 u1)) V"))
			"G -> blv_record O (blv_at P T) (blv_put I N A B C D V) E (blv_at Q S)"
			(lets
				((w (λ (h k) `(mpbird (Lsyl blsWordC (iand ,(at 9 1) ,(if k (at 9 k) same))) (Lsyl ,h ,(up 9)))))
					(put (λ (names body) (foldr (λ (x p) `(!! xPut ,(car x) ,(cdr x) ,p)) body names))))
				(named
					`(!! sxrPut p hP (!! sxrPut t (Lsyl hT anl)
						(iand
							(iand ,(pair (is 1 2) (is 2 2))
								(mEqTrd (sylc xPairEq (La1i (ax_mp hq Teqcom)) (La1i (ax_mp hs Teqcom))) (Lsyl blsAfterC (iand ,(is 1 2) ,(is 2 2)))))
							,(put '((i . hI) (n . hN) (a . hA) (b . hB) (c . hC) (d . hD) (v . hV))
								`(iand ,(pair (is 3 9) (pair (is 4 9) (pair (is 5 9) (pair (is 6 9) (pair (is 7 9) (pair (is 8 9) (is 9 9)))))))
									(iand (iand (iand ,(w 'w0 3) ,(w 'w1 4)) (iand ,(w 'w2 #f) ,(w 'w3 5)))
										(iand (iand ,(w 'w4 6) ,(w 'w5 7)) (iand ,(w 'w6 8) ,(w 'w7 9))))))))))))
		(define (bits-hyps) (map (λ (x) (list (string->symbol (str "b" x)) (str "yb_bits u40 " x))) rec-names))
		(define (bits-of x) (string->symbol (str "b" x)))
		# the place of the word J, from the premise AT of the first one
		(define (word-at j at) (if (= j 0) at `(Lsyl (!! lctNext i b m j k ,(bkM-suc (- j 1))) ,(word-at (- j 1) at))))
		(define F
			(add-theorem F 'lctRecord
				`((O Q S P T R NO ,@(map string->symbol rec-names) class) (bound i b m j k set) (hO "bytes_seq O NO") ,@(bits-hyps)
					(hq "pAdd (pAdd P u40) (pMul u8 E) = Q") (hs "pAdd T (ms E) = S"))
				(str "lct_at O P mz (lct_record " (foldr (λ (x r) (str x " " r)) "R" rec-names)
					") /\\ pNat T -> blv_record O (blv_at P T) (blv_put I N A B C D V) E (blv_at Q S) /\\ lct_at O P u8 R")
				`(iand
					(lctRecordOf (Lsyl lctNatSet (Lsyl anl (Lsyl lctNats anl))) (Lsyl lctNatSet anr)
						,@(map (λ (x) `(lctSetOf ,(bits-of x))) '("I" "N" "A" "B" "C" "D" "V")) hq hs
						,@(map (λ (j) `(Lsyl (lctRead hO) (iand ,(word-at j 'anl) (La1i ,(bits-of (list-ref rec-names j)))))) (iota 0 1 8)))
					,(word-at 8 'anl))))
	))
