# Octets that are written one by one, or 8 zeros at a time: the first I octets of a sequence are at a place, up to all of them
(define-library (frontend lisp reader proof fills)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (frontend sx text terms) open sym cases*)
		(only (frontend lisp reader proof lifts) lifted)
		(prefix (only (frontend lisp reader proof kept) F) frontend/lisp/reader/proof/kept:)
		(prefix (only (backend object proof leword) F) backend/object/proof/leword:)
		(prefix (only (backend baseline proof octetput) F) backend/baseline/proof/octetput:)
		(prefix (only (backend baseline proof forks) F) backend/baseline/proof/forks:)
		(prefix (only (frontend sx baseline proof nums) F) frontend/sx/baseline/proof/nums:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/fills"))
		(import-unit F frontend/lisp/reader/proof/kept:F)
		(import-unit F backend/object/proof/leword:F)
		(import-unit F backend/baseline/proof/octetput:F)
		(import-unit F backend/baseline/proof/forks:F)
		(import-unit F frontend/sx/baseline/proof/nums:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(def F pub lrc_fill ((M Q S I class) (dummy j b q set)) wff #"A. j A. b A. q ((bytes_at S j b /\ (paLT j I /\ q = pAdd Q j)) -> bytes_at M q b)")
		(theorem F lrcFillAt ((M Q S I class) (bound j b q set)) #"lrc_fill M Q S I /\ (bytes_at S j b /\ (paLT j I /\ q = pAdd Q j)) -> bytes_at M q b"
			(named '(Lmpd anr (Lsyl (!! eal q) (Lsyl (!! eal b) (Lsyl (!! eal j) anl))))))
		(define (each p) `(!! iald j (!! iald b (!! iald q (exp ,p)))))

		# -- The octets of a load
		(theorem F lrcOfLoad ((M A K X class) (k b set) (bound q set)) #"mem_raw_loadRel M A K X /\ (q = pAdd A k /\ bytes_at (mem_raw_le K X) k b) -> bytes_at M q b"
			`(Lsyl anr (mpbid (Lsyl bytes_sliceIndex ,(sym (on 'anr 'anl))) (mpbird (Lsyl bkM_atCongM ,(on 'anl 'anr 'anr)) ,(on 'anr 'anr)))))
		(theorem F lrcZeroIndex ((k set)) "k = mz -> word_below u1 k" 'sknBelow0)
		(theorem F lrcOneAt ((x b k set)) #"(word_below word_mod8 x /\ b = x) /\ k = mz -> bytes_at (mem_raw_le u1 x) k b"
			`(mpbird (Lsyl bkM_atCongM (Lsyl sknLe1 (Lsyl anl anl))) (Lsyl (bi2i bytes_oneAt) (iand anr ,(on 'anl 'anr)))))
		(theorem F lrcZeroAt ((b k set)) #"word_below u8 k /\ b = mz -> bytes_at (mem_raw_le u8 mz) k b"
			(named '(mpbird (Lsyl bkM_atCongM (La1i (!! sklLeZero t1 i1 b1 c1 k1 q1 r1 x1 y1))) (bi2i seq_repAt))))
		(theorem F lrcAtPlus0 ((A class)) "pNat A -> A = pAdd A mz" (proof (by lia)))
		(theorem F lrcOctetAt ((M A class) (x b set) (bound q k set)) #"(mem_raw_loadRel M A u1 x /\ pNat A) /\ (b = x /\ q = A) -> bytes_at M q b"
			`(!! opsUseZero k (Lsyl (!! lrcOfLoad q) (iand ,(on 'anl 'anl 'anl) (iand (mEqTrd ,(on 'anl 'anr 'anr) (mEqTrd (Lsyl lrcAtPlus0 ,(on 'anl 'anl 'anr)) ,(congr 'congr_pAdd same (sym '(Lsyl mZeroBridge anr)))))
				(Lsyl lrcOneAt (iand (iand (Lsyl (iand (Lsyl lit_fin anl) anr) (Lsyl blm_octetBelow ,(on 'anl 'anl 'anl))) ,(on 'anl 'anr 'anl)) (Lsyl mZeroBridge anr))))))))

		# -- 1 octet more
		(theorem F lrcNoneBelow ((J class)) "pNat J -> ~ paLT J mz" (proof (by lia)))
		(theorem F lrcFillNone ((M Q S F class) (bound j b q set)) "bytes_seq S F -> lrc_fill M Q S mz"
			(each '(sylc absurd (Lsyl lrcNoneBelow (word_belowNat (Lsyl anl (sylc bytes_bound anl (Lsyl anl anr))))) (Lsyl anl (Lsyl anr anr)))))
		(theorem F lrcNotBelow ((J I class)) #"((pNat J /\ pNat I) /\ paLT J (pAdd u1 I)) -> ~ paLT I J" (proof (by lia :cert ((0 1)))))
		(theorem F lrcLastIndex ((J I class)) #"((pNat J /\ pNat I) /\ paLT J (pAdd u1 I)) /\ ~ paLT J I -> J = I"
			`(Lmpd (sylc word_compare ,(on 'anl 'anl 'anl) ,(on 'anl 'anl 'anr)) (eord
				(exp (Lmpd (bytes_leCases (Lsyl ,(on 'anl 'anl 'anr) anl) anr) (eord (exp (opsSym anr)) (exp (sylc absurd (Lsyl lrcNotBelow (Lsyl anl (Lsyl anl anl))) anr)))))
				(exp (sylc absurd (Lsyl anr anl) anr)))))
		(theorem F lrcFillOctet ((M Q S F class) (bound i c j b q k set))
			#"((pNat Q /\ pNat i) /\ (bytes_seq S F /\ bytes_at S i c)) /\ (mem_raw_loadRel M (pAdd Q i) u1 c /\ lrc_fill M Q S i) -> lrc_fill M Q S (pAdd u1 i)"
			(let* ((given (λ (d . steps) `(Lsyl ,(apply on steps) ,(up d)))) (nat-j (λ (d) `(word_belowNat (Lsyl anl (sylc bytes_bound ,(given (+ d 1) 'anl 'anr 'anl) (Lsyl (Lsyl anl anr) ,(up d))))))))
				(define j-is `(Lsyl lrcLastIndex (iand (iand (iand ,(nat-j 1) ,(given 2 'anl 'anl 'anr)) (Lsyl (Lsyl anl (Lsyl anr anr)) anl)) anr)))
				(each `(Lmpd (La1i em) (eord
					(exp (Lsyl (!! lrcFillAt j b q) (iand ,(given 2 'anr 'anr) (iand (Lsyl (Lsyl anl anr) anl) (iand anr (Lsyl (Lsyl anr (Lsyl anr anr)) anl))))))
					(exp (Lsyl (!! lrcOctetAt q k) (iand (iand ,(given 2 'anr 'anl) (sylc pAddNat ,(given 2 'anl 'anl 'anl) ,(given 2 'anl 'anl 'anr)))
						(iand
							(Lsyl (bi2i mSetEq) (Lmpd ,(given 2 'anl 'anr 'anr) (sylc bytes_unique ,(given 2 'anl 'anr 'anl) (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,j-is)) (Lsyl (Lsyl anl anr) anl)))))
							(mEqTrd (Lsyl (Lsyl anr (Lsyl anr anr)) anl) ,(congr 'congr_pAdd same j-is)))))))))))

		# -- 8 zeros more
		(theorem F lrcZerosLia ((J I K class)) #"((pNat J /\ pNat I) /\ paLT J (pMul u8 (pAdd u1 I))) /\ (pNat K /\ pAdd (pMul u8 I) K = J) -> paLT K u8" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrcEightNat ((I class)) "pNat I -> pNat (pMul u8 I)" (proof (by lia)))
		(theorem F lrcPlaceNext ((Q B K class)) #"(pNat Q /\ pNat B) /\ pNat K -> pAdd Q (pAdd B K) = pAdd (pAdd Q B) K" (proof (by lia)))
		(theorem F lrcFillZeros ((M Q L I class) (bound j b q k set))
			#"(pNat Q /\ pNat I) /\ (mem_raw_loadRel M (pAdd Q (pMul u8 I)) u8 mz /\ lrc_fill M Q (seq_rep mz L) (pMul u8 I)) -> lrc_fill M Q (seq_rep mz L) (pMul u8 (pAdd u1 I))"
			(let* ((given (λ (d . steps) `(Lsyl ,(apply on steps) ,(up d)))) (rep (λ (d) `(Lsyl (bi1i seq_repAt) (Lsyl (Lsyl anl anr) ,(up d))))) (nat-j (λ (d) `(word_belowNat (Lsyl anl ,(rep d)))))
						(eight (λ (d) `(Lsyl lrcEightNat ,(given d 'anl 'anr)))) (nat-k '(Lsyl indNatCv (Lsyl anl anr))))
				(each `(Lmpd (La1i em) (eord
					(exp (Lsyl (!! lrcFillAt j b q) (iand ,(given 2 'anr 'anr) (iand (Lsyl (Lsyl anl anr) anl) (iand anr (Lsyl (Lsyl anr (Lsyl anr anr)) anl))))))
					(exp (Lmpd (sylc (!! cgc_left k) (iand ,(eight 2) ,(nat-j 1)) anr) (!! opsElim k (exp
						(Lsyl (!! lrcOfLoad q) (iand ,(given 3 'anr 'anl) (iand
							(mEqTrd (Lsyl (Lsyl anr (Lsyl anr anr)) ,(up 2)) (mEqTrd ,(congr 'congr_pAdd same (sym '(Lsyl anr anr)))
								(Lsyl lrcPlaceNext (iand (iand ,(given 3 'anl 'anl) ,(eight 3)) ,nat-k))))
							(Lsyl lrcZeroAt (iand
								(iand (Lsyl anl anr) (Lsyl lrcZerosLia (iand (iand (iand ,(nat-j 2) ,(given 3 'anl 'anr)) (Lsyl (Lsyl anl (Lsyl anr anr)) ,(up 2))) (iand ,nat-k (Lsyl anr anr)))))
								(Lsyl anr ,(rep 2))))))))))))))))

		# -- What stays, and all of them
		(theorem F lrcWithin ((Q I J class)) #"(pNat Q /\ pNat I) /\ (pNat J /\ paLT J I) -> pNat (pAdd Q J) /\ (~ paLT (pAdd Q J) Q /\ paLT (pAdd Q J) (pAdd Q I))" (proof (by lia :cert (#false (#false ((0 1)))))))
		(theorem F lrcFreeSame ((A B S class)) "A = B -> (blm_free A S <-> blm_free B S)" (proof (by congr)))
		(theorem F lrcFillStays1 ((W M N S F I class) (a set) (bound j b q set))
			#"((blm_same W M N /\ blm_far W (blm_span a (pAdd a I))) /\ (bytes_seq S F /\ (pNat a /\ pNat I))) /\ lrc_fill M a S I -> lrc_fill N a S I"
			(let* ((given (λ (d . steps) `(Lsyl ,(apply on steps) ,(up d)))) (nat-j '(word_belowNat (Lsyl anl (sylc bytes_bound (Lsyl anl (Lsyl anr (Lsyl anl anl))) (Lsyl anl anr)))))
						(in `(Lsyl lrcWithin (iand ,(given 1 'anl 'anr 'anr) (iand ,nat-j (Lsyl anl (Lsyl anr anr)))))) (is '(Lsyl anr (Lsyl anr anr))))
				(each `(Lmpd (Lsyl (!! lrcFillAt j b q) (iand ,(given 1 'anr) anr)) (Lsyl (!! blm_sameOctet q b) (iand ,(given 1 'anl 'anl 'anl)
					(iand (mpbird (Lsyl bNatCong ,is) ,(fst in)) (mpbird (Lsyl lrcFreeSame ,is) (Lsyl (lrcFarFree xSetS blm_addSet) (iand ,(given 1 'anl 'anl 'anr) ,in))))))))))
		(define F (lifted F 'lrc_fillStays '(W M N S F I) '((bound j b q set)) `((a Q ,(on 'anl 'anr 'anr 'anl)))
			(λ (a) (str "((blm_same W M N /\\ blm_far W (blm_span " a " (pAdd " a " I))) /\\ (bytes_seq S F /\\ (pNat " a #" /\ pNat I))) /\ lrc_fill M " a " S I -> lrc_fill N " a " S I"))
			'(!! lrcFillStays1 j b q)))
		(theorem F lrcFillAll1((M Q S F class) (bound i b c j q set)) #"(bytes_seq S F /\ bytes_seq (bytes_slice M Q F) F) /\ lrc_fill M Q S F -> S = bytes_slice M Q F"
			(let ((bound '(sylc bytes_bound (Lsyl anl (Lsyl anl anl)) anr)))
				`(Lsyl (!! obl_sameSeq i b c) (iand (!! iald i (!! iald b (exp
						(!! opsUse q (La1i blm_addSet) (mpbird (Lsyl bytes_sliceIndex ,(sym 'anr))
							(iand (Lsyl anl (Lsyl ,bound anl)) (Lsyl (!! lrcFillAt i b q) (iand (Lsyl anr (Lsyl anl anl)) (iand (Lsyl anr anl) (iand (Lsyl anr (Lsyl anl (Lsyl ,bound anl))) anr))))))))))
					anl))))
		(theorem F pub lrc_fillAll ((M Q S F class)) #"(bytes_seq S F /\ mem_raw_readable M Q F) /\ lrc_fill M Q S F -> bytes_slice M Q F = S" (named '(opsSym (!! lrcFillAll1 i b c j q))))
		# the last R of K zeros
		(theorem F lrcLastLia ((J G R class)) #"(pNat J /\ pNat G) /\ paLT J R -> pNat (pAdd G J) /\ paLT (pAdd G J) (pAdd G R)" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcPlaceBack ((Q G J class)) #"(pNat Q /\ pNat G) /\ pNat J -> pAdd (pAdd Q G) J = pAdd Q (pAdd G J)" (proof (by lia)))
		(theorem F lrcLastZeros1 ((M Q G R K class) (bound j b q k set))
			#"((pNat Q /\ pNat G) /\ pAdd G R = K) /\ lrc_fill M Q (seq_rep mz K) K -> lrc_fill M (pAdd Q G) (seq_rep mz R) R"
			(let* ((given (λ (d . steps) `(Lsyl ,(apply on steps) ,(up d)))) (nat-j (λ (d) `(word_belowNat (Lsyl anl (Lsyl (bi1i seq_repAt) (Lsyl (Lsyl anl anr) ,(up d)))))))
						(in (λ (d) `(Lsyl lrcLastLia (iand (iand ,(nat-j d) ,(given (+ d 1) 'anl 'anl 'anr)) (Lsyl (Lsyl anl (Lsyl anr anr)) ,(up d))))))
						(below `(mpbid ,(congr 'congr_paLT same (given 2 'anl 'anr)) ,(snd (in 1)))) (lt `(mpbird ,(congr 'congr_paLT '(Lsyl anr anr) same) ,below)))
				(each `(!! opsUseNat k ,(fst (in 0)) (Lsyl (!! lrcFillAt k b q) (iand ,(given 2 'anr) (iand
					(Lsyl (bi2i seq_repAt) (iand (iand (Lsyl anl anr) ,lt) (Lsyl anr (Lsyl (bi1i seq_repAt) (Lsyl (Lsyl anl anr) anl)))))
					(iand ,lt (mEqTrd (Lsyl (Lsyl anr (Lsyl anr anr)) anl) (mEqTrd (Lsyl lrcPlaceBack (iand ,(given 2 'anl 'anl) ,(nat-j 1))) ,(congr 'congr_pAdd same (sym '(Lsyl anr anr)))))))))))))
		(theorem F pub lrc_lastZeros ((M Q G R K class)) #"((pNat Q /\ pNat G) /\ pAdd G R = K) /\ lrc_fill M Q (seq_rep mz K) K -> lrc_fill M (pAdd Q G) (seq_rep mz R) R" (named '(!! lrcLastZeros1 j b q k)))
))
