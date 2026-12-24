# The counts of a new object in the memory
(define-library (backend collector proof counted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(only (backend collector proof cells) eight)
		(prefix (only (backend collector proof added) F) backend/collector/proof/added:)
		(prefix (only (backend object proof arena) F) backend/object/proof/arena:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/counted"))
		(import-unit F backend/collector/proof/added:F)
		(import-unit F backend/object/proof/arena:F)
		(define str string-append)
		(define mem #"(obl_split M N W /\ obl_split N F E) /\ (obl_under W /\ obl_under E)")
		(def F cge_mem ((M N W F E class)) wff mem)
		(define F (congr-lemmas F '((cge_mem 5 #t))))
		(def F cge_kept ((E V P J class) (dummy a k set)) wff
			#"A. a A. k ((pNat a /\ pNat k) /\ obl_clear P J a k -> bytes_slice V a k = bytes_slice E a k)")
		(define F (congr-lemmas F '((cge_kept 4 #t))))
		(theorem F cge_keptOf ((E V P J class) (bound a k set)) #"cge_kept E V P J -> (pNat a /\ pNat k) /\ obl_clear P J a k -> bytes_slice V a k = bytes_slice E a k"
			(named (inst '(a k))))
		(theorem F pub cge_keptAt ((E V P J A K class)) #"cge_kept E V P J -> (pNat A /\ pNat K) /\ obl_clear P J A K -> bytes_slice V A K = bytes_slice E A K"
			(let* ((a-is (snd 'anlr)) (k-is (snd 'anr)) (slice (λ (_) (congr 'congr_bytes_slice same a-is k-is))))
				`(exp (!! opsUseNat a ,(pth 'anr 'anl 'anl) (!! opsUseNat k ,(pth 'anl 'anr 'anl 'anr)
					(mEqTrd (opsSym ,(slice 0)) (mEqTrd ,(mps '(!! cge_keptOf a k) (pth (up 2) 'anl)
						`(iand (iand (Lsyl indNatCv ,(fst 'anlr)) (Lsyl indNatCv ,(fst 'anr))) (mpbird ,(congr 'congr_obl_clear same same a-is k-is) ,(pth (up 2) 'anr 'anr)))) ,(slice 0))))))))
		(theorem F cge_keptI ((E V P J class) (bound a k set)) #"A. a A. k ((pNat a /\ pNat k) /\ obl_clear P J a k -> bytes_slice V a k = bytes_slice E a k) -> cge_kept E V P J" 'Lid)
		(theorem F cge_keptSelf ((E P J class)) #"cge_kept E E P J" (named `(ax_mp tru (Lsyl (!! cge_keptI a k) ,(all '(a k) `(exp ,same))))))
		# a write of a window in those octets
		(theorem F cge_keptWrite ((E V U P J A X K class))
			#"((pNat P /\ pNat J) /\ obl_within A K P J) /\ U = seq_write V A X K -> cge_kept E V P J -> cge_kept E U P J"
			(let ((g '(Lsyl anl (Lsyl anl anll))))
				(named `(exp (Lsyl (!! cge_keptI a k) ,(all '(a k) `(exp (mEqTrd ,(congr 'congr_bytes_slice '(Lsyl anr anll) same same)
					(mEqTrd ,(mps 'abp_sliceKeep `(Lsyl anl (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anl anl))))) (pth 'anr 'anl 'anl)
						(mps 'obl_clearIn `(iand (Lsyl anl (Lsyl anl anll)) (Lsyl anl anr)) '(Lsyl anr (Lsyl anl anll)) '(Lsyl obl_withinAll (Lsyl anl anr)) '(Lsyl anr anr)))
						,(mps '(!! cge_keptOf a k) 'anlr 'anr))))))))))

		# -- 1 window goes to the ghost
		(theorem F cge_underAdd ((E W A K class)) #"obl_under E /\ obl_under W -> obl_under (seq_write E A (bytes_slice W A K) K)"
			(named `(!! iald i (!! opsElim b (exp (Lmpd (Lsyl (bi1i cga_addAt) anr) (eord
				(exp (sylc (!! obl_underOf i b) (Lsyl anr anll) (Lsyl (!! iex b) anrr))) (exp (sylc (!! obl_underOf i b) (Lsyl anl anll) (Lsyl (!! iex b) anrr))))))))))
		(theorem F cge_addSet ((N W A K class) (hN "xSet N")) #"pNat A /\ mem_raw_readable W A K -> xSet (seq_write N A (bytes_slice W A K) K)"
			(named (mps '(!! abp_writeSet j b hN) 'anl '(!! iald j (!! iald b (exp (Lsyl cga_natFin (word_belowNat (Lsyl anr (sylc bytes_bound (Lsyl anr anl) anr))))))))))
		(define add "(seq_write E Z (bytes_slice W Z K) K)")
		(theorem F cge_addSlice ((E W Z K class)) (str #"pNat Z /\ mem_raw_readable W Z K -> bytes_slice " add " Z K = bytes_slice W Z K")
			(named '(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd (seq_writeSliceAt (Lsyl (bi1i seq_bytes) anr) anl) (La1i (!! bytes_sliceAt j)))))
		(theorem F cge_addRead ((E W Z K class)) (str #"pNat Z /\ mem_raw_readable W Z K -> mem_raw_readable " add " Z K")
			(mps 'cga_sameRead 'cge_addSlice 'anr))
		(theorem F cge_move ((F Z K class) (m n w e set) (bound v u x set))
			#"cge_mem m n w F e /\ (pNat Z /\ mem_raw_readable w Z K) -> E. v E. u E. x (cge_mem m u v F x /\ (v = seq_write w Z mz K /\ x = seq_write e Z (bytes_slice w Z K) K))"
			(let ((g (λ (d . path) (apply pth (cons (up d) path)))))
				`(Lmpd ,(mps `(!! cga_movedSets v u ,V ,V) 'anr) (!! eximd v (!! eximd u (exp (Lmpd (Lsyl (cge_addSet ,V) (Lsyl anr anl)) (!! eximd x (exp
					(iand
						(iand (iand ,(mps 'cga_movedSplit `(iand ,(g 2 'anl 'anl 'anl) ,(g 2 'anr)) 'anlr)
								(mpbird ,(congr 'congr_obl_split same same 'anr) ,(mps 'cga_movedBeside `(iand ,(g 2 'anl 'anl) ,(g 2 'anr)) 'anlr)))
							(iand (mpbird (Lsyl congr_obl_under (Lsyl anl anlr)) (Lsyl cga_underCut ,(g 2 'anl 'anr 'anl)))
								(mpbird (Lsyl congr_obl_under anr) (Lsyl cge_underAdd (iand ,(g 2 'anl 'anr 'anr) ,(g 2 'anl 'anr 'anl))))))
						(iand (Lsyl anl anlr) anr)))))))))))
		(theorem F cge_bits ((X class)) #"yb_bits u40 X -> yb_bits (pMul u8 u8) X"
			`(mpbird (La1i (ax_mp ,(bkM-mul 8 8) (Lsyl congr_yb_bits (iand Lid ,same)))) Lid))
		# the store, where the ghost has the whole window
		(theorem F cge_put ((F Z H class) (m n w e set) (bound t u x set))
			#"cge_mem m n w F e /\ (pNat Z /\ mem_raw_readable e Z u8) -> yb_bits u40 H -> E. t E. u E. x ((mem_raw_storeRel m Z u8 H t /\ mem_raw_storeRel e Z u8 H x) /\ cge_mem t u w F x)"
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (beside (λ (d) `(Lsyl obl_splitSym ,(g d 'anl 'anl 'anr)))) (size `(orrd ,same)))
				`(exp (Lmpd ,(mps '(!! obl_stored t u) '(Lsyl obl_splitSym (Lsyl anl (Lsyl anl anll)))
						`(iand (Lsyl anl anlr) ,(mps 'obl_readable `(iand ,(beside 1) (Lsyl anl anlr)) '(Lsyl anr anlr))) `(iand ,size (Lsyl cge_bits anr)))
					(!! eximd t (!! eximd u (exp (Lmpd
						,(mps `(!! abp_storeSet x ,V) (g 2 'anr 'anl) `(iand (iand ,size ,(g 2 'anr 'anr)) (Lsyl cge_bits anlr)))
						(!! eximd x (exp (iand (iand (Lsyl anl (Lsyl anl anlr)) anr)
							(iand
								(iand (Lsyl obl_splitSym (Lsyl anr anlr))
									(mpbird ,(congr 'congr_obl_split same same '(Lsyl anr (Lsyl anr anr))) (Lsyl obl_splitSym (Lsyl anr
										,(mps 'obl_storeIn `(iand ,(beside 3) ,(g 3 'anr 'anl)) (g 3 'anr 'anr) '(Lsyl anr (Lsyl anl anlr)))))))
								(iand ,(g 3 'anl 'anr 'anl) ,(mps 'obl_underStore (g 3 'anl 'anr 'anr) `(iand ,(g 3 'anr 'anl) anr)))))))))))))))
		(theorem F pub cge_counted ((F P J Z A K H class) (m n w e set) (bound t u v x set))
			#"cge_mem m n w F e /\ ((pNat P /\ pNat J) /\ (obl_within Z u8 P J /\ obl_within A K P J)) -> ((mem_raw_readable w Z u8 /\ mem_raw_readable w A K) /\ obl_clear Z u8 A K) /\ yb_bits u40 H -> E. t E. u E. v E. x (((mem_raw_storeRel m Z u8 H t /\ cge_mem t u v F x) /\ v = seq_write (seq_write w Z mz u8) A mz K) /\ (cge_kept e x P J /\ (cgc_word x Z H /\ mem_raw_readable x A K)))"
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (base (λ (d . path) (apply pth (cons (up (+ d 1)) path)))) (more (λ (d . path) (apply pth (cons `(Lsyl anr ,(up d)) path))))
					(in-z (λ (d) (base d 'anr 'anr 'anl))) (in-a (λ (d) (base d 'anr 'anr 'anr))) (z-nat (λ (d) (pth (in-z d) 'anl 'anl))) (a-nat (λ (d) (pth (in-a d) 'anl 'anl)))
					(clear (λ (d) (more d 'anl 'anr))) (read-z (λ (d) (more d 'anl 'anl 'anl))) (read-a (λ (d) (more d 'anl 'anl 'anr)))
					# facts: 1 both windows gone, 2 the store
					(v1 (λ (d) (pth (at d 1) 'anr 'anl))) (x1 (λ (d) (pth (at d 1) 'anr 'anr))) (v2 (λ (d) (pth (at d 2) 'anr 'anl))) (x2 (λ (d) (pth (at d 2) 'anr 'anr)))
					(st (λ (d) (pth (at d 3) 'anl 'anr)))
					(a-read-w1 (λ (d) (mps 'cga_sameRead `(mEqTrd ,(congr 'congr_bytes_slice (v1 d) same same) ,(mps 'abp_sliceKeep (z-nat d) (a-nat d) (clear d))) (read-a d))))
					(z-read-e1 (λ (d) `(mpbird (Lsyl xSeqC ,(congr 'congr_bytes_slice (x1 d) same same)) (Lsyl cge_addRead (iand ,(z-nat d) ,(read-z d))))))
					(z-read-e2 (λ (d) (mps 'cga_sameRead `(mEqTrd ,(congr 'congr_bytes_slice (x2 d) same same) ,(mps 'abp_sliceKeep (a-nat d) (z-nat d) `(Lsyl obl_clearSym ,(clear d)))) (z-read-e1 d))))
					(pj (λ (d) (base d 'anr 'anl))))
				`(exp (Lmpd ,(mps '(!! cge_move v1 u1 x1) `(iand ,(base 0 'anl) (iand ,(z-nat 0) ,(read-z 0)))) ,(elim '(v1 u1 x1)
					`(Lmpd ,(mps '(!! cge_move v2 u2 x2) `(iand ,(fst (at 1 1)) (iand ,(a-nat 1) ,(a-read-w1 1)))) ,(elim '(v2 u2 x2)
						`(Lmpd ,(mps '(!! cge_put t3 u3 x3) `(iand ,(fst (at 2 2)) (iand ,(z-nat 2) ,(z-read-e2 2))) (more 2 'anr)) ,(elim '(t3 u3 x3)
							(put-names '() `((t ,V) (u ,V) (v ,V) (x ,V)) (λ (lf eq)
								(lf '(and (and (and (mem_raw_storeRel m Z (u8) H t) (cge_mem t u v F x)) (= v (seq_write (seq_write w Z (mz) (u8)) A (mz) K)))
										(and (cge_kept e x P J) (and (cgc_word x Z H) (mem_raw_readable x A K))))
									`(iand
										(iand (iand ,(pth (at 3 3) 'anl 'anl) ,(snd (at 3 3))) (mEqTrd ,(v2 3) ,(congr 'congr_seq_write (v1 3) same same same)))
										(iand ,(mps 'cge_keptWrite `(iand (iand ,(pj 3) ,(in-z 3)) ,(pth (st 3) 'anr 'anr))
												(mps 'cge_keptWrite `(iand (iand ,(pj 3) ,(in-a 3)) ,(x2 3)) (mps 'cge_keptWrite `(iand (iand ,(pj 3) ,(in-z 3)) ,(x1 3)) '(La1i cge_keptSelf))))
											(iand ,(mps 'mem_raw_storeLoad (z-nat 3) (st 3))
												,(mps 'abp_readKeep (z-nat 3) (st 3) `(mpbird (Lsyl xSeqC ,(congr 'congr_bytes_slice (x2 3) same same)) (Lsyl cge_addRead (iand ,(a-nat 3) ,(a-read-w1 3))))))))))))))))))))
		))
