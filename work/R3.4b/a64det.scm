(define-library (R3.4b a64det)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 bk stepOp) F) R3.2.3/bk/stepOp:)
		(prefix (only (R3.4a a64fwdPath) F) R3.4a/a64fwdPath:)
		(only (R3.2.3 a64 sem) bkM-ks bkM-lt bkM-nat bkM-suc))
	(export F)
	(begin
		(define F (unit "R3.4b/a64det"))
		# The machine of R3.2.3 is deterministic up to RFLAGS, which no instruction reads: from 2 states that differ in flags
		# only, runs of one length end in such states, as long as the first run has no event
		(import-unit F R3.4a/a64fwdPath:F)
		(import-unit F R3.2.3/bk/stepOp:F)

		# --Memory: 1 write has 1 result

		(theorem F nl_lt8
			((G Q wff) (D class) (n #"G -> pNat D") (l #"G -> paLT D u8") (c0 #"G -> D = mz -> Q")
				(c1 #"G -> D = u1 -> Q") (c2 #"G -> D = u2 -> Q") (c3 #"G -> D = Tb1 u1 -> Q") (c4 #"G -> D = u4 -> Q")
				(c5 #"G -> D = Tb1 u2 -> Q") (c6 #"G -> D = Tb0 (Tb1 u1) -> Q") (c7 #"G -> D = Tb1 (Tb1 u1) -> Q"))
			#"G -> Q"
			(let loop ((k 8) (l 'l) (cs '(c7 c6 c5 c4 c3 c2 c1 c0)) (up (λ (x) x)))
				(if (= k 0)
					`(sylc absurd (Lsyl ordZeroLeast ,(up 'n)) ,l)
					`(Lmpd
						(Lmpd (mpbird (La1i (ordLtCongR ,(bkM-suc (- k 1)))) ,l)
							(sylc bkS_LltSucc ,(up 'n) (La1i ,(bkM-nat (- k 1)))))
						(eord ,(up (car cs)) (exp ,(loop (- k 1) 'anr (cdr cs) (λ (x) (list 'anwl (up x))))))))))
		(theorem F nl_digitNat ((G wff) (B H class) (b #"G -> pNat B") (h #"G -> pNat H")) #"G -> pNat (x_digit B H)"
			'(sylc pAddNat b (x_radixNat h)))
		(theorem F nl_digit
			((G wff) (B H C J class) (hb #"G -> x_bound B word_mod8") (hc #"G -> x_bound C word_mod8") (nh #"G -> pNat H")
				(nj #"G -> pNat J") (e #"G -> x_digit B H = x_digit C J"))
			#"G -> H = J /\ B = C"
			(proof
				(turned #"G -> pAdd (pMul word_mod8 H) B = pAdd (pMul word_mod8 J) C"
					(mEqTrd (Daddcom (x_radixNat nh) (Lsyl anl hb)) (mEqTrd e (Daddcom (Lsyl anl hc) (x_radixNat nj)))))
				(bkM_digit (La1i word_mod8Nat) nh nj (Lsyl anl hb) (Lsyl anl hc) (word_posFromBound (Lsyl anl hb) (Lsyl anr hb))
					(Lsyl anr hb) (Lsyl anr hc) turned)))
		# Two memories with the same quadword at `A` have the same octets there
		(theorem F nl_rdCell ((M K A X D class))
			#"a64_rd M A X /\ a64_rd K A X /\ (pNat D /\ paLT D u8) -> x_codeAt M A D = x_codeAt K A D"
			(let*
				((M '(Lsyl anl anll)) (K '(Lsyl anl anlr))
					(bound (λ (side k) `(Lsyl x_fetchBound (Lsyl ,(caddr (list-ref bkM-ks k)) ,side))))
					(tail
						(λ (side k)
							(let loop ((k k))
								(if (= k 7) `(Lsyl anl ,(bound side 7)) `(nl_digitNat (Lsyl anl ,(bound side k)) ,(loop (+ k 1)))))))
					(split (λ (k e) `(nl_digit ,(bound M k) ,(bound K k) ,(tail M (+ k 1)) ,(tail K (+ k 1)) ,e)))
					(rest
						(λ (k)
							(let loop ((i 0) (e '(mEqTrd (opsSym (Lsyl anr anll)) (Lsyl anr anlr))))
								(if (= i k) e (loop (+ i 1) `(Lsyl anl ,(split i e)))))))
					(at
						(λ (k)
							(let ((e (if (= k 7) (rest 7) `(Lsyl anr ,(split k (rest k))))))
								`(exp (mEqTrd (Lsyl x_byteCong (Lsyl Taddeq2 anr)) (mEqTrd (anwl ,e) (opsSym (Lsyl x_byteCong (Lsyl Taddeq2 anr))))))))))
				`(nl_lt8 anrl anrr ,@(map at (iota 0 1 8)))))
		(theorem F nl_offset ((M A K class)) #"x_rx M A -> pNat K -> x_offset (pAdd A K) = pAdd (x_offset A) K"
			(proof
				(moved #"x_rx M A /\ pNat K -> pAdd A K = x_addr (pAdd (x_offset A) K)"
					(mEqTrd (Lsyl Taddeq1 (opsSym (Lsyl anl anl))) (Daddass (La1i tu400000) (La1i pTheNat) anr)))
				(exp (mEqTrd (Lsyl x_offsetCong moved) (Lsyl x_offsetAddr (sylc pAddNat (La1i pTheNat) anr))))))
		(theorem F nl_rdRx ((M A X class)) #"a64_rd M A X -> pNat A -> x_rx M A"
			'(exp @ mpbid (Lsyl x_rxCong (Dadd02 anr)) @ Lsyl anll @ Lsyl anll @ Lsyl anl @ Lsyl anl @ Lsyl anl anl))
		(theorem F nl_cell ((G wff) (M A X K class) (r #"G -> a64_rd M A X") (a #"G -> pNat A") (k #"G -> pNat K"))
			#"G -> x_codeAt M A K = x_at M (pAdd (x_offset A) K)"
			'(Lsyl x_atCong (sylc nl_offset (sylc nl_rdRx r a) k)))
		# An index is one of the 8 cells or outside
		(theorem F nl_cellOr ((O class) (i set) (bound k set))
			#"pNat O -> pNat i -> ~ (paLT i O \/ ~ paLT i (pAdd O u8)) -> E. k (pAdd O k = i /\ (pNat k /\ paLT k u8))"
			(proof
				(above #"pNat O /\ pNat i /\ ~ (paLT i O \/ ~ paLT i (pAdd O u8)) -> word_le O i"
					(bkM_nlt anlr anll (Lsyl (con3 orl) anr)))
				(below #"pNat O /\ pNat i /\ ~ (paLT i O \/ ~ paLT i (pAdd O u8)) -> paLT i (pAdd O u8)"
					(Lsyl (bi2i notnot) (Lsyl (con3 orr) anr)))
				(far #"pNat O /\ pNat i /\ paLT i (pAdd O u8) /\ (finiteNat k /\ pAdd O k = i) /\ word_le u8 k -> paLT k u8"
					(!! opsUse l anr
						(word_noUp (anwll anllr) (Lsyl indNatCv anrl) (anwll anlr)
							(mEqTrd (Daddass (anwll an3l) (La1i tu8) (Lsyl indNatCv anrl))
								(mEqTrd (Lsyl Taddeq2 anrr) (anwll anrr))))))
				(near #"pNat O /\ pNat i /\ paLT i (pAdd O u8) /\ (finiteNat k /\ pAdd O k = i) -> paLT k u8"
					(Lmpd (sylc word_compare (Lsyl indNatCv anrl) (La1i tu8)) (eord (exp far) idd)))
				(exp @ exp @ Lmpd above @ !! eximd k @ exp @ iand anrr @ iand (Lsyl indNatCv anrl)
					(Lsyl near (iand (anwl (iand anl below)) anr)))))
		(theorem F nl_wrOut ((M A X M2 class) (bound i set))
			#"a64_wr M A X M2 -> pNat i -> (paLT i (x_offset A) \/ ~ paLT i (pAdd (x_offset A) u8)) -> x_at M2 i = x_at M i"
			'(Lsyl eal anr))
		(theorem F nl_wrAt ((M A X M2 M3 class) (bound i k set))
			#"a64_wr M A X M2 /\ a64_wr M A X M3 /\ pNat A -> pNat i -> x_at M2 i = x_at M3 i"
			(proof
				(cells #"a64_wr M A X M2 /\ a64_wr M A X M3 /\ pNat A /\ (pNat k /\ paLT k u8) -> x_codeAt M2 A k = x_codeAt M3 A k"
					(Lsyl nl_rdCell (iand (iand (Lsyl bkM_wrRd an3l) (Lsyl bkM_wrRd anllr)) anr)))
				(inside #"a64_wr M A X M2 /\ a64_wr M A X M3 /\ pNat A /\ (pAdd (x_offset A) k = i /\ (pNat k /\ paLT k u8)) -> x_at M2 i = x_at M3 i"
					(mEqTrd (Lsyl x_atCong (opsSym anrl)) @
						mEqTrd (opsSym (nl_cell (Lsyl bkM_wrRd an3l) anlr (Lsyl anrl anr))) @
						mEqTrd (Lsyl cells (iand anl (Lsyl anr anr))) @
						mEqTrd (nl_cell (Lsyl bkM_wrRd anllr) anlr (Lsyl anrl anr)) (Lsyl x_atCong anrl)))
				(exp @ casesd
					(exp (mEqTrd (Lmpd anr (Lmpd anlr (Lsyl nl_wrOut (Lsyl anll anll))))
						(opsSym (Lmpd anr (Lmpd anlr (Lsyl nl_wrOut (Lsyl anlr anll)))))))
					(exp (!! opsUse k (Lmpd anr (Lmpd anlr (La1i (ax_mp pTheNat nl_cellOr)))) (Lsyl inside (iand (Lsyl anll anl) anr)))))))
		(theorem F nl_atSub ((M K N class) (i b set))
			#"bytes_seq M N /\ bytes_seq K N /\ (pNat i -> x_at M i = x_at K i) -> bytes_at M i b -> bytes_at K i b"
			(proof
				(below #"bytes_seq M N /\ bytes_seq K N /\ (pNat i -> x_at M i = x_at K i) /\ bytes_at M i b -> word_below N i"
					(sylc xSqBound an3l anr))
				(same #"bytes_seq M N /\ bytes_seq K N /\ (pNat i -> x_at M i = x_at K i) /\ bytes_at M i b /\ bytes_at K i c -> c = b"
					(mEqTrd (opsSym (sylc x_atRead (anwl anllr) anr))
						(mEqTrd (opsSym (Lmpd (word_belowNat (anwl below)) (anwl anlr))) (sylc x_atRead (anwl an3l) anlr))))
				(exp (!! opsUse c (Lmpd below (Lsyl xSqTotal anllr)) (mpbid (Lsyl edgeR (Lsyl (bi1i mSetEq) same)) anr)))))
		(theorem F nl_everyAt ((M K class) (j set) (bound i set))
			#"A. i (pNat i -> x_at M i = x_at K i) -> pNat j -> x_at M j = x_at K j"
			'(!! get i @ bi1d @ imeqd (Lsyl bNatCong (bi2i mSetEq)) (Teqeqd (Lsyl x_atCong (bi2i mSetEq)) (Lsyl x_atCong (bi2i mSetEq)))))
		(theorem F nl_seqExt ((M K N class) (bound i set))
			#"bytes_seq M N /\ bytes_seq K N -> A. i (pNat i -> x_at M i = x_at K i) -> M = K"
			(fresh
				'(exp @ Lmpd
					(iald @ iald @ ibid (Lsyl nl_atSub (iand anl (Lsyl nl_everyAt anr)))
						(Lsyl nl_atSub (iand (iand (Lsyl anr anl) (Lsyl anl anl)) (exp (opsSym (Lmpd anr (anwl (Lsyl nl_everyAt anr))))))))
					(sylc bytes_ext (Lsyl anl anl) (Lsyl anr anl)))))
		(theorem F nl_wrFun ((M A X M2 M3 class)) #"a64_wr M A X M2 /\ a64_wr M A X M3 /\ pNat A -> M2 = M3"
			(fresh
				'(sylc nl_seqExt
					(iand (Lsyl (mpbid (Lsyl xSqCong anr) anl) (Lsyl bkM_wrSeq anll))
						(Lsyl (mpbid (Lsyl xSqCong anr) anl) (Lsyl bkM_wrSeq anlr)))
					(iald nl_wrAt))))))
