# What a new mapping leaves as it was: the octets before it are kept, those in it are 0, and it's apart from all that could be read
(define-library (frontend lisp compiler top placed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (backend amd64-bootstrap proof mmmem) F) backend/amd64-bootstrap/proof/mmmem:)
		(prefix (only (frontend lisp compiler top input) F) frontend/lisp/compiler/top/input:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/top/placed"))
		(import-unit F frontend/lisp/compiler/top/input:F)
		(import-unit F backend/amd64-bootstrap/proof/mmmem:F)
		(define str string-append)
		(define (neg p) `(Lsyl inot (exp ,p)))
		(define (flip p) `(opsSym ,p))
		(define mapped #"(linux_amd64_mmapRel M C R N /\ ~ linux_amd64_error R)")

		(theorem F lct_freshOf ((M C R N class)) (str mapped #" -> abp_mmFresh M R C /\ N = seq_write M R (seq_rep mz C) C")
			(named (split 'anl `(sylc absurd ,(snd 'anl) ,(fst 'anr)) (snd 'anr))))
		(define new '(Lsyl lct_freshOf anl))
		(theorem F pub lct_slicePast ((M C R N A L class)) (str mapped #" /\ (pNat A /\ mem_raw_readable M A L) -> bytes_slice N A L = bytes_slice M A L")
			`(mEqTrd (Lsyl xSliceC ,(snd new)) (abp_mmSliceEq ,(fst 'anr) ,(snd 'anr) ,(fst new))))
		(theorem F pub lct_zeros ((M C R N class) (bound i b t j set)) (str mapped #" /\ pNat C -> bytes_slice N R C = seq_rep mz C")
			`(mEqTrd (Lsyl xSliceC ,(snd new)) (Lsyl (!! skmNewIs i b t j) (iand ,(fst '(Lsyl lct_mapped anl)) anr))))

		# --An octet that can be read isn't in the new part
		(theorem F lct_freshAt ((M R C class) (bound j b set)) #"abp_mmFresh M R C /\ bytes_at M j b -> ~ seq_win R C j" `(Lmpd anr ,(all-of '(j b) 'anl)))
		(theorem F lct_winI ((R C class) (i set) (bound j set)) #"word_below C j /\ pAdd R j = i -> seq_win R C i" 'iex)
		(theorem F lct_hits ((M R C A L class) (bound g b j i set)) #"(abp_mmFresh M R C /\ mem_raw_readable M A L) /\ (word_below L g /\ pAdd A g = i) -> ~ seq_win R C i"
			(uses '(b) `(Lmpd ,(fst 'anr) (Lsyl (!! bytes_total g b) ,(snd 'anl)))
				(uses '(j) (snd '(Lsyl (bi1i (!! bytes_sliceAt j)) anr))
					`(mpbid (noteqd (Lsyl seq_winCong (Lsyl (bi1i mSetEq) ,(tr2 (fst 'anr) (pth (up 2) 'anr 'anr)))))
						(Lsyl (!! lct_freshAt j b) (iand ,(pth (up 2) 'anl 'anl) ,(snd 'anr)))))))
		(theorem F lct_gapLow ((X C G Y class)) #"((pNat X /\ pNat C) /\ pNat G) /\ (pAdd X G = Y /\ paLT Y (pAdd X C)) -> paLT G C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lct_lessOnce ((X Y class)) #"(pNat X /\ pNat Y) /\ paLT X Y -> ~ paLT Y X" (proof (by lia :cert ((0 1)))))
		(theorem F lct_apartNow ((M C R A L class) (bound g b j i k set))
			#"(abp_mmFresh M R C /\ mem_raw_readable M A L) /\ (((pNat R /\ pNat A) /\ pNat C) /\ (paLT mz C /\ paLT mz L)) -> ~ paLT A (pAdd R C) \/ ~ paLT R (pAdd A L)"
			(let* ((r (λ (d) (pth (up d) 'anr 'anl 'anl 'anl))) (a (λ (d) (pth (up d) 'anr 'anl 'anl 'anr))) (c (λ (d) (pth (up d) 'anr 'anl 'anr))) (l (λ (d) `(Lsyl bytes_nat ,(pth (up d) 'anl 'anr))))
					(first (λ (side) `(iand ,(fst 'anr) (mpbird (Lsyl lct_lessC ,(snd 'anr)) ,(pth (up 6) 'anr 'anr side)))))
					(there (λ (nat) `(mEqTrd (Lsyl Taddeq2 ,(snd 'anr)) (mEqTrd (Dadd02 ,(nat 6)) ,(flip (snd (at 6 5)))))))
					(gap (λ (x size less) `(iand ,(fst (at 6 4)) (Lsyl lct_gapLow (iand (iand (iand ,(x 6) ,(size 6)) (Lsyl indNatCv ,(fst (at 6 4)))) (iand ,(snd (at 6 4)) ,(at 6 less)))))))
					(moved `(mEqTrd ,(snd (at 6 4)) ,(flip (snd (at 6 5)))))
					(apart (λ (x y no nat out in)
						(uses '(g) `(Lsyl (!! skmGap g) (iand (iand ,(x 3) ,(y 3)) ,no))
							`(!! opsUseNat i ,(nat 4) (!! opsUseNat k (La1i pZeroNat)
								(sylc absurd (Lsyl (!! lct_hits ,(car out) b j i) (iand ,(pth (up 6) 'anl) (iand ,(cadr out) ,(caddr out)))) (Lsyl (!! lct_winI ,(car in)) (iand ,(cadr in) ,(caddr in))))))))))
				`(casesd
					(exp (orrd ,(neg `(casesd
						(exp ,(apart a r `(Lsyl lct_lessOnce (iand (iand ,(a 3) ,(r 3)) anr)) r (list 'g (gap a l 2) moved) (list 'k (first 'anl) (there r))))
						(exp ,(apart r a 'anr a (list 'k (first 'anr) (there a)) (list 'g (gap r c 1) moved)))))))
					(exp (orld anr)))))
		(theorem F pub lct_farNew ((M C R N A L class) (bound g b j i k set))
			(str "(" mapped #" /\ pNat C) /\ ((pNat A /\ mem_raw_readable M A L) /\ (paLT mz C /\ paLT mz L)) -> blm_far (blm_span R (pAdd R C)) (blm_span A (pAdd A L))")
			(let* ((r (fst `(Lsyl lct_mapped ,(fst 'anl)))) (a (pth 'anr 'anl 'anl)) (read (pth 'anr 'anl 'anr)))
				`(Lsyl blm_farSpan (iand (iand (iand ,r (sylc pAddNat ,r ,(snd 'anl))) (iand ,a (sylc pAddNat ,a (Lsyl bytes_nat ,read))))
					(Lsyl (!! lct_apartNow g b j i k) (iand (iand ,(fst `(Lsyl lct_freshOf ,(fst 'anl))) ,read) (iand (iand (iand ,r ,a) ,(snd 'anl)) ,(snd 'anr))))))))

		# --The room that `input-is-there` asks for is a number, and not 0
		(theorem F lct_natLeast ((X Y class)) #"pNat X /\ pNat Y -> pNat (lct_least X Y)"
			'(casesd (exp (mpbird (Lsyl bNatCong (Lsyl ws_ifT anr)) (Lsyl anl anl))) (exp (mpbird (Lsyl bNatCong (Lsyl ws_ifF anr)) (Lsyl anr anl)))))
		(theorem F lct_natMost ((Q class)) #"pNat Q -> pNat (pAdd (pMul Q blc_result_share) blc_result_slack) /\ pNat (pMul blv_most u40)" (proof (by lia)))
		(theorem F lct_natSum ((Q R J S class))
			#"((pNat Q /\ pNat R) /\ pNat J) /\ pNat S -> pNat (pAdd S (pAdd (pAdd (pAdd J (pAdd (pMul Q blc_const_share) blc_const_slack)) R) blc_result_slack)) /\ paLT mz (pAdd S (pAdd (pAdd (pAdd J (pAdd (pMul Q blc_const_share) blc_const_slack)) R) blc_result_slack))"
			(proof (by lia)))
		(theorem F pub lct_needsNat ((Q R class)) #"(pNat Q /\ paLT Q blc_most_text) /\ pNat R -> pNat (lct_needs Q R) /\ paLT mz (lct_needs Q R)"
			(let ((q (pth 'anl 'anl)))
				`(Lsyl lct_natSum (iand (iand (iand ,q anr) (Lsyl lct_natLeast (Lsyl lct_natMost ,q))) (mpbid (Lsyl bNatCong (Lsyl lct_outIs ,q)) ,(fst '(Lsyl lct_outLow anl)))))))
	))
