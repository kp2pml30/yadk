# The state behind `first-arm`, from what its walks write. The facts are hypotheses under any context Gi
#
# The row starts in M, `first-arm` in E, `save` runs from Ma to Mb, and Mc is the memory at the 1st item of the arm. The text goes on at Mi, the hole is 2 octets behind it
(define-library (backend baseline proof openarm)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof relate) core-of)
		(prefix (only (backend baseline proof openafter) F) backend/baseline/proof/openafter:))
	(export F open-classes open-sets open-facts open-ends open-bind open-goal core-m order-m spots rooms nat-mi)
	(begin
		(define F (unit "backend/baseline/proof/openarm"))
		(import-unit F backend/baseline/proof/openafter:F)
		(define str string-append)
		(define same '(La1i mEqId))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define branch (number-text (offset "blc_size_branch")))

		# --The member of `blr_saved`
		(define member "pr m (pr M (pr (pr X (blu_at X (ms Rn))) Eh)) e. blr_saved M A Z G O In Fu Rn")
		(theorem F blr_savedIn ((M A Z G O In Fu Rn X Eh class) (m set) (bound y k e set) (hM "xSet M") (hX "xSet X") (hE "xSet Eh"))
			(str #"(pNat Eh /\ pAdd Eh u4 = In) /\ blr_branch M m A Z G O X Eh Fu -> " member)
			(let* ((g (λ path (apply on (append '(anl anl anl) path)))) (is-k 'anlr) (is-e 'anr))
				(named `(!! opsUse y (La1i (xSetP hM (xSetP (xSetP hX blm_addSet) hE))) (mpbid (Lsyl blr_savedPut anr) (mpbird (La1i (!! blr_savedAt k e))
					(!! abl_put k (La1i hX) (!! abl_put e (La1i hE) (iand
						(mEqTrd ,(on 'anl 'anl 'anr) (opsSym ,(congr 'congr_pr same (congr 'congr_pr (congr 'congr_pr is-k (congr 'congr_blu_at is-k same)) is-e))))
						(iand (iand (mpbird (Lsyl bNatCong ,is-e) ,(g 'anl 'anl)) (mEqTrd (Lsyl Taddeq1 ,is-e) ,(g 'anl 'anr)))
							(mpbird ,(congr 'congr_blr_branch same same same same same same is-k is-e same) ,(g 'anr))))))))))))

		# --Numbers: the text to come has room for the jump
		(define ends
			(str #"((((pNat R /\ pNat O) /\ (pNat I /\ pNat Q)) /\ (pNat Mi /\ (pNat In /\ pNat Qn))) /\ (~ paLT R (pAdd (pAdd (pAdd O I) Q) u10) /\ pAdd I Q = pAdd In Qn)) /\ "
				"pAdd (pAdd Mi u2) u4 = In"))
		(theorem F blr_openRooms ((R O I Q Mi In Qn class)) (str ends #" -> ~ paLT R (pAdd (pAdd O Mi) u10) /\ ~ paLT R (pAdd (pAdd O (pAdd Mi u2)) u10)")
			(proof (by lia :cert (((0 -1) (1 1) (2 1)) ((0 -1) (1 1) (2 1))))))
		(theorem F blr_holeSpot ((Mi I class)) #"(pNat Mi /\ pNat I) /\ ~ paLT Mi I -> ~ paLT (pAdd Mi u2) I" (proof (by lia :cert ((0 1)))))
		(theorem F blr_openPos ((O Mi In class)) #"((pNat O /\ pNat Mi) /\ pNat In) /\ pAdd (pAdd Mi u2) u4 = In -> pAdd (pAdd O (pAdd Mi u2)) u4 = pAdd O In" (proof (by lia :cert ((0 1)))))

		# --What is given
		(define hole "(pAdd Mi u2)")
		(define open-classes '(P L R J V Vf M E Ma Mb Mc A B C O S G I Q H Sr D W Z F X Hh Xs Ys Rn Hw Ls Ad Nb K Mi In Qn Jc Fu N))
		(define open-sets '((hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hX "xSet X") (hM "xSet M")))
		(define (load m at x) (str "mem_raw_loadRel " m " " at " u8 " x))
		(define (word m name x) (load m (str "(pAdd A blf_" name ")") x))
		(define (own c x) (load "Ma" (if (= c 0) "Z" (str "(pAdd Z " (number-text c) ")")) x))
		(define open-facts
			(list
				'(gM . "blr_all J V Vf M A B C O S G I Q H Sr D W Z F (ms Rn) Hw Ls Ad Nb K") '(gN . "pNat Rn")
				(cons 'gZ #"blr_between B C Z /\ blr_between B C (pAdd Z blc_size_branch)")
				(cons 'gX (word "M" "change" "X")) (cons 'gH (str (word "M" "head" "Hh") #" /\ (pNat Hh /\ paLT Hh (Tb0 (Tb0 (Tb1 u1))))"))
				(cons 'gXs (word "M" "scope" "Xs")) (cons 'gYs (word "M" "wide" "Ys"))
				'(gS . "blm_same (blr_before A O S) M E") '(gT . "blo_has V E O Mi H")
				(cons 'gJ (str "abs_ob V (pAdd Mi mz) " (number-text 15) #" /\ abs_ob V (pAdd Mi u1) Jc"))
				(cons 'gI (str #"(pNat Mi /\ ~ paLT Mi I) /\ pAdd " hole " u4 = In")) (cons 'gQ #"pAdd I Q = pAdd In Qn /\ pNat Qn")
				(cons 'gE #"sx_isList abs_ins sx_Nil /\ abl_text V In (ab_puts sx_Nil Ls sx_Nil) In mz")))
		# in the order in which the ways have them; the last one is not theirs
		(define open-ends
			(list
				(list
					(cons 'fA (str "blm_same (blm_and (blo_out A (pAdd O Mi) u10) (blm_and (blm_span (pAdd Z mz) (pAdd Z " branch ")) (blm_span (pAdd A blf_open) (pAdd A blf_opens_end)))) E Ma"))
					(cons 'fJ (str "blm_low Ma (pAdd O Mi) u2 (blo_four " (number-text 15) " Jc mz mz)")) (cons 'fP (word "Ma" "pos" "(pAdd (pAdd O Mi) u2)"))
					(cons 'fO (word "Ma" "open" (str "(pAdd Z " branch ")"))) (cons 'f0 (own 0 "X")) (cons 'f1 (own 8 "G")) (cons 'f2 (own 16 "Xs")) (cons 'f3 (own 24 "Ys"))
					(cons 'f4 (own 32 "(pAdd (pAdd O Mi) u2)")) (cons 'f5 (own 40 "Fu")))
				(list (cons 'fR "blr_ringTo Ma Mb A Z Hh (Tb0 (Tb0 (Tb1 u1)))"))
				(list
					(cons 'fC (str "blm_same (blm_and (blo_out A (pAdd O " hole ") u10) (blm_span (pAdd A blf_head_frame) (pAdd A blf_args))) Mb Mc")) (cons 'fL (str "blm_low Mc (pAdd O " hole ") u8 mz")) (cons 'fE (word "Mc" "pos" (str "(pAdd (pAdd O " hole ") u4)"))))
				(list (cons 'fH (word "Mc" "held" "mz")))))
		(define (open-bind facts) (map (λ (f) (list (car f) (str "Gi -> " (cdr f)))) facts))
		(define all-facts (append open-facts (foldr append '() open-ends)))
		(define classes (filter (λ (v) (not (memq v '(P L R N)))) open-classes))
		(define given (append (map car open-sets) (map car all-facts)))
		(define binders (append `((Gi wff) (,@classes class)) (append open-sets (open-bind all-facts))))
		(define (extend F name text proof)
			(add-theorem F name (append `((Gi wff) (,@classes class) (bound h i j x y z set)) (append open-sets (open-bind all-facts))) (str "Gi -> " text) (named proof)))
		(define (use name) `(!! ,name h i j x y z ,@given))

		(define core-m (pth 'gM 'anl 'anl 'anl))
		(define order-m (core-of core-m 'order))
		(define nat-o `(Lsyl bls_natO ,order-m))
		(define nat-mi (pth 'gI 'anl 'anl))
		(define nat-hole `(sylc pAddNat ,nat-mi ,(n 2)))
		(define nat-in `(mpbid (Lsyl bNatCong ,(snd 'gI)) (sylc pAddNat ,nat-hole ,(n 4))))
		(define spots `(iand ,order-m gZ))
		(define rooms `(Lsyl blr_openRooms (iand (iand (iand (iand (iand (Lsyl bls_natEnd ,order-m) ,nat-o) (iand ,(core-of core-m 'nat-i) ,(fst (core-of core-m 'room))))
			(iand ,nat-mi (iand ,nat-in ,(snd 'gQ)))) (iand ,(snd (core-of core-m 'room)) ,(fst 'gQ))) ,(snd 'gI))))
		(define at-mi `(iand ,spots ,nat-mi))
		(define at-hole `(iand ,spots ,nat-hole))
		(define started `(Lsyl blm_sameLess (iand (Lsyl (!! blm_lessThen x y) (iand (Lsyl blr_startLate (iand ,at-mi ,(fst rooms))) (Lsyl blr_lateOpened ,at-mi))) fA)))
		(define ended `(Lsyl blm_sameLess (iand (Lsyl blr_lastBefore (iand ,at-hole ,(snd rooms))) fC)))
		(define chain `(iand (iand ,spots (iand gS ,started)) (iand fR ,ended)))
		(define there `(Lsyl blo_there (iand (iand ,nat-o ,nat-mi) ,(n 2))))
		(define F (extend F 'blr_openHas "blo_has V Mc O In (blo_and H (pAdd Mi u2))"
			`(mpbid ,(congr 'congr_blo_has same same same (snd 'gI) same)
				(Lsyl blr_firstText (iand (iand (iand (iand ,at-mi ,rooms) (iand gT fA)) (iand fJ (iand (Lsyl blr_ringSame fR) fC))) (iand fL gJ))))))
		(define F (extend F 'blr_openIs (str "blr_branch M Mc A Z G O X " hole " Fu")
			`(Lsyl (!! blr_branchIs h i j x y z) (iand ,chain (iand (iand (iand gX ,(fst 'gH)) (iand gXs gYs))
				(iand f0 (iand f1 (iand f2 (iand f3 (iand (mpbid ,(congr 'congr_mem_raw_loadRel same same same there) f4) f5))))))))))
		(define F (extend F 'blr_openState
			(str "blr_all J V Vf Mc A B C O S G In Qn (blo_and H " hole ") Sr D M (pAdd Z blc_size_branch) (pr X (blu_at X (ms Rn))) (ms Rn) mz Ls Ad Nb K")
			`(Lsyl (blr_openAll hA hB hC hO hG hX) (iand
				(iand (iand gM gN) (iand ,(fst 'gZ) (Lsyl blr_branchSame ,chain)))
				(iand (iand (iand (iand (iand (iand ,(core-of core-m 'nat-i) ,nat-hole) (Lsyl blr_holeSpot (iand (iand ,nat-mi ,(core-of core-m 'nat-i)) ,(pth 'gI 'anl 'anr)))) ,(snd 'gI)) gQ)
						(iand ,(use 'blr_openHas) gE))
					(iand (iand gX (mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl blr_openPos (iand (iand (iand ,nat-o ,nat-mi) ,nat-in) ,(snd 'gI)))) fE))
						(iand (Lmpd fO (Lsyl (!! blr_branchOpen x blm_addSet) ,chain)) fH)))))))
		# the goal for the mark X and the memory M, with room for R changes and the word FU
		(define (open-goal x m r fu)
			(str "(blr_all J V Vf " m " A B C O S G In Qn (blo_and H " hole ") Sr D M (pAdd Z blc_size_branch) (pr " x " (blu_at " x " (ms Rn))) " r #" mz Ls Ad Nb K /\ "
				"((blm_same (blr_opening A B C S Z) M " m #" /\ blr_blocks M " m #" A Nb) /\ blr_branch M " m " A Z G O " x " " hole " " fu "))"))
		(define F (add-theorem F 'blr_openFull binders (str "Gi -> " (open-goal "X" "Mc" "(ms Rn)" "Fu"))
			(named `(iand ,(use 'blr_openState) (iand (Lsyl blr_openSame (iand (iand (iand ,order-m ,(fst 'gZ)) (Lsyl blr_branchSame ,chain)) ,(pth 'gM 'anr 'anr 'anl))) ,(use 'blr_openIs))))))
		(define F (add-theorem F 'blr_openLess binders (str "Gi -> " (open-goal "X" "Mc" "Rn" "Fu"))
			`(Lsyl (iand (Lsyl blr_allLess (iand anll anr)) anlr) (iand (blr_openFull ,@given) gN))))
))
