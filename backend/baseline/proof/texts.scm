# What the compiler still has to write: from the text of SX to the octets that the parts of emit.scm store
(define-library (backend baseline proof texts)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof maskop) num8)
		(prefix (only (backend amd64-baseline proof maskop) F) backend/amd64-baseline/proof/maskop:)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/texts"))
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/amd64-baseline/proof/maskop:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define eight "(sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))")
		# written up to I, and the instructions J are to come
		(def F blo_to ((V M O I H E J L T class)) wff
			#"(blo_has V M O I H /\ (pNat O /\ pNat I)) /\ ((sx_isList abs_ins J /\ (ws_isSet L /\ ws_isSet T)) /\ abl_text V E (ab_puts J L T) I mz)")
		(define F (congr-lemmas F '((blo_to 9 #t) (blm_free 2 #t))))

		(define same '(La1i mEqId))
		(define (is k) `(La1i ,(sxb-isnat k)))
		(define natv-of sxb-natv)

		# --Of a memory in which only octets from I on have changed
		(theorem F blo_kept1 ((S M N class) (bound b x set)) #"blm_same S M N /\ (pNat b /\ blm_free b S) -> pr b x e. M -> pr b x e. N"
			'(exp (Lsyl (bi1i xEdge) (Lmpd (Lsyl (bi2i xEdge) anr) (Lsyl (!! blm_sameOctet b x) anl)))))
		(theorem F blo_kept ((S M N B X class) (hB "xSet B") (hX "xSet X")) #"blm_same S M N /\ (pNat B /\ blm_free B S) -> pr B X e. M -> pr B X e. N"
			(of-names '((b hB) (x hX)) '(imp (and (blm_same S M N) (and (pNat b) (blm_free b S))) (imp (wcel (pr b x) M) (wcel (pr b x) N))) '(!! blo_kept1 b x)))
		(def F blo_after ((O I S class) (dummy j set)) wff #"A. j ((pNat j /\ paLT j I) -> blm_free (pAdd O j) S)")
		(theorem F blo_keep1 ((V M N O I H S class) (bound j b set))
			#"(blo_has V M O I H /\ blm_same S M N) /\ (pNat O /\ blo_after O I S) -> blo_has V N O I H"
			(named `(iand
				(!! iald j (!! iald b (exp (exp
					(Lmpd (Lmpd anr (Lmpd anlr (Lsyl (!! eal b) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl 'anl 'anl)))))
						(Lsyl (blo_kept blm_addSet xSetS) (iand ,(on 'anl 'anl 'anl 'anr) (iand (sylc pAddNat ,(on 'anl 'anl 'anr 'anl) ,(on 'anl 'anr 'anl 'anl))
							(Lmpd ,(on 'anl 'anr 'anl) (Lsyl (!! eal j) ,(on 'anl 'anl 'anr 'anr)))))))))))
				,(let ((old '(Lmpd anr (Lsyl (!! eal j) (Lsyl anr (Lsyl anl anll))))))
					`(!! iald j (exp (iand ,(fst old) (Lmpd ,(snd old)
						(Lsyl (blo_kept blm_addSet (xSetN pZeroNat)) (iand ,(on 'anl 'anl 'anr) (iand (sylc pAddNat ,(on 'anl 'anr 'anl) anrl)
							(Lmpd (iand anrl ,(fst old)) (Lsyl (!! eal j) ,(on 'anl 'anr 'anr))))))))))))))
		(theorem F pub blo_keep ((V M N O I H S class)) #"(blo_has V M O I H /\ blm_same S M N) /\ (pNat O /\ blo_after O I S) -> blo_has V N O I H" (named '(!! blo_keep1 j b)))

		# --The hole at E is filled, where no other one is: J is outside of it or in it
		(define outside #"(paLT J E \/ ~ paLT J (pAdd E u4))")
		(define hole-at #"(~ paLT J E /\ paLT J (pAdd E u4))")
		(define three #"((pNat E /\ pNat J) /\ pNat H)")
		(def F blo_alone ((H E class) (dummy h set)) wff #"A. h (h ec. H -> (pNat h /\ (~ paLT E (pAdd h u4) \/ ~ paLT h (pAdd E u4))))")
		(theorem F blo_holeUnder ((E J H class)) (str three #" /\ (~ paLT E (pAdd H u4) /\ paLT J (pAdd H u4)) -> paLT J E") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blo_holeOver ((E J H class)) (str three #" /\ (~ paLT H (pAdd E u4) /\ ~ paLT J H) -> ~ paLT J (pAdd E u4)") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blo_aloneOut ((H E J class) (bound h set)) (str #"(blo_alone H E /\ (pNat E /\ pNat J)) /\ blo_hole H J -> " outside)
			(let* ((there `(Lmpd ,(on 'anl 'anl) (Lsyl (!! eal h) ,(on 'anr 'anl 'anl)))) (nats `(iand ,(on 'anr 'anl 'anr) ,(fst there))))
				(named `(Lmpd anr (Lcom12 (!! eex h (exp (Lmpd ,(snd there) (eord
					(exp (orld (Lsyl blo_holeUnder (iand (Lsyl ,nats anl) (iand anr ,(on 'anl 'anl 'anr 'anr))))))
					(exp (orrd (Lsyl blo_holeOver (iand (Lsyl ,nats anl) (iand anr ,(on 'anl 'anl 'anr 'anl)))))))))))))))
		(theorem F blo_notIn ((J E class)) (str "~ " hole-at " -> " outside) (named '(casesd (exp (orld anr)) (exp (orrd (mtd anl (exp (iand anlr anr))))))))
		(define apart3 #"((pNat O /\ pNat E) /\ pNat J)")
		(theorem F blo_storeOver ((O E J class)) (str apart3 #" /\ paLT J E -> ~ paLT (pAdd O E) (pAdd (pAdd O J) u1)") (proof (by lia :cert ((0 1)))))
		(theorem F blo_storeUnder ((O E J class)) (str apart3 #" /\ ~ paLT J (pAdd E u4) -> ~ paLT (pAdd O J) (pAdd (pAdd O E) u4)") (proof (by lia :cert ((0 1)))))
		(theorem F blo_outFree ((O E J class)) (str apart3 #" /\ " outside " -> blm_free (pAdd O J) (blm_span (pAdd O E) (pAdd (pAdd O E) u4))")
			`(Lsyl blk_free (Lmpd anr (eord (exp (orrd (Lsyl blo_storeOver (iand anll anr)))) (exp (orld (Lsyl blo_storeUnder (iand anll anr))))))))
		(define stored #"((blo_has V M O I (blo_and H E) /\ blm_same (blm_span (pAdd O E) (pAdd (pAdd O E) u4)) M N) /\ ((pNat O /\ pNat E) /\ (blo_filled V N O E /\ blo_alone H E)))")
		(theorem F blo_storeKeeps ((V M N O I H E J B class) (hB "xSet B")) (str stored #" /\ (pNat J /\ " outside ") -> pr (pAdd O J) B e. M -> pr (pAdd O J) B e. N")
			`(Lsyl (blo_kept blm_addSet hB) (iand ,(on 'anl 'anl 'anr) (iand (sylc pAddNat ,(on 'anl 'anr 'anl 'anl) anrl) (Lsyl blo_outFree (iand (iand ,(on 'anl 'anr 'anl) anrl) anrr))))))
		(theorem F blo_filledText ((V M N O I H E class) (bound h j b set)) (str stored " -> blo_text V N O I H")
			`(!! iald j (!! iald b (exp (casesd
				(exp (Lmpd anr (Lsyl (!! eal b) (Lsyl (!! eal j) ,(on 'anl 'anl 'anr 'anr 'anl)))))
				(exp (syld
					(Lmpd (iand ,(on 'anl 'anr 'anl) (mtd ,(on 'anl 'anr 'anr) (exp (Lmpd (Lsyl (!! blo_holeAnd h) anr) (eord (La1i Lid) (exp (sylc absurd ,(on 'anl 'anl 'anr) anr)))))))
						(Lsyl (!! eal b) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl 'anl 'anl))))
					(Lsyl (blo_storeKeeps xSetS) (iand ,(on 'anl 'anl) (iand ,(on 'anl 'anr 'anl 'anl) (Lsyl blo_notIn anr)))))))))))
		(theorem F blo_filledBlank ((V M N O I H E class) (bound h j set)) (str stored " -> blo_blank N O I H")
			(let ((old `(Lmpd (iand anrl (Lsyl (!! blo_holeMore h) anrr)) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl 'anr)))))
				`(!! iald j (exp (iand ,(fst old) (Lmpd ,(snd old) (Lsyl (blo_storeKeeps (xSetN pZeroNat)) (iand anl (iand anrl
					(Lsyl (!! blo_aloneOut h) (iand (iand ,(on 'anl 'anr 'anr 'anr) (iand ,(on 'anl 'anr 'anl 'anr) anrl)) anrr)))))))))))
		(theorem F pub blo_filledHas ((V M N O I H E class)) (str stored " -> blo_has V N O I H") (named '(iand (!! blo_filledText h j b) (!! blo_filledBlank h j))))

		# --SHL and SHR
		(theorem F blo_rexSum ((A B class)) #"A = mz /\ pNat B -> pAdd x_rexW (pAdd (pMul u4 A) B) = pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) B" (proof (by lia :cert ((0 4)))))
		(theorem F blo_loSum ((A N K class)) #"(A = mz /\ pNat K) /\ N = pAdd (pMul u8 A) K -> K = N" (proof (by lia :cert ((1 -1) (0 -8)))))
		(theorem F blo_notOver ((N class)) #"pNat N /\ paLT N u40 -> ~ paLT u40 N" (proof (by lia :cert ((0 1)))))
		(theorem F blo_rexB ((R class)) #"abl_num R -> natv (bl_rex sx_Z R) = pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) (abl_hi R)"
			(tr '(Lsyl abl_rexV (iand (La1i (ax_mp abl_numLit anl)) Lid))
				`(Lsyl blo_rexSum (iand (Lsyl abl_hiZ (iand (La1i (ax_mp abl_numLit anl)) (mpbird (sylc sxa_ltV ,(is 0) ,(is 8)) (mpbird (sylc abs_oxLtCg ,(natv-of 0) ,(natv-of 8)) (La1i ,(lt 0 8))))))
					abl_hiNat))))
		(theorem F blo_loSmall ((G class)) (str #"abl_num G /\ nat_lt G " eight " = sx_True -> abl_lo G = natv G")
			'(Lsyl blo_loSum (iand (iand abl_hiZ (Lsyl abl_loNat anl)) (Lsyl (Lsyl anr abl_numParts) anl))))
		(theorem F pub blo_doShift ((V M O I H E G R C J L T class))
			(str #"(blo_to V M O I H E (bl_shift G R C J) L T /\ (((abl_num G /\ nat_lt G " eight #" = sx_True) /\ abl_num R) /\ sx_isNat C)) /\ "
				#"blm_low M (pAdd O I) u4 (blo_shift (natv G) (abl_hi R) (abl_lo R) (natv C)) -> blo_to V M O (pAdd I u4) H E J L T")
			(let* ((nI (on 'anl 'anl 'anl 'anr 'anr)) (sets (on 'anl 'anl 'anr 'anl 'anr)) (num-g (on 'anl 'anr 'anl 'anl)) (num-r (on 'anl 'anr 'anl 'anr))
					(raw `(Lsyl abl_raw4 (iand (iand ,nI ,(on 'anl 'anl 'anr 'anl)) ,(on 'anl 'anl 'anr 'anr)))) (obs (fst raw))
					(eight-lo `(sylc pAddEq ,(natv-of 192) (sylc pAddEq (sylc pMulEq ,same (Lsyl blo_loSmall ,num-g)) ,same)))
					(has `(Lsyl blo_more4 (iand (iand ,(on 'anl 'anl 'anl) anr) (iand (mpbid (sylc abs_wObCg ,same (Lsyl blo_rexB ,num-r)) ,(fst obs))
						(iand (mpbid (sylc abs_wObCg ,same ,(natv-of 193)) ,(fst (snd obs)))
							(iand (mpbid (sylc abs_wObCg ,same ,(tr `(Lsyl abl_modrmV (iand ,(is 192) (iand (Lsyl anl ,num-g) ,num-r))) eight-lo)) ,(fst (snd (snd obs))))
								,(snd (snd (snd obs)))))))))
					(n4 `(La1i ,(nat 4))))
				`(iand (iand ,has (iand ,(on 'anl 'anl 'anl 'anr 'anl) (sylc pAddNat ,nI ,n4)))
					(iand (iand ,(fst (snd raw)) ,sets) (Lsyl abl_textOn (iand (iand ,nI ,n4) ,(snd (snd raw))))))))

		# --R mod 2^N, as `narrow` writes it
		(define F (congr-lemmas F '((blo_shift 4 #f))))
		(theorem F blo_subOf ((K N D class)) #"((pNat K /\ pNat N) /\ pNat D) /\ (pAdd K N = u40 /\ pAdd N D = u40) -> K = D" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F blo_twice ((I class)) "pNat I -> pAdd (pAdd I u4) u4 = pAdd I u8" (proof (by lia)))
		(define (small-is n-nat below) `(mpbird (sylc sxa_ltV ,n-nat ,(is 64)) (mpbird (Lsyl ordLtCongR ,(natv-of 64)) ,below)))
		(theorem F pub blo_doMask ((V M O I H E N R J L T K class))
			(str #"((blo_to V M O I H E (bl_mask N R J) L T /\ (abl_num R /\ sx_isNat N)) /\ ((pNat K /\ pAdd K (natv N) = u40) /\ paLT (natv N) u40)) /\ "
				#"(blm_low M (pAdd O I) u4 (blo_shift u4 (abl_hi R) (abl_lo R) K) /\ blm_low M (pAdd (pAdd O I) u4) u4 (blo_shift (Tb1 u2) (abl_hi R) (abl_lo R) K)) -> blo_to V M O (pAdd I u8) H E J L T")
			(let* ((num (on 'anl 'anl 'anr 'anl)) (nN (on 'anl 'anl 'anr 'anr)) (below (on 'anl 'anr 'anr)) (nats (on 'anl 'anl 'anl 'anl 'anr)) (n4 `(La1i ,(nat 4)))
					(nD `(sylc nat_subTy ,(is 64) ,nN))
					(sum (tr `(Lmpd (mtbird (Lsyl word_ltCongL ,(natv-of 64)) (Lsyl blo_notOver (iand (Lsyl natvNat ,nN) ,below))) (sylc sxa_subV ,(is 64) ,nN)) (natv-of 64)))
					(k-is `(Lsyl blo_subOf (iand (iand (iand ,(on 'anl 'anr 'anl 'anl) (Lsyl natvNat ,nN)) (Lsyl natvNat ,nD)) (iand ,(on 'anl 'anr 'anl 'anr) ,sum))))
					(word (λ (g) (congr 'congr_blo_shift (sym (natv-of g)) same same k-is)))
					(to `(mpbid ,(congr 'congr_blo_to same same same same same same `(Lsyl ws_ifT ,(small-is nN below)) same same) ,(on 'anl 'anl 'anl)))
					(one `(Lsyl blo_doShift (iand (iand ,to (iand (iand ,(num8 4) ,num) ,nD)) (mpbid ,(congr 'congr_blm_low same same same (word 4)) ,(on 'anr 'anl)))))
					(two `(Lsyl blo_doShift (iand (iand ,one (iand (iand ,(num8 5) ,num) ,nD))
						(mpbid ,(congr 'congr_blm_low same `(Lsyl blo_there (iand ,nats ,n4)) same (word 5)) ,(on 'anr 'anr))))))
				`(mpbid ,(congr 'congr_blo_to same same same `(Lsyl blo_twice (Lsyl anr ,nats)) same same same same same) ,two)))

		# --REX.W O /r of the registers 8 U + V and 8 S + T: `bl_rr`
		(def F blo_rr ((O U V S T class)) class
			"blo_four (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) (pAdd (pMul u4 U) S)) O (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) (pAdd (pMul u8 V) T)) mz")
		(theorem F pub blo_doRR ((V M O I H E Op D B J L T class))
			(str #"(blo_to V M O I H E (bl_rr Op D B J) L T /\ (abl_num D /\ abl_num B)) /\ "
				#"blm_low M (pAdd O I) (Tb1 u1) (blo_rr (natv Op) (abl_hi D) (abl_lo D) (abl_hi B) (abl_lo B)) -> blo_to V M O (pAdd I (Tb1 u1)) H E J L T")
			(let* ((nI (on 'anl 'anl 'anl 'anr 'anr)) (nums (on 'anl 'anr)) (n3 `(La1i ,(nat 3))) (sets (on 'anl 'anl 'anr 'anl 'anr))
					(raw `(Lsyl abl_raw3 (iand (iand ,nI ,(on 'anl 'anl 'anr 'anl)) ,(on 'anl 'anl 'anr 'anr)))) (obs (fst raw)))
				`(iand (iand (Lsyl blo_more3 (iand (iand ,(on 'anl 'anl 'anl) anr) (iand (mpbid (sylc abs_wObCg ,same (Lsyl abl_rexV ,nums)) ,(fst obs))
							(iand ,(fst (snd obs)) (mpbid (sylc abs_wObCg ,same ,(tr `(Lsyl abl_modrmV (iand ,(is 192) ,nums)) `(sylc pAddEq ,(natv-of 192) ,same))) ,(snd (snd obs)))))))
						(iand ,(on 'anl 'anl 'anl 'anr 'anl) (sylc pAddNat ,nI ,n3)))
					(iand (iand ,(fst (snd raw)) ,sets) (Lsyl abl_textOn (iand (iand ,nI ,n3) ,(snd (snd raw))))))))
))
