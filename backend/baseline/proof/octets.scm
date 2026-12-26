# The octets that the compiler has written are those of the ELF V, apart from those that wait for a label or the end of an arm
#
# The octet J of V lies at O + J, O the start of the output. H has the first octets of the holes, each of 4 octets
(define-library (backend baseline proof octets)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-suc)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend baseline proof walk) le)
		(prefix (only (backend amd64 layout oct64) F) backend/amd64/layout/oct64:)
		(prefix (only (backend amd64-baseline proof does) F) backend/amd64-baseline/proof/does:)
		(prefix (only (backend baseline proof emit) F) backend/baseline/proof/emit:)
		(prefix (only (backend baseline proof state) F) backend/baseline/proof/state:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/octets"))
		(import-unit F backend/baseline/proof/state:F)
		(import-unit F backend/baseline/proof/emit:F)
		(import-unit F backend/amd64-baseline/proof/does:F)
		(import-unit F backend/amd64/layout/oct64:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		(def F blo_hole ((H J class) (dummy h set)) wff #"E. h (h ec. H /\ (~ paLT J h /\ paLT J (pAdd h u4)))")
		(def F blo_gap ((H J class)) wff #"blo_hole H J \/ (~ paLT J blf_elf_code_size /\ paLT J blf_elf_code_align)")
		(def F blo_text ((V M O I H class) (dummy j b set)) wff
			#"A. j A. b (((pNat j /\ paLT j I) /\ ~ blo_gap H j) -> abs_ob V j b -> pr (pAdd O j) b e. M)")
		(def F blo_blank ((M O I H class) (dummy j set)) wff #"A. j ((pNat j /\ blo_hole H j) -> (paLT j I /\ pr (pAdd O j) mz e. M))")
		(def F blo_has ((V M O I H class)) wff #"blo_text V M O I H /\ blo_blank M O I H")
		(define F (congr-lemmas F '((blo_hole 2 #t) (blo_gap 2 #t) (abs_ob 3 #t) (blo_has 5 #t))))

		# --1 octet more
		(theorem F blo_oneOb ((V I A B class)) #"abs_ob V I A /\ abs_ob V I B -> A = B" '(mEqTrd (opsSym (Lsyl anr (Lsyl anl anl))) (Lsyl anr (Lsyl anl anr))))
		(theorem F blo_moreText ((V M O I H A class)) #"(blo_text V M O I H /\ pNat I) /\ (pr (pAdd O I) A e. M /\ abs_ob V I A) -> blo_text V M O (ms I) H"
			(named `(!! iald j (!! iald b (exp (Lmpd ,(mps 'xi_ltSuccOr (on 'anr 'anl 'anl) (on 'anl 'anl 'anr) (on 'anr 'anl 'anr)) (eord
				(exp (exp (Lmpd ,(on 'anl 'anl 'anl 'anr 'anl) (Lsyl xElL (sylc xPairEq (Lsyl Taddeq2 (opsSym anlr))
					(Lsyl blo_oneOb (iand ,(on 'anl 'anl 'anl 'anr 'anr) (mpbid ,(congr 'congr_abs_ob same 'anlr same) anr))))))))
				(exp (Lmpd (iand (iand ,(on 'anl 'anr 'anl 'anl) anr) ,(on 'anl 'anr 'anr)) (Lsyl (!! eal b) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl 'anl))))))))))))
		(theorem F blo_ltMore ((J I class)) #"(pNat J /\ pNat I) /\ paLT J I -> paLT J (ms I)" (proof (by lia :cert ((0 1)))))
		(theorem F blo_moreBlank ((M O I H class)) #"blo_blank M O I H /\ pNat I -> blo_blank M O (ms I) H"
			(let ((old '(Lmpd anr (Lsyl (!! eal j) anll))))
				(named `(!! iald j (exp (iand (Lsyl blo_ltMore (iand (iand anrl anlr) ,(fst old))) ,(snd old)))))))
		(theorem F blo_more1 ((V M O I H A class)) #"(blo_has V M O I H /\ pNat I) /\ (pr (pAdd O I) A e. M /\ abs_ob V I A) -> blo_has V M O (ms I) H"
			`(iand (Lsyl blo_moreText (iand (iand ,(on 'anl 'anl 'anl) anlr) anr)) (Lsyl blo_moreBlank (iand ,(on 'anl 'anl 'anr) anlr))))
		(theorem F blo_next ((I K L class)) #"(pNat I /\ pNat K) /\ ms K = L -> ms (pAdd I K) = pAdd I L" (proof (by lia :cert ((0 1)))))
		(theorem F blo_there ((O I K class)) #"(pNat O /\ pNat I) /\ pNat K -> pAdd (pAdd O I) K = pAdd O (pAdd I K)" (proof (by lia)))
		(theorem F blo_step ((V M O I H A K L class) (hK "pNat K") (hL "ms K = L"))
			#"(blo_has V M O (pAdd I K) H /\ (pNat O /\ pNat I)) /\ (pr (pAdd (pAdd O I) K) A e. M /\ abs_ob V (pAdd I K) A) -> blo_has V M O (pAdd I L) H"
			`(mpbid ,(congr 'congr_blo_has same same same `(Lsyl blo_next (iand (iand ,(on 'anl 'anr 'anr) (La1i hK)) (La1i hL))) same)
				(Lsyl blo_more1 (iand (iand anll (sylc pAddNat ,(on 'anl 'anr 'anr) (La1i hK)))
					(iand (Lmpd anrl (Lsyl xElL (Lsyl xEq1 (Lsyl blo_there (iand anlr (La1i hK)))))) anrr)))))

		# --The octets of a word that was stored
		(theorem F blo_ltEight ((I N class)) #"(pNat I /\ pNat N) /\ (paLT I N /\ ~ paLT u8 N) -> paLT I u8" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blo_octetAt ((M Q N X I B class)) #"blm_low M Q N X /\ ((pNat I /\ pNat N) /\ (paLT I N /\ ~ paLT u8 N)) -> p4Q_o X I B -> pr (pAdd Q I) B e. M"
			(let* ((is '(Lsyl anr (Lsyl anl (Lsyl anl anr)))) (oct '(Lsyl anr anr)) (fin `(Lsyl (Lsyl anr anl) (Lsyl p4Q_octF ,oct))) (below (λ (p) `(iand ,fin (mpbird (Lsyl word_ltCongL ,is) ,p)))))
				(named `(!! opsElim x (!! opsElim i (!! opsElim b (exp
					(Lmpd (Lmpd (iand ,(below (on 'anl 'anr 'anr 'anl)) (mpbird (Lsyl xLeAt (Lsyl anl (Lsyl anl (Lsyl anl anr)))) (iand ,(below `(Lsyl blo_ltEight ,(on 'anl 'anr))) ,oct)))
							(Lsyl (!! eal b) (Lsyl (!! eal i) ,(on 'anl 'anl))))
						(Lsyl xElL (sylc xPairEq (Lsyl Taddeq2 ,is) (Lsyl anr (Lsyl anl anr))))))))))))
		(define (digit x) (str "(pNat " x #" /\ paLT " x " word_mod8)"))
		(define (index-is k p) `(mpbid (Lsyl p4Q_oC (iand (iand (La1i mEqId) (La1i ,(bkM-suc (- k 1)))) (La1i mEqId))) ,p))
		(theorem F blo_fourAt ((A B C D class)) (str "(" (digit "A") #" /\ " (digit "B") #") /\ (" (digit "C") #" /\ " (digit "D") ") -> "
				#"(p4Q_o (blo_four A B C D) mz A /\ p4Q_o (blo_four A B C D) u1 B) /\ (p4Q_o (blo_four A B C D) u2 C /\ p4Q_o (blo_four A B C D) (Tb1 u1) D)")
			(let* ((a (on 'anl 'anl)) (b (on 'anl 'anr)) (c (on 'anr 'anl)) (d (on 'anr 'anr)) (n3 (fst d)) (n2 `(wrLe_digitNat ,(fst c) ,n3)) (n1 `(wrLe_digitNat ,(fst b) ,n2))
					(up (λ (k p x) (index-is k `(sylc p4Q_oS ,p ,x)))))
				`(iand (iand (sylc p4Q_o0 ,a ,n1) ,(up 1 `(sylc p4Q_o0 ,b ,n2) a))
					(iand ,(up 2 (up 1 `(sylc p4Q_o0 ,c ,n3) b) a) ,(up 3 (up 2 (up 1 `(Lsyl p4Q_o7 ,d) c) b) a)))))
		# one of 3, as abl_raw3 has it
		(theorem F pub blo_more3 ((V M O I H A B C class))
			(str #"((blo_has V M O I H /\ (pNat O /\ pNat I)) /\ blm_low M (pAdd O I) (Tb1 u1) (blo_four A B C mz)) /\ "
				#"(abs_ob V (pAdd I mz) A /\ (abs_ob V (pAdd I u1) B /\ abs_ob V (pAdd I u2) C)) -> blo_has V M O (pAdd I (Tb1 u1)) H")
			(let* ((obs (list (on 'anr 'anl) (on 'anr 'anr 'anl) (on 'anr 'anr 'anr))) (digs (map snd obs)) (nats (on 'anl 'anl 'anr))
					(four `(Lsyl blo_fourAt (iand (iand ,(list-ref digs 0) ,(list-ref digs 1)) (iand ,(list-ref digs 2) (La1i (iani pZeroNat ,(bkM-lt 0 256)))))))
					(ats (list (fst (fst four)) (snd (fst four)) (fst (snd four)))))
				(let loop ((k 0) (has `(mpbid ,(congr 'congr_blo_has same same same `(Lsyl blm_zero ,(snd nats)) same) ,(on 'anl 'anl 'anl))))
					(if (= k 3) has
						(loop (+ k 1) `(Lsyl (blo_step ,(bkM-nat k) ,(bkM-suc k)) (iand (iand ,has ,nats)
							(iand (Lmpd ,(list-ref ats k) (Lsyl blo_octetAt (iand ,(on 'anl 'anr) (La1i (iani (iani ,(bkM-nat k) ,(bkM-nat 3)) (iani ,(bkM-lt k 3) ,(le 3 8))))))) ,(list-ref obs k)))))))))
		# an instruction of 4 octets, as abl_raw4 has it
		(theorem F pub blo_more4 ((V M O I H A B C D class))
			(str #"((blo_has V M O I H /\ (pNat O /\ pNat I)) /\ blm_low M (pAdd O I) u4 (blo_four A B C D)) /\ "
				#"(abs_ob V (pAdd I mz) A /\ (abs_ob V (pAdd I u1) B /\ (abs_ob V (pAdd I u2) C /\ abs_ob V (pAdd I (Tb1 u1)) D))) -> blo_has V M O (pAdd I u4) H")
			(let* ((obs (list (on 'anr 'anl) (on 'anr 'anr 'anl) (on 'anr 'anr 'anr 'anl) (on 'anr 'anr 'anr 'anr))) (digs (map snd obs)) (nats (on 'anl 'anl 'anr))
					(four `(Lsyl blo_fourAt (iand (iand ,(list-ref digs 0) ,(list-ref digs 1)) (iand ,(list-ref digs 2) ,(list-ref digs 3)))))
					(ats (list (fst (fst four)) (snd (fst four)) (fst (snd four)) (snd (snd four)))))
				(let loop ((k 0) (has `(mpbid ,(congr 'congr_blo_has same same same `(Lsyl blm_zero ,(snd nats)) same) ,(on 'anl 'anl 'anl))))
					(if (= k 4) has
						(loop (+ k 1) `(Lsyl (blo_step ,(bkM-nat k) ,(bkM-suc k)) (iand (iand ,has ,nats)
							(iand (Lmpd ,(list-ref ats k) (Lsyl blo_octetAt (iand ,(on 'anl 'anr) (La1i (iani (iani ,(bkM-nat k) ,(bkM-nat 4)) (iani ,(bkM-lt k 4) ,(le 4 8))))))) ,(list-ref obs k)))))))))

		# --A hole at h is filled, by the end of an arm or at a label
		(def F blo_and ((H E class) (dummy h set)) class #"{h | h ec. H \/ h = E}")
		(theorem F blo_andAt ((H E class) (h set)) #"h ec. blo_and H E <-> h ec. H \/ h = E" (named '(!! mBeta x (oreqd xClel (Lsyl Teqeq1 (bi2i mSetEq))))))
		(theorem F blo_holeAnd ((H E J class) (bound h set)) #"blo_hole (blo_and H E) J -> blo_hole H J \/ (~ paLT J E /\ paLT J (pAdd E u4))"
			`(!! eex h (Lmpd (Lsyl (bi1i blo_andAt) anl) (eord
				(exp (orld (Lsyl (!! iex h) (iand anr (Lsyl anr anl)))))
				(exp (orrd (iand (mpbid (noteqd (Lsyl ordLtCongR anr)) ,(on 'anl 'anr 'anl)) (mpbid (Lsyl ordLtCongR (Lsyl Taddeq1 anr)) ,(on 'anl 'anr 'anr)))))))))
		(def F blo_filled ((V M O E class) (dummy j b set)) wff #"A. j A. b ((~ paLT j E /\ paLT j (pAdd E u4)) -> abs_ob V j b -> pr (pAdd O j) b e. M)")
		(theorem F blo_holeMore ((H E J class) (bound h set)) #"blo_hole H J -> blo_hole (blo_and H E) J"
			'(!! eex h (Lsyl (!! iex h) (iand (Lsyl (bi2i blo_andAt) (orld anl)) anr))))
		(theorem F blo_gapAnd ((H E J class) (bound h set)) #"blo_gap (blo_and H E) J -> blo_gap H J \/ (~ paLT J E /\ paLT J (pAdd E u4))"
			'(eori (Lsyl (eori (orld orl) orr) (!! blo_holeAnd h)) (orld orr)))
		(theorem F blo_gapMore ((H E J class) (bound h set)) #"blo_gap H J -> blo_gap (blo_and H E) J" '(eori (orld (!! blo_holeMore h)) orr))
		(theorem F pub blo_fill ((V M O I H E class)) #"blo_text V M O I (blo_and H E) /\ blo_filled V M O E -> blo_text V M O I H"
			(named `(!! iald j (!! iald b (exp (casesd
				(exp (Lmpd anr (Lsyl (!! eal b) (Lsyl (!! eal j) ,(on 'anl 'anl 'anr)))))
				(exp (Lmpd (iand ,(on 'anl 'anr 'anl) (mtd ,(on 'anl 'anr 'anr) (exp (Lmpd (Lsyl (!! blo_gapAnd h) anr) (eord (La1i Lid) (exp (sylc absurd ,(on 'anl 'anl 'anr) anr)))))))
					(Lsyl (!! eal b) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl)))))))))))
))
