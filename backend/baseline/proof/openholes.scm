# The jump of a branch where its 1st arm starts: 2 octets, and a hole of 4 zeros for the distance, which waits for the end of the arm
(define-library (backend baseline proof openholes)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-suc)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) mps congr)
		(only (backend baseline proof walk) le)
		(prefix (only (backend baseline proof filled) F) backend/baseline/proof/filled:)
		(prefix (only (backend baseline proof armjump) F) backend/baseline/proof/armjump:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/openholes"))
		(import-unit F backend/baseline/proof/filled:F)
		(import-unit F backend/baseline/proof/armjump:F)
		(define str string-append)
		(define same '(La1i mEqId))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))

		# --4 octets of 0
		(theorem F blh_noOctets () "T. -> blo_four mz mz mz mz = mz" (proof (by lia)))
		(theorem F blh_fourEight ((I class)) #"pNat I /\ paLT I u4 -> paLT I u8" (proof (by lia :cert ((0 1)))))
		(theorem F blh_emptyLow ((M Q class) (bound j set)) "blm_low M Q u8 mz -> blh_empty M Q"
			(let* ((digit `(iani ,(bkM-nat 0) ,(bkM-lt 0 256))) (zeros `(Lsyl blo_fourAt (La1i (iani (iani ,digit ,digit) (iani ,digit ,digit)))))
					(zero (λ (k) `(mpbid (Lsyl p4Q_oC (iand (iand (La1i (ax_mp tru blh_noOctets)) ,same) ,same)) ,(apply pth (cons zeros (list-ref '((anl anl) (anl anr) (anr anl) (anr anr)) k)))))))
				(named `(!! iald j (exp (p4Q_case ,(on 'anr 'anl) (Lsyl blh_fourEight anr)
					,@(map (λ (k)
						(if (>= k 4) `(exp (sylc absurd (La1i ,(le 4 k)) (mpbid (Lsyl word_ltCongL anr) ,(on 'anl 'anr 'anr))))
							`(exp (mpbird ,(congr 'congr_wcel (congr 'congr_pr '(Lsyl Taddeq2 anr) same) same)
								(Lmpd ,(zero k) (Lsyl blo_octetAt (iand anll (La1i (iani (iani ,(bkM-nat k) ,(bkM-nat 8)) (iani ,(bkM-lt k 8) ,(le 8 8)))))))))))
						(iota 0 1 8))))))))

		# --1 more hole, at the end of what is written
		(theorem F blh_holeLast ((H E J class) (bound h set) (hE "xSet E")) #"~ paLT J E /\ paLT J (pAdd E u4) -> blo_hole (blo_and H E) J"
			(named `(!! abl_put h (La1i hE) (iand (Lsyl (bi2i blo_andAt) (orrd anr))
				(iand (mpbird (noteqd (Lsyl ordLtCongR anr)) anll) (mpbird (Lsyl ordLtCongR (Lsyl Taddeq1 anr)) anlr))))))
		(theorem F blh_lastLess ((E J class)) #"(pNat E /\ pNat J) /\ paLT J E -> paLT J (pAdd E u4)" (proof (by lia :cert ((0 1)))))
		(define last-given #"(blo_has V M O E H /\ (pNat O /\ pNat E)) /\ blh_empty M (pAdd O E)")
		(theorem F blh_openText ((V M O E H class) (bound h j b set) (hE "xSet E")) (str last-given " -> blo_text V M O (pAdd E u4) (blo_and H E)")
			(let ((hole (on 'anl 'anr 'anr)))
				(named `(!! iald j (!! iald b (exp (casesd
					(exp (Lmpd (iand (iand ,(on 'anl 'anr 'anl 'anl) anr) (mtd ,hole (La1i (!! blo_gapMore h))))
						(Lsyl (!! eal b) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl 'anl 'anl)))))
					(exp (sylc absurd ,hole (orld (Lsyl (!! blh_holeLast h hE) (iand anr ,(on 'anl 'anr 'anl 'anr)))))))))))))
		(theorem F blh_openBlank ((V M O E H class) (bound h i j set) (hE "xSet E")) (str last-given " -> blo_blank M O (pAdd E u4) (blo_and H E)")
			(let* ((nat-e (on 'anl 'anl 'anl 'anr 'anr)) (nat-j (on 'anl 'anr 'anl)) (old `(Lmpd (iand ,nat-j anr) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl 'anl 'anr))))
					(up1 (λ (p) `(Lsyl ,p anl))) (i-nat `(Lsyl indNatCv ,(on 'anr 'anl))) (i-sum (on 'anr 'anr)))
				(named `(!! iald j (exp (Lmpd (Lsyl (!! blo_holeAnd h) anrr) (eord
					(exp (iand (Lsyl blh_lastLess (iand (iand ,nat-e ,nat-j) ,(fst old))) ,(snd old)))
					(exp (iand anrr (Lmpd (Lsyl (!! blt_gap i) (iand (iand ,nat-e ,nat-j) anrl)) (!! opsElim i (exp
						(mpbid ,(congr 'congr_wcel (congr 'congr_pr `(Lsyl blr_holeAt (iand (iand (iand ,(up1 (on 'anl 'anl 'anl 'anr 'anl)) ,(up1 nat-e)) ,i-nat) ,i-sum)) same) same)
							(Lmpd (iand ,i-nat (Lsyl blr_holeLow (iand (iand (iand ,(up1 nat-e) ,i-nat) ,i-sum) ,(up1 'anrr))))
								(Lsyl (!! eal i) ,(up1 (on 'anl 'anl 'anr)))))))))))))))))
		(theorem F blh_openHole ((V M O E H class) (hE "xSet E")) (str last-given " -> blo_has V M O (pAdd E u4) (blo_and H E)")
			(named '(iand (!! blh_openText h j b hE) (!! blh_openBlank h i j hE))))
		# the 2 octets A and B in front of it
		(theorem F blh_jumpHas ((V M O I H A B class))
			(str #"((blo_has V M O I H /\ (pNat O /\ pNat I)) /\ blm_low M (pAdd O I) u2 (blo_four A B mz mz)) /\ (abs_ob V (pAdd I mz) A /\ abs_ob V (pAdd I u1) B) -> blo_has V M O (pAdd I u2) H")
			(let* ((obs (list (on 'anr 'anl) (on 'anr 'anr))) (digs (map snd obs)) (nats (on 'anl 'anl 'anr)) (zero `(La1i (iani ,(bkM-nat 0) ,(bkM-lt 0 256))))
					(four `(Lsyl blo_fourAt (iand (iand ,(car digs) ,(cadr digs)) (iand ,zero ,zero)))) (ats (list (fst (fst four)) (snd (fst four)))))
				(let loop ((k 0) (has `(mpbid ,(congr 'congr_blo_has same same same `(Lsyl blm_zero ,(snd nats)) same) ,(on 'anl 'anl 'anl))))
					(if (= k 2) has
						(loop (+ k 1) `(Lsyl (blo_step ,(bkM-nat k) ,(bkM-suc k)) (iand (iand ,has ,nats)
							(iand (Lmpd ,(list-ref ats k) (Lsyl blo_octetAt (iand ,(on 'anl 'anr) (La1i (iani (iani ,(bkM-nat k) ,(bkM-nat 2)) (iani ,(bkM-lt k 2) ,(le 2 8))))))) ,(list-ref obs k)))))))))
		(theorem F pub blh_opened ((V M O I H A B class))
			(str #"((blo_has V M O I H /\ (pNat O /\ pNat I)) /\ (blm_low M (pAdd O I) u2 (blo_four A B mz mz) /\ blh_empty M (pAdd O (pAdd I u2)))) /\ "
				#"(abs_ob V (pAdd I mz) A /\ abs_ob V (pAdd I u1) B) -> blo_has V M O (pAdd (pAdd I u2) u4) (blo_and H (pAdd I u2))")
			`(Lsyl (blh_openHole blm_addSet) (iand (iand (Lsyl blh_jumpHas (iand (iand ,(on 'anl 'anl) ,(on 'anl 'anr 'anl)) anr))
				(iand ,(on 'anl 'anl 'anr 'anl) (sylc pAddNat ,(on 'anl 'anl 'anr 'anr) ,(n 2)))) ,(on 'anl 'anr 'anr))))

		# --What is to come behind all places that wait is as in the whole ELF
		(theorem F pub blt_owedText ((V Vf Ls Z K I P E L class))
			#"blt_owed V Vf Ls Z K I /\ ((pNat I /\ pNat P) /\ ~ paLT P I) -> abl_text Vf E L P mz -> abl_text V E L P mz"
			(let ((ends (on 'anl 'anl 'anr)) (more `(sylc pAddNat (La1i pZeroNat) ,(on 'anr 'anl))))
				(named `(exp (iand ,(on 'anr 'anl) (iand
					(Lmpd ,(on 'anr 'anr 'anl) (Lsyl (!! alimd j (exp (exp (Lsyl (!! blt_owedBack j1 b p u a) (iand
						(iand ,(on 'anl 'anl 'anl) (iand (iand ,(pth ends 'anl 'anl) (sylc pAddNat ,(pth ends 'anl 'anr) ,more)) (Lsyl blt_moreEnd (iand ,ends ,more))))
						(Lmpd anr ,(on 'anl 'anr))))))) anl))
					,(on 'anr 'anr 'anr)))))))

		# --The jump in the ELF
		(define fifteen
			(let loop ((k 1) (nat '(ax_mp sx_isNat_Z sx_isNat_B1)) (is '(mEqTr (ax_mp sx_isNat_Z natv_B1) (ax_mp natv_Z Tb1eq))))
				(if (= k 4) is (loop (+ k 1) `(ax_mp ,nat sx_isNat_B1) `(mEqTr (ax_mp ,nat natv_B1) (ax_mp ,is Tb1eq))))))
		(theorem F blh_textC ((V E L I M class)) "I = M -> (abl_text V E L I mz <-> abl_text V E L M mz)" (proof (by congr)))
		(theorem F blr_sixUp ((I M L class)) #"((pNat I /\ pNat M) /\ pNat L) /\ pAdd (pAdd I mz) L = M -> ~ paLT M I" (proof (by lia :cert ((0 1)))))
		(define fork #"((blt_text V Ls X I M /\ blt_text V Ls (blt_jcc J U) M C) /\ (sx_isNat U /\ pAdd C (natv U) = N))")
		(theorem F pub blr_forkTwo ((V Ls X J I C N M U class))
			(str "(" fork #" /\ (ws_isSet Ls /\ ws_isSet sx_Nil)) /\ paLT N " (number-text (expt 2 32)) #" -> ((abs_ob V (pAdd M mz) " (number-text 15) #" /\ abs_ob V (pAdd M u1) (natv J)) /\ ~ paLT M I) /\ "
				#"((pAdd (pAdd M u2) u4 = C /\ sx_isList abs_ins sx_Nil) /\ abl_text V C (ab_puts sx_Nil Ls sx_Nil) C mz)")
			(let* ((t1 (on 'anl 'anl 'anl 'anl)) (t2 (on 'anl 'anl 'anl 'anr)) (sets (on 'anl 'anr)) (nat-m (pth t2 'anl 'anl 'anl))
					(nat-u (on 'anl 'anl 'anr 'anl)) (nat-d `(Lsyl natvNat ,nat-u)) (sum (on 'anl 'anl 'anr 'anr))
					(raw `(Lsyl abl_raw2 (iand (iand ,nat-m (iand ,(pth t2 'anl 'anr) ,sets)) ,(snd t2))))
					(less `(Lsyl blr_distanceLess (iand (iand (iand ,(pth t2 'anl 'anl 'anr) ,nat-d) ,sum) anr)))
					(four `(Lsyl blt_textFour (iand (iand (iand (sylc pAddNat ,nat-m ,(n 2)) (iand ,(fst (snd raw)) ,sets)) (Lsyl abl_textOn (iand (iand ,nat-m ,(n 2)) ,(snd (snd raw)))))
						(iand ,nat-u (iand ,nat-d ,(mps 'word_remSmall (n (expt 2 32)) nat-d less))))))
					(end (pth four 'anr 'anr 'anr 'anr))
					(none `(mEqTrd (Lsyl natvEq (Lsyl list_lenEq (sylc abs_oxPutsN ,(fst sets) ,(snd sets)))) (mEqTrd (Lsyl natvEq (La1i abs_lenNil)) (La1i natv_Z))))
					(six `(sylc pAddNat (sylc pAddNat ,nat-m ,(n 2)) ,(n 4)))
					(is `(mEqTrd (mEqTrd (Lsyl blm_zero ,six) (Lsyl blm_zero (sylc pAddNat ,six ,(n 0)))) (mEqTrd (sylc pAddEq ,same (opsSym ,none)) ,end)))
					(len `(Lsyl natvNat (sylc list_lenTy ,(pth t1 'anr 'anl) (La1i abs_byteSized)))))
				`(iand (iand (iand (mpbid ,(congr 'congr_abs_ob same same `(La1i ,fifteen)) ,(pth raw 'anl 'anl)) ,(pth raw 'anl 'anr))
						(Lsyl blr_sixUp (iand (iand (iand ,(pth t1 'anl 'anl 'anl) ,nat-m) ,len) ,(pth t1 'anr 'anr 'anr))))
					(iand (iand ,is ,(pth four 'anr 'anl 'anl)) (mpbid (Lsyl blh_textC ,is) ,(snd (snd four)))))))
))
