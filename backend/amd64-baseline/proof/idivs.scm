# IDIV after CQO gives the quotient and the rest of 64 bits, and there is one but for the least number by -1
(define-library (backend amd64-baseline proof idivs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth same)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(prefix (only (backend amd64-baseline proof signcpu) F) backend/amd64-baseline/proof/signcpu:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/idivs"))
		(import-unit F backend/amd64-baseline/proof/signcpu:F)
		(define (st . xs) (apply string-append xs))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(foldr (λ (x e) `(!! eex ,x ,e)) `(Lcom12 (exp ,body)) xs))))
		(define (split p l r) `(Lmpd ,p (eorda ,l ,r)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (tr . ps) (fold (λ (acc p) (if acc `(mEqTrd ,acc ,p) p)) #f ps))
		(define (natv p) `(Lsyl indNatCv ,p))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define (exs xs p) (foldr (λ (x e) `(Lsyl (!! iex ,x) ,e)) p xs))
		(define to64 '(La1i (ax_mp abp_pow64 Teqcom)))

		# -- The number of 128 bits is that of rax

		(def F abl_fills ((A D class)) wff #"~ cpu_neg A /\ D = mz \/ cpu_neg A /\ ms D = word_mod64")
		(theorem F abl_highLow ((A D class)) #"(pNat D /\ pNat A) /\ (paLT A u8000000000000000 /\ D = mz) -> paLT (pAdd (pMul D word_mod64) A) (pMul u8000000000000000 word_mod64) /\ pAdd (pMul D word_mod64) A = A" (proof (by lia :cert (((0 18446744073709551616) (1 1)) ((0 18446744073709551616))))))
		(theorem F abl_highNot ((A D class)) #"(pNat D /\ pNat A) /\ (~ paLT A u8000000000000000 /\ ms D = word_mod64) -> ~ paLT (pAdd (pMul D word_mod64) A) (pMul u8000000000000000 word_mod64)" (proof (by lia :cert ((0 -18446744073709551616)))))
		(theorem F abl_highSum ((A D C class)) #"((pNat D /\ pNat A) /\ pNat C) /\ (ms D = word_mod64 /\ pAdd (pAdd (pMul D word_mod64) A) C = pAdd (pMul u8000000000000000 word_mod64) (pMul u8000000000000000 word_mod64)) -> pAdd A C = pAdd u8000000000000000 u8000000000000000" (proof (by lia :cert ((0 -18446744073709551616) (1 1)))))
		(theorem F abl_highBack ((A D C class)) #"((pNat D /\ pNat A) /\ pNat C) /\ (ms D = word_mod64 /\ pAdd A C = pAdd u8000000000000000 u8000000000000000) -> pAdd (pAdd (pMul D word_mod64) A) C = pAdd (pMul u8000000000000000 word_mod64) (pMul u8000000000000000 word_mod64)" (proof (by lia :cert ((0 18446744073709551616) (1 1)))))
		(theorem F abl_absWide ((A D C class))
			#"(pNat D /\ pNat A) /\ abl_fills A D -> (cpu_abs (pAdd (pMul D word_mod64) A) (pMul u8000000000000000 word_mod64) C <-> cpu_abs A u8000000000000000 C)"
			(let* ((nats '(Lsyl anl (Lsyl anl anl))) (lo '(Lsyl abl_highLow (iand anll (iand (Lsyl dne (Lsyl anl anr)) (Lsyl anr anr))))) (hi '(Lsyl abl_highNot (iand anll anr)))
					(sum (λ (lem) `(Lsyl ,lem (iand (iand ,nats (Lsyl anl anrr)) (iand (Lsyl anr anlr) (Lsyl anr anrr)))))))
				(split 'anr
					`(ibid
						(eord (exp (orld (iand (Lsyl dne (Lsyl anl anlr)) (mEqTrd anrr (Lsyl (Lsyl anr ,lo) anl))))) (exp (sylc absurd anrl (Lsyl (Lsyl anl ,lo) anl))))
						(eord (exp (orld (iand (Lsyl (Lsyl anl ,lo) anl) (mEqTrd anrr (opsSym (Lsyl (Lsyl anr ,lo) anl)))))) (exp (sylc absurd (Lsyl anl anlr) anrl))))
					`(ibid
						(eord (exp (sylc absurd (Lsyl ,hi anl) anrl)) (exp (orrd (iand (Lsyl anl anlr) (iand (Lsyl anl anrr) ,(sum 'abl_highSum))))))
						(eord (exp (sylc absurd (Lsyl anl anlr) anrl)) (exp (orrd (iand (Lsyl ,hi anl) (iand (Lsyl anl anrr) ,(sum 'abl_highBack))))))))))
		(theorem F abl_noNeg () #"~ cpu_neg mz" `(ax_mp ,(bkM-lt 0 (expt 2 63)) notnot1))
		(theorem F abl_mostNeg ((D class)) #"pNat D /\ ms D = word_mod64 -> ~ paLT D u8000000000000000" (proof (by lia :cert ((0 -1)))))
		(theorem F abl_negBy ((A B class)) #"A = B -> (cpu_neg A <-> cpu_neg B)" (proof (by congr)))
		(theorem F abl_fillNeg ((A D class)) #"pNat D /\ abl_fills A D -> (cpu_neg D <-> cpu_neg A)"
			(split 'anr
				'(binthd (mtbird (Lsyl abl_negBy (Lsyl anr anr)) (La1i abl_noNeg)) (Lsyl anl anr))
				'(bithd (Lsyl abl_mostNeg (iand anll (Lsyl anr anr))) (Lsyl anl anr))))

		(theorem F abl_half64 () #"pAdd u8000000000000000 u8000000000000000 = word_mod64" (proof (by lia)))
		(define whole '(La1i (mEqTr abl_half64 (ax_mp abp_pow64 Teqcom))))
		(theorem F abl_absIs ((X C class)) #"pNat X -> (cpu_abs X u8000000000000000 C <-> yb_abs u40 X C)"
			(let ((iff '(Lsyl abl_negIs anll)))
				`(ibid
					(exp ,(split 'anr
						`(iand (mpbird (Lsyl bNatCong (Lsyl anr anr)) anll) (orld (iand (mtbid ,iff (Lsyl notnot1 (Lsyl anl anr))) (Lsyl anr anr))))
						`(iand (Lsyl anl (Lsyl anr anr)) (orrd (iand (mpbid ,iff (Lsyl anl anr)) (mEqTrd (Lsyl anr (Lsyl anr anr)) ,whole))))))
					(exp ,(split 'anrr
						`(orld (iand (Lsyl dne (mtbird ,iff (Lsyl anl anr))) (Lsyl anr anr)))
						`(orrd (iand (mpbird ,iff (Lsyl anl anr)) (iand (Lsyl anrl anl) (mEqTrd (Lsyl anr anr) (opsSym ,whole))))))))))

		# -- The results as words

		(theorem F abl_halfWord ((V class)) #"pNat V /\ paLT V u8000000000000000 -> paLT V word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F abl_wrapRem ((X class)) #"pNat X -> paRem X word_mod64 (a64_wrap X)"
			(cases-ex (mps '(!! word_remTotal r) (n (expt 2 64)) `(La1i ,(bkM-lt 0 (expt 2 64))) 'Lid) '(r)
				`(mpbird (Lsyl abw_restBy (Lsyl bkM_wrapEq (iand ,(natv 'anrl) anrr))) anrr)))
		(theorem F abl_fitsOut ((V Z class) (P wff)) #"pNat V /\ cpu_fits P V Z -> x_word Z /\ yb_signed u40 P V Z"
			(split 'anr
				'(iand (iand (mpbird (Lsyl bNatCong (Lsyl anrr anr)) anll) (mpbird (Lsyl word_ltCongL (Lsyl anrr anr)) (Lsyl abl_halfWord (iand anll (Lsyl anrl anr)))))
					(orld (iand (Lsyl anl anr) (Lsyl anrr anr))))
				(let ((word (pth 'anr 'anr 'anr 'anl)))
					`(iand ,word (orrd (iand (Lsyl anl anr) (mpbird (La1i (ax_mp abp_pow64 abw_modBy))
						(mpbid (Lsyl abw_restBy ,(pth 'anr 'anr 'anr 'anr)) (Lsyl abl_wrapRem (sylc pAddNat anll (Lsyl anl ,word)))))))))))
		(theorem F abl_wrapNone ((V class)) #"V = mz -> a64_wrap (pAdd V mz) = mz"
			`(mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 Lid)) (La1i (mEqTr (ax_mp (Tadd0 pZeroNat) bkM_wrapCong) (ax_mp ,(bkM-lt 0 (expt 2 64)) (ax_mp pZeroNat bkM_wrapId))))))
		(theorem F abl_wrapWhole ((X class)) #"X = word_mod64 -> a64_wrap X = mz"
			`(mEqTrd (Lsyl bkM_wrapCong (mEqTrd Lid (La1i (ax_mp (Tadd01 ,(bkM-nat (expt 2 64))) Teqcom)))) (La1i (ax_mp ,(bkM-lt 0 (expt 2 64)) (ax_mp pZeroNat abp_wrapM)))))
		(theorem F abl_diffLess ((V D N class)) #"((pNat V /\ pNat D) /\ pNat N) /\ (paLT mz V /\ pAdd D V = N) -> paLT D N" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abl_halfLess ((V class)) #"pNat V /\ ~ paLT u8000000000000000 V -> paLT V word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F abl_lessNot ((R H class)) #"(pNat R /\ pNat H) /\ paLT R H -> ~ paLT H R" (proof (by lia :cert ((0 1)))))
		(theorem F abl_wordBy2 ((A B class)) #"A = B -> (x_word A <-> x_word B)" (proof (by congr)))
		(theorem F abl_fitsAny ((V class) (P wff) (bound z set)) #"pNat V /\ ((~ P -> paLT V u8000000000000000) /\ (P -> ~ paLT u8000000000000000 V)) -> E. z cpu_fits P V z"
			`(casesda
				(casesda
					,(put 'z '(La1i pZeroNat) `(orrd (iand (Lsyl anlr anl) (iand (Lmpd (Lsyl anlr anl) (Lsyl ,(pth 'anl 'anl 'anr 'anr) anl))
						(iand (mpbird (Lsyl abl_wordBy2 anr) (La1i (iani pZeroNat ,(bkM-lt 0 (expt 2 64)))))
							(mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq2 anr)) (Lsyl abl_wrapNone anlr)))))))
					,(cases-ex `(Lsyl (!! abl_someDiff d) (iand (iand ,(n (expt 2 64)) (Lsyl anll anl)) (Lsyl abl_lessNot (iand (iand (Lsyl anll anl) ,(n (expt 2 64)))
							(Lsyl abl_halfLess (iand (Lsyl anll anl) (Lmpd anlr ,(pth 'anl 'anl 'anr 'anr)))))))) '(d)
						(put 'z 'anrl `(orrd (iand (Lsyl anlr ,(up 2)) (iand (Lmpd (Lsyl anlr ,(up 2)) (Lsyl ,(pth 'anl 'anl 'anr 'anr) ,(up 2)))
							(iand (mpbird (Lsyl abl_wordBy2 anr) (iand (Lsyl anrl anl)
									(Lsyl abl_diffLess (iand (iand (iand (Lsyl anll ,(up 3)) (Lsyl anrl anl)) ,(n (expt 2 64))) (iand (sylc ordNonzero (Lsyl anll ,(up 3)) (Lsyl anr ,(up 2))) (Lsyl anrr anl))))))
								(Lsyl abl_wrapWhole ,(tr '(Lsyl Taddeq2 anr) '(Daddcom (Lsyl anll (Lsyl anl (Lsyl anl anl))) (Lsyl anrl anl)) '(Lsyl anrr anl))))))))))
				,(put 'z 'anll `(orld (iand anlr (iand (Lmpd anlr (Lsyl anrl (Lsyl anl anl))) anr))))))

		# -- The instruction's numbers

		(def F abl_idivs ((D A B L H class) (dummy m d q r set)) wff (st #"E. m E. d E. q E. r (((cpu_abs (pAdd (pMul D word_mod64) A) (pMul u8000000000000000 word_mod64) m /\ "
			#"cpu_abs B u8000000000000000 d) /\ ((pNat q /\ (pNat r /\ paLT r d)) /\ m = pAdd (pMul q d) r)) /\ (cpu_fits (~ (cpu_neg D <-> cpu_neg B)) q L /\ cpu_fits (cpu_neg D) r H))"))
		(def F abl_divided ((A B L H class) (dummy v r set)) wff (st #"E. v E. r (abp_parts u40 A B v r /\ ((x_word L /\ x_word H) /\ "
			#"(yb_signed u40 (~ (yb_neg u40 A <-> yb_neg u40 B)) v L /\ yb_signed u40 (yb_neg u40 A) r H)))"))
		(theorem F abl_signedBy ((V Z class) (P S wff)) #"(P <-> S) -> (yb_signed u40 P V Z <-> yb_signed u40 S V Z)" '(oreqd (aneq1d (noteqd Lid)) (aneq1d Lid)))
		(define ctx #"((x_word A /\ x_word B) /\ (pNat D /\ abl_fills A D))")
		(define (na p) `(Lsyl ,(pth 'anl 'anl 'anl) ,p)) (define (nb p) `(Lsyl ,(pth 'anl 'anr 'anl) ,p))
		(define (nd p) `(Lsyl anrl ,p)) (define (wide p) `(Lsyl abl_absWide (iand (iand ,(nd p) ,(na p)) (Lsyl anrr ,p))))
		(define (rest-neg p) `(bitrd (Lsyl abl_fillNeg (Lsyl anr ,p)) (Lsyl abl_negIs ,(na p))))
		(define (quo-neg p) `(noteqd (bieqd ,(rest-neg p) (Lsyl abl_negIs ,(nb p)))))
		(theorem F pub abl_idivOut ((D A B L H class)) (st ctx #" /\ abl_idivs D A B L H -> abl_divided A B L H")
			(let* ((g '(Lsyl anl anl)) (its (λ path (apply pth (cons 'anr path)))) (q (its 'anl 'anr 'anl 'anl)) (r (its 'anl 'anr 'anl 'anr 'anl))
					(lq `(Lsyl abl_fitsOut (iand ,q ,(its 'anr 'anl)))) (lr `(Lsyl abl_fitsOut (iand ,r ,(its 'anr 'anr)))))
				(cases-ex 'anr '(m d q r)
					(exs '(q r) `(iand
						(Lsyl (!! abp_partsI m d) (iand
							(iand (mpbid (bitrd ,(wide 'anll) (Lsyl abl_absIs ,(na 'anll))) ,(its 'anl 'anl 'anl)) (mpbid (Lsyl abl_absIs ,(nb 'anll)) ,(its 'anl 'anl 'anr)))
							,(its 'anl 'anr)))
						(iand (iand (Lsyl anl ,lq) (Lsyl anl ,lr))
							(iand (mpbid (Lsyl abl_signedBy ,(quo-neg 'anll)) (Lsyl anr ,lq)) (mpbid (Lsyl abl_signedBy ,(rest-neg 'anll)) (Lsyl anr ,lr)))))))))

		# -- There are such numbers

		(define four #"(((pNat Q /\ pNat R) /\ (pNat D /\ pNat C)) /\ (paLT R D /\ C = pAdd (pMul Q D) R))")
		(theorem F abl_quoLeast ((Q R C T class)) #"((pNat Q /\ pNat R) /\ pNat T) /\ C = pAdd (pAdd T Q) R -> ~ paLT C Q" (proof (by lia :cert ((0 -1)))))
		(theorem F abl_quoTwice ((Q R C T class)) #"((pNat Q /\ pNat R) /\ pNat T) /\ C = pAdd (pAdd (pAdd T Q) Q) R -> ~ paLT C (pAdd Q Q)" (proof (by lia :cert ((0 -1)))))
		(theorem F abl_sucSum ((R E D class)) #"(pNat R /\ pNat E) /\ pAdd (ms R) E = D -> D = ms (pAdd R E)" (proof (by lia :cert ((0 -1)))))
		(theorem F abl_quoBy ((Q D S R C class)) #"D = S -> (C = pAdd (pMul Q D) R <-> C = pAdd (pMul Q S) R)" (proof (by congr)))
		(theorem F abl_quoOne ((Q R S C class)) #"((pNat Q /\ pNat R) /\ pNat S) /\ C = pAdd (pMul Q (ms S)) R -> ~ paLT C Q"
			'(Lsyl abl_quoLeast (iand (iand anll (sylc pMulNat (Lsyl anl anll) anlr)) (mEqTrd anr (Lsyl Taddeq1 (DmulS2 (Lsyl anl anll) anlr))))))
		(theorem F abl_quoTwo ((Q R S C class)) #"((pNat Q /\ pNat R) /\ pNat S) /\ C = pAdd (pMul Q (ms (ms S))) R -> ~ paLT C (pAdd Q Q)"
			`(Lsyl abl_quoTwice (iand (iand anll (sylc pMulNat (Lsyl anl anll) anlr)) ,(tr 'anr
				'(Lsyl Taddeq1 (DmulS2 (Lsyl anl anll) (Lsyl pSuccNat anlr))) '(Lsyl Taddeq1 (Lsyl Taddeq1 (DmulS2 (Lsyl anl anll) anlr)))))))
		(theorem F abl_quoCases ((Q R D C class)) (st four #" -> ~ paLT C Q /\ (D = ms mz \/ ~ paLT C (pAdd Q Q))")
			(let* ((g (λ (d . path) `(Lsyl ,(apply pth path) ,(up d)))) (qr (λ (d) (g d 'anl 'anl))) (s `(sylc pAddNat ,(g 1 'anl 'anl 'anr) ,(natv 'anrl)))
					(suc `(Lsyl abl_sucSum (iand (iand ,(g 1 'anl 'anl 'anr) ,(natv 'anrl)) anrr))) (sum `(mpbid (Lsyl abl_quoBy ,suc) ,(g 1 'anr 'anr))))
				(cases-ex 'anrl '(e)
					`(iand (Lsyl abl_quoOne (iand (iand ,(qr 1) ,s) ,sum)) (casesda
						(orld (mEqTrd (Lsyl ,suc anl) (Lsyl Tsuceq anr)))
						(orrd ,(cases-ex `(sylc ordNonzero (Lsyl ,s anl) anr) '(f)
							`(Lsyl abl_quoTwo (iand (iand (Lsyl ,(qr 1) ,(up 2)) ,(natv 'anrl))
								(mpbid (Lsyl abl_quoBy (Lsyl Tsuceq (opsSym (Lsyl abw_oneLess (iand ,(natv 'anrl) anrr))))) (Lsyl ,sum ,(up 2))))))))))))
		(theorem F abl_absMostK ((A C class)) #"(pNat A /\ pNat C) /\ (~ paLT A u8000000000000000 /\ pAdd A C = pAdd u8000000000000000 u8000000000000000) -> ~ paLT u8000000000000000 C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abl_lowMost ((A C class)) #"pNat A /\ (paLT A u8000000000000000 /\ C = A) -> ~ paLT u8000000000000000 C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abl_absMost ((A C class)) #"pNat A /\ cpu_abs A u8000000000000000 C -> ~ paLT u8000000000000000 C"
			(split 'anr '(Lsyl abl_lowMost (iand anll anr)) '(Lsyl abl_absMostK (iand (iand anll (Lsyl anl anrr)) (iand anrl (Lsyl anr anrr))))))
		(theorem F abl_absLess ((A C class)) #"~ cpu_neg A /\ cpu_abs A u8000000000000000 C -> paLT C u8000000000000000"
			(split 'anr '(mpbird (Lsyl word_ltCongL anrr) anrl) '(sylc absurd anll anrl)))
		(theorem F abl_absNeg ((A C class)) #"cpu_neg A /\ cpu_abs A u8000000000000000 C -> pAdd A C = pAdd u8000000000000000 u8000000000000000"
			(split 'anr '(sylc absurd anll anrl) '(Lsyl anr anrr)))
		(theorem F abl_mostIs ((Q C class)) #"(pNat Q /\ pNat C) /\ (~ paLT C Q /\ (~ paLT u8000000000000000 C /\ ~ paLT Q u8000000000000000)) -> ~ paLT C u8000000000000000" (proof (by lia :cert ((2 1) (0 1)))))
		(theorem F abl_leastTwice ((A C class)) #"pNat A /\ (pAdd A C = pAdd u8000000000000000 u8000000000000000 /\ C = u8000000000000000) -> pAdd A A = word_mod64" (proof (by lia :cert ((0 2) (1 -2)))))
		(theorem F abl_lastOne ((B D class)) #"pNat B /\ (pAdd B D = pAdd u8000000000000000 u8000000000000000 /\ D = ms mz) -> ms B = word_mod64" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F abl_twiceMore ((Q C class)) #"(pNat Q /\ pNat C) /\ (~ paLT C (pAdd Q Q) /\ ~ paLT Q u8000000000000000) -> paLT u8000000000000000 C" (proof (by lia :cert ((0 1) (1 2)))))
		(theorem F abl_twiceLess ((Q C class)) #"(pNat Q /\ pNat C) /\ (~ paLT C (pAdd Q Q) /\ ~ paLT u8000000000000000 C) -> paLT Q u8000000000000000"
			'(casesda anr (sylc absurd (Lsyl anrr anl) (Lsyl abl_twiceMore (iand (Lsyl anl anl) (iand (Lsyl anrl anl) anr))))))
		(theorem F abl_mostTrans ((Q C H class)) #"((pNat Q /\ pNat C) /\ pNat H) /\ (~ paLT C Q /\ ~ paLT H C) -> ~ paLT H Q" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abl_leLess ((Q C H class)) #"((pNat Q /\ pNat C) /\ pNat H) /\ (~ paLT C Q /\ paLT C H) -> paLT Q H" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abl_lessLe ((R D H class)) #"((pNat R /\ pNat D) /\ pNat H) /\ (paLT R D /\ ~ paLT H D) -> paLT R H" (proof (by lia :cert ((0 1) (1 1)))))
		(define half63 (n (expt 2 63)))
		# both numbers are negative
		(theorem F abl_quoFits ((A B Q R C D class))
			(st #"((pNat A /\ pNat B) /\ (cpu_abs A u8000000000000000 C /\ cpu_abs B u8000000000000000 D)) /\ (" four #" /\ ((cpu_neg A /\ cpu_neg B) /\ ~ yb_overflows u40 A B)) -> paLT Q u8000000000000000")
			(let* ((g (λ (d . path) `(Lsyl ,(apply pth path) ,(up d)))) (na (λ (d) (g d 'anl 'anl 'anl))) (nb (λ (d) (g d 'anl 'anl 'anr)))
					(nq (λ (d) (g d 'anr 'anl 'anl 'anl 'anl))) (nc (λ (d) (g d 'anr 'anl 'anl 'anr 'anr)))
					(cases (λ (d) `(Lsyl abl_quoCases ,(g d 'anr 'anl)))) (most (λ (d) `(Lsyl abl_absMost (iand ,(na d) ,(g d 'anl 'anr 'anl)))))
					(sum (λ (d side) `(Lsyl abl_absNeg (iand ,(g d 'anr 'anr 'anl side) ,(g d 'anl 'anr side)))))
					(c-is `(Lsyl abw_antisym (iand (iand ,(nc 2) ,half63) (iand (Lsyl abl_mostIs (iand (iand ,(nq 2) ,(nc 2)) (iand (Lsyl anl ,(cases 2)) (iand ,(most 2) anr)))) ,(most 2))))))
				(split `(Lsyl anr ,(cases 0))
					`(casesda anr (sylc absurd ,(g 2 'anr 'anr 'anr) (iand
						(mEqTrd (Lsyl abl_leastTwice (iand ,(na 2) (iand ,(sum 2 'anl) ,c-is))) ,to64)
						(mEqTrd (Lsyl abl_lastOne (iand ,(nb 2) (iand ,(sum 2 'anr) anlr))) ,to64))))
					`(Lsyl abl_twiceLess (iand (iand ,(nq 1) ,(nc 1)) (iand anr ,(most 1)))))))
		(def F abl_idivAny ((D A B class) (dummy l h set)) wff #"E. l E. h abl_idivs D A B l h")
		(theorem F abl_idivPut ((D A B class) (bound c d q r l h set))
			(st #"((cpu_abs (pAdd (pMul D word_mod64) A) (pMul u8000000000000000 word_mod64) c /\ cpu_abs B u8000000000000000 d) /\ ((pNat q /\ (pNat r /\ paLT r d)) /\ c = pAdd (pMul q d) r)) /\ "
				#"(cpu_fits (~ (cpu_neg D <-> cpu_neg B)) q l /\ cpu_fits (cpu_neg D) r h) -> abl_idivs D A B l h") (exs '(c d q r) 'Lid))
		(theorem F pub abl_idivIn ((D A B class) (bound q r set)) (st ctx #" /\ (abp_parts u40 A B q r /\ ~ yb_overflows u40 A B) -> abl_idivAny D A B")
			(let* ((x (λ (d) `(Lsyl anll ,(up d)))) (its (λ (d . path) `(Lsyl ,(apply pth (cons 'anr path)) ,(up d))))
					(ca (λ (d) `(mpbird (Lsyl abl_absIs ,(na (x d))) ,(its d 'anl 'anl)))) (cb (λ (d) `(mpbird (Lsyl abl_absIs ,(nb (x d))) ,(its d 'anl 'anr))))
					(nq (λ (d) (its d 'anr 'anl 'anl))) (nr (λ (d) (its d 'anr 'anl 'anr 'anl)))
					(nc (λ (d) (its d 'anl 'anl 'anl))) (nd2 (λ (d) (its d 'anl 'anr 'anl)))
					(facts (λ (d) `(iand (iand (iand ,(nq d) ,(nr d)) (iand ,(nd2 d) ,(nc d))) (iand ,(its d 'anr 'anl 'anr 'anr) ,(its d 'anr 'anr)))))
					(cases (λ (d) `(Lsyl abl_quoCases ,(facts d))))
					(same-neg `(mpbid (bieqd ,`(Lsyl abl_fillNeg (Lsyl anr ,(x 1))) biidd) (Lsyl dne anr)))
					(r-less (λ (d) `(Lsyl abl_lessLe (iand (iand (iand ,(nr d) ,(nd2 d)) ,half63) (iand ,(its d 'anr 'anl 'anr 'anr) (Lsyl abl_absMost (iand ,(nb (x d)) ,(cb d))))))))
					(fits-q `(Lsyl (!! abl_fitsAny l) (iand ,(nq 0) (iand
						(exp (casesda
							(Lsyl abl_quoFits (iand (iand (iand ,(na (x 2)) ,(nb (x 2))) (iand ,(ca 2) ,(cb 2)))
								(iand ,(facts 2) (iand (iand anr (mpbid (Lsyl ,same-neg anl) anr)) (Lsyl anrr (Lsyl anl ,(up 2)))))))
							(Lsyl abl_leLess (iand (iand (iand ,(nq 2) ,(nc 2)) ,half63) (iand (Lsyl anl ,(cases 2)) (Lsyl abl_absLess (iand anr ,(ca 2))))))))
						(a1d (Lsyl abl_mostTrans (iand (iand (iand ,(nq 0) ,(nc 0)) ,half63) (iand (Lsyl anl ,(cases 0)) (Lsyl abl_absMost (iand ,(na (x 0)) ,(ca 0)))))))))))
					(fits-r `(Lsyl (!! abl_fitsAny h) (iand ,(nr 0) (iand (a1d ,(r-less 0)) (a1d (Lsyl abl_lessNot (iand (iand ,(nr 0) ,half63) ,(r-less 0)))))))))
				(cases-ex 'anrl '(c d) (cases-ex fits-q '(l) (cases-ex `(Lsyl ,fits-r anl) '(h)
					(exs '(l h) `(Lsyl (!! abl_idivPut c d) (iand
						(iand (iand (mpbird ,(wide (x 2)) ,(ca 2)) ,(cb 2)) ,(its 2 'anr))
						(iand anlr anr)))))))))
))
