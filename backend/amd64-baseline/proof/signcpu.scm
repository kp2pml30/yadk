# The CPU's numbers with a sign are the bottom's of 64 bits
(define-library (backend amd64-baseline proof signcpu)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth same)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(prefix (only (backend amd64-bootstrap proof sim signs) F) backend/amd64-bootstrap/proof/sim/signs:)
		(prefix (only (backend amd64-bootstrap proof tailarith) F) backend/amd64-bootstrap/proof/tailarith:)
		(prefix (only (backend amd64-baseline proof jumpar) F) backend/amd64-baseline/proof/jumpar:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/signcpu"))
		(import-unit F backend/amd64-bootstrap/proof/sim/signs:F)
		(import-unit F backend/amd64-bootstrap/proof/tailarith:F)
		(import-unit F backend/amd64-baseline/proof/jumpar:F)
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

		# -- 2^64, and the highest bit

		(theorem F abl_twiceLow ((X class)) #"pNat X /\ paLT X u8000000000000000 -> paLT (pAdd X X) word_mod64" (proof (by lia :cert ((0 2)))))
		(theorem F abl_twiceHigh ((X class)) #"pNat X /\ ~ paLT X u8000000000000000 -> ~ paLT (pAdd X X) word_mod64" (proof (by lia :cert ((0 2)))))
		(theorem F abl_to64 ((A class)) #"paLT A (pow2 u40) <-> paLT A word_mod64" '(ax_mp abp_pow64 ordLtCongR))
		(theorem F pub abl_negIs ((X class)) #"pNat X -> (cpu_neg X <-> yb_neg u40 X)"
			'(noteqd (bitrd (ibid (exp abl_twiceLow) (casesd (exp (a1d anr)) (exp (exp (sylc absurd (Lsyl abl_twiceHigh anl) anr)))))
				(La1i (bicom abl_to64)))))
		(theorem F pub abl_wordBits ((X class)) #"x_word X -> yb_bits u40 X" '(iand (La1i abw_range64) (iand anl (mpbird (La1i abl_to64) anr))))
		(theorem F pub abl_bitsWord64 ((X class)) #"yb_bits u40 X -> x_word X" '(iand anrl (mpbid (La1i abl_to64) anrr)))
		(theorem F abl_sucSwap ((A B class)) #"pNat A /\ pNat B -> pAdd (ms A) B = pAdd (ms B) A" (proof (by lia)))
		(theorem F abl_someDiff ((A B class) (bound d set)) #"(pNat A /\ pNat B) /\ ~ paLT A B -> E. d (pNat d /\ pAdd d B = A)"
			(split 'abw_notLess
				(put 'd '(La1i pZeroNat) `(iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat)) ,(tr '(Lsyl Taddeq1 anr) '(Dadd01 (Lsyl anlr anll)) 'anlr)))
				(cases-ex 'anr '(e) (let* ((e (natv '(Lsyl anl anr))) (b '(Lsyl anlr anll)))
					(put 'd `(Lsyl pSuccNat ,e) `(iand (mpbird (Lsyl bNatCong anr) (Lsyl (Lsyl pSuccNat ,e) anl))
						,(tr '(Lsyl Taddeq1 anr) `(Lsyl ,(tr `(Lsyl abl_sucSwap (iand ,e ,b)) '(Lsyl anr anr)) anl))))))))

		# -- MOVSXD

		(theorem F abl_low32 ((T class)) #"pNat T /\ paLT T u80000000 -> paLT (pAdd T T) u100000000" (proof (by lia :cert ((0 2)))))
		(theorem F abl_high32 ((T class)) #"pNat T /\ ~ paLT T u80000000 -> ~ paLT (pAdd T T) u100000000" (proof (by lia :cert ((0 2)))))
		(theorem F abl_half32 () #"u100000000 = pAdd u80000000 u80000000" (proof (by lia)))
		(define (pow-double n p)
			`(Teqtr (word_powAdd ,(bkM-nat 2) ,(bkM-nat n) ,(bkM-nat n))
				(Teqtr (Tmuleq1 ,p) (Teqtr (Tmuleq2 ,p) ,(bkM-mul (expt 2 n) (expt 2 n))))))
		(theorem F abl_pow32 () #"pow2 u20 = u100000000" (fold (λ (p n) (pow-double n p)) 'abp_pow1 '(1 2 4 8 16)))
		(theorem F abl_to32 ((A class)) #"paLT A (pow2 u20) <-> paLT A u100000000" '(ax_mp abl_pow32 ordLtCongR))
		(theorem F pub abl_sxWide ((T X class)) #"pNat T /\ cpu_sx T u80000000 X -> abp_wideOf u20 T X"
			(split 'anr
				'(iand (mpbird (Lsyl bNatCong (Lsyl anr anr)) anll) (orld (iand
					(Lsyl notnot1 (mpbird (La1i abl_to32) (Lsyl abl_low32 (iand anll anrl)))) anrr)))
				`(iand (Lsyl abl_sumNat (iand anll anrr)) (orrd (iand
					(mtbird (La1i abl_to32) (Lsyl abl_high32 (iand anll anrl)))
					,(tr '(Lsyl Taddeq2 (La1i (mEqTr abl_pow32 abl_half32))) 'anrr `(Lsyl Taddeq2 ,to64)))))))

		# -- SAR

		(theorem F abl_sarDiv ((U V T C class)) #"pNat C /\ ((pNat V /\ (pNat T /\ paLT T (a64_pow2 C))) /\ U = pAdd (pMul V (a64_pow2 C)) T) -> word_div U (pow2 C) V"
			(let ((p2 '(Lsyl abp_pow2Eq anl)))
				`(Lsyl abw_divI (iand ,(pth 'anr 'anl 'anr 'anl) (iand (mpbid (Lsyl ordLtCongR ,p2) ,(pth 'anr 'anl 'anr 'anr))
					(opsSym ,(tr 'anrr `(Lsyl Taddeq1 (Lsyl Tmuleq2 ,p2)))))))))
		(theorem F abl_sarFlip ((X U class)) #"(pNat X /\ pNat U) /\ ms (pAdd X U) = word_mod64 -> pAdd (ms X) U = pow2 u40" (tr '(DaddS1 anll anlr) 'anr to64))
		(theorem F abl_sarBack ((X U class)) #"(pNat X /\ pNat U) /\ pAdd (ms X) U = pow2 u40 -> ms (pAdd X U) = word_mod64"
			(tr '(opsSym (DaddS1 anll anlr)) 'anr '(La1i abp_pow64)))
		(theorem F abl_pow2Nat ((C class)) #"pNat (a64_pow2 C)" (with-dummies (a b c) 'pTheNat))
		(theorem F abl_wrapNat ((X class)) #"pNat (a64_wrap X)" (with-dummies (a) 'pTheNat))
		(theorem F abl_divCg ((A B K C D class)) #"A = C /\ B = D -> (word_div A K B <-> word_div C K D)" (proof (by congr)))
		(theorem F pub abl_sarTo ((X C Y class)) #"((pNat X /\ pNat Y) /\ pNat C) /\ cpu_sar X C Y -> yb_sar u40 C X Y"
			(let* ((div `(Lsyl abl_sarDiv (iand (Lsyl anlr ,(up 2)) (Lsyl anl anlr)))) (nx `(Lsyl anll (Lsyl anl ,(up 2)))) (ny `(Lsyl anlr (Lsyl anl ,(up 2))))
					(nv (pth 'anl 'anr 'anl 'anl 'anl)) (nt (pth 'anl 'anr 'anl 'anl 'anr 'anl))
					(nu `(mpbird (Lsyl bNatCong ,(pth 'anl 'anr 'anl 'anr)) (sylc pAddNat (sylc pMulNat ,nv (La1i abl_pow2Nat)) ,nt))))
				(cases-ex 'anr '(t u v)
					(split '(Lsyl anr anr)
						`(Lsyl abw_sarUp (orld (iand (mtbid (Lsyl abl_negIs ,nx) anrl)
							(mpbird (Lsyl abl_divCg (Lsyl anrr Lid)) ,div))))
						`(Lsyl (!! abw_sarI u v) (iand (mpbid (Lsyl abl_negIs ,nx) anrl) (iand
							(iand (iand ,nu ,nv) (iand (Lsyl abl_sarFlip (iand (iand ,nx ,nu) (Lsyl anrl anr))) (Lsyl abl_sarFlip (iand (iand ,ny ,nv) (Lsyl anrr anr))))) ,div)))))))
		(theorem F abl_sarPut ((X C Y class) (bound t u v set))
			#"((pNat v /\ (pNat t /\ paLT t (a64_pow2 C))) /\ u = pAdd (pMul v (a64_pow2 C)) t) /\ (~ cpu_neg X /\ (X = u /\ Y = v) \/ cpu_neg X /\ (ms (pAdd X u) = word_mod64 /\ ms (pAdd Y v) = word_mod64)) -> cpu_sar X C Y"
			(exs '(t u v) 'Lid))
		(theorem F pub abl_sarFrom ((X C Y class)) #"((pNat X /\ pNat Y) /\ pNat C) /\ yb_sar u40 C X Y -> cpu_sar X C Y"
			(let* ((g (λ (d) `(Lsyl anl ,(up d)))) (nx (λ (d) `(Lsyl anll ,(g d)))) (ny (λ (d) `(Lsyl anlr ,(g d)))) (p2 (λ (d) `(Lsyl abp_pow2Eq (Lsyl anr ,(g d)))))
					# from a proof of the rest T, in the context with it D deep
					(rest (λ (d at) `(iand ,(natv `(Lsyl anll ,at)) (mpbird (Lsyl ordLtCongR ,(p2 d)) (Lsyl anlr ,at)))))
					(sum (λ (d at) `(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq2 ,(p2 d))) (Lsyl anr ,at)))))
				(split '(Lsyl abw_sarCases anr)
					(cases-ex '(Lsyl anr anr) '(t)
						`(Lsyl (!! iex t) ,(put 'u (nx 2) (put 'v (ny 3) `(iand
							(iand (iand (mpbird (Lsyl bNatCong anr) ,(ny 4)) ,(rest 4 (at 2 0)))
								,(tr 'anlr `(opsSym (mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 anr)) ,(sum 4 (at 2 0))))))
							(orld (iand (mtbird (Lsyl abl_negIs ,(nx 4)) (Lsyl anrl ,(up 3))) (iand (opsSym anlr) (opsSym anr)))))))))
					(cases-ex '(Lsyl anr anr) '(u v) (cases-ex '(Lsyl anr anr) '(t)
						`(Lsyl (!! abl_sarPut t u v) (iand
							(iand (iand ,(pth 'anl 'anr 'anl 'anl 'anr) ,(rest 3 'anr)) (opsSym ,(sum 3 'anr)))
							(orrd (iand (mpbird (Lsyl abl_negIs ,(nx 3)) (Lsyl anrl ,(up 2)))
								(iand (Lsyl abl_sarBack (iand (iand ,(nx 3) ,(pth 'anl 'anr 'anl 'anl 'anl)) ,(pth 'anl 'anr 'anl 'anr 'anl)))
									(Lsyl abl_sarBack (iand (iand ,(ny 3) ,(pth 'anl 'anr 'anl 'anl 'anr)) ,(pth 'anl 'anr 'anl 'anr 'anr)))))))))))))

		# -- The comparison

		(def F local abl_bias ((A B class)) wff #"pNat B /\ (~ cpu_neg A /\ B = pAdd A u8000000000000000 \/ cpu_neg A /\ pAdd B u8000000000000000 = A)")
		(theorem F abl_biasLow ((A class)) #"pNat A /\ paLT A u8000000000000000 -> paLT (pAdd A u8000000000000000) word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F abl_biasSum ((A D class)) #"pNat D /\ pAdd D u8000000000000000 = A -> pAdd A u8000000000000000 = pAdd D word_mod64" (proof (by lia :cert ((0 -1)))))
		(theorem F abl_biasLt ((A D class)) #"(pNat D /\ pAdd D u8000000000000000 = A) /\ paLT A word_mod64 -> paLT D word_mod64" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abl_biasOf ((A class)) #"x_word A -> abl_bias A (a64_wrap (pAdd A u8000000000000000))"
			`(iand (La1i abl_wrapNat) (casesda
				(orrd (iand anr ,(cases-ex `(Lsyl (!! abl_someDiff d) (iand (iand anll ,(n (expt 2 63))) anr)) '(d)
					(tr `(Lsyl Taddeq1 ,(tr '(Lsyl bkM_wrapCong (Lsyl abl_biasSum anr)) `(sylc abp_wrapM anrl (Lsyl abl_biasLt (iand anr (Lsyl anlr anl)))))) 'anrr))))
				(orld (iand anr (sylc bkM_wrapId (sylc pAddNat anll ,(n (expt 2 63))) (Lsyl abl_biasLow (iand anll (Lsyl dne anr)))))))))
		(define two-nat #"((pNat A /\ pNat C) /\ (pNat P /\ pNat Q))")
		(theorem F abl_ltPP ((A C P Q class)) #"((pNat A /\ pNat C) /\ (pNat P /\ pNat Q)) /\ (P = pAdd A u8000000000000000 /\ Q = pAdd C u8000000000000000) -> paLT P Q -> paLT A C" (proof (by lia :cert ((0 -1) (2 1) (1 1)))))
		(theorem F abl_ltPP2 ((A C P Q class)) #"((pNat A /\ pNat C) /\ (pNat P /\ pNat Q)) /\ (P = pAdd A u8000000000000000 /\ Q = pAdd C u8000000000000000) -> paLT A C -> paLT P Q" (proof (by lia :cert ((0 1) (2 1) (1 -1)))))
		(theorem F abl_ltNN ((A C P Q class)) #"((pNat A /\ pNat C) /\ (pNat P /\ pNat Q)) /\ (pAdd P u8000000000000000 = A /\ pAdd Q u8000000000000000 = C) -> paLT P Q -> paLT A C" (proof (by lia :cert ((0 -1) (2 1) (1 1)))))
		(theorem F abl_ltNN2 ((A C P Q class)) #"((pNat A /\ pNat C) /\ (pNat P /\ pNat Q)) /\ (pAdd P u8000000000000000 = A /\ pAdd Q u8000000000000000 = C) -> paLT A C -> paLT P Q" (proof (by lia :cert ((0 1) (2 1) (1 -1)))))
		(theorem F abl_ltNP ((A C P Q class)) #"((pNat A /\ pNat C) /\ (pNat P /\ pNat Q)) /\ ((pAdd P u8000000000000000 = A /\ paLT A word_mod64) /\ Q = pAdd C u8000000000000000) -> paLT P Q" (proof (by lia :cert ((0 1) (2 1) (1 -1)))))
		(theorem F abl_ltPN ((A C P Q class)) #"((pNat A /\ pNat C) /\ (pNat P /\ pNat Q)) /\ (P = pAdd A u8000000000000000 /\ (pAdd Q u8000000000000000 = C /\ paLT C word_mod64)) -> ~ paLT P Q" (proof (by lia :cert ((1 1) (2 1) (0 -1)))))
		(theorem F abl_belowSame ((a c l wff)) #"(a <-> c) -> (l <-> (a /\ ~ c \/ (a <-> c) /\ l))"
			'(ibid (exp (orrd Lid)) (eord (exp (sylc absurd anrr (mpbid anl anrl))) (La1i anr))))
		(theorem F abl_belowNot ((a c l wff)) #"~ a /\ c -> ~ (a /\ ~ c \/ (a <-> c) /\ l)"
			'(inotda (Lmpd anr (eord (exp (sylc absurd (Lsyl anl anll) anrl)) (exp (sylc absurd (Lsyl anl anll) (mpbird anrl (Lsyl anr anll))))))))
		(theorem F abl_belowBy ((a b c d l wff)) #"(a <-> b) /\ (c <-> d) -> ((a /\ ~ c \/ (a <-> c) /\ l) <-> (b /\ ~ d \/ (b <-> d) /\ l))"
			'(oreqd (aneqd anl (noteqd anr)) (aneq1d (bieqd anl anr))))
		(theorem F abl_ltBias ((A C P Q class)) #"((x_word A /\ x_word C) /\ (abl_bias A P /\ abl_bias C Q)) -> (paLT P Q <-> (cpu_neg A /\ ~ cpu_neg C \/ (cpu_neg A <-> cpu_neg C) /\ paLT A C))"
			(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 2)))) (nats `(iand (iand ,(g 'anl 'anl 'anl) ,(g 'anl 'anr 'anl)) (iand ,(g 'anr 'anl 'anl) ,(g 'anr 'anr 'anl))))
					(eqs '(iand (Lsyl anr anlr) (Lsyl anr anr))) (na '(Lsyl anl anlr)) (nc '(Lsyl anl anr)) (iff (λ (a b) `(ibid (exp (Lsyl ,a (iand anl anr))) (exp ,b)))))
				(split (pth 'anr 'anl 'anr)
					(split `(Lsyl ,(pth 'anr 'anr 'anr) anl)
						`(bitrd (ibid (Lsyl abl_ltPP (iand ,nats ,eqs)) (Lsyl abl_ltPP2 (iand ,nats ,eqs))) (Lsyl abl_belowSame (binthd ,na ,nc)))
						`(binthd (Lsyl abl_ltPN (iand ,nats (iand (Lsyl anr anlr) (iand (Lsyl anr anr) ,(g 'anl 'anr 'anr))))) (Lsyl abl_belowNot (iand ,na ,nc))))
					(split `(Lsyl ,(pth 'anr 'anr 'anr) anl)
						`(bithd (Lsyl abl_ltNP (iand ,nats (iand (iand (Lsyl anr anlr) ,(g 'anl 'anl 'anr)) (Lsyl anr anr)))) (orld (iand ,na ,nc)))
						`(bitrd (ibid (Lsyl abl_ltNN (iand ,nats ,eqs)) (Lsyl abl_ltNN2 (iand ,nats ,eqs))) (Lsyl abl_belowSame (bithd ,na ,nc)))))))
		(theorem F pub abl_ltIs ((A C class)) #"x_word A /\ x_word C -> (cpu_signedLt A C <-> yb_below u40 A C)"
			'(bitrd (Lsyl abl_ltBias (iand Lid (iand (Lsyl abl_biasOf anl) (Lsyl abl_biasOf anr))))
				(Lsyl abl_belowBy (iand (Lsyl abl_negIs anll) (Lsyl abl_negIs anrl)))))
))
