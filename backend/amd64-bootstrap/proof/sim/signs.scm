# Words of 32 bits with a sign in registers of 64: their numbers without the sign, quotients, rests and shifts
(define-library (backend amd64-bootstrap proof sim signs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth same)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt)
		(prefix (only (backend amd64-bootstrap proof sim wides) F) backend/amd64-bootstrap/proof/sim/wides:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/signs"))
		(import-unit F backend/amd64-bootstrap/proof/sim/wides:F)
		(define (st . xs) (apply string-append xs))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(foldr (λ (x e) `(!! eex ,x ,e)) `(Lcom12 (exp ,body)) xs))))
		(define (split p l r) `(Lmpd ,p (eorda ,l ,r)))
		(define pow '(La1i word_powNat))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (tr . ps) (fold (λ (acc p) (if acc `(mEqTrd ,acc ,p) p)) #f ps))
		(define (natv p) `(Lsyl indNatCv ,p))

		# -- 2^64 is a multiple of 2^W

		(theorem F abw_posC ((X Y class)) #"X = Y -> (paLT mz (word_pow u2 X) <-> paLT mz (word_pow u2 Y))" (proof (by congr)))
		(theorem F abw_posUp ((Q class)) #"pNat Q /\ paLT mz Q -> paLT mz (pMul Q u2)" (proof (by lia :cert ((0 1)))))
		(theorem F abw_powPos ((N class)) #"pNat N -> paLT mz (pow2 N)"
			`(!! interpInd x y abw_posC abw_posC abw_posC abw_posC
				(mpbir (ordLtCongR (ax_mp ,(bkM-nat 2) word_powZero)) (ax_mp pZeroNat ordLtSuccSelf))
				(exp (mpbird (Lsyl ordLtCongR (sylc word_powSucc ,(n 2) anl)) (Lsyl abw_posUp (iand ,pow anr))))))
		(theorem F abw_oneLess ((Q W class)) #"pNat W /\ pAdd (ms mz) W = Q -> ms W = Q" (proof (by lia :cert ((0 1)))))
		(theorem F abw_wholeBy ((K J P N class)) #"K = J -> (pAdd (pMul K P) P = N <-> pAdd (pMul J P) P = N)" (proof (by congr)))
		(def F local abw_whole ((P N class) (dummy k set)) wff #"E. k (finiteNat k /\ pAdd (pMul k P) P = N)")
		(theorem F abw_wholeI ((K P N class)) #"pNat K /\ pAdd (pMul K P) P = N -> abw_whole P N"
			`(!! opsUseNat k anl (Lsyl (!! iex k) (iand (Lsyl anl anr) (mpbird (Lsyl abw_wholeBy (Lsyl anr anr)) (Lsyl anr anl))))))
		(theorem F abw_wholeC ((W K N class)) #"W = K -> (abw_whole (pow2 W) N <-> abw_whole (pow2 K) N)" (proof (by congr)))
		(theorem F abw_noTimes ((P class)) #"pNat P -> pAdd (pMul mz P) P = P" '(mEqTrd (Lsyl Taddeq1 (Dmul01 Lid)) (Dadd01 Lid)))
		(theorem F abw_whole64 () #"abw_whole (pow2 u40) (pow2 u40)" '(ax_mp (iani pZeroNat (ax_mp word_powNat abw_noTimes)) abw_wholeI))
		(theorem F abw_twice32 () #"pMul (pow2 u20) (pow2 u20) = pow2 u40"
			`(mEqTr (ax_mp (ax_mp ,(bkM-nat 32) (ax_mp ,(bkM-nat 32) (ax_mp ,(bkM-nat 2) word_powAdd))) Teqcom) (ax_mp ,(bkM-add 32 32) word_powIdx)))
		(theorem F abw_whole32 () #"abw_whole (pow2 u20) (pow2 u40)"
			`(ax_mp (ax_mp ,(bkM-nat 32) abw_powPos) (!! eex w (Lsyl abw_wholeI (iand (Lsyl indNatCv anl) ,(tr
				`(opsSym (DmulS1 (Lsyl indNatCv anl) ,pow))
				'(Lsyl Tmuleq1 (Lsyl abw_oneLess (iand (Lsyl indNatCv anl) anr)))
				'(La1i abw_twice32)))))))
		(theorem F abw_wideWhole ((W class)) #"yb_wide W -> abw_whole (pow2 W) (pow2 u40)"
			'(eori (mpbird abw_wholeC (La1i abw_whole32)) (mpbird abw_wholeC (La1i abw_whole64))))
		(theorem F abw_geSum ((D P N class)) #"((pNat D /\ pNat P) /\ pNat N) /\ pAdd D P = N -> ~ paLT N P" (proof (by lia :cert ((0 1)))))
		(theorem F abw_wideLe ((W class)) #"yb_wide W -> ~ paLT (pow2 u40) (pow2 W)"
			(cases-ex 'abw_wideWhole '(k) `(Lsyl abw_geSum (iand (iand (iand (sylc pMulNat ,(natv '(Lsyl anl anr)) ,pow) ,pow) ,pow) (Lsyl anr anr)))))

		# -- The word A of 64 bits is X of W bits with its sign

		(def F abp_wideOf ((W X A class)) wff
			#"pNat A /\ (~ yb_neg W X /\ A = X \/ yb_neg W X /\ pAdd A (pow2 W) = pAdd X (pow2 u40))")
		(define of #"(yb_wide W /\ yb_bits W X) /\ abp_wideOf W X A")
		(define of-b #"(yb_wide W /\ yb_bits W Y) /\ abp_wideOf W Y B")
		(define nats #"((pNat X /\ pNat A) /\ (pNat P /\ pNat N)) /\ (paLT X P /\ ~ paLT N P)")
		# from a proof D of OF
		(define (w-of d) (pth d 'anl 'anl)) (define (nx-of d) (pth d 'anl 'anr 'anr 'anl)) (define (lx-of d) (pth d 'anl 'anr 'anr 'anr))
		(define (na-of d) (pth d 'anr 'anl)) (define (cases-of d) (pth d 'anr 'anr))
		(define (nats-of d) `(iand (iand (iand ,(nx-of d) ,(na-of d)) (iand ,pow ,pow)) (iand ,(lx-of d) (Lsyl abw_wideLe ,(w-of d)))))
		(define negs `(iand (Lsyl anl anr) (Lsyl anr anr)))
		(define not-neg '(Lsyl dne (Lsyl anl anr)))
		(theorem F abw_sameUp ((X A P N class)) (st nats #" /\ (paLT (pAdd X X) P /\ A = X) -> paLT A N /\ paLT (pAdd A A) N")
			(proof (by lia :cert (((0 1) (1 1) (2 1)) ((0 2) (3 1) (2 1))))))
		(theorem F abw_negUp ((X A P N class)) (st nats #" /\ (~ paLT (pAdd X X) P /\ pAdd A P = pAdd X N) -> paLT A N /\ ~ paLT (pAdd A A) N")
			(proof (by lia :cert (((0 1) (1 1)) ((0 -2) (3 1) (2 1))))))
		(theorem F abw_range64 () #"pNat u40 /\ paLT mz u40 /\ ~ paLT u40 u40" `(iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ax_mp ,(bkM-nat 64) ordIrrefl)))
		(theorem F pub abp_wideNeg ((W X A class)) (st of #" -> yb_bits u40 A /\ (yb_neg u40 A <-> yb_neg W X)")
			(let ((p (λ (lem pos) `(Lsyl ,lem (iand ,(nats-of (up 1)) (iand ,pos (Lsyl anr anr))))))
					(bits (λ (lt) `(iand (La1i abw_range64) (iand ,(na-of (up 1)) (Lsyl anl ,lt))))))
				(let ((lo (p 'abw_sameUp not-neg)) (hi (p 'abw_negUp '(Lsyl anl anr))))
					(split (cases-of 'Lid)
						`(iand ,(bits lo) (binthd (Lsyl notnot1 (Lsyl anr ,lo)) (Lsyl anl anr)))
						`(iand ,(bits hi) (bithd (Lsyl anr ,hi) (Lsyl anl anr)))))))
		(theorem F abw_absUp ((X A P N C class)) #"((pNat X /\ pNat A) /\ (pNat P /\ (pNat N /\ pNat C))) /\ (pAdd A P = pAdd X N /\ pAdd X C = P) -> pAdd A C = N"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub abp_wideAbs ((W X A C class)) (st #"(" of #") /\ yb_abs W X C -> yb_abs u40 A C")
			(let* ((w (up 1)) (nc (pth 'anr 'anl)) (iff (λ (d) `(Lsyl anr (Lsyl abp_wideNeg (Lsyl anl ,(up d))))))
					(no '(Lsyl anl anlr)) (yes '(Lsyl anl anr)))
				`(iand ,nc ,(split (cases-of w)
					(split '(Lsyl (Lsyl anr anr) anl)
						`(orld (iand (mtbird ,(iff 2) ,yes) (mEqTrd (Lsyl anr anr) (opsSym (Lsyl anr anlr)))))
						`(sylc absurd ,no ,yes))
					(split '(Lsyl (Lsyl anr anr) anl)
						`(sylc absurd ,yes ,no)
						`(orrd (iand (mpbird ,(iff 2) ,yes) (Lsyl abw_absUp (iand
							(iand (iand ,(nx-of `(Lsyl anl ,(up 2))) ,(na-of `(Lsyl anl ,(up 2)))) (iand ,pow (iand ,pow (Lsyl ,nc ,(up 2)))))
							(iand (Lsyl anr anlr) (Lsyl anr anr)))))))))))
		(theorem F abw_notLess ((A B class)) #"(pNat A /\ pNat B) /\ ~ paLT A B -> B = A \/ paLT B A" (proof (by lia :cert ((0 1)))))
		(theorem F abw_antisym ((A B class)) #"(pNat A /\ pNat B) /\ (~ paLT A B /\ ~ paLT B A) -> A = B"
			(split '(Lsyl abw_notLess (iand anl anrl)) '(opsSym anr) '(sylc absurd (Lsyl anrr anl) anr)))
		(theorem F abw_overNo ((X A P N class)) (st nats #" /\ (A = X /\ pAdd A A = N) -> ~ paLT (pAdd X X) P") (proof (by lia :cert ((3 1) (1 -1) (0 2)))))
		(theorem F abw_overLe ((X A P N class)) (st nats #" /\ ((~ paLT (pAdd X X) P /\ pAdd A P = pAdd X N) /\ pAdd A A = N) -> ~ paLT P N") (proof (by lia :cert ((0 -2) (1 1) (4 1)))))
		(theorem F abw_overSum ((X A P N class)) (st nats #" /\ ((pAdd A P = pAdd X N /\ pAdd A A = N) /\ N = P) -> pAdd X X = P") (proof (by lia :cert ((0 -2) (1 1) (2 -1)))))
		(theorem F abw_overUp ((X A P N class)) (st nats #" /\ ((~ paLT (pAdd X X) P /\ pAdd A P = pAdd X N) /\ pAdd A A = N) -> pAdd X X = P /\ N = P")
			(let ((same-as `(Lsyl abw_antisym (iand (iand ,(pth 'anl 'anl 'anr 'anr) ,(pth 'anl 'anl 'anr 'anl)) (iand (Lsyl anrr anl) abw_overLe)))))
				`(iand (Lsyl abw_overSum (iand anl (iand (iand (Lsyl anlr anr) anrr) ,same-as))) ,same-as)))
		(theorem F abw_lastNo ((X A P N class)) (st nats #" /\ ((paLT (pAdd X X) P /\ A = X) /\ (ms A = N /\ N = P)) -> ms X = P")
			(proof (by lia :cert ((2 1) (0 -1) (1 1)))))
		(theorem F abw_lastUp ((X A P N class)) (st nats #" /\ ((~ paLT (pAdd X X) P /\ pAdd A P = pAdd X N) /\ (ms A = N /\ N = P)) -> ms X = P")
			(proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F abw_wideHalf ((W X A class)) (st #"(" of #") /\ pAdd A A = pow2 u40 -> pAdd X X = pow2 W /\ pow2 u40 = pow2 W")
			(let ((h (λ (pos) `(iand ,(nats-of (up 2)) (iand (iand ,pos (Lsyl anr anr)) anlr)))))
				(split (cases-of (up 1))
					`(sylc absurd (Lsyl abw_overNo (iand ,(nats-of (up 2)) (iand (Lsyl anr anr) anlr))) ,not-neg)
					`(Lsyl abw_overUp ,(h '(Lsyl anl anr))))))
		(theorem F abw_wideLast ((W X A class)) (st #"(" of #") /\ (ms A = pow2 u40 /\ pow2 u40 = pow2 W) -> ms X = pow2 W")
			(let ((h (λ (pos) `(iand ,(nats-of (up 2)) (iand (iand ,pos (Lsyl anr anr)) anlr)))))
				(split (cases-of (up 1)) `(Lsyl abw_lastNo ,(h not-neg)) `(Lsyl abw_lastUp ,(h '(Lsyl anl anr))))))
		(theorem F pub abp_wideOver ((W X Y A B class)) (st #"((" of #") /\ (" of-b #")) /\ yb_overflows u40 A B -> yb_overflows W X Y")
			(let ((half '(Lsyl abw_wideHalf (iand anll (Lsyl anl anr)))))
				`(iand (Lsyl anl ,half) (Lsyl abw_wideLast (iand anlr (iand (Lsyl anr anr) (Lsyl anr ,half)))))))

		# -- Signed `<`

		(theorem F abw_ltUp ((X Y A B P N class)) #"(((pNat X /\ pNat A) /\ (pNat Y /\ pNat B)) /\ (pNat P /\ pNat N)) /\ (pAdd A P = pAdd X N /\ pAdd B P = pAdd Y N) -> paLT X Y -> paLT A B"
			(proof (by lia :cert ((0 1) (2 1) (1 -1)))))
		(theorem F abw_ltDown ((X Y A B P N class)) #"(((pNat X /\ pNat A) /\ (pNat Y /\ pNat B)) /\ (pNat P /\ pNat N)) /\ (pAdd A P = pAdd X N /\ pAdd B P = pAdd Y N) -> paLT A B -> paLT X Y"
			(proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F abw_belowBy ((p q s t a b wff)) #"((p <-> s) /\ (q <-> t)) /\ ((s <-> t) -> (a <-> b)) -> ((p /\ ~ q \/ (p <-> q) /\ a) <-> (s /\ ~ t \/ (s <-> t) /\ b))"
			(let ((p-s '(Lsyl anl anl)) (q-t '(Lsyl anr anl)))
				`(oreqd (aneqd ,p-s (noteqd ,q-t)) (bitrd (aneq1d (bieqd ,p-s ,q-t)) (Lsyl aneq2a anr)))))
		(theorem F abw_ltSame ((A B X Y class)) #"A = X /\ B = Y -> (paLT A B <-> paLT X Y)" (proof (by congr)))
		(theorem F pub abp_wideBelow ((W X Y A B class)) (st #"(" of #") /\ (" of-b #") -> (yb_below u40 A B <-> yb_below W X Y)")
			(let* ((a (λ (d) `(Lsyl anl ,(up d)))) (b (λ (d) `(Lsyl anr ,(up d)))) (iff-x (λ (i) `(Lsyl anr ,(at 3 i))))
					(nat8 `(iand (iand (iand ,(nx-of (a 3)) ,(na-of (a 3))) (iand ,(nx-of (b 3)) ,(na-of (b 3)))) (iand ,pow ,pow)))
					(eqs '(iand (Lsyl anr anlr) (Lsyl anr anr))))
				`(Lsyl abw_belowBy (iand (iand (Lsyl anr (Lsyl abp_wideNeg anl)) (Lsyl anr (Lsyl abp_wideNeg anr))) (exp
					,(split (cases-of (a 1))
						(split (cases-of (b 2))
							`(Lsyl abw_ltSame ,eqs)
							`(sylc absurd (Lsyl anl anlr) (mpbird ,(at 3 1) (Lsyl anl anr))))
						(split (cases-of (b 2))
							`(sylc absurd (Lsyl anl anr) (mpbid ,(at 3 1) (Lsyl anl anlr)))
							`(ibid (Lsyl abw_ltDown (iand ,nat8 ,eqs)) (Lsyl abw_ltUp (iand ,nat8 ,eqs))))))))))

		# -- The low W bits of a quotient or a rest with its sign

		(theorem F abw_plusSum ((S Q R M A class)) #"((pNat S /\ pNat Q) /\ pNat R) /\ (M = pAdd S Q /\ pAdd Q R = A) -> pAdd M R = pAdd S A" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abw_remPlus ((K A P R class)) #"(pNat K /\ (pNat P /\ pNat R)) /\ paRem A P R -> paRem (pAdd (pMul K P) A) P R"
			(let ((nk '(Lsyl anl (Lsyl anl anl))) (np '(Lsyl anrl (Lsyl anl anl))) (q (natv '(Lsyl anl anr))))
				(cases-ex '(Lsyl anr anr) '(q)
					`(Lsyl abw_remI (iand (sylc pAddNat ,nk ,q) (iand (Lsyl anl (Lsyl anr anl)) (Lsyl abw_plusSum (iand
						(iand (iand (sylc pMulNat ,nk ,np) (sylc pMulNat ,q ,np)) (Lsyl anrr (Lsyl anl anl)))
						(iand (Daddmul ,nk ,q ,np) (Lsyl anr anr))))))))))
		(theorem F abw_someAbove ((U P class)) #"(pNat U /\ pNat P) /\ paLT U P -> paLT mz P" (proof (by lia :cert ((0 1)))))
		# A and U differ by a multiple of P
		(theorem F abw_remCancel ((K L A U P class)) #"(((pNat K /\ pNat L) /\ (pNat A /\ pNat U)) /\ (pNat P /\ paLT U P)) /\ pAdd (pMul K P) A = pAdd (pMul L P) U -> paRem A P U"
			(let* ((g (λ (d . path) `(Lsyl ,(apply pth path) ,(up d)))) (np (λ (d) (g d 'anl 'anr 'anl))) (na (λ (d) (g d 'anl 'anl 'anr 'anl))) (nu (λ (d) (g d 'anl 'anl 'anr 'anr)))
					(r (natv '(Lsyl anl anr))))
				(cases-ex (mps '(!! word_remTotal r) (np 0) `(Lsyl abw_someAbove (iand (iand ,(nu 0) ,(np 0)) ,(g 0 'anl 'anr 'anr))) (na 0)) '(r)
					`(mpbid (Lsyl abw_restBy ,(mps 'word_remUnique (np 1) r (nu 1)
							`(Lsyl abw_remPlus (iand (iand ,(g 1 'anl 'anl 'anl 'anl) (iand ,(np 1) ,r)) (Lsyl anr anr)))
							`(Lsyl abw_remI (iand ,(g 1 'anl 'anl 'anl 'anr) (iand ,(g 1 'anl 'anr 'anr) (opsSym (Lsyl anr anl)))))))
						(Lsyl anr anr)))))
		(theorem F abw_timesWhole ((K L P N class)) #"((pNat K /\ pNat L) /\ pNat P) /\ pAdd (pMul K P) P = N -> pMul (pMul L (ms K)) P = pMul L N"
			(let ((nk (pth 'anl 'anl 'anl)) (nl (pth 'anl 'anl 'anr)) (np (pth 'anl 'anr)))
				(tr `(Dmulass ,nl (Lsyl pSuccNat ,nk) ,np) `(Lsyl Tmuleq2 ,(tr `(DmulS1 ,nk ,np) 'anr)))))
		(theorem F abw_remDown ((X P N class)) #"(pNat P /\ paLT mz P) /\ (abw_whole P N /\ paRem X N mz) -> paRem X P mz"
			(let ((k (natv '(Lsyl anl anlr))) (l (natv '(Lsyl anl anr))) (g (λ (p) `(Lsyl ,p (Lsyl anl ,(up 2))))))
				(cases-ex '(Lsyl anl anr) '(k) (cases-ex '(Lsyl (Lsyl anr (Lsyl anr anr)) anl) '(l)
					`(Lsyl abw_remI (iand (sylc pMulNat ,l (Lsyl pSuccNat ,k)) (iand ,(g 'anr)
						,(tr `(Lsyl Taddeq1 (Lsyl abw_timesWhole (iand (iand (iand ,k ,l) ,(g 'anl)) (Lsyl anr anlr)))) '(Lsyl anr anr)))))))))
		(theorem F abw_signSum ((V U L A B class)) #"(((pNat V /\ pNat U) /\ pNat L) /\ (pNat A /\ pNat B)) /\ (pAdd A mz = pAdd V U /\ pAdd B mz = pAdd V L) -> pAdd A L = pAdd B U" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F abw_remZero ((V U L P class)) #"(((pNat V /\ pNat U) /\ pNat L) /\ (pNat P /\ paLT U P)) /\ (paRem (pAdd V U) P mz /\ paRem (pAdd V L) P mz) -> paRem L P U"
			(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 2)))) (e (natv '(Lsyl anl anlr))) (f (natv '(Lsyl anl anr))) (np (g 'anl 'anr 'anl)))
				(cases-ex (pth 'anr 'anl 'anr) '(q) (cases-ex `(Lsyl ,(pth 'anr 'anr 'anr) anl) '(r)
					`(Lsyl abw_remCancel (iand (iand (iand (iand ,e ,f) (iand ,(g 'anl 'anl 'anr) ,(g 'anl 'anl 'anl 'anr))) ,(g 'anl 'anr))
						(Lsyl abw_signSum (iand (iand ,(g 'anl 'anl) (iand (sylc pMulNat ,e ,np) (sylc pMulNat ,f ,np))) (iand (Lsyl anr anlr) (Lsyl anr anr))))))))))
		(theorem F pub abp_signedLow ((W V U L class) (P wff))
			#"((yb_wide W /\ (pNat V /\ yb_bits W U)) /\ pNat L) /\ (yb_signed W P V U /\ yb_signed u40 P V L) -> paRem L (pow2 W) U"
			(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 2)))) (nu (g 'anl 'anl 'anr 'anr 'anr 'anl)) (lu (g 'anl 'anl 'anr 'anr 'anr 'anr)))
				(split '(Lsyl anl anr)
					(split '(Lsyl (Lsyl anr anr) anl)
						`(mpbird (Lsyl abw_remBy (mEqTrd (Lsyl anr anr) (opsSym (Lsyl anr anlr)))) ,(mps 'word_remSmall pow nu lu))
						'(sylc absurd (Lsyl anl anlr) (Lsyl anl anr)))
					(split '(Lsyl (Lsyl anr anr) anl)
						'(sylc absurd (Lsyl anl anr) (Lsyl anl anlr))
						`(Lsyl abw_remZero (iand (iand (iand (iand ,(g 'anl 'anl 'anr 'anl) ,nu) ,(g 'anl 'anr)) (iand ,pow ,lu)) (iand (Lsyl anr anlr)
							(Lsyl abw_remDown (iand (iand ,pow (Lsyl abw_someAbove (iand (iand ,nu ,pow) ,lu))) (iand (Lsyl abw_wideWhole ,(g 'anl 'anl 'anl)) (Lsyl anr anr)))))))))))

		# -- The quotient Q and the rest R without signs

		(def F abp_parts ((W X Y Q R class) (dummy c d set)) wff
			#"E. c E. d ((yb_abs W X c /\ yb_abs W Y d) /\ ((pNat Q /\ (pNat R /\ paLT R d)) /\ c = pAdd (pMul Q d) R))")
		(theorem F abp_partsI ((W X Y Q R class) (bound c d set))
			#"(yb_abs W X c /\ yb_abs W Y d) /\ ((pNat Q /\ (pNat R /\ paLT R d)) /\ c = pAdd (pMul Q d) R) -> abp_parts W X Y Q R" '(Lsyl (!! iex c) (!! iex d)))
		(def F abp_quosBy ((W X Y U class) (dummy v r set)) wff #"E. v E. r (abp_parts W X Y v r /\ yb_signed W (~ (yb_neg W X <-> yb_neg W Y)) v U)")
		(def F abp_restsBy ((W X Y U class) (dummy v r set)) wff #"E. v E. r (abp_parts W X Y v r /\ yb_signed W (yb_neg W X) r U)")
		(theorem F pub abp_quosParts ((W X Y U class)) #"yb_quos W X Y U -> abp_quosBy W X Y U"
			(cases-ex 'Lid '(c d v) (cases-ex (pth 'anr 'anr 'anl) '(r)
				`(Lsyl (!! iex v) (Lsyl (!! iex r) (iand
					(Lsyl (!! abp_partsI c d) (iand (Lsyl anl (Lsyl anl anlr)) (iand (iand (Lsyl anr (Lsyl anl anlr)) (iand ,(natv '(Lsyl anll anr)) (Lsyl anlr anr))) (opsSym (Lsyl anr anr)))))
					(Lsyl anr (Lsyl anr anlr))))))))
		(theorem F pub abp_restsParts ((W X Y U class)) #"yb_rests W X Y U -> abp_restsBy W X Y U"
			(cases-ex 'Lid '(c d r) (cases-ex (pth 'anr 'anr 'anl 'anr) '(v)
				`(Lsyl (!! iex v) (Lsyl (!! iex r) (iand
					(Lsyl (!! abp_partsI c d) (iand (Lsyl anl (Lsyl anl anlr)) (iand (iand ,(natv '(Lsyl anl anr)) (iand (Lsyl anr (Lsyl anl anlr)) (Lsyl anl (Lsyl anl (Lsyl anr anlr))))) (opsSym (Lsyl anr anr)))))
					(Lsyl anr (Lsyl anr anlr))))))))
		(theorem F pub abp_wideParts ((W X Y A B Q R class)) (st #"((" of #") /\ (" of-b #")) /\ abp_parts W X Y Q R -> abp_parts u40 A B Q R")
			(cases-ex 'anr '(c d)
				'(Lsyl (!! abp_partsI c d) (iand (iand (Lsyl abp_wideAbs (iand (Lsyl anl anll) (Lsyl anll anr))) (Lsyl abp_wideAbs (iand (Lsyl anr anll) (Lsyl anlr anr)))) (Lsyl anr anr)))))
		(theorem F pub abp_partsOne ((W A B Q R S T class)) #"(pNat A /\ pNat B) /\ (abp_parts W A B Q R /\ abp_parts W A B S T) -> Q = S /\ R = T"
			(let* ((one (λ path (apply pth (cons '(Lsyl anr anl) path)))) (two (λ path (apply pth (cons 'anr path))))
					(cs (mps 'abp_absOne `(Lsyl anll ,(up 2)) (one 'anl 'anl) (two 'anl 'anl))) (ds (mps 'abp_absOne `(Lsyl anlr ,(up 2)) (one 'anl 'anr) (two 'anl 'anr)))
					(nd (one 'anl 'anr 'anl)) (by (λ (c) `(Lsyl ,c (iand ,cs ,ds)))))
				(let ((div (λ (at) `(Lsyl abw_divI (iand ,(at 'anr 'anl 'anr 'anl) (iand ,(at 'anr 'anl 'anr 'anr) (opsSym ,(at 'anr 'anr)))))))
						(rem (λ (at) `(Lsyl abw_remI (iand ,(at 'anr 'anl 'anl) (iand ,(at 'anr 'anl 'anr 'anr) (opsSym ,(at 'anr 'anr))))))))
					(cases-ex 'anrl '(c d) (cases-ex '(Lsyl anrr anl) '(s t)
						`(iand
							(Lsyl abw_divOne (iand (iand ,nd (iand ,(one 'anr 'anl 'anl) ,(two 'anr 'anl 'anl))) (iand ,(div one) (mpbird ,(by 'abw_quoBy) ,(div two)))))
							,(mps 'word_remUnique nd (one 'anr 'anl 'anr 'anl) (two 'anr 'anl 'anr 'anl) (rem one) `(mpbird ,(by 'abw_remsBy) ,(rem two)))))))))

		# -- The arithmetic shift

		(def F local abw_sarOut ((W K A U Y class)) wff #"yb_bits u40 Y /\ (yb_sar u40 K A Y /\ paRem Y (pow2 W) U)")
		(theorem F abw_sarOutBy ((W K A U Y Z class)) #"Y = Z -> (abw_sarOut W K A U Y <-> abw_sarOut W K A U Z)" (proof (by congr)))
		(def F abp_sarBy ((W K A U class) (dummy y set)) wff #"E. y (yb_bits u40 y /\ (yb_sar u40 K A y /\ paRem y (pow2 W) U))")
		(theorem F abw_sarOutI ((W K A U Y class) (bound y set)) #"pNat Y /\ abw_sarOut W K A U Y -> abp_sarBy W K A U"
			`(!! opsUseNat y anl (Lsyl (!! iex y) (mpbird (Lsyl abw_sarOutBy (Lsyl anr anr)) (Lsyl anr anl)))))
		(theorem F abw_ltWide ((U P N class)) #"((pNat U /\ pNat P) /\ pNat N) /\ (paLT U P /\ ~ paLT N P) -> paLT U N" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abw_sarSums ((X A U P N D u v class))
			(st #"(((pNat X /\ pNat A) /\ (pNat U /\ pNat P)) /\ ((pNat N /\ pNat D) /\ (pNat u /\ pNat v))) /\ ((pAdd D P = N /\ pAdd A P = pAdd X N) /\ (pAdd (ms X) u = P /\ pAdd (ms U) v = P)) -> "
				#"paLT (pAdd D U) N /\ (pAdd (ms A) u = N /\ pAdd (ms (pAdd D U)) v = N)") (proof (by lia :cert (((3 1) (0 1)) (((1 1) (2 1)) ((0 1) (3 1)))))))
		(theorem F abw_sarUp ((W K X Z class)) #"~ yb_neg W X /\ word_div X (pow2 K) Z \/ yb_neg W X /\ abw_sarDown W K X Z -> yb_sar W K X Z" 'Lid)
		(theorem F abw_sarI ((W K X Z class) (bound u v set))
			#"yb_neg W X /\ (((pNat u /\ pNat v) /\ (pAdd (ms X) u = pow2 W /\ pAdd (ms Z) v = pow2 W)) /\ word_div u (pow2 K) v) -> yb_sar W K X Z"
			'(orrd (iand anl (Lsyl (!! iex u) (Lsyl (!! iex v) anr)))))
		(theorem F pub abp_wideSar ((W K X A U class) (bound y set))
			(st #"((" of #") /\ yb_bits W U) /\ yb_sar W K X U -> abp_sarBy W K A U")
			(let* ((h (λ (d) `(Lsyl anl (Lsyl anl ,(up d))))) (nu (λ (d) `(Lsyl ,(pth 'anl 'anr 'anr 'anl) ,(up d)))) (lu (λ (d) `(Lsyl ,(pth 'anl 'anr 'anr 'anr) ,(up d))))
					(iff (λ (d) `(Lsyl anr (Lsyl abp_wideNeg ,(h d))))) (bits (λ (n lt) `(iand (La1i abw_range64) (iand ,n ,lt)))))
				(split '(Lsyl abw_sarCases anr)
					(split (cases-of (h 1))
						`(Lsyl (!! abw_sarOutI y) (iand ,(nu 2) (iand
							,(bits (nu 2) `(Lsyl abw_ltWide (iand (iand (iand ,(nu 2) ,pow) ,pow) (iand ,(lu 2) (Lsyl abw_wideLe ,(w-of (h 2)))))))
							(iand (Lsyl abw_sarUp (orld (iand (mtbird ,(iff 2) (Lsyl anl anr)) (mpbird (Lsyl abw_quoBy (iand (Lsyl anr anr) ,same)) (Lsyl anr anlr)))))
								,(mps 'word_remSmall pow (nu 2) (lu 2))))))
						'(sylc absurd (Lsyl anl anlr) (Lsyl anl anr)))
					(split (cases-of (h 1))
						'(sylc absurd (Lsyl anl anr) (Lsyl anl anlr))
						(cases-ex '(Lsyl anr anlr) '(u v) (cases-ex `(Lsyl abw_wideWhole ,(w-of (h 3))) '(k)
							(let* ((k (natv '(Lsyl anl anr))) (d `(sylc pMulNat ,k ,pow)) (uv (λ path (apply pth (cons '(Lsyl anr anl) path))))
									(sums `(Lsyl abw_sarSums (iand
										(iand (iand (iand ,(nx-of (h 4)) ,(na-of (h 4))) (iand ,(nu 4) ,pow)) (iand (iand ,pow ,d) ,(uv 'anl 'anl)))
										(iand (iand (Lsyl anr anr) (Lsyl anr (Lsyl anr ,(up 2)))) ,(uv 'anl 'anr)))))
									(ny `(sylc pAddNat ,d ,(nu 4))))
								`(Lsyl (!! abw_sarOutI y) (iand ,ny (iand
									,(bits ny `(Lsyl anl ,sums))
									(iand (Lsyl (!! abw_sarI u v) (iand (mpbird ,(iff 4) (Lsyl anl (Lsyl anr ,(up 2)))) (iand (iand ,(uv 'anl 'anl) (Lsyl anr ,sums)) ,(uv 'anr))))
										(Lsyl abw_remI (iand ,k (iand ,(lu 4) ,same))))))))))))))
))
