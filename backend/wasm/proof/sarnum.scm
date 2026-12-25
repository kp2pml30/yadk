# The arithmetic shift of YAIR, by the complement of a negative number, is that of WASM, by the sign of a shorter quotient
(define-library (backend wasm proof sarnum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) pth at up)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(prefix (only (model wasm wasm32 numeric) F) model/wasm/wasm32/numeric:)
		(prefix (only (backend amd64-baseline proof countnum) F) backend/amd64-baseline/proof/countnum:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/sarnum"))
		(import-unit F model/wasm/wasm32/numeric:F)
		(import-unit F backend/amd64-baseline/proof/countnum:F)
		(define same '(La1i mEqId))
		(define (st . xs) (apply string-append xs))
		(define pow-nat '(La1i word_powNat))
		(define two `(La1i ,(nat 2)))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(foldr (λ (x e) `(!! eex ,x ,e)) `(Lcom12 (exp ,body)) xs))))
		(define (split p l r) `(Lmpd ,p (eorda ,l ,r)))

		(def F bwd_sarAs ((N K X Z class) (dummy h q set)) wff
			#"E. h E. q ((pNat h /\ pAdd K h = N) /\ (word_div X (pow2 K) q /\ w32_signExtend h N q Z))")
		(define F (congr-lemmas F '((w32_signExtend 4 #t) (bwd_sarAs 4 #t))))
		(theorem F bwd_sarBody ((N K H G X Q R Z class))
			#"H = G /\ Q = R -> ((pNat H /\ pAdd K H = N) /\ (word_div X (pow2 K) Q /\ w32_signExtend H N Q Z) <-> (pNat G /\ pAdd K G = N) /\ (word_div X (pow2 K) R /\ w32_signExtend G N R Z))"
			(proof (by congr)))
		(define ext-nat (pth 'anr 'anr 'anl 'anl 'anl 'anr 'anl))
		(theorem F pub bwd_sarAsI ((N K H X Q Z class))
			#"((pNat H /\ pAdd K H = N) /\ (word_div X (pow2 K) Q /\ w32_signExtend H N Q Z)) -> bwd_sarAs N K X Z"
			`(!! opsUseNat h (Lsyl anl anl) (!! opsUseNat q (Lsyl ,ext-nat anl)
				(Lsyl (!! iex h) (Lsyl (!! iex q) (mpbird (Lsyl bwd_sarBody (iand (Lsyl anr anlr) (Lsyl anr anr))) ,(up 2)))))))

		# -- 1 result

		(define ext-z (pth 'anl 'anl 'anr 'anr 'anl))
		(theorem F bwd_extOne ((H N Q Y Z class)) #"w32_signExtend H N Q Y /\ w32_signExtend H N Q Z -> Y = Z"
			(split '(Lsyl anr anl)
				(split '(Lsyl anr anlr)
					`(Lsyl abw_sumOne (iand (iand (iand (Lsyl ,ext-z (Lsyl anl ,(up 2))) (Lsyl ,ext-z (Lsyl anr ,(up 2)))) ,pow-nat) (iand (Lsyl anr anlr) (Lsyl anr anr))))
					'(sylc absurd (Lsyl anl anr) (Lsyl anl anlr)))
				(split '(Lsyl anr anlr)
					'(sylc absurd (Lsyl anl anlr) (Lsyl anl anr))
					'(mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr))))))
		(theorem F bwd_extBy ((H G N Q R Z class)) #"H = G /\ Q = R -> (w32_signExtend H N Q Z <-> w32_signExtend G N R Z)" (proof (by congr)))
		(theorem F pub bwd_sarAsOne ((N K X Y Z class)) #"pNat K -> bwd_sarAs N K X Y -> bwd_sarAs N K X Z -> Y = Z"
			`(exp (exp ,(cases-ex 'anlr '(h q) (cases-ex '(Lsyl anr anl) '(g r)
				(let* ((a (λ path `(Lsyl ,(apply pth path) anlr))) (b (λ path (apply pth (cons 'anr path))))
						(hg `(Lsyl abw_addOne (iand (iand (iand ,(a 'anl 'anl) ,(b 'anl 'anl)) ,(pth 'anl 'anl 'anl 'anl)) (iand ,(a 'anl 'anr) ,(b 'anl 'anr)))))
						(qr `(Lsyl abw_divOne (iand (iand ,pow-nat (iand (Lsyl ,ext-nat anlr) (Lsyl ,ext-nat anr))) (iand ,(a 'anr 'anl) ,(b 'anr 'anl))))))
					`(Lsyl bwd_extOne (iand ,(a 'anr 'anr) (mpbird (Lsyl bwd_extBy (iand ,hg ,qr)) ,(b 'anr 'anr))))))))))

		# -- 2^N is twice W * P, with P = 2^K and W = 2^D for N = K + 1 + D

		(theorem F bwd_twoIs () "u2 = ms (ms mz)" (proof (by lia)))
		(theorem F bwd_double ((A class)) "pNat A -> pMul A u2 = pAdd A A" (tr '(Lsyl Tmuleq2 (La1i bwd_twoIs)) '(Dmul22 Lid)))
		(define diff #"((pNat K /\ pNat D) /\ pAdd (ms K) D = N)")
		(theorem F bwd_powParts ((K D N class)) (st diff " -> pow2 N = pAdd (pMul (pow2 D) (pow2 K)) (pMul (pow2 D) (pow2 K))")
			(let ((k '(Lsyl anl anl)) (d '(Lsyl anr anl)))
				(tr (sym '(Lsyl word_powIdx anr)) (mp* 'word_powAdd two `(Lsyl pSuccNat ,k) d) `(Lsyl Tmuleq1 ,(mp* 'word_powSucc two k))
					`(Dmulcom (sylc pMulNat ,pow-nat ,two) ,pow-nat) `(Lsyl Tmuleq2 (Lsyl bwd_double ,pow-nat)) `(Dmuladd ,pow-nat ,pow-nat ,pow-nat))))
		(theorem F bwd_powDouble ((D class)) "pNat D -> pow2 (ms D) = pAdd (pow2 D) (pow2 D)" (tr (mp* 'word_powSucc two 'Lid) `(Lsyl bwd_double ,pow-nat)))
		(theorem F bwd_restSum ((K D N class)) (st diff " -> pAdd K (ms D) = N") (proof (by lia :cert ((0 1)))))
		(theorem F bwd_restPos ((D class)) "pNat D -> paLT mz (ms D)" (proof (by lia)))
		(theorem F bwd_restLow ((K D N class)) (st diff #" /\ ~ paLT u40 N -> ~ paLT u40 (ms D)") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwd_restBelow ((K D N class)) (st diff " -> ~ paLT N (ms D)") (proof (by lia :cert ((0 1)))))
		(theorem F bwd_extBits ((K D N Q Z class))
			(st "(" diff #" /\ yb_bits N Z) /\ (pNat Q /\ paLT Q (pow2 (ms D))) -> (yb_bits (ms D) Q /\ yb_bits N Z) /\ ~ paLT N (ms D)")
			(let* ((h (pth 'anl 'anl)) (d `(Lsyl ,(pth 'anl 'anr) ,h)))
				`(iand (iand (iand (iand (iand (Lsyl pSuccNat ,d) (Lsyl bwd_restPos ,d)) (Lsyl bwd_restLow (iand ,h ,(pth 'anl 'anr 'anl 'anr)))) anr) (Lsyl anr anl))
					(Lsyl bwd_restBelow ,h))))
		# a quotient by P is below W if the number is below W * P
		(theorem F bwd_noLess ((A B R X class)) #"((pNat A /\ pNat B) /\ pNat R) /\ pAdd (pAdd A B) R = X -> ~ paLT X B" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_quotLt ((Z W P R X class) (bound t set))
			#"((pNat Z /\ pNat W) /\ (pNat P /\ pNat R)) /\ (pAdd (pMul Z P) R = X /\ paLT X (pMul W P)) -> paLT Z W"
			`(Lsyl dne (inotda ,(cases-ex `(Lsyl (!! abl_someDiff t) (iand ,(pth 'anl 'anl 'anl) anr)) '(t)
				(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 2)))) (nt '(Lsyl anl anr)) (nw (g 'anl 'anl 'anr)) (np (g 'anl 'anr 'anl)))
					`(sylc absurd
						(Lsyl bwd_noLess (iand (iand (iand (sylc pMulNat ,nt ,np) (sylc pMulNat ,nw ,np)) ,(g 'anl 'anr 'anr))
							,(tr `(Lsyl Taddeq1 ,(tr (sym `(Lsyl abl_mulSum (iand (iand ,nt ,nw) ,np))) '(Lsyl Tmuleq1 (Lsyl anr anr)))) (g 'anr 'anl))))
						,(g 'anr 'anr)))))))

		# -- The shift of a number without a sign

		(theorem F bwd_halfNot ((X A P class)) #"(pNat X /\ pNat A) /\ (~ paLT X A /\ P = pAdd A A) -> ~ paLT (pAdd X X) P" (proof (by lia :cert ((0 1) (1 2)))))
		(theorem F bwd_halfLt ((X A P class)) #"(pNat X /\ pNat A) /\ (paLT (pAdd X X) P /\ P = pAdd A A) -> paLT X A"
			`(Lsyl dne (inotda (sylc absurd (Lsyl bwd_halfNot (iand (Lsyl anl anl) (iand anr ,(pth 'anl 'anr 'anr)))) ,(pth 'anl 'anr 'anl)))))
		(theorem F bwd_twiceLt ((Q W class)) #"(pNat Q /\ pNat W) /\ paLT Q W -> paLT (pAdd Q Q) (pAdd W W)" (proof (by lia :cert ((0 2)))))
		(theorem F bwd_underTwice ((Q W class)) #"(pNat Q /\ pNat W) /\ paLT Q W -> paLT Q (pAdd W W)" (proof (by lia :cert ((0 1)))))
		(define args (st "(" diff #" /\ (yb_bits N X /\ yb_bits N Z))"))
		(define nk (pth 'anl 'anl 'anl 'anl))
		(define nd (pth 'anl 'anl 'anl 'anr))
		(define nx (pth 'anl 'anr 'anl 'anr 'anl))
		(define nz (pth 'anl 'anr 'anr 'anr 'anl))
		(define wp-nat `(sylc pMulNat ,pow-nat ,pow-nat))
		(define mk (λ (div ext) `(Lsyl bwd_sarAsI (iand (iand (Lsyl pSuccNat ,(car ext)) (Lsyl bwd_restSum ,(cadr ext))) (iand ,div ,(caddr ext))))))
		(theorem F bwd_sarPlus ((N K D X Z class)) (st args #" /\ (~ yb_neg N X /\ word_div X (pow2 K) Z) -> bwd_sarAs N K X Z")
			(cases-ex '(Lsyl anr anr) '(r)
				(let* ((g (λ (p) `(Lsyl ,p anl))) (diff (g (pth 'anl 'anl))) (d (g nd)) (double `(Lsyl ordLtCongR (Lsyl bwd_powDouble ,d)))
						(low `(Lsyl (!! bwd_quotLt j) (iand (iand (iand ,(g nz) ,pow-nat) (iand ,pow-nat (Lsyl indNatCv ,(pth 'anr 'anl 'anl)))) (iand (Lsyl anr anr)
							(Lsyl bwd_halfLt (iand (iand ,(g nx) ,wp-nat) (iand (Lsyl dne ,(g '(Lsyl anl anr))) (Lsyl bwd_powParts ,diff))))))))
						(both `(iand (iand ,(g nz) ,pow-nat) ,low)))
					(mk (g '(Lsyl anr anr)) (list d diff
						`(iand (Lsyl bwd_extBits (iand (iand ,diff ,(g (pth 'anl 'anr 'anr))) (iand ,(g nz) (mpbird ,double (Lsyl bwd_underTwice ,both)))))
							(orrd (iand (Lsyl notnot1 (mpbird ,double (Lsyl bwd_twiceLt ,both))) ,same))))))))

		# -- And of a negative one, with U = 2^N - 1 - X, V its quotient, R the rest, and S = P - 1 - R, T = W - 1 - V

		(theorem F bwd_halfUnder ((X A P class)) #"(pNat X /\ pNat A) /\ (paLT X A /\ P = pAdd A A) -> paLT (pAdd X X) P" (proof (by lia :cert ((0 -1) (1 2)))))
		(theorem F bwd_upsideLt ((X U A P class))
			#"((pNat X /\ pNat U) /\ pNat A) /\ (~ paLT X A /\ (P = pAdd A A /\ pAdd (ms X) U = P)) -> paLT U A" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F bwd_highLt ((X U A P class))
			#"((pNat X /\ pNat U) /\ pNat A) /\ (~ paLT (pAdd X X) P /\ (P = pAdd A A /\ pAdd (ms X) U = P)) -> paLT U A"
			`(Lsyl bwd_upsideLt (iand anl (iand
				(inotda (sylc absurd ,(pth 'anl 'anr 'anl) (Lsyl bwd_halfUnder (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)) (iand anr ,(pth 'anl 'anr 'anr 'anl))))))
				(Lsyl anr anr)))))
		(theorem F bwd_restUnder ((R S P class)) #"(pNat R /\ pNat S) /\ pAdd (ms R) S = P -> paLT S P" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_minusSum ((A P C R S U X M class))
			(st #"(((pNat A /\ pNat P) /\ (pNat C /\ pNat R)) /\ ((pNat S /\ pNat U) /\ pNat X)) /\ ((pAdd (ms X) U = M /\ M = pAdd (pAdd (pAdd A P) C) (pAdd (pAdd A P) C)) /\ "
				#"(pAdd A R = U /\ pAdd (ms R) S = P)) -> pAdd (pAdd (pAdd (pAdd A P) C) C) S = X") (proof (by lia :cert ((0 -1) (1 -1) (2 -1) (3 1)))))
		(theorem F bwd_minusExt ((Z V W T M class))
			#"((pNat Z /\ pNat V) /\ (pNat W /\ pNat T)) /\ (pAdd (ms Z) V = M /\ pAdd (ms V) T = W) -> pAdd Z (pAdd W W) = pAdd (pAdd W T) M" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F bwd_minusLow ((V W T class)) #"((pNat V /\ pNat W) /\ pNat T) /\ pAdd (ms V) T = W -> paLT (pAdd W T) (pAdd W W)" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_minusHigh ((W T class)) #"pNat W /\ pNat T -> ~ paLT (pAdd (pAdd W T) (pAdd W T)) (pAdd W W)" (proof (by lia)))
		(theorem F bwd_sarMinus ((N K D U V X Z class))
			(st args #" /\ (yb_neg N X /\ (((pNat U /\ pNat V) /\ (pAdd (ms X) U = pow2 N /\ pAdd (ms Z) V = pow2 N)) /\ word_div U (pow2 K) V)) -> bwd_sarAs N K X Z")
			(cases-ex (pth 'anr 'anr 'anr) '(r) (cases-ex (pth 'anr 'anl 'anr) '(s)
				(cases-ex
					(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 2)))) (u (g 'anr 'anr 'anl 'anl 'anl)) (v (g 'anr 'anr 'anl 'anl 'anr)))
						`(Lsyl (!! bwd_quotLt j) (iand (iand (iand ,v ,pow-nat) (iand ,pow-nat (Lsyl indNatCv (Lsyl ,(pth 'anl 'anl) anlr)))) (iand (Lsyl anr anlr)
							(Lsyl bwd_highLt (iand (iand (iand (Lsyl ,nx ,(up 2)) ,u) ,wp-nat)
								(iand ,(g 'anr 'anl) (iand (Lsyl bwd_powParts ,(g 'anl 'anl)) ,(g 'anr 'anr 'anl 'anr 'anl)))))))))
					'(t)
					(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 3)))) (diff (g 'anl 'anl)) (d `(Lsyl ,nd ,(up 3)))
							(u (g 'anr 'anr 'anl 'anl 'anl)) (v (g 'anr 'anr 'anl 'anl 'anr)) (x `(Lsyl ,nx ,(up 3))) (z `(Lsyl ,nz ,(up 3)))
							(rs `(Lsyl ,(pth 'anl 'anl) ,(at 3 1))) (r `(Lsyl indNatCv ,rs)) (s `(Lsyl indNatCv (Lsyl anl ,(at 3 2)))) (t '(Lsyl indNatCv (Lsyl anl anr)))
							(vt '(Lsyl anr anr)) (double `(Lsyl bwd_powDouble ,d)) (vp `(sylc pMulNat ,v ,pow-nat)) (tp `(sylc pMulNat ,t ,pow-nat)) (q `(sylc pAddNat ,pow-nat ,t))
							# W * P = (V * P + P) + T * P
							(wp (tr `(Lsyl Tmuleq1 ,(sym vt)) `(Lsyl abl_mulSum (iand (iand (Lsyl pSuccNat ,v) ,t) ,pow-nat)) `(Lsyl Taddeq1 (DmulS1 ,v ,pow-nat))))
							(sum `(Lsyl bwd_minusSum (iand (iand (iand (iand ,vp ,pow-nat) (iand ,tp ,r)) (iand (iand ,s ,u) ,x))
								(iand (iand ,(g 'anr 'anr 'anl 'anr 'anl) ,(tr `(Lsyl bwd_powParts ,diff) `(sylc pAddEq ,wp ,wp)))
									(iand (Lsyl anr ,(at 3 1)) (Lsyl anr ,(at 3 2))))))))
						(mk `(Lsyl abw_divI (iand ,s (iand (Lsyl bwd_restUnder (iand (iand ,r ,s) (Lsyl anr ,(at 3 2))))
								,(tr `(Lsyl Taddeq1 ,(tr `(Lsyl abl_mulSum (iand (iand ,pow-nat ,t) ,pow-nat)) `(Lsyl Taddeq1 ,wp))) sum))))
							(list d diff
								`(iand (Lsyl bwd_extBits (iand (iand ,diff ,(g 'anl 'anr 'anr)) (iand ,q
										(mpbird (Lsyl ordLtCongR ,double) (Lsyl bwd_minusLow (iand (iand (iand ,v ,pow-nat) ,t) ,vt))))))
									(orld (iand (mtbird (Lsyl ordLtCongR ,double) (Lsyl bwd_minusHigh (iand ,pow-nat ,t)))
										,(tr `(sylc pAddEq ,same ,double) `(Lsyl bwd_minusExt (iand (iand (iand ,z ,v) (iand ,pow-nat ,t)) (iand ,(g 'anr 'anr 'anl 'anr 'anr) ,vt))))))))))))))
		(theorem F bwd_divCap ((X K M V class))
			#"((pNat X /\ pNat V) /\ (pNat K /\ pNat M)) /\ ((~ paLT K M /\ paLT X (pow2 M)) /\ word_div X (pow2 K) V) -> word_div X (pow2 M) V"
			(let* ((nx (pth 'anl 'anl 'anl)) (low (pth 'anr 'anl 'anr)) (none (λ (lt) `(Lsyl abl_divNone (iand (iand ,nx ,pow-nat) ,lt)))))
				`(mpbird (Lsyl abl_quotIs (Lsyl abw_divOne (iand (iand ,pow-nat (iand ,(pth 'anl 'anl 'anr) (La1i pZeroNat))) (iand (Lsyl anr anr)
						,(none `(Lsyl (!! abl_belowPow d) (iand (iand (iand ,nx ,(pth 'anl 'anr 'anr)) ,low) (iand ,(pth 'anl 'anr 'anl) ,(pth 'anr 'anl 'anl)))))))))
					,(none low))))
		(theorem F bwd_twiceTop ((N M class)) #"pNat M /\ N = ms M -> pow2 N = pAdd (pow2 M) (pow2 M)" (tr '(Lsyl word_powIdx anr) '(Lsyl bwd_powDouble anl)))
		(theorem F pub bwd_sarDeep ((N M K X Z class))
			#"((pNat M /\ N = ms M) /\ (pNat K /\ ~ paLT K M)) /\ ((pNat X /\ pNat Z) /\ yb_sar N K X Z) -> yb_sar N M X Z"
			(let* ((g (λ (k . path) `(Lsyl ,(apply pth path) ,(up k)))) (nx (λ (k) (g k 'anr 'anl 'anl))) (top (λ (k) `(Lsyl bwd_twiceTop ,(g k 'anl 'anl))))
					(cap (λ (k nu nv low div) `(Lsyl bwd_divCap (iand (iand (iand ,nu ,nv) (iand ,(g k 'anl 'anr 'anl) ,(g k 'anl 'anl 'anl))) (iand (iand ,(g k 'anl 'anr 'anr) ,low) ,div))))))
				(split `(Lsyl abw_sarCases ,(pth 'anr 'anr))
					`(Lsyl abw_sarUp (orld (iand (Lsyl anl anr) ,(cap 1 (nx 1) (g 1 'anr 'anl 'anr)
						`(Lsyl bwd_halfLt (iand (iand ,(nx 1) ,pow-nat) (iand (Lsyl dne (Lsyl anl anr)) ,(top 1)))) '(Lsyl anr anr)))))
					(cases-ex '(Lsyl anr anr) '(u v)
						(let ((nu (pth 'anr 'anl 'anl 'anl)))
							`(Lsyl (!! abw_sarI u v) (iand (Lsyl anl anlr) (iand (Lsyl anl anr) ,(cap 2 nu (pth 'anr 'anl 'anl 'anr)
								`(Lsyl bwd_highLt (iand (iand (iand ,(nx 2) ,nu) ,pow-nat) (iand (Lsyl anl anlr) (iand ,(top 2) ,(pth 'anr 'anl 'anr 'anl))))) '(Lsyl anr anr))))))))))
		(theorem F pub bwd_sarAsOf ((N K X Z class)) #"(pNat K /\ paLT K N) /\ ((yb_bits N X /\ yb_bits N Z) /\ yb_sar N K X Z) -> bwd_sarAs N K X Z"
			(cases-ex '(Lsyl anr anl) '(d)
				(let* ((args (λ (g) `(iand (iand (iand (Lsyl ,(pth 'anl 'anl 'anl) ,g) (Lsyl indNatCv (Lsyl ,(pth 'anr 'anl) ,g))) (Lsyl ,(pth 'anr 'anr) ,g)) (Lsyl ,(pth 'anl 'anr 'anl) ,g)))))
					(split `(Lsyl abw_sarCases ,(pth 'anl 'anr 'anr))
						`(Lsyl bwd_sarPlus (iand ,(args 'anl) anr))
						(cases-ex '(Lsyl anr anr) '(u v)
							`(Lsyl bwd_sarMinus (iand ,(args '(Lsyl anl anl)) (iand (Lsyl anl anlr) anr))))))))
))
