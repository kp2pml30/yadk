# That a literal is the number (A - B) / M: `lp_num` of integers and of rationals in lowest terms
(define-library (frontend lisp source numbers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (logic word lia) lia-add lia-mul)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source steps) wits)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:)
		(prefix (only (frontend lisp source steps) F) frontend/lisp/source/steps:))
	(export F value is-diff is-num fraction)
	(begin
		(define F (unit "frontend/lisp/source/numbers"))
		(import-unit F frontend/lisp/source/primitives:F)
		(import-unit F frontend/lisp/source/steps:F)
		(import-unit F logic/word/lia:F)
		(define (closed p) `(ax_mp tru ,p))
		(theorem F lmnDiffC ((Z A B C D class)) #"A = C /\ B = D -> (lp_diff Z A B <-> lp_diff Z C D)" (proof (by congr)))
		(theorem F lmnDiffE ((Z A B C D class) (ha #"A = C") (hb #"B = D") (h #"lp_diff Z C D")) #"lp_diff Z A B"
			'(ax_mp h (bi2i (ax_mp (iani ha hb) lmnDiffC))))
		(define n= (sym (snd 'anr)))
		(define (diff side rest)
			(closed (el '(La1i hn) (el-ex '(n1) (leaf
				`(iand (iand (La1i ha) (La1i hb)) (Lsyl (!! iex n1) (iand ,(fst 'anr) ,(list side `(iand (sylc xPairEq ,refl ,n=) ,rest))))))))))
		(theorem F lmnDiffNat ((A B N class) (ha #"pNat A") (hb #"pNat B") (hn #"pNat N") (h #"pAdd B N = A")) #"lp_diff (lp_nat N) A B"
			(diff 'orld (tr '(La1i (Teqcom h)) `(Lsyl Taddeq2 ,n=))))
		(theorem F lmnDiffNeg ((A B N class) (ha #"pNat A") (hb #"pNat B") (hn #"pNat N") (h #"pAdd A (ms N) = B")) #"lp_diff (lp_neg N) A B"
			(diff 'orrd (tr '(La1i (Teqcom h)) `(Lsyl Taddeq2 (Lsyl Tsuceq ,n=)))))

		# -- That Q is the least: of (a - b) / p = (A - B) / M times U, with (A - B) U = g + (X - W) M and g Q = M, follows that g p is
		# a multiple of M
		(theorem F lmnSum ((X1 X2 X3 X4 X5 X6 Y class))
			#"((pNat X1 /\ (pNat X2 /\ pNat X3)) /\ (pNat X4 /\ (pNat X5 /\ (pNat X6 /\ pNat Y)))) /\ (pAdd X1 X2 = pAdd X3 X4 /\ pAdd X4 X5 = pAdd X2 (pAdd Y X6)) -> pAdd X1 X5 = pAdd (pAdd X3 X6) Y"
			(proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lmnTurn ((G wff) (A B C D M class) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C") (nd #"G -> pNat D") (nm #"G -> pNat M"))
			#"G -> pMul (pAdd (pMul A B) (pMul C D)) M = pAdd (pMul (pMul A M) B) (pMul (pMul C M) D)"
			'(mEqTrd (Daddmul (sylc pMulNat na nb) (sylc pMulNat nc nd) nm) (Taddeqd (Dmulrass na nb nm) (Dmulrass nc nd nm))))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(theorem F lmnMultiple ((G wff) (A B M U W X H I J P class)
				(na #"G -> pNat A") (nb #"G -> pNat B") (nm #"G -> pNat M") (nu #"G -> pNat U") (nw #"G -> pNat W") (nx #"G -> pNat X") (nh #"G -> pNat H")
				(ni #"G -> pNat I") (nj #"G -> pNat J") (np #"G -> pNat P")
				(e #"G -> pAdd (pMul I M) (pMul B P) = pAdd (pMul J M) (pMul A P)")
				(f #"G -> pAdd (pMul A U) (pMul W M) = pAdd (pMul B U) (pAdd H (pMul X M))"))
			#"G -> pMul (pAdd (pMul I U) (pMul W P)) M = pAdd (pMul (pAdd (pMul J U) (pMul X P)) M) (pMul H P)"
			(lets ((im (mul 'ni 'nm)) (jm (mul 'nj 'nm)) (ap (mul 'na 'np)) (bp (mul 'nb 'np)) (wm (mul 'nw 'nm)) (xm (mul 'nx 'nm))
					# the 2 equations, times U and times P
					(by-u `(mEqTrd (opsSym (Daddmul ,im ,bp nu)) (mEqTrd (Lsyl Tmuleq1 e) (Daddmul ,jm ,ap nu))))
					(by-p
						`(mEqTrd (Lsyl Taddeq1 (Dmulrass na np nu)) (mEqTrd (opsSym (Daddmul ,(mul 'na 'nu) ,wm np)) (mEqTrd (Lsyl Tmuleq1 f)
							(mEqTrd (Daddmul ,(mul 'nb 'nu) (sylc pAddNat nh ,xm) np) (Taddeqd (Dmulrass nb nu np) (Daddmul nh ,xm np))))))))
				`(mEqTrd (lmnTurn ni nu nw np nm)
					(mEqTrd
						(Lsyl lmnSum (iand
							(iand (iand ,(mul im 'nu) (iand ,(mul bp 'nu) ,(mul jm 'nu))) (iand ,(mul ap 'nu) (iand ,(mul wm 'np) (iand ,(mul xm 'np) ,(mul 'nh 'np)))))
							(iand ,by-u ,by-p)))
						(Lsyl Taddeq1 (opsSym (lmnTurn nj nu nx np nm)))))))
		(theorem F lmnUnder ((A B H M class)) #"((pNat A /\ pNat B) /\ pNat H) /\ (M = pAdd (pAdd A H) B /\ paLT mz H) -> paLT A M" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lmnTimes ((G wff) (bound d set) (H A B class) (nh #"G -> pNat H") (na #"G -> pNat A") (h #"G -> paLT mz H") (l #"G -> paLT A B"))
			#"G -> paLT (pMul H A) (pMul H B)"
			(let ((nd '(Lsyl indNatCv anrl)))
				`(!! opsUse d l @ Lsyl lmnUnder @ iand
					(iand (iand (anwl ,(mul 'nh 'na)) ,(mul '(anwl nh) nd)) (anwl nh))
					(iand
						(mEqTrd (Lsyl Tmuleq2 (opsSym anrr)) (mEqTrd (Dmuladd (anwl nh) (Lsyl pSuccNat (anwl na)) ,nd) (Lsyl Taddeq1 (DmulS2 (anwl nh) (anwl na)))))
						(anwl h)))))
		(theorem F lmnNotZero ((G wff) (bound d set) (H P class) (nh #"G -> pNat H") (np #"G -> pNat P") (h #"G -> paLT mz H") (n #"G -> ~ P = mz"))
			#"G -> ~ mz = pMul H P"
			`(mtand (La1i (ax_mp pZeroNat ordIrrefl))
				(mpbird (Lsyl ordLtCongR anr) (anwl (mpbid (Lsyl word_ltCongL (Lsyl pMul0 nh)) (!! lmnTimes d nh (La1i pZeroNat) h (sylc ordNonzero np n)))))))
		(theorem F lmnSame ((G wff) (M K L B class) (nm #"G -> pNat M") (nk #"G -> pNat K") (nl #"G -> pNat L") (nb #"G -> pNat B") (l #"G -> paLT B M")
				(e #"G -> pAdd (pMul L M) B = pMul K M"))
			#"G -> mz = B"
			`(Lmpd (iand l (word_quoI nl e)) (Lmpd (iand (word_posFromBound nb l) (word_quoI nk (Dadd02 ,(mul 'nk 'nm)))) (Lmpd nb (sylc word_remUnique nm (La1i pZeroNat))))))
		(theorem F lmnLeast ((bound d set) (A B M U W X H Q I J P class)
				(na #"pNat A") (nb #"pNat B") (nm #"pNat M") (nu #"pNat U") (nw #"pNat W") (nx #"pNat X") (nh #"pNat H") (h #"paLT mz H") (q #"pMul H Q = M")
				(f #"pAdd (pMul A U) (pMul W M) = pAdd (pMul B U) (pAdd H (pMul X M))"))
			#"((pNat P /\ ~ P = mz) /\ (pNat I /\ pNat J)) /\ pAdd (pMul I M) (pMul B P) = pAdd (pMul J M) (pMul A P) -> ~ paLT P Q"
			(lets ((np (fst (fst (up 2)))) (ni (fst (snd (up 2)))) (nj (snd (snd (up 2)))) (c (λ (n) `(La1i ,n)))
					(hp (mul (c 'nh) np)) (sum (λ (u x) `(sylc pAddNat ,(mul u (c 'nu)) ,(mul (c x) np)))))
				`(Lsyl inot (exp (sylc absurd
					(!! lmnNotZero d ,(c 'nh) ,np ,(c 'h) ,(snd (fst (up 2))))
					(lmnSame ,(c 'nm) ,(sum ni 'nw) ,(sum nj 'nx) ,hp (mpbid (La1i (ax_mp q ordLtCongR)) (!! lmnTimes d ,(c 'nh) ,np ,(c 'h) anr))
						(opsSym (lmnMultiple ,@(map c '(na nb nm nu nw nx nh)) ,ni ,nj ,np ,(snd (up 1)) ,(c 'f)))))))))

		(def F local lmnRatioP ((Z Q A B M C D class)) wff #"lp_diff Z C D /\ pAdd (pMul C M) (pMul B Q) = pAdd (pMul D M) (pMul A Q)")
		(theorem F lmnRatioC ((Z Q A B M C D X Y class)) #"C = X /\ D = Y -> (lmnRatioP Z Q A B M C D <-> lmnRatioP Z Q A B M X Y)" (proof (by congr)))
		(theorem F lmnRatio ((Z Q A B M C D class) (nq #"pNat Q") (q0 #"~ Q = mz") (hc #"xSet C") (hd #"xSet D") (h #"lmnRatioP Z Q A B M C D"))
			#"lp_ratio Z Q A B M"
			(closed (wits '((a1 hc) (b1 hd)) `(iand (La1i (iani nq q0)) ,(ex '(a1 b1) `(mpbird (Lsyl lmnRatioC (iand ,(at 2 1) ,(at 2 2))) (La1i h)))))))
		(def F local lmnNumP ((V A B M Z Q class) (dummy y p set)) wff
			#"(lp_ratio Z Q A B M /\ A. y A. p (lp_ratio y p A B M -> ~ paLT p Q)) /\ (Q = u1 /\ V = Z \/ ~ Q = u1 /\ V = lp_rat Z Q)")
		(theorem F lmnNumC ((V A B M Z Q X Y class)) #"Z = X /\ Q = Y -> (lmnNumP V A B M Z Q <-> lmnNumP V A B M X Y)" (proof (by congr)))
		# Z / Q in lowest terms, with the U, W, X and H of above
		(theorem F lmnNum ((V Z Q C D A B M U W X H class) (hz #"xSet Z") (hc #"xSet C") (hd #"xSet D")
				(na #"pNat A") (nb #"pNat B") (nm #"pNat M") (m #"~ M = mz") (nu #"pNat U") (nw #"pNat W") (nx #"pNat X") (nh #"pNat H") (h #"paLT mz H")
				(nq #"pNat Q") (q0 #"~ Q = mz") (q #"pMul H Q = M") (f #"pAdd (pMul A U) (pMul W M) = pAdd (pMul B U) (pAdd H (pMul X M))")
				(r #"lmnRatioP Z Q A B M C D") (v #"Q = u1 /\ V = Z \/ ~ Q = u1 /\ V = lp_rat Z Q"))
			#"lp_num V A B M"
			(with-dummies (d1 d2 d3 d4 d5 d6) (closed
				(wits '((z1 hz) (q1 (xSetN nq)))
					`(iand (La1i (iani (iani na nb) (iani nm m)))
						,(ex '(z1 q1)
							`(mpbird (Lsyl lmnNumC (iand ,(at 2 1) ,(at 2 2)))
								(La1i (iani (iani (lmnRatio nq q0 hc hd r)
										,(closed `(!! iald y @ !! iald p @ exp
											,(el '(Lsyl anr anr) (el-ex '(a b) (leaf
												`(Lsyl (!! lmnLeast d na nb nm nu nw nx nh h q f)
													(iand (iand ,(fst (at 2 1)) (iand ,(fst (fst (fst 'anr))) ,(snd (fst (fst 'anr))))) ,(snd 'anr)))))))))
									v)))))))))
		(theorem F lmnSwap ((V A B M C D K class)) #"(A = C /\ B = D) /\ M = K -> (lp_num V A B M <-> lp_num V C D K)" (proof (by congr)))
		(theorem F lmnNumE ((V A B M C D K class) (ha #"A = C") (hb #"B = D") (hm #"M = K") (h #"lp_num V C D K")) #"lp_num V A B M"
			'(ax_mp h (bi2i (ax_mp (iani (iani ha hb) hm) lmnSwap))))

		# -- For literals. A sum or product with its value and the proof that it is
		(define (value t)
			(if (number? t) (cons t 'mEqId)
				(lets ((a (value (cadr t))) (b (value (caddr t))) (both (λ (eq) `(ax_mp ,(cdr b) (ax_mp ,(cdr a) ,eq)))))
					(if (eq? (car t) '+)
						(cons (+ (car a) (car b)) `(Teqtr ,(both 'pAddEq) ,(lia-add (car a) (car b))))
						(cons (* (car a) (car b)) `(Teqtr ,(both 'pMulEq) ,(lia-mul (car a) (car b))))))))
		(define (same s t) `(Teqtr ,(cdr (value s)) (Teqcom ,(cdr (value t)))))
		# X as (A B . M), for (A - B) / M
		(define (fraction x)
			(case (car x)
				((8) (ilist (cdr x) 0 1))
				((9) (ilist 0 (+ 1 (cdr x)) 1))
				(else (let ((f (fraction (cadr x)))) (ilist (car f) (cadr f) (cddr x))))))
		# that the integer X is A - B
		(define (is-diff x a b)
			(let ((n (cdr x)))
				(if (= (car x) 8)
					`(lmnDiffNat ,(nat a) ,(nat b) ,(nat n) ,(lia-add b n))
					`(lmnDiffNeg ,(nat a) ,(nat b) ,(nat n) (Teqtr (Taddeq2 ,(suc n)) ,(lia-add a (+ n 1)))))))
		# that the number X is (A - B) / M
		(define (is-num x a b m)
			(lets
				((f (fraction x)) (c (car f)) (d (cadr f)) (q (cddr f)) (z (if (= (car x) 12) (cadr x) x)) (h (quotient m q))
					(u (let loop ((u 0)) (if (= 0 (remainder (- (* (- a b) u) h) m)) u (loop (+ u 1)))))
					(t (quotient (- (* (- a b) u) h) m)) (w (max 0 (- 0 t))) (x1 (max 0 t)))
				`(lmnNum ,(tset z) ,(num-set c) ,(num-set d) ,(nat a) ,(nat b) ,(nat m) ,(ne m 0) ,(nat u) ,(nat w) ,(nat x1) ,(nat h) ,(lt 0 h) ,(nat q) ,(ne q 0)
					,(same (list '* h q) m) ,(same `(+ (* ,a ,u) (* ,w ,m)) `(+ (* ,b ,u) (+ ,h (* ,x1 ,m))))
					(iani ,(is-diff z c d) ,(same `(+ (* ,c ,m) (* ,b ,q)) `(+ (* ,d ,m) (* ,a ,q))))
					,(if (= q 1) `(ax_mp (iani mEqId mEqId) orl) `(ax_mp (iani ,(ne q 1) mEqId) orr)))))
		# 5, 1/2 + 1/3 and -4/6
		(theorem F lmnTest1 () #"lp_num (lp_nat (Tb1 u2)) (Tb1 u2) mz u1" (is-num '(8 . 5) 5 0 1))
		(theorem F lmnTest2 () #"lp_num (lp_rat (lp_nat (Tb1 u2)) (Tb0 (Tb1 u1))) (Tb1 u2) mz (Tb0 (Tb1 u1))" (is-num '(12 (8 . 5) . 6) 5 0 6))
		(theorem F lmnTest3 () #"lp_num (lp_rat (lp_neg u1) (Tb1 u1)) mz u4 (Tb0 (Tb1 u1))" (is-num '(12 (9 . 1) . 3) 0 4 6))))
