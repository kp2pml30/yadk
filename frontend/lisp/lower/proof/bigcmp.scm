# The blocks `big` and `less-big`: `=` and `<` where at least 1 of the integers is an object
(define-library (frontend lisp lower proof bigcmp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof lets) const below equal64 branch after then else-of seen lit given)
		(only (frontend lisp lower proof digitloop) env-of any word)
		(only (frontend lisp lower proof strings) object word-at env0 part-of ready state fact)
		(only (frontend lisp lower proof wideword) count-of sign-of)
		(only (frontend lisp lower proof bigsmall) number wide-by int-of)
		(only (frontend lisp lower proof sumset) sums-in arith-by)
		(prefix (only (frontend lisp lower proof bigsmall) F) frontend/lisp/lower/proof/bigsmall:)
		(prefix (only (frontend lisp lower proof compared) F) frontend/lisp/lower/proof/compared:)
		(prefix (only (frontend lisp lower proof sumset) F) frontend/lisp/lower/proof/sumset:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/bigcmp"))
		(import-unit F frontend/lisp/lower/proof/bigsmall:F)
		(import-unit F frontend/lisp/lower/proof/compared:F)
		(import-unit F frontend/lisp/lower/proof/sumset:F)
		(define V 'xSetS)
		(define heap (expt 2 31))

		(theorem F lcbSome ((A G wff) (bound v set)) "G -> E. v lp_says v A"
			(split '(La1i em) (put-as 'v `(xSetP ,(num 7) ,(num 0)) `(orld (iand anr anlr))) (put-as 'v `(xSetP ,(num 1) ,(num 0)) `(orrd (iand anr anlr)))))
		(theorem F lcbLess ((N P M Q X Y class) (A wff) (bound v set))
			#"((pNat N /\ pNat M) /\ (lz_signs X N P /\ lz_signs Y M Q)) /\ lz_lessBy N P M Q A -> E. v (lp_says v A /\ lp_arith lp_less X Y v)"
			(map-ex '(v) '(!! lcbSome v) `(iand anr (Lsyl lz_lessBig (iand (Lsyl anl anl) (iand anr (Lsyl anr anl)))))))
		(theorem F lcbEqual ((X Y class) (bound v set)) #"lp_isInt X /\ lp_isInt Y -> E. v (lp_says v (X = Y) /\ lp_arith lp_equal X Y v)"
			(map-ex '(v) '(!! lcbSome v) '(iand anr (Lsyl lz_equalInts Lid))))
		(theorem F lcbBelow ((N M class)) #"(pNat N /\ pNat M) /\ (paLT N u20000000 /\ ~ paLT M u20000000) -> paLT N M" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lcbDigits ((D N M X class)) #"N = M /\ lz_digits D M X -> lz_digits D N X" `(mpbird (Lsyl lzDigitsC (iand anl ,refl)) anr))

		# -- The statement and the ends

		(define (facts op) (str #"((((lz_rep Y C H x a /\ lz_word H x D1) /\ (lz_rep Y C H y b /\ lz_word H y D2)) /\ ((lp_isInt a /\ lp_isInt b) /\ ~ (paLT D1 u80000000 /\ paLT D2 u80000000))) /\ " op ")"))
		(define (goal op env n) (str (given "(lz_sums i a b)" (facts op)) " -> lz_goes U I T P Y C L H M " env " lzb_" (number->string n) " S"))
		(define env81 (env-of (any "x") (any "y") (word "D1") (word "D2") (any "K") (any "Z")))
		(define env76 (env-of (word "i") (any "x") (any "y") (word "D1") (word "D2") (any "K") (any "Z")))
		(define op (fact 'anr))
		(define (truths d) `(Lsyl lz_readyTruths ,(fst (ready d))))
		(define (runtime d) (fst (truths d)))
		(define (word-nat side) (λ (d) `(Lsyl lz_wordNat ,((fact 'anl 'anl side 'anr) d))))
		(define not-both (fact 'anl 'anr 'anr))
		(define (jump n k d env vals goal)
			(let ((ns (caddr k))) (run-to n (map num ns) (map (λ (x) ((seen env x) d)) ns) vals (runtime d) (all-of '(g) goal))))
		# with the value that PICKED gives, and that the primitive may: GO proves the rest for it 1 deeper
		(define (with-value picked d go)
			(let ((e (+ d 1)))
				(uses '(v) picked (go e (fst (at e e))
					(λ (goes) `(Lsyl (lz_asksGoes hS ,V hE) (iand (iand ,(ready e) ,(sums-in V (arith-by (op e) (snd (at e e))))) ,goes)))))))
		# the jump K to `answer` with the bit that CASE says
		(define (answer k d env picked case)
			(with-value picked d (λ (d says wrap)
				(let ((ns (caddr k)))
					(all-of '(g) (wrap `(Lsyl (lz_toAnswer ,@(map num ns) hK hZ ,V hE) (iand ,(truths d) (iand (iand ,(state d) (Lsyl lz_saysBit (iand ,says ,(case d))))
						(iand (iand ,((seen env (car ns)) d) ,((seen env (cadr ns)) d)) ,((seen env (caddr ns)) d)))))))))))
		(define (as-bit bit p) (λ (d) `(,(if (= bit 1) 'orld 'orrd) (iand ,(p d) ,refl))))
		# the test whether A and B are the same, where the depth D + 1 says it: GO has the bit and the rest
		(define (tested a b k d env go)
			(let ((side (λ (bit) ((equal64 bit a b (λ (d) 'anr)) k (+ d 1) env (λ (env) (go bit (after 1 k) (+ d 1) env))))))
				(split '(La1i em) (side 1) (side 0))))

		# -- The parts of an integer, which are at the depth E: (NUMBERS BIT SIGNS SIZE), SIZE says how it lies to 2^29

		(define (row e) (λ (d) (at d e)))
		(define (parts-of number signs size)
			(λ (e) (list (part-of (λ (d) (number (at d e)))) (λ (d) `(Lsyl lzSignIsBit ,(signs (at d e)))) (λ (d) (signs (at d e))) (λ (d) (size (at d e))))))
		(define small (parts-of (λ (p) (pth p 'anl 'anl 'anl)) snd (λ (p) (pth p 'anl 'anl 'anr))))
		(define wide (parts-of (λ (p) (pth `(Lsyl lz_digitsNat ,(pth p 'anl 'anr 'anl)) 'anr 'anl)) (λ (p) (pth p 'anl 'anr 'anr)) (λ (p) (pth p 'anr 'anr 'anl))))
		(define (value p) (car p))
		(define (bit p) (cadr p))
		(define (signs p) (caddr p))
		(define (size p) (cadddr p))
		(define (bit-nat p) (λ (d) `(Lsyl anl (Lsyl lzBitWord ,((bit p) d)))))
		(define (both f p q d) `(iand ,((f p) d) ,((f q) d)))
		(define (picked p q d by) `(Lsyl (!! lcbLess v) (iand (iand ,(both value p q d) ,(both signs p q d)) ,by)))
		(define (sized thm p q d low high) `(Lsyl ,thm (iand (iand ,(both bit p q d) ,(both value p q d)) (Lsyl lcbBelow (iand ,(both value low high d) ,(both size low high d))))))
		(define (count-nat e) (λ (d) `(Lsyl anl (Lsyl lz_digitsNat ,(pth (at d e) 'anl 'anr 'anl)))))

		(define (small-parts names side e d go) (uses names `(Lsyl (!! lz_smallParts ,@names) (Lsyl anl ,(number side e d))) go))
		(define (wide-parts names side not-low d go) (uses names `(Lsyl (!! lzWideParts ,@names) ,(wide-by side d not-low)) go))
		(define (other-big d) `(mtd ,(not-both d) (exp (iand ,(at (+ d 1) 2) anr))))

		# -- `below`, for the objects A and B with their parts at the depths E and F

		(define (to-below k d env picked e f)
			(with-value picked d (λ (d says wrap)
				(let*
					((p (λ (e . path) (apply pth (cons (at d e) path)))) (two (λ path `(iand ,(apply p (cons e path)) ,(apply p (cons f path)))))
						(digits (λ (e) `(iand ,(p e 'anl 'anr 'anl) ,(p e 'anr 'anl 'anl)))) (length (λ (e) (p e 'anr 'anr 'anr 'anl)))
						(top (λ (e) `(iand (iand (Lsyl lcmPredNat (iand ,((count-nat e) d) ,(length e))) ,(length e)) ,(p e 'anr 'anr 'anr 'anr)))))
					(jump 82 k d env (list (object V) (word-at (count-nat e) d) (object V) (word-at (count-nat f) d) (object 'hK) (object 'hZ))
						(wrap `(Lsyl (lz_belowDigits ,V ,V hK hZ ,V hE) (iand (iand ,(truths d) ,(state d)) (iand ,(two 'anl 'anl 'anl)
							(iand (iand (iand ,(digits e) ,(digits f)) (iand ,(top e) ,(top f))) ,says))))))))))

		# -- `less-big`

		(define k81 (body-of 81))
		(define (vals81 d) (list (object V) (object V) (word-at (word-nat 'anl) d) (word-at (word-nat 'anr) d) (object 'hK) (object 'hZ)))
		# from the test of the 1st word on, at depth D, where LOW says how it comes out
		(define (from-first bit low d go)
			((const 64 heap) k81 d (env0 vals81) (λ (env) ((below bit (word-nat 'anl) (lit heap) low) (after 1 k81) d env (λ (env)
				(branch (after 2 k81) d env bit (go ((if (= bit 1) then else-of) (after 2 k81)) env)))))))
		# the 1st integer is an object with its parts at depth 3, and depth 4 says whether the 2nd one is
		(define (sign-first d go)
			(from-first 0 (row 2) d (λ (k env)
				((sign-of (row 3) (word-nat 'anl)) k d env (λ (env) ((const 64 1) (after 3 k) d env (λ (env)
					(tested (bit-nat (wide 3)) (lit 1) (after 4 k) d env go))))))))
		(theorem F lcbLessBig ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (bound g n p k m b0 q d v n1 m1 b1 p1 d1 set)
				(hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (goal "i = lp_less" env81 81)
			`(!! iald g (skr_sets ,(split '(La1i em)
				(small-parts '(n p) 'anl 2 2 (wide-parts '(k m b0 q d) 'anr (other-big 3) 3
					(let ((one (small 3)) (other (wide 4)))
						(from-first 1 (row 2) 4 (λ (k env)
							((sign-of (row 4) (word-nat 'anr)) k 4 env (λ (env) ((const 64 0) (after 3 k) 4 env (λ (env)
								(tested (bit-nat other) (lit 0) (after 4 k) 4 env (λ (bit k d env)
									(answer k d env (picked one other d (sized 'lz_lessUnder one other d one other)) (as-bit bit (row 5))))))))))))))
				(wide-parts '(n m b0 p d) 'anl (at 2 2) 2 (split '(La1i em)
					(small-parts '(k q) 'anr 4 4
						(let ((one (wide 3)) (other (small 5)))
							(sign-first 5 (λ (bit k d env)
								((below 1 (word-nat 'anr) (lit heap) (row 4)) k d env (λ (env) (branch (after 1 k) d env 1
									(answer (then (after 1 k)) d env (picked one other d (sized 'lz_lessOver one other d other one)) (as-bit bit (row 6))))))))))
					(wide-parts '(n1 m1 b1 p1 d1) 'anr (at 4 4) 4
						(let ((one (wide 3)) (other (wide 5)))
							(sign-first 5 (λ (bit k d env)
								((below 0 (word-nat 'anr) (lit heap) (row 4)) k d env (λ (env) (branch (after 1 k) d env 0
									(let ((k (else-of (after 1 k))))
										((sign-of (row 3) (word-nat 'anl)) k d env (λ (env) ((sign-of (row 5) (word-nat 'anr)) (after 3 k) d env (λ (env)
											(tested (bit-nat one) (bit-nat other) (after 6 k) d env (λ (same k d env)
												(branch k d env same
													(if (= same 0)
														(answer (else-of k) d env (picked one other d `(Lsyl lz_lessSigns (iand ,(both cadr one other d) ,(at d 7)))) (as-bit bit (row 6)))
														(branch (then k) d env bit
															(if (= bit 1)
																(let ((k (then (then k))))
																	((count-of (row 5) (word-nat 'anr)) k d env (λ (env) ((count-of (row 3) (word-nat 'anl)) (after 3 k) d env (λ (env)
																		(to-below (after 6 k) d env (picked one other d `(Lsyl lz_lessMinus (iand ,(at d 7) ,(at d 6)))) 5 3))))))
																(let ((k (else-of (then k))))
																	((count-of (row 3) (word-nat 'anl)) k d env (λ (env) ((count-of (row 5) (word-nat 'anr)) (after 3 k) d env (λ (env)
																		(to-below (after 6 k) d env (picked one other d `(Lsyl lz_lessPlus (iand (iand ,(at d 7) ,((cadr one) d)) ,(at d 6)))) 3 5))))))))))))))))))))))))))))))

		# -- `big`

		(define (nat-op n) (λ (d) `(mpbird (Lsyl bNatCong ,(op d)) (La1i ,(bkM-nat n)))))
		(define (vals76 n) (λ (d) (cons (word-at (nat-op n) d) (vals81 d))))
		(define k76 (body-of 76))
		(theorem F lcbBigLess ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (bound g n p k m b0 q d v n1 m1 b1 p1 d1 set)
				(hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (goal "i = lp_less" env76 76)
			`(!! iald g (skr_sets ,((const 64 11) k76 1 (env0 (vals76 12)) (λ (env)
				((equal64 0 (nat-op 12) (lit 11) (λ (d) `(mpbird (noteqd (Lsyl Teqeq1 ,(op d))) (La1i ,(ne 12 11))))) (after 1 k76) 1 env (λ (env) (branch (after 2 k76) 1 env 0
					(let ((k (else-of (after 2 k76))))
						((const 64 12) k 1 env (λ (env) ((equal64 1 (nat-op 12) (lit 12) op) (after 1 k) 1 env (λ (env) (branch (after 2 k) 1 env 1
							(jump 81 (then (after 2 k)) 1 env (vals81 1) `(Lsyl (!! lcbLessBig g n p k m b0 q d v n1 m1 b1 p1 d1 hS hE hK hZ) ,(up 1)))))))))))))))))

		# X and Y have other words
		(define (differ d)
			(split '(La1i em)
				`(Lsyl lz_smallNotWide (iand (Lsyl anl ,(number 'anl (+ d 1) (+ d 1))) ,(wide-by 'anr (+ d 1) `(mtd ,(not-both (+ d 1)) (exp (iand ,(at (+ d 2) (+ d 1)) anr))))))
				(split '(La1i em)
					`(mtd (Lsyl lz_smallNotWide (iand (Lsyl anl ,(number 'anr (+ d 2) (+ d 2))) ,(wide-by 'anl (+ d 2) (at (+ d 2) (+ d 1))))) (exp (opsSym anr)))
					`(Lsyl lz_wideNotSame (iand (iand ,(wide-by 'anl (+ d 2) (at (+ d 2) (+ d 1))) ,(wide-by 'anr (+ d 2) (at (+ d 2) (+ d 2)))) ,(at (+ d 2) d))))))
		(define (pick-equal d) `(Lsyl (!! lcbEqual v) (iand ,((int-of 'anl) d) ,((int-of 'anr) d))))
		# the 2 words are the same, by depth 2, so none is below 2^31
		(theorem F lcbNoneFirst ((D G class)) #"~ (paLT D u80000000 /\ paLT G u80000000) /\ D = G -> ~ paLT D u80000000" '(mtd anl (exp (iand anr (mpbid (Lsyl word_ltCongL anlr) anr)))))
		(theorem F lcbNoneLast ((D G class)) #"~ (paLT D u80000000 /\ paLT G u80000000) /\ D = G -> ~ paLT G u80000000" '(mtd anl (exp (iand (mpbird (Lsyl word_ltCongL anlr) anr) anr))))
		(theorem F lcbBigEqual ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (bound g n m b0 p d n1 m1 b1 p1 d1 v set)
				(hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (goal "i = lp_equal" env76 76)
			`(!! iald g (skr_sets ,((const 64 11) k76 1 (env0 (vals76 11)) (λ (env)
				((equal64 1 (nat-op 11) (lit 11) op) (after 1 k76) 1 env (λ (env) (branch (after 2 k76) 1 env 1
					(tested (word-nat 'anl) (word-nat 'anr) (then (after 2 k76)) 1 env (λ (bit k d env)
						(branch k d env bit
							(if (= bit 0)
								(let ((k (else-of k)))
									((const 1 0) k d env (λ (env) (answer (after 1 k) d env (pick-equal d) (as-bit 0 (λ (d) `(Lsyl ,(differ 2) ,(up (- d 2)))))))))
								(let ((none (λ (thm d) `(Lsyl ,thm (iand ,(not-both d) ,(at d 2))))) (k (then k)))
									(wide-parts '(n m b0 p d) 'anl (none 'lcbNoneFirst 2) 2 (wide-parts '(n1 m1 b1 p1 d1) 'anr (none 'lcbNoneLast 3) 3
										((count-of (row 3) (word-nat 'anl)) k 4 env (λ (env)
											(with-value (pick-equal 4) 4 (λ (d says wrap)
												(let*
													((p (λ (e . path) (apply pth (cons (at d e) path))))
														(side (λ (e) `(iand (iand ,((count-nat e) d) ,(p e 'anr 'anl 'anl)) (iand ,(p e 'anl 'anr 'anr) ,(p e 'anr 'anl 'anr)))))
														(same `(Lsyl lz_wideSame (iand (iand ,(side 3) ,(side 4)) (iand (iand ,((value (wide 3)) d) ,((value (wide 4)) d)) ,(at d 2))))))
													(jump 79 (after 3 k) d env (list (object V) (object V) (word-at (count-nat 3) d) (object 'hK) (object 'hZ))
														(wrap `(Lsyl (lz_sameDigits ,V ,V hK hZ ,V hE) (iand (iand ,(truths d) ,(state d)) (iand (iand ,(p 3 'anl 'anl 'anl) ,(p 4 'anl 'anl 'anl))
															(iand (iand ,(p 3 'anl 'anr 'anl) (Lsyl lcbDigits (iand ,(pth same 'anl 'anl) ,(p 4 'anl 'anr 'anl))))
																(iand ,(p 3 'anr 'anl 'anl) (mpbid (Lsyl lzSaysC ,(snd same)) ,says))))))))))))))))))))))))))))
		(define goal76 (goal #"(i = lp_equal \/ i = lp_less)" env76 76))
		(theorem F lcbBig ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (bound g n p k m b0 q d v n1 m1 b1 p1 d1 set)
				(hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) goal76
			(let ((with `(iand ,(ready 1) (iand ,(state 1) (iand ,((fact 'anl) 1) anr)))))
				(split ((fact 'anr) 0) `(Lsyl (!! lcbBigEqual g n m b0 p d n1 m1 b1 p1 d1 v hS hE hK hZ) ,with)
					`(Lsyl (!! lcbBigLess g n p k m b0 q d v n1 m1 b1 p1 d1 hS hE hK hZ) ,with))))
		(theorem F pub lz_bigCompare((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) goal76
			(with-dummies (a1 a2 a3 a4 a5 a6 a7 a8 a9 c1 c2 c3 c4 c5) '(lcbBig hS hE hK hZ)))
))
