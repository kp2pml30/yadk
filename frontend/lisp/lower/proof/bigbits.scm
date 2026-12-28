# The block `big-bits`: a shift goes to `shift-count`, and for a bit op a small integer becomes 1 digit
(define-library (frontend lisp lower proof bigbits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof lets) const below equal64 branch after then else-of seen lit given)
		(only (frontend lisp lower proof digitloop) env-of any word)
		(only (frontend lisp lower proof strings) digit-ops object word-at env0 part-of ready state fact)
		(only (frontend lisp lower proof wideword) count-of sign-of)
		(only (frontend lisp lower proof bigwide) tight-of)
		(only (frontend lisp lower proof bigsmall) all-names small-wide make-by nat-j nat-d over less object-of int-of number wide-by)
		(prefix (only (frontend lisp lower proof bigsmall) F) frontend/lisp/lower/proof/bigsmall:)
		(prefix (only (frontend lisp lower proof shiftcount) F) frontend/lisp/lower/proof/shiftcount:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/bigbits"))
		(import-unit F frontend/lisp/lower/proof/bigsmall:F)
		(import-unit F frontend/lisp/lower/proof/shiftcount:F)
		(define V 'xSetS)
		(define heap (expt 2 31))
		(define shift-ops #"(i = lp_shl \/ i = lp_shr)")
		(define bit-ops #"((i = lp_band \/ i = lp_bior) \/ i = lp_bxor)")
		(define k115 (body-of 115))
		(define (runtime d) `(Lsyl anr (Lsyl lz_readyHas ,(fst (ready d)))))
		(define op (fact 'anr))
		(define F
			(fold
				(λ (u row)
					(add-theorem u (string->symbol (str "lbbAt" (car row))) '((i set)) (str "i = " (number-text (car row)) " -> " (cadr row) "paLT i " (number-text 28))
						`(:steps (by lia :cert ,(caddr row)))))
				F '((26 "" ((0 1))) (27 "" ((0 1))) (28 "~ " ((0 -1))) (29 "~ " ((0 -1))) (30 "~ " ((0 -1))))))
		(theorem F lbbBelow ((i set)) (str shift-ops " -> paLT i " (number-text 28)) '(eori lbbAt26 lbbAt27))
		(theorem F lbbPast ((i set)) (str bit-ops " -> ~ paLT i " (number-text 28)) '(eori (eori lbbAt28 lbbAt29) lbbAt30))
		# the jump K at depth D to the block N with VALS, by GOAL
		(define (jump n k d env vals goal)
			(let ((ns (caddr k))) (run-to n (map num ns) (map (λ (n) ((seen env n) d)) ns) vals (runtime d) (all-of '(g) goal))))

		# -- The shifts

		(define (facts ops)
			(str #"((((lz_rep Y C H x a /\ lz_word H x D1) /\ (lz_rep Y C H y b /\ lz_word H y D2)) /\ ((lp_isInt a /\ lp_isInt b) /\ ~ (paLT D1 u80000000 /\ paLT D2 u80000000))) /\ " ops ")"))
		(define (goal ops n)
			(str (given "(lz_sums i a b)" (facts ops)) " -> lz_goes U I T P Y C L H M "
				(env-of (word "i") (any "x") (any "y") (word "D1") (word "D2") (any "K") (any "Z")) " lzb_" (number->string n) " S"))
		(define (nat-of side) (λ (d) `(Lsyl lz_wordNat ,((fact 'anl 'anl side 'anr) d))))
		(theorem F lbbShift ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (bound g set) (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (goal shift-ops 115)
			(let*
				((nat-i (λ (d) `(Lsyl lscOp ,(op d))))
					(vals (λ (d) (list (word-at nat-i d) (object V) (object V) (word-at (nat-of 'anl) d) (word-at (nat-of 'anr) d) (object 'hK) (object 'hZ))))
					(integer (λ (side) `(iand ,((fact 'anl 'anl side) 1) ,((int-of side) 1)))))
				`(!! iald g (skr_sets
					,((const 64 28) k115 1 (env0 vals) (λ (env) ((below 1 nat-i (lit 28) (λ (d) `(Lsyl lbbBelow ,(op d)))) (after 1 k115) 1 env (λ (env)
						(branch (after 2 k115) 1 env 1
							(jump 116 (then (after 2 k115)) 1 env (vals 1)
								`(Lsyl (lz_shiftCount hS hE hK hZ) (iand (iand (iand ,(ready 1) ,(state 1)) ,(op 1)) (iand ,(integer 'anl) ,(integer 'anr))))))))))))))

		# -- The bit ops, where 1 integer is small

		(define (string-op d) `(orrd ,(op d)))
		(define (nat-i d) `(Lsyl lzOpNat ,(string-op d)))
		# from the test of the op at depth D on, by GO
		(define (past d env go)
			((const 64 28) k115 d env (λ (env) ((below 0 nat-i (lit 28) (λ (d) `(Lsyl lbbPast ,(op d)))) (after 1 k115) d env (λ (env)
				(branch (after 2 k115) d env 0 (go (else-of (after 2 k115)) env)))))))
		(define (one-goal x1 x2 env)
			(str (given (str "(lz_sums i " x1 " " x2 ")") (str "(" (small-wide "X1" "X2") #" /\ paLT J u80000000) /\ " bit-ops)) " -> lz_goes U I T P Y C L H M " env " lzb_115 S"))
		(theorem F lbbFirst ((U I T P Y C L H M J A B D X1 X2 E K Z W S class) (i set) (bound g o j e v n m b p d o1 n1 b1 p1 q1 s1 i1 e1 m1 n2 t i2 r m2 b2 p2 q set)
				(hA #"xSet A") (hB #"xSet B") (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z"))
			(one-goal "X1" "X2" (env-of (word "i") (any "A") (any "B") (word "J") (word "D") (any "K") (any "Z")))
			`(!! iald g (skr_sets
				,(past 1 (env0 (λ (d) (list (word-at nat-i d) (object 'hA) (object 'hB) (word-at nat-j d) (word-at nat-d d) (object 'hK) (object 'hZ)))) (λ (k env)
					((const 64 heap) k 1 env (λ (env) ((below 1 nat-j (lit heap) less) (after 1 k) 1 env (λ (env) (branch (after 2 k) 1 env 1
						(make-by string-op (then (after 2 k)) 1 env (list (word-at nat-i 1) (word-at nat-j 1) (object 'hB) (word-at nat-d 1) (object 'hK) (object 'hZ)) 'lzFirstDigit)))))))))))
		(theorem F lbbSecond ((U I T P Y C L H M J A B D X1 X2 E K Z W S class) (i set) (bound g o j e v n m b p d o1 n1 b1 p1 q1 s1 i1 e1 m1 n2 t i2 r m2 b2 p2 q set)
				(hA #"xSet A") (hB #"xSet B") (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z"))
			(one-goal "X2" "X1" (env-of (word "i") (any "B") (any "A") (word "D") (word "J") (any "K") (any "Z")))
			`(!! iald g (skr_sets
				,(past 1 (env0 (λ (d) (list (word-at nat-i d) (object 'hB) (object 'hA) (word-at nat-d d) (word-at nat-j d) (object 'hK) (object 'hZ)))) (λ (k env)
					((const 64 heap) k 1 env (λ (env) ((below 0 nat-d (lit heap) over) (after 1 k) 1 env (λ (env) (branch (after 2 k) 1 env 0
						(let ((k (else-of (after 2 k))))
							((below 1 nat-j (lit heap) less) k 1 env (λ (env) (branch (after 1 k) 1 env 1
								(make-by string-op (then (after 1 k)) 1 env (list (word-at nat-i 1) (object 'hB) (word-at nat-d 1) (word-at nat-j 1) (object 'hK) (object 'hZ)) 'lzSecondDigit)))))))))))))))

		# -- The bit ops of 2 integers in objects

		(theorem F lbbWide ((U I T P Y C L H M A B D1 D2 E K Z W S V1 V2 class) (i set) (bound g n m b p d n1 m1 b1 p1 d1 set)
				(hA #"xSet A") (hB #"xSet B") (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z"))
			(str (given "(lz_sums i V1 V2)" (str #"(lz_wide H A V1 D1 /\ lz_wide H B V2 D2) /\ " bit-ops)) " -> lz_goes U I T P Y C L H M "
				(env-of (word "i") (any "A") (any "B") (word "D1") (word "D2") (any "K") (any "Z")) " lzb_115 S")
			(let*
				((nat-w (λ (side) (λ (d) `(Lsyl lz_wordNat (Lsyl lzWideWord ,((fact 'anl side) d))))))
					(row (λ (e) (λ (d) (at d e))))
					(nat-n (λ (e) (λ (d) `(Lsyl anl (Lsyl lz_digitsNat ,((part-of (row e) 'anl 'anr 'anl) d))))))
					(nat-p (λ (e) (λ (d) `(Lsyl anl (Lsyl lzTrimSign ,((part-of (row e) 'anl 'anr 'anr) d))))))
					(over (λ (e) (λ (d) `(Lsyl lzWideOver (iand (iand ,((nat-n e) d) ,((nat-p e) d)) ,((part-of (row e) 'anr 'anl 'anr) d))))))
					(positive (λ (e) `(Lsyl lzWidePos (iand ,((nat-n e) 3) ,((part-of (row e) 'anr 'anr 'anr 'anl) 3)))))
					(both (λ path `(iand ,((apply part-of (cons (row 2) path)) 3) ,((apply part-of (cons (row 3) path)) 3))))
					(facts
						`(iand ,(ready 3) (iand ,(state 3) (iand
							(iand (iand ,(both 'anl 'anl 'anl) (iand ,(both 'anl 'anr 'anl) (iand ,(both 'anr 'anl 'anl) (iand ,(positive 2) ,(positive 3))))) ,(both 'anl 'anr 'anr))
							(iand (iand ,(tight-of (row 2) 3) ,(tight-of (row 3) 3)) ,(string-op 3)))))))
				`(!! iald g (skr_sets
					,(uses '(n m b p d) `(Lsyl (!! lzWideParts n m b p d) ,((fact 'anl 'anl) 1)) (uses '(n1 m1 b1 p1 d1) `(Lsyl (!! lzWideParts n1 m1 b1 p1 d1) ,((fact 'anl 'anr) 2))
						(past 3 (env0 (λ (d) (list (word-at nat-i d) (object 'hA) (object 'hB) (word-at (nat-w 'anl) d) (word-at (nat-w 'anr) d) (object 'hK) (object 'hZ)))) (λ (k env)
							((const 64 heap) k 3 env (λ (env) ((below 0 (nat-w 'anl) (lit heap) (over 2)) (after 1 k) 3 env (λ (env) (branch (after 2 k) 3 env 0
								(let ((k (else-of (after 2 k))))
									((below 0 (nat-w 'anr) (lit heap) (over 3)) k 3 env (λ (env) (branch (after 1 k) 3 env 0
										(let ((k (else-of (after 1 k))))
											((count-of (row 2) (nat-w 'anl)) k 3 env (λ (env) ((sign-of (row 2) (nat-w 'anl)) (after 3 k) 3 env (λ (env)
												((count-of (row 3) (nat-w 'anr)) (after 6 k) 3 env (λ (env) ((sign-of (row 3) (nat-w 'anr)) (after 9 k) 3 env (λ (env)
													(jump 84 (after 12 k) 3 env
														(list (word-at nat-i 3) (object 'hA) (word-at (nat-n 2) 3) (word-at (nat-p 2) 3) (object 'hB) (word-at (nat-n 3) 3) (word-at (nat-p 3) 3) (object 'hK) (object 'hZ))
														`(Lsyl (lz_toStrings hA hB ,V ,V ,V hS hE hK hZ) ,facts))))))))))))))))))))))))))))

		# -- `big-bits`

		(define both-ops (str "(" shift-ops #" \/ " bit-ops ")"))
		(define digit-names `(g o j e v n m b0 ,@(cdr (cdr (cdr all-names)))))
		(define F (add-theorem F 'lbbBits `((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (bound ,@digit-names n3 m3 b3 p3 d3 set)
				(hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z"))
			(goal both-ops 115)
			(let*
				((with (λ (d facts) `(iand ,(ready d) (iand ,(state d) (iand ,facts ,(at d 1))))))
					(not-both (λ (d) ((fact 'anl 'anr 'anr) d))))
				(split ((fact 'anr) 0)
					`(Lsyl (!! lbbShift g hS hE hK hZ) ,(with 1 ((fact 'anl) 1)))
					(split '(La1i em)
						`(Lsyl (!! lbbFirst ,@digit-names ,V ,V hS hE hK hZ) ,(with 2 `(iand (iand ,(number 'anl 2 2) ,(wide-by 'anr 2 `(mtd ,(not-both 2) (exp (iand ,(at 3 2) anr))))) ,(at 2 2))))
						(split '(La1i em)
							`(Lsyl (!! lbbSecond ,@digit-names ,V ,V hS hE hK hZ) ,(with 3 `(iand (iand ,(number 'anr 3 3) ,(wide-by 'anl 3 (at 3 2))) ,(at 3 3))))
							`(Lsyl (!! lbbWide g n m b0 p d n3 m3 b3 p3 d3 ,V ,V hS hE hK hZ) ,(with 3 `(iand ,(wide-by 'anl 3 (at 3 2)) ,(wide-by 'anr 3 (at 3 3)))))))))))
		(theorem F pub lz_bigBits ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (goal both-ops 115)
			(named `(!! lbbBits ,@(map (λ (n) (string->symbol (str "f" n))) (iota 1 1 (+ 6 (length digit-names)))) hS hE hK hZ)))

		# -- `big`

		(define F
			(fold
				(λ (u n)
					(add-theorem u (string->symbol (str "lbbOver" n)) '((i set)) (str "i = " (number-text n) " -> pNat i /\\ paLT " (number-text 25) " i")
						`(:steps (iand (mpbiri ,(bkM-nat n) bNatCong) (by lia :cert ((0 -1)))))))
				F (iota 26 1 31)))
		(theorem F lbbOver ((i set)) (str both-ops " -> pNat i /\\ paLT " (number-text 25) " i") '(eori (eori lbbOver26 lbbOver27) (eori (eori lbbOver28 lbbOver29) lbbOver30)))
		(theorem F lbbNot11 ((i set)) (str "pNat i /\\ paLT " (number-text 25) " i -> ~ i = " (number-text 11)) (proof (by lia :cert (gt ((0 1))))))
		(theorem F lbbNot12 ((i set)) (str "pNat i /\\ paLT " (number-text 25) " i -> ~ i = " (number-text 12)) (proof (by lia :cert (gt ((0 1))))))
		(theorem F lbbBig ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (bound g set) (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (goal both-ops 76)
			(let*
				((k (body-of 76)) (over (λ (d) `(Lsyl lbbOver ,(op d)))) (nat-i (λ (d) `(Lsyl anl ,(over d))))
					(vals (λ (d) (list (word-at nat-i d) (object V) (object V) (word-at (nat-of 'anl) d) (word-at (nat-of 'anr) d) (object 'hK) (object 'hZ))))
					(not (λ (n thm k env go)
						((const 64 n) k 1 env (λ (env) ((equal64 0 nat-i (lit n) (λ (d) `(Lsyl ,thm ,(over d)))) (after 1 k) 1 env (λ (env)
							(branch (after 2 k) 1 env 0 (go (else-of (after 2 k)) env)))))))))
				`(!! iald g (skr_sets
					,(not 11 'lbbNot11 k (env0 vals) (λ (k env) (not 12 'lbbNot12 k env (λ (k env)
						((const 64 25) k 1 env (λ (env) ((below 1 (lit 25) nat-i (λ (d) `(Lsyl anr ,(over d)))) (after 1 k) 1 env (λ (env)
							(branch (after 2 k) 1 env 1
								(jump 115 (then (after 2 k)) 1 env (vals 1) `(Lsyl (lz_bigBits hS hE hK hZ) ,(up 1))))))))))))))))
		(define all-ops (str "(" digit-ops #" \/ " both-ops ")"))
		(theorem F lbbAll ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (bound g o j e v n m b0 p d o1 n1 b1 p1 q1 s1 i1 e1 m1 n2 t i2 r m2 b2 p2 q set)
				(hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (goal all-ops 76)
			(let ((with `(iand ,(ready 1) (iand ,(state 1) (iand ,((fact 'anl) 1) anr)))))
				(split ((fact 'anr) 0) `(Lsyl (!! lzToBig ,@digit-names hS hE hK hZ) ,with) `(Lsyl (!! lbbBig g hS hE hK hZ) ,with))))
		(theorem F pub lz_toBig ((U I T P Y C L H M D1 D2 E K Z W S class) (i x y a b set) (hS #"xSet S") (hE #"xSet E") (hK #"xSet K") (hZ #"xSet Z")) (goal all-ops 76)
			(with-dummies (a1 a2 a3 a4 a5 a6 a7 a8 a9 c1 c2 c3 c4 c5 c6 c7 c8 c9 f1 f2 f3 f4 f5 f6 f7 f8 f9) '(lbbAll hS hE hK hZ)))
))
