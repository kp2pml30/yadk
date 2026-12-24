# The primitives of 1 argument: the blocks `unary` and `tests` to `tests4`
(define-library (frontend lisp lower proof unary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look enter word-of)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to BIT)
		(only (frontend lisp lower proof rows) lit)
		(only (frontend lisp lower proof tests) stores lit-nat width put const-let bits-let branch eq-op ltu-op trunc-let says-jump world-cont runtime-of)
		(prefix (only (frontend lisp lower proof tests) F) frontend/lisp/lower/proof/tests:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/unary"))
		(import-unit F frontend/lisp/lower/proof/tests:F)
		(define V 'xSetS)

		# -- The exits that are proved elsewhere

		(define listed #"((skv_is e u1 (pr yo_any X) /\ skv_is e u2 (pr (yb_bv u40) mz)) /\ skv_is e (Tb1 u1) (pr yo_any X)) /\ (skv_is e u4 (pr yo_any K) /\ skv_is e (Tb1 u2) (pr yo_any Z))")
		(define said #"skv_is e u1 (pr yo_any X) /\ skv_is e u2 (pr yo_any Z)")
		(def F lz_listing ((U I T P Y C L H M X K Z S class) (dummy e set)) wff (str "A. e (" listed " -> lz_goes U I T P Y C L H M e lzb_27 S)"))
		(def F lz_saying ((U I T P Y C L H M X Z S class) (dummy e set)) wff (str "A. e (" said " -> lz_goes U I T P Y C L H M e lzb_55 S)"))
		(theorem F lzListedC ((U I T P Y C L H M X K Z S G class) (e set))
			(str "e = G -> ((" listed " -> lz_goes U I T P Y C L H M e lzb_27 S) <-> ((((skv_is G u1 (pr yo_any X) /\\ skv_is G u2 (pr (yb_bv u40) mz)) /\\ skv_is G (Tb1 u1) (pr yo_any X)) /\\ (skv_is G u4 (pr yo_any K) /\\ skv_is G (Tb1 u2) (pr yo_any Z))) -> lz_goes U I T P Y C L H M G lzb_27 S))")
			(proof (by congr)))
		(theorem F lzSaidC ((U I T P Y C L H M X Z S G class) (e set))
			(str "e = G -> ((" said " -> lz_goes U I T P Y C L H M e lzb_55 S) <-> ((skv_is G u1 (pr yo_any X) /\\ skv_is G u2 (pr yo_any Z)) -> lz_goes U I T P Y C L H M G lzb_55 S))")
			(proof (by congr)))
		(define (instance cong)
			`(!! iald g (exp (!! opsUse e ,(pth 'anr 'anr 'anl) (Lmpd ,(snd (up 1)) ,(all-of '(g) `(Lmpd ,(pth (up 1) 'anl 'anr) (mpbid (Lsyl ,cong anr) ,(all-of '(e) (pth (up 1) 'anl 'anl))))))))))
		(theorem F lzListingAt ((U I T P Y C L H M X K Z S G class) (bound e g set))
			(str "lz_listing U I T P Y C L H M X K Z S /\\ (((skv_is G u1 (pr yo_any X) /\\ skv_is G u2 (pr (yb_bv u40) mz)) /\\ skv_is G (Tb1 u1) (pr yo_any X)) /\\ "
				"(skv_is G u4 (pr yo_any K) /\\ skv_is G (Tb1 u2) (pr yo_any Z))) -> lz_goes U I T P Y C L H M G lzb_27 S")
			(instance 'lzListedC))
		(theorem F lzSayingAt ((U I T P Y C L H M X Z S G class) (bound e g set))
			#"lz_saying U I T P Y C L H M X Z S /\ (skv_is G u1 (pr yo_any X) /\ skv_is G u2 (pr yo_any Z)) -> lz_goes U I T P Y C L H M G lzb_55 S"
			(instance 'lzSaidC))

		# -- The statement of the blocks with the parameters of `unary`

		(define asks "((~ i = (Tb1 (Tb0 (Tb0 (Tb1 u1)))) -> lz_asks W s c (lz_unaryOf i v)) /\\ ((i = (Tb0 (Tb1 u4)) -> lz_listing U I T P Y C L H M x k z s) /\\ (i = (Tb1 (Tb0 (Tb0 (Tb1 u1)))) -> lz_saying U I T P Y C L H M x z s)))")
		(define object (str "((" world-cont " /\\ (lz_rep Y C H x v /\\ lz_word H x w)) /\\ pNat i)"))
		(define names "(((skv_is G u1 (pr (yb_bv u40) i) /\\ skv_is G u2 (pr yo_any x)) /\\ skv_is G (Tb1 u1) (pr (yb_bv u40) w)) /\\ (skv_is G u4 (pr yo_any k) /\\ skv_is G (Tb1 u2) (pr yo_any z)))")
		(define (nots ns) (fold (λ (t n) (str "(" t " /\\ ~ i = " (lit n) ")")) "T." ns))
		# block N, where the number of the primitive is none of NS
		(define (statement n ns)
			(str "((lz_ready U I T P Y C L W /\\ " asks ") /\\ " object ") /\\ (" (nots ns) " /\\ " names ") -> lz_goes U I T P Y C L H M G lzb_" (number->string n) " s"))
		# its parts at depth D
		(define (part . path) (λ (d) (apply pth (cons (up d) path))))
		(define ready (part 'anl 'anl 'anl))
		(define world (part 'anl 'anr 'anl 'anl))
		(define repped (part 'anl 'anr 'anl 'anr))
		(define nat-i (part 'anl 'anr 'anr))
		(define (nat-w d) `(Lsyl lz_wordNat ,(snd (repped d))))
		(define (obj d) `(iand (Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(fst (world d))))) ,(repped d)))
		(define (env0 d)
			(let ((p (λ path (apply pth (cons (up d) (cons 'anr (cons 'anr path)))))))
				`((1 ,(p 'anl 'anl 'anl) #f) (2 ,(p 'anl 'anl 'anr) #f) (3 ,(p 'anl 'anr) #f) (4 ,(p 'anr 'anl) #f) (5 ,(p 'anr 'anr) #f))))
		(define (deeper p) `(Lsyl ,p anl))
		# IS says at depth D that i is N
		(define (asked d n is) `(iand ,(ready d) (Lmpd (mtd (La1i ,(ne n 25)) (exp ,(tr2 (deeper is) 'anr))) ,((part 'anl 'anl 'anr 'anl) d))))
		(define (allows name is)
			(let ((row (λ (part) `(Lsyl ,(string->symbol (str "lzRow" name part)) (iand ,(deeper is) anr)))))
				`(iand (exp (Lsyl (lz_unaryIn ,(pS (num 7) (num 0))) ,(row "Yes"))) (exp (Lsyl (lz_unaryIn ,(pS (num 1) (num 0))) ,(row "No"))))))
		# P or not, by IFF from the end of the context, which is a fact or its negation
		(define (by-iff yes? iff) (if yes? `(mpbid ,iff anr) `(mtd anr (exp (mpbird ,(deeper iff) anr)))))
		# the answer of the bit YES? at T, which KIND says of v
		(define (answer t yes? env d n name is kind)
			(says-jump t 4 5 env d `(iand ,(asked d n is) ,(allows name is)) (world d) (if yes? `(orld (iand ,kind ,refl)) `(orrd (iand ,kind ,refl)))))
		(define (lift n p) (if (= n 0) p `(Lsyl ,p ,(up n))))
		# whether i is N, at the lets K of N and of the test
		(define (number-let k d n env go)
			(const-let k d 64 n env (λ (k env) (bits-let k d (eq-op 64 1 (- (cadr k) 1) nat-i (λ (_) (lit-nat n))) env go))))
		(define (word-let k d n env go)
			(const-let k d 64 n env (λ (k env) (bits-let k d (eq-op 64 3 (- (cadr k) 1) nat-w (λ (_) (lit-nat n))) env go))))

		(define any-of-set (cons ANY `(La1i ,V)))
		# to block N with the names XS of the values VALS, and there GO with the environment
		(define (to-block n xs vals env d go)
			(run-to n (map num xs) (map (λ (x) (look (env d) x)) xs) vals (runtime-of (ready d)) (all-of '(g) (go (enter vals)))))
		(define (five d) (list (word-of (nat-i d)) any-of-set (word-of (nat-w d)) any-of-set any-of-set))
		(define (names-in e) `(iand (iand (iand ,(look e 1) ,(look e 2)) ,(look e 3)) (iand ,(look e 4) ,(look e 5))))
		# to the block with more tests, by its theorem, where KNOWN extends what i is not
		(define (to-tests n thm env d known)
			(to-block n '(1 2 3 4 5) (five d) env d (λ (e) `(Lsyl ,thm (iand ,(fst (up d)) (iand ,known ,(names-in e)))))))

		# -- The parts of a pair and of a typed value

		(theorem F lzRepAt ((Y C H X V U class)) #"V = U -> (lz_rep Y C H X V <-> lz_rep Y C H X U)" (proof (by congr)))
		(theorem F lzPairE ((v set) (bound a b set)) #"lz_aPair v -> E. a E. b v = lm_pair a b" 'Lid)
		(theorem F lzTypedE ((v set) (bound a b set)) #"lz_aTyped v -> E. a E. b v = lp_typed a b" 'Lid)
		# to `part` with the bit YES? at T, which KIND says of v, and the slot at name S: the SIDE of FIELDS for the row NAME of N
		(define (to-part yes? env d t s slot n name is kind open fields side)
			(let ((vals (λ (d) (list (cons BIT `(La1i ,(num (if yes? 1 0)))) (word-of (lit-nat slot)) any-of-set any-of-set any-of-set))) (row (string->symbol (str "lzRow" name))) (only (string->symbol (str "lzOnly" name))))
				(if yes?
					(uses '(a b) `(Lsyl (!! ,open a b) ,kind)
						(let ((d (+ d 1)) (is (deeper is)))
							(to-block 9 (list t s 2 4 5) (vals d) env d
								(λ (e) `(Lsyl (lz_partYes ,(num slot)) (iand (iand (iand ,(asked d n is) (Lsyl (lz_unaryIn ,V) (Lsyl ,row (iand ,is anr))))
									(iand ,(world d) ,(side (snd `(Lsyl ,fields (mpbid (Lsyl lzRepAt anr) ,(fst (repped d)))))))) ,(names-in e)))))))
					(to-block 9 (list t s 2 4 5) (vals d) env d
						(λ (e) `(Lsyl (!! lz_partNo y) (iand (iand (iand ,(asked d n is) (!! lz_unaryNone y (sylc absurd ,(deeper kind) (Lsyl ,only (iand ,(deeper is) anr)))))
							,(fst (world d))) ,(names-in e))))))))

		(theorem F lzPairNum () #"Tb1 u40000000 = pAdd u80000000 (pAdd (pMul u10 mz) u1)" (proof (by lia)))
		(theorem F lzTypedNum () #"Tb1 (Tb1 (Tb1 u10000000)) = pAdd u80000000 (pAdd (pMul u10 mz) (Tb1 (Tb1 u1)))" (proof (by lia)))
		(define (literal num) `(ibid (exp (mpbid anl (mEqTrd anr (La1i ,num)))) (exp (mEqTrd (mpbird anl anr) (opsSym (La1i ,num))))))
		(theorem F lzPairLit ((W class) (Q wff)) #"(W = lz_isPair <-> Q) -> (W = Tb1 u40000000 <-> Q)" (literal 'lzPairNum))
		(theorem F lzTypedLit ((W class) (Q wff)) #"(W = lz_isTyped <-> Q) -> (W = Tb1 (Tb1 (Tb1 u10000000)) <-> Q)" (literal 'lzTypedNum))

		# -- The blocks

		# the lets K compare i with the number of each of ROWS, (N . GO), and its GO goes on; else GO gets what i is not
		(define (cases k d env known rows go)
			(if (null? rows) (go k env d known)
				(number-let k d (caar rows) env
					(λ (k yes? env d) (branch k yes? env d
						(λ (k) (if yes? ((cdar rows) k env d) (cases k d env (λ (e) `(iand ,(known e) ,(at e d))) (cdr rows) go))))))))
		(define known (part 'anr 'anl))
		(define (block body) `(!! iald g (skr_sets ,body)))
		(define params '((U I T P Y C L H M G W class) (s c k z x v w i set)))
		(define of-8 '())
		(define of-10 (append of-8 '(1 2)))
		(define of-11 (append of-10 '(3 4 13 14)))
		(define of-12 (append of-11 '(15 16)))
		(define of-13 (append of-12 '(18 17 19)))
		(define rows '(2 3 4 13 14 15 16 17 18 19 21 23 24))
		(define any-row (fold (λ (t n) (str t " \\/ i = " (lit n))) "i = u1" rows))
		(theorem F lzUnaryNums ((i v y set)) (str "lp_unary i v y -> " any-row)
			(with-dummies (d1 d2) (fold (λ (p n) `(ax_mp anl (ax_mp ,p orim))) 'anl rows)))
		(theorem F lzNoNum ((i set)) (str (nots (append of-13 '(21 23 24 25))) " -> ~ (" any-row ")") '(:steps (by decide)))
		(theorem F lzNoUnary ((i v y set)) (str (nots (append of-13 '(21 23 24 25))) " /\\ lp_unary i v y -> mz = u1")
			'(sylc absurd (Lsyl lzNoNum anl) (Lsyl lzUnaryNums anr)))
		(define two31 (expt 2 31))
		(theorem F lzTests4At ((U I T P Y C L H M G W class) (s c k z x v w i set) (bound g a b y e g1 set)) (statement 13 of-13)
			(block (word-let (body-of 13) 1 (+ two31 7) env0
				(λ (k is? env d0)
					(let*
						((kind (λ (d) (lift (- d d0) (by-iff is? `(Lsyl lzTypedLit (Lsyl lz_wordTyped ,(obj d0)))))))
							(slot (λ (n name slot side) (cons n (λ (k env d)
											(const-let k d 64 slot env (λ (k2 env) (to-part is? env d 7 (cadr k) slot n name 'anr (kind d) 'lzTypedE 'lz_typedAt side))))))))
						(cases k d0 env known
							(list
								(cons 21 (λ (k env d) (answer 7 is? env d 21 "Typed" 'anr (kind d))))
								(slot 23 "Name" 0 fst) (slot 24 "Inner" 1 snd)
								(cons 25 (λ (k env d)
										(to-block 55 '(2 5) (list any-of-set any-of-set) env d
											(λ (e) `(Lsyl (!! lzSayingAt e g1) (iand (Lmpd anr ,((part 'anl 'anl 'anr 'anr 'anr) d)) (iand ,(look e 1) ,(look e 2)))))))))
							(λ (k env d known)
								(all-of '(g) `(Lsyl (lz_toWrongCount ,V ,(num 5) ,V) (iand (iand ,(ready d) (iand
									(Lsyl (!! lz_asksFail y) (iand (Lmpd anr ,((part 'anl 'anl 'anr 'anl) d)) (!! lz_unaryNone y (Lsyl lzNoUnary (iand ,(deeper (known d)) anr)))))
									,(fst (world d)))) ,(look (env d) 5)))))))))))
))
