# The primitives of 1 argument: the blocks `unary` and `tests` to `tests4`
(define-library (frontend lisp lower proof unary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let word-op enter word-of)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to BIT)
		(only (frontend lisp lower proof rows) lit)
		(only (frontend lisp lower proof codes) any-of-set deeper lift by-iff names-in low-in known-v is-nat rem-of div-by shift tag-lets)
		(only (frontend lisp lower proof tests) stores lit-nat width put const-let bits-let branch eq-op ltu-op trunc-let says-jump world-cont runtime-of)
		(prefix (only (frontend lisp lower proof codes) F) frontend/lisp/lower/proof/codes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/unary"))
		(import-unit F frontend/lisp/lower/proof/codes:F)
		(define V 'xSetS)

		# -- The exits that are proved elsewhere

		(define listed #"((skv_is e u1 (pr yo_any X) /\ skv_is e u2 (pr (yb_bv u40) mz)) /\ skv_is e (Tb1 u1) (pr yo_any X)) /\ (skv_is e u4 (pr yo_any K) /\ skv_is e (Tb1 u2) (pr yo_any Z))")
		(define said #"skv_is e u1 (pr yo_any X) /\ skv_is e u2 (pr yo_any Z)")
		(def F lz_listing ((U I T P Y C L H M X K Z S class) (dummy e set)) wff (str "A. e (" listed " -> lz_goes U I T P Y C L H M e lzb_27 S)"))
		(def F lz_saying ((U I T P Y C L H M X Z S class) (dummy e set)) wff (str "A. e (" said " -> lz_goes U I T P Y C L H M e lzb_55 S)"))
		(theorem F lzListingC ((U I T P Y C L H M X K Z S G class) (e set))
			(str "e = G -> ((" listed " -> lz_goes U I T P Y C L H M e lzb_27 S) <-> ((((skv_is G u1 (pr yo_any X) /\\ skv_is G u2 (pr (yb_bv u40) mz)) /\\ skv_is G (Tb1 u1) (pr yo_any X)) /\\ (skv_is G u4 (pr yo_any K) /\\ skv_is G (Tb1 u2) (pr yo_any Z))) -> lz_goes U I T P Y C L H M G lzb_27 S))")
			(proof (by congr)))
		(theorem F lzSayingC ((U I T P Y C L H M X Z S G class) (e set))
			(str "e = G -> ((" said " -> lz_goes U I T P Y C L H M e lzb_55 S) <-> ((skv_is G u1 (pr yo_any X) /\\ skv_is G u2 (pr yo_any Z)) -> lz_goes U I T P Y C L H M G lzb_55 S))")
			(proof (by congr)))
		(define (instance cong)
			`(!! iald g (exp (!! opsUse e ,(pth 'anr 'anr 'anl) (Lmpd ,(snd (up 1)) ,(all-of '(g) `(Lmpd ,(pth (up 1) 'anl 'anr) (mpbid (Lsyl ,cong anr) ,(all-of '(e) (pth (up 1) 'anl 'anl))))))))))
		(theorem F lzListingAt ((U I T P Y C L H M X K Z S G class) (bound e g set))
			(str "lz_listing U I T P Y C L H M X K Z S /\\ (((skv_is G u1 (pr yo_any X) /\\ skv_is G u2 (pr (yb_bv u40) mz)) /\\ skv_is G (Tb1 u1) (pr yo_any X)) /\\ "
				"(skv_is G u4 (pr yo_any K) /\\ skv_is G (Tb1 u2) (pr yo_any Z))) -> lz_goes U I T P Y C L H M G lzb_27 S")
			(instance 'lzListingC))
		(theorem F lzSayingAt ((U I T P Y C L H M X Z S G class) (bound e g set))
			#"lz_saying U I T P Y C L H M X Z S /\ (skv_is G u1 (pr yo_any X) /\ skv_is G u2 (pr yo_any Z)) -> lz_goes U I T P Y C L H M G lzb_55 S"
			(instance 'lzSayingC))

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
		# IS says at depth D that i is N
		(define (asked d n is) `(iand ,(ready d) (Lmpd (mtd (La1i ,(ne n 25)) (exp ,(tr2 (deeper is) 'anr))) ,((part 'anl 'anl 'anr 'anl) d))))
		(define (allows name is)
			(let ((row (λ (part) `(Lsyl ,(string->symbol (str "lzRow" name part)) (iand ,(deeper is) anr)))))
				`(iand (exp (Lsyl (lz_unaryIn ,(pS (num 7) (num 0))) ,(row "Yes"))) (exp (Lsyl (lz_unaryIn ,(pS (num 1) (num 0))) ,(row "No"))))))
		# the answer of the bit YES? at T, which KIND says of v
		(define (answer t yes? env d n name is kind)
			(says-jump t 4 5 env d `(iand ,(asked d n is) ,(allows name is)) (world d) (if yes? `(orld (iand ,kind ,refl)) `(orrd (iand ,kind ,refl)))))
		# whether i is N, at the lets K of N and of the test
		(define (number-let k d n env go)
			(const-let k d 64 n env (λ (k env) (bits-let k d (eq-op 64 1 (- (cadr k) 1) nat-i (λ (_) (lit-nat n))) env go))))
		(define (word-let k d n env go)
			(const-let k d 64 n env (λ (k env) (bits-let k d (eq-op 64 3 (- (cadr k) 1) nat-w (λ (_) (lit-nat n))) env go))))

		# to block N with the names XS of the values VALS, and there GO with the environment
		(define (to-block n xs vals env d go)
			(run-to n (map num xs) (map (λ (x) (look (env d) x)) xs) vals (runtime-of (ready d)) (all-of '(g) (go (enter vals)))))
		(define (five d) (list (word-of (nat-i d)) any-of-set (word-of (nat-w d)) any-of-set any-of-set))
		# to the block with more tests, by its theorem, where KNOWN extends what i is not
		(define (to-tests n thm env d known)
			(to-block n '(1 2 3 4 5) (five d) env d (λ (e) `(Lsyl ,thm (iand ,(fst (up d)) (iand ,known ,(names-in e)))))))

		# -- The parts of a pair and of a typed value

		(theorem F lzPairE ((v set) (bound a b set)) #"lz_aPair v -> E. a E. b v = lm_pair a b" 'Lid)
		(theorem F lzTypedOpen ((v set) (bound a b set)) #"lz_aTyped v -> E. a E. b v = lp_typed a b" 'Lid)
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
											(const-let k d 64 slot env (λ (k2 env) (to-part is? env d 7 (cadr k) slot n name 'anr (kind d) 'lzTypedOpen 'lz_typedAt side))))))))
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
		(theorem F lzTests4 ((U I T P Y C L H M G W class) (s c k z x v w i set)) (statement 13 of-13) (named '(!! lzTests4At q1 q2 q3 q4 q5 q6)))

		(define (length-is s n) (str "(V = lp_bytes " s " /\\ (bytes_seq " s " " n " /\\ lp_nat N = lp_nat " n "))"))
		(theorem F lzLengthC ((V N A B K M class)) (str "A = K /\\ B = M -> (" (length-is "A" "B") " <-> " (length-is "K" "M") ")") (proof (by congr)))
		(theorem F lzLengthEx ((V S N class) (bound y m set) (hS #"xSet S") (hN #"xSet N")) (str "V = lp_bytes S /\\ bytes_seq S N -> E. y E. m " (length-is "y" "m"))
			(put-as 'y 'hS (put-as 'm 'hN `(mpbird (Lsyl lzLengthC (iand anlr anr)) (iand ,(fst (up 2)) (iand ,(snd (up 2)) ,refl))))))
		(theorem F lzRowLength ((i v s n set)) (str "i = " (lit 19) " /\\ (v = lp_bytes s /\\ bytes_seq s n) -> lp_unary i v (lp_nat n)")
			(with-dummies (d1 d2) (dis 10 14 `(iand anl (Lsyl (lzLengthEx ,V ,V) anr)))))
		(define (known-word d) `(iand ,(nat-w d) (Lsyl lz_wordBelow ,(snd (repped d)))))
		# the lets K: the word at 3 without 2^31, over 16, twice; the facts of each: a natural, below 2^64, what the op asks for
		(define (measured k env d u q x go)
			(const-let k d 64 two31 env
				(λ (k env)
					(let ((env2 (λ (d) (put-word (cadr k) ((car u) d) (env d)))))
						(run-let k BV64
							(word-op 'skv_opSub (stores d) (look (env d) 3) (look (env d) (- (cadr k) 1)) (nat-w d) (lit-nat two31) ((car u) d) ((cadr u) d) ((caddr u) d))
							(shift 'skv_opLshr 4 (cadddr k) d env2 (cadr k) (car u) (car q) (cadr q) (caddr q)
								(λ (k env) (shift 'skv_opShl 1 k d env (- (cadr k) 1) (car q) (car x) (cadr x) (caddr x) (λ (k env) (go k env d))))))))))
		(define (twice nat self) `(mpbird (Lsyl skxRemC (Lsyl lzShl1 ,nat)) ,self))
		# `length`: with octets, the count of the word; else an error
		(define (length-of is? kind k env d19)
			(let ((is (λ (d) (at d d19))))
				(if is?
					(uses '(s1 n) `(Lmpd (Lsyl (!! lzTagOpen s1) ,(kind d19)) (Lsyl (!! lzTagCount s1 n) ,(obj d19)))
						(let*
							((d (+ d19 2)) (fact (λ path (λ (e) (apply pth (cons (at e (- d 1)) path))))) (num-of (λ path (λ (e) (apply pth (cons (at e d) path)))))
								(nn (λ (e) `(Lsyl bytes_nat ,((fact 'anl 'anr) e)))) (count (λ (e) `(iand ,(nn e) ,((fact 'anr 'anl) e)))) (n2 (num-of 'anr 'anr 'anl)) (lt2 (num-of 'anr 'anr 'anr 'anl)))
							(note `(Lsyl lzTagLen (iand ,(count (- d 1)) ,((fact 'anr 'anr) (- d 1))))
								(measured k env d
									(list (num-of 'anl 'anl 'anl) (num-of 'anl 'anl 'anr) (λ (e) `(mpbird (Lsyl skxRemC ,((num-of 'anl 'anr) e)) (Lsyl skxRemSelf ,(known-word e)))))
									(list nn (num-of 'anr 'anl) (λ (_) (div-by 4 refl `(La1i ,(bkM-lt 5 16)) (lit-nat 5))))
									(list n2 lt2 (λ (e) (twice (nn e) `(Lsyl skxRemSelf (iand ,(n2 e) ,(lt2 e))))))
									(λ (k env d)
										(let* ((x (caar (env d))) (set (pS (num 8) V)) (asks `(iand ,(asked d 19 (is d)) (Lsyl (lz_unaryIn ,set) (Lsyl lzRowLength (iand ,(is d) ,((fact 'anl) d)))))))
											(branch k #true env d
												(λ (_) (all-of '(g) `(Lsyl (lz_asksGoes ,V ,set ,V) (iand ,asks (Lsyl (lz_toSmall ,(num x) ,(num 4) ,(num 5) ,V ,V ,set ,V)
													(iand (Lsyl (lz_asksStop ,set ,V) ,asks)
														(iand (iand ,(world d) (iand (Lsyl lzTagNat (iand ,(count d) ,((num-of 'anr 'anr 'anr 'anr) d))) (iand ,(n2 d) ,(lt2 d))))
															(iand (iand ,(look (env d) x) ,(look (env d) 4)) ,(look (env d) 5))))))))))))))))
					(let*
						((du (+ d19 1)) (dr (+ d19 2)) (dq (+ d19 3)) (d (+ d19 4)) (nu (λ (e) (pth (at e du) 'anl 'anl))) (u-lt (λ (e) (pth (at e du) 'anl 'anr)))
							(nq (λ (e) (is-nat (fst (at e dq))))) (nr (λ (e) (is-nat (fst (at e dr))))) (eq (λ (e) (snd (at e dq)))) (r-lt (λ (e) `(Lsyl lzRemLt ,(snd (at e dr))))))
						(uses '(u) `(Lsyl (!! lzTagLess u) ,(known-word d19))
							(uses '(r) (rem-of 'r (nu du) 16)
								(uses '(q) (snd `(Lsyl (!! lzRemE q) ,(snd 'anr)))
									(uses '(n) (rem-of 'n `(mpbird (Lsyl bNatCong (Lsyl lzShl1 ,(nq dq))) (sylc pMulNat (La1i ,(bkM-nat 2)) ,(nq dq))) (expt 2 64))
										(measured k env d
											(list nu u-lt (λ (e) (snd (at e du))))
											(list nq (λ (e) `(Lsyl lzTagQuo (iand (iand (iand ,(nq e) ,(nr e)) ,(eq e)) ,(u-lt e)))) (λ (e) (div-by 4 (eq e) (r-lt e) (nr e))))
											(list (λ (e) (is-nat (fst (at e d)))) (λ (e) `(Lsyl lzRemLt ,(snd (at e d)))) (λ (e) `(mpbird (La1i (ax_mp abp_pow64 sklRemBitC)) ,(snd (at e d)))))
											(λ (k env d)
												(branch k #false env d
													(λ (_) (all-of '(g) `(Lsyl (lz_toWrongArgument ,V ,(num 5) ,V)
														(iand (iand ,(ready d) (iand
															(Lsyl (!! lz_asksFail y) (iand ,(snd (asked d 19 (is d))) (!! lz_unaryNone y (sylc absurd ,(deeper (kind d)) (Lsyl lzOnlyLength (iand ,(deeper (is d)) anr))))))
															,(fst (world d)))) ,(look (env d) 5))))))))))))))))
		# what `tests3` does with the number at G, a natural by NG, by IFF 21 for octets only; LIST? says whether the primitive is `list->bytes`
		(define (tests3-end k g env d ng list? d0 iff)
			(const-let k d 64 21 env
				(λ (k env)
					(bits-let k d (eq-op 64 g (+ g 1) ng (λ (_) (lit-nat 21))) env
						(λ (k is? env d-is)
							(let ((kind (λ (d) (lift (- d d-is) (by-iff is? (iff d-is))))))
								(branch k list? env d-is
									(λ (k)
										(if list?
											(const-let k d-is 64 0 env
												(λ (_ env)
													(to-block 27 (list 2 (cadr k) 2 4 5) (list any-of-set (word-of (lit-nat 0)) any-of-set any-of-set any-of-set) env d-is
														(λ (e) `(Lsyl (!! lzListingAt e g1) (iand (Lmpd ,(at d-is d0) ,((part 'anl 'anl 'anr 'anr 'anl) d-is)) ,(names-in e)))))))
											(cases k d-is env (λ (e) `(iand ,(known e) ,(at e d0)))
												(list
													(cons 17 (λ (k env d) (answer (+ g 2) is? env d 17 "Bytes" 'anr (kind d))))
													(cons 19 (λ (k env d) (length-of is? kind k env d))))
												(λ (k env d known) (to-tests 13 'lzTests4 env d (known d)))))))))))))
		(theorem F lzTests3At ((U I T P Y C L H M G W class) (s c k z x v w i set) (bound g t h l s1 n u r q y e g1 set)) (statement 12 of-12)
			(block (number-let (body-of 12) 1 18 env0
				(λ (k list? env d0)
					(tag-lets k d0 env 3 nat-w (λ (d) `(Lsyl lz_wordBelow ,(snd (repped d))))
						(λ (k g env d ng parts) (tests3-end k g env d ng list? d0 (λ (e) `(Lsyl lzTagIs (iand ,(obj e) ,(parts e)))))))))))
		(theorem F lzTests3 ((U I T P Y C L H M G W class) (s c k z x v w i set)) (statement 12 of-12) (named '(!! lzTests3At q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12)))

		(theorem F lzProcLow ((Y C H class) (x v w r set)) (str "(" known-v " /\\ paLT w u80000000) /\\ " low-in " -> (r = Tb1 u1 <-> lp_isProc v)") '(Lsyl lz_wordPrim (iand (Lsyl anl anl) anr)))
		(theorem F lzProcHigh ((Y C H class) (x v w set)) (str "(" known-v " /\\ paLT w u80000000) /\\ ~ paLT w u80000000 -> ~ lp_isProc v") `(sylc absurd anr ,(snd 'anl)))
		# to `small-kind` with the constant LOW that K starts with, for the row NAME of N, by Q and what it says below 2^31 and above
		(define (to-kind k env d low n name is q below above)
			(const-let k d 3 low env
				(λ (_ env)
					(to-block 14 (list (cadr k) 3 4 5) (list (cons (width 3) `(La1i ,(num low))) (word-of (nat-w d)) any-of-set any-of-set) env d
						(λ (e) `(Lsyl (!! lz_smallKind r ,below ,above) (iand (iand ,(asked d n is) ,(allows name is))
							(iand (iand (iand ,(world d) (iand ,(nat-w d) ,(lit-nat low))) ,q) (iand (iand ,(look e 1) ,(look e 2)) (iand ,(look e 3) ,(look e 4)))))))))))
		(theorem F lzBoolF ((v set)) #"v = lm_false -> v = lp_true \/ v = lm_false" 'orr)
		(theorem F lzBoolT ((Q wff) (v set)) #"~ v = lm_false -> (Q <-> v = lp_true) -> (Q <-> v = lp_true \/ v = lm_false)"
			`(exp (ibid (exp (orld (mpbid anlr anr))) (exp ,(split 'anr `(mpbird ,(pth 'anl 'anl 'anr) anr) `(sylc absurd ,(pth 'anl 'anl 'anl) anr))))))
		(theorem F lzTests2At ((U I T P Y C L H M G W class) (s c k z x v w i set) (bound g l r set)) (statement 11 of-11)
			(block (cases (body-of 11) 1 env0 known
				(list
					(cons 15 (λ (k env d)
							(word-let k d 13 env
								(λ (k f? env d2)
									(let ((is `(Lsyl ,(at d d) anl)) (false (by-iff f? `(Lsyl lz_wordFalse ,(obj d2)))) (bit (caar (env d2))))
										(branch k f? env d2
											(λ (k)
												(if f? (answer bit #true env d2 15 "Bool" is `(Lsyl lzBoolF ,false))
													(word-let k d2 21 env
														(λ (k t? env d3)
															(answer (caar (env d3)) t? env d3 15 "Bool" `(Lsyl ,is anl)
																(by-iff t? `(Lmpd (Lsyl lz_wordTrue ,(obj d3)) (Lsyl lzBoolT (Lsyl ,false anl)))))))))))))))
					(cons 16 (λ (k env d)
							(const-let k d 64 two31 env
								(λ (k env)
									(bits-let k d (ltu-op 64 3 (- (cadr k) 1) nat-w (λ (_) (lit-nat two31))) env
										(λ (k small? env d2)
											(let ((is `(Lsyl ,(at d d) anl)))
												(branch k small? env d2
													(λ (k)
														(if small?
															(to-kind k env d2 3 16 "Proc" is `(iand ,(obj d2) anr) 'lzProcLow 'lzProcHigh)
															(uses '(l) (rem-of 'l (nat-w d2) 16)
																(let* ((d3 (+ d2 1)) (nl (λ (e) (is-nat (fst (at e d3))))) (rem (λ (e) (snd (at e d3)))))
																	(trunc-let k 4 d3 3 nat-w nl rem env
																		(λ (k env d)
																			(const-let k d 4 3 env
																				(λ (k env)
																					(bits-let k d (eq-op 4 (- (cadr k) 2) (- (cadr k) 1) nl (λ (_) (lit-nat 3))) env
																						(λ (k t? env d4)
																							(answer (caar (env d4)) t? env d4 16 "Proc" `(Lsyl ,is ,(up 2))
																								(by-iff t? `(Lsyl lz_wordClosure (iand ,(obj d4) (iand ,(nl d4) (iand ,(at d4 d2) ,(rem d4))))))))))))))))))))))))))
				(λ (k env d known) (to-tests 12 'lzTests3 env d (known d))))))
		(theorem F lzTests2 ((U I T P Y C L H M G W class) (s c k z x v w i set)) (statement 11 of-11) (named '(!! lzTests2At q1 q2 q3)))

		(theorem F lzTestsAt ((U I T P Y C L H M G W class) (s c k z x v w i set) (bound g o r set)) (statement 10 of-10)
			(let
				((word (λ (m n name iff)
							(cons n (λ (k env d) (word-let k d m env
								(λ (k t? env d2) (answer (caar (env d2)) t? env d2 n name `(Lsyl ,(at d d) anl) (by-iff t? (iff (obj d2)))))))))))
				(block (cases (body-of 10) 1 env0 known
					(list
						(word 5 3 "Nil" (λ (o) `(Lsyl lz_wordNil ,o)))
						(word (+ two31 1) 4 "Pair" (λ (o) `(Lsyl lzPairLit (Lsyl lz_wordPair ,o))))
						(cons 13 (λ (k env d)
								(uses '(o) (rem-of 'o (nat-w d) 2)
									(let* ((d2 (+ d 1)) (no (λ (e) (is-nat (fst (at e d2))))) (rem (λ (e) (snd (at e d2)))))
										(trunc-let k 1 d2 3 nat-w no rem env
											(λ (k env d)
												(const-let k d 1 0 env
													(λ (k env)
														(bits-let k d (eq-op 1 (- (cadr k) 2) (- (cadr k) 1) no (λ (_) (lit-nat 0))) env
															(λ (k t? env d3)
																(answer (caar (env d3)) t? env d3 13 "Int" (at d3 (- d2 1))
																	(by-iff t? `(Lsyl lz_wordInt (iand ,(obj d3) (iand ,(no d3) ,(rem d3))))))))))))))))
						(cons 14 (λ (k env d) (to-kind k env d 1 14 "Symbol" 'anr (obj d) 'lzSymLow 'lzSymHigh))))
					(λ (k env d known) (to-tests 11 'lzTests2 env d (known d)))))))
		(theorem F lzTests ((U I T P Y C L H M G W class) (s c k z x v w i set)) (statement 10 of-10) (named '(!! lzTestsAt q1 q2 q3)))

		(theorem F lzUnaryAt8 ((U I T P Y C L H M G W class) (s c k z x v w i set) (bound g a b y set)) (statement 8 of-8)
			(block (number-let (body-of 8) 1 1 env0
				(λ (k car? env d1)
					(word-let k d1 (+ two31 1) env
						(λ (k is? env d2)
							(let*
								((bit (caar (env d2))) (kind (λ (d) (lift (- d d2) (by-iff is? `(Lsyl lzPairLit (Lsyl lz_wordPair ,(obj d2)))))))
									(slot (λ (k env d n name slot side is)
										(const-let k d 64 slot env (λ (_ env) (to-part is? env d bit (cadr k) slot n name is (kind d) 'lzPairE 'lz_pairAt side))))))
								(branch k car? env d2
									(λ (k)
										(if car? (slot k env d2 1 "Car" 0 fst (at d2 d1))
											(cases k d2 env (λ (e) `(iand ,(known e) ,(at e d1)))
												(list (cons 2 (λ (k env d) (slot k env d 2 "Cdr" 1 snd 'anr))))
												(λ (k env d known) (to-tests 10 'lzTests env d (known d))))))))))))))
		(theorem F pub lz_unary ((U I T P Y C L H M G W class) (s c k z x v w i set))
			(str "((lz_ready U I T P Y C L W /\\ " asks ") /\\ " object ") /\\ " names " -> lz_goes U I T P Y C L H M G lzb_8 s")
			(named '(Lsyl (!! lzUnaryAt8 q1 q2 q3 q4) (iand anl (iand (La1i tru) anr)))))
))
