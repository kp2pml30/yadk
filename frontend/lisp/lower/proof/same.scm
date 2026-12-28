# The rows of the primitives of 2 arguments, and the block `same`, which is `eq?`
(define-library (frontend lisp lower proof same)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof rows) lit)
		(only (frontend lisp lower proof tests) lit-nat const-let bits-let branch eq-op ltu-op trunc-let says-jump asked allows world-cont)
		(prefix (only (frontend lisp source bits) F) frontend/lisp/source/bits:)
		(prefix (only (frontend lisp lower proof codes) F) frontend/lisp/lower/proof/codes:)
		(prefix (only (frontend lisp lower proof equal) F) frontend/lisp/lower/proof/equal:))
	(export F table)
	(begin
		(define F (unit "frontend/lisp/lower/proof/same"))
		(import-unit F frontend/lisp/source/bits:F)
		(import-unit F frontend/lisp/lower/proof/codes:F)
		(import-unit F frontend/lisp/lower/proof/equal:F)
		(define V 'xSetS)

		# -- The rows

		(define (table n x y v) (let ((of (str " " n " " x " " y " " v))) (str "(lp_binary" of #" \/ lp_arith" of #" \/ lp_bits" of ")")))
		(def F lz_binaryOf ((N X Y class) (dummy v set)) class (str "{v | " (table "N" "X" "Y" "v") "}"))
		(theorem F lzBinaryC ((N X Y V U class)) (str "V = U -> (" (table "N" "X" "Y" "V") " <-> " (table "N" "X" "Y" "U") ")") (proof (by congr)))
		(theorem F lzBinaryAt ((N X Y class) (y set) (bound z set)) (str "y ec. lz_binaryOf N X Y <-> " (table "N" "X" "Y" "y")) '(!! mBeta z (Lsyl lzBinaryC (bi2i mSetEq))))
		(theorem F lzBinaryIn ((N X Y V class) (bound y z set) (hV #"xSet V")) (str (table "N" "X" "Y" "V") " -> V e. lz_binaryOf N X Y")
			'(!! opsUse y (La1i hV) (Lsyl (bi2i (!! df_clel y)) (Lsyl (!! iex y) (iand anr (Lsyl (bi2i (!! lzBinaryAt z)) (mpbird (Lsyl lzBinaryC anr) anl)))))))
		(theorem F pub lz_binaryIn ((N X Y V class) (hV #"xSet V")) (str (table "N" "X" "Y" "V") " -> V e. lz_binaryOf N X Y") (named '(lzBinaryIn hV)))
		(theorem F lzBinaryHas ((N X Y V class) (bound y z set)) (str "V e. lz_binaryOf N X Y -> " (table "N" "X" "Y" "V"))
			(uses '(y) '(bi1i (!! df_clel y)) `(mpbid (Lsyl lzBinaryC ,(fst 'anr)) (Lsyl (bi1i (!! lzBinaryAt z)) ,(snd 'anr)))))
		(theorem F lzBinaryNone ((G wff) (N X Y class) (bound y w z set) (h #"G /\ (lp_binary N X Y y \/ lp_arith N X Y y \/ lp_bits N X Y y) -> mz = u1")) #"G -> ~ E. y y e. lz_binaryOf N X Y"
			`(mtd (La1i ,(ne 0 1)) (com12 (!! eex y (com12 (exp (Lsyl h (iand anl (Lsyl (!! lzBinaryHas w z) anr)))))))))
		(theorem F pub lz_binaryNone ((G wff) (N X Y class) (bound y set) (h #"G /\ (lp_binary N X Y y \/ lp_arith N X Y y \/ lp_bits N X Y y) -> mz = u1")) #"G -> ~ E. y y e. lz_binaryOf N X Y"
			(named '(!! lzBinaryNone y q1 q2 h)))

		(theorem F lzRowCons ((i a b set)) #"i = mz -> lp_binary i a b (lm_pair a b)" '(:steps (by decide)))
		(theorem F lzRowSame ((i a b set)) (str "i = " (lit 5) #" /\ (a = b /\ lp_small a) -> lp_binary i a b lp_true") (with-dummies (d1 d2 d3) (dis 1 4 `(iand anl (orld (iand ,refl anr))))))
		(theorem F lzRowOther ((i a b set)) (str "i = " (lit 5) #" /\ ~ (a = b /\ lp_small a) -> lp_binary i a b lm_false") (with-dummies (d1 d2 d3) (dis 1 4 `(iand anl (orrd (iand ,refl anr))))))
		(theorem F lzOnlyType ((i a b y set)) (str "i = " (lit 22) " /\\ lp_binary i a b y -> lzASym a") '(:steps (by decide)))
		(theorem F lzTypeRow ((a set) (T class) (bound n set)) #"lzASym a -> E. n (a = lp_sym n /\ T = T)" (map-ex '(n) '(!! lzSymOpen n) `(iand anr ,refl)))
		(theorem F lzRowType ((i a b set)) (str "i = " (lit 22) " /\\ lzASym a -> lp_binary i a b (lp_typed a b)") (with-dummies (d1 d2 d3) (dis 3 4 '(iand anl (Lsyl lzTypeRow anr)))))
		(define either (table "i" "a" "b" "y"))
		(define (three p a b c) `(Lmpd ,p (eord (eord (exp ,a) (exp ,b)) (exp ,c))))
		(theorem F lzBinaryNums ((i a b y set)) (str "lp_binary i a b y -> i = mz \\/ i = " (lit 5) " \\/ i = " (lit 20) " \\/ i = " (lit 22))
			(with-dummies (d1 d2 d3) '(ax_mp anl (ax_mp (ax_mp anl (ax_mp (ax_mp anl (ax_mp anl orim)) orim)) orim))))
		(define range (str "(~ paLT i " (lit 6) " /\\ paLT i " (lit 13) ")"))
		(define F
			(fold (λ (u n) (add-theorem u (string->symbol (str "lzFrom6At" n)) '((i set)) (str "i = " (lit n) " -> " range) '(:steps (by lia :cert (((0 -1)) ((0 1))))))) F (iota 6 1 13)))
		(define (from6 n) (string->symbol (str "lzFrom6At" n)))
		(theorem F lzArithRows ((i x y v set) (bound a b c d r set))
			(flat #"lp_arith i x y v -> E. a E. b E. c E. d ((lp_diff x a b /\ lp_diff y c d) /\ (
				i = lp_add /\ lp_diff v (pAdd a c) (pAdd b d) \/
				i = lp_sub /\ lp_diff v (pAdd a d) (pAdd b c) \/
				i = lp_mul /\ lp_diff v (pAdd (pMul a c) (pMul b d)) (pAdd (pMul a d) (pMul b c)) \/
				i = lp_equal /\ lp_says v (x = y) \/
				i = lp_less /\ lp_says v (paLT (pAdd a d) (pAdd b c)))) \/
				E. r (i = lp_quotient /\ lp_divides v r x y \/ i = lp_remainder /\ lp_divides r v x y)") 'Lid)
		(define (cases ns) (fold (λ (p n) `(ax_mp (Lsyl ,(from6 n) anl) (ax_mp ,p eor))) `(Lsyl ,(from6 (car ns)) anl) (cdr ns)))
		(theorem F lzArithNums ((i x y v set) (bound a b c d r set)) (str "lp_arith i x y v -> " range)
			`(Lsyl (ax_mp (!! eex r ,(cases '(9 10))) (ax_mp (!! eex a (!! eex b (!! eex c (!! eex d (Lsyl ,(cases '(6 7 8 11 12)) anr))))) eor)) (!! lzArithRows a b c d r)))
		(theorem F lzArithRange ((i x y v set)) (str "lp_arith i x y v -> " range) (named 'lzArithNums))
		(define (from26 n) (string->symbol (str "lzFrom26At" n)))
		(define bits-range (str "(~ paLT i " (lit 26) " /\\ paLT i " (lit 31) ")"))
		(define F
			(fold (λ (u n) (add-theorem u (from26 n) '((i set)) (str "i = " (lit n) " -> " bits-range) '(:steps (by lia :cert (((0 -1)) ((0 1))))))) F (iota 26 1 31)))
		(theorem F lzBitsRange ((i x y v set)) (str "lp_bits i x y v -> " bits-range)
			`(Lsyl ,(fold (λ (p n) `(eori ,p ,(from26 n))) (from26 26) (iota 27 1 31)) lbiBitsIs))
		(define F
			(fold (λ (u n) (add-theorem u (string->symbol (str "lzIsBelow26At" n)) '((i set)) (str "i = " (lit n) " -> paLT i " (lit 26)) '(:steps (by lia :cert ((0 1)))))) F '(0 5 9 10 20 22)))
		(theorem F lzBelow26 ((i set)) (str "pNat i /\\ paLT i " (lit 5) " -> paLT i " (lit 26)) (proof (by lia :cert ((0 1)))))
		(define F
			(fold (λ (u n) (add-theorem u (string->symbol (str "lzNotBelow" n)) '((i set)) (str "i = " (lit n) " -> ~ paLT i " (lit (if (= n 22) 13 5))) '(:steps (by lia :cert ((0 -1)))))) F '(5 20 22)))
		(theorem F lzFiveNext ((i set)) (str "pNat i /\\ paLT i " (lit 6) " -> paLT i (pAdd " (lit 5) " u1)") (proof (by lia :cert ((0 1)))))
		(theorem F lzFive ((i set)) (str "pNat i /\\ (~ paLT i " (lit 5) " /\\ paLT i " (lit 6) ") -> i = " (lit 5))
			`(Lsyl lzTagNext (iand (iand (La1i ,(bkM-nat 5)) anl) (iand ,(fst 'anr) (Lsyl lzFiveNext (iand anl ,(snd 'anr)))))))
		(theorem F lzBelow13 ((i set)) (str "pNat i /\\ paLT i " (lit 5) " -> paLT i " (lit 13)) (proof (by lia :cert ((0 1)))))
		(theorem F lzBelow6 ((i set)) (str "i = " (lit 5) " -> paLT i " (lit 6)) (proof (by lia :cert ((0 1)))))
		(theorem F lzBelow5 ((i set)) (str "pNat i /\\ paLT i " (lit 5) " -> paLT i " (lit 6)) (proof (by lia :cert ((0 1)))))
		(define (four p a b c d) `(Lmpd ,p (eord (eord (eord (exp ,a) (exp ,b)) (exp ,c)) (exp ,d))))
		(define (not-by p q) `(sylc absurd ,p ,q))
		# no row: for 1 to 4, for the type of no symbol, and for the numbers that the last test leaves
		(theorem F lzNoLow ((i a b y set)) (str "(pNat i /\\ (~ i = mz /\\ paLT i " (lit 5) ")) /\\ " either " -> mz = u1")
			(let ((low (λ (n) (not-by `(Lsyl ,(string->symbol (str "lzNotBelow" n)) anr) (pth 'anl 'anl 'anl 'anr 'anr)))))
				(three 'anr
					(four '(Lsyl lzBinaryNums anr) (not-by (pth 'anl 'anl 'anl 'anr 'anl) 'anr) (low 5) (low 20)
						(not-by '(Lsyl lzNotBelow22 anr) `(Lsyl lzBelow13 (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anl 'anr 'anr)))))
					(not-by (fst '(Lsyl lzArithRange anr)) `(Lsyl lzBelow5 (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anr))))
					(not-by (fst '(Lsyl lzBitsRange anr)) `(Lsyl lzBelow26 (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anr)))))))
		(theorem F lzNoType ((i a b y set)) (str "(i = " (lit 22) " /\\ ~ lzASym a) /\\ " either " -> mz = u1")
			(three 'anr
				(not-by (pth 'anl 'anl 'anr) `(Lsyl lzOnlyType (iand ,(pth 'anl 'anl 'anl) anr)))
				(not-by `(Lsyl lzNotBelow22 ,(pth 'anl 'anl 'anl)) (snd '(Lsyl lzArithRange anr)))
				(not-by (fst '(Lsyl lzBitsRange anr)) `(Lsyl lzIsBelow26At22 ,(pth 'anl 'anl 'anl)))))
		(theorem F lzNoLast ((i a b y set))
			(str "(((~ i = mz /\\ ~ paLT i " (lit 6) ") /\\ (~ paLT i " (lit 13) " /\\ (~ i = " (lit 20) " /\\ ~ i = " (lit 22) "))) /\\ (paLT i " (lit 26) " \\/ ~ paLT i " (lit 31) ")) /\\ "
				either " -> mz = u1")
			(let ((not (λ path (apply pth (append '(anl anl anl anl) path)))))
				(three 'anr
					(four '(Lsyl lzBinaryNums anr) (not-by (not 'anl 'anl) 'anr) (not-by (not 'anl 'anr) '(Lsyl lzBelow6 anr)) (not-by (not 'anr 'anr 'anl) 'anr) (not-by (not 'anr 'anr 'anr) 'anr))
					(not-by (pth 'anl 'anl 'anl 'anr 'anl) (snd '(Lsyl lzArithRange anr)))
					(split (pth 'anl 'anl 'anr) (not-by (fst '(Lsyl lzBitsRange anlr)) 'anr) (not-by 'anr (snd '(Lsyl lzBitsRange anlr)))))))

		# -- `same`

		(define k19 (body-of 19))
		(define is-same #"(a = b /\ lp_small a)")
		(define two-objects #"((lz_rep Y C H x a /\ lz_word H x v) /\ (lz_rep Y C H y b /\ lz_word H y w))")
		(define names19 #"((skv_is G u1 (pr (yb_bv u40) v) /\ skv_is G u2 (pr (yb_bv u40) w)) /\ (skv_is G (Tb1 u1) (pr yo_any k) /\ skv_is G u4 (pr yo_any z)))")
		(define said (str "((" is-same " -> lp_true e. R) /\\ (~ " is-same " -> lm_false e. R))"))
		(define given19 (str "((" asked " /\\ " said ") /\\ ((" world-cont " /\\ (lz_oneName Y /\\ lz_oneNumber Y)) /\\ " two-objects ")) /\\ " names19 " -> lz_goes U I T P Y C L H M G lzb_19 s"))
		(theorem F lzSameAt ((U I T P Y C L H M G W R class) (s c k z x y a b v w set) (bound g r set)) given19
			(let*
				((q (λ path (λ (d) (apply pth (cons (up d) path))))) (world (q 'anl 'anr 'anl 'anl)) (reps (q 'anl 'anr 'anr))
					(objects (λ (d) `(iand (iand ,((q 'anl 'anr 'anl 'anr) d) (Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(fst (world d)))))) ,(reps d))))
					(first (λ (d) `(iand ,(snd (fst (objects d))) ,(fst (reps d)))))
					(nv (λ (d) `(Lsyl lz_wordNat ,(snd (fst (reps d)))))) (nw (λ (d) `(Lsyl lz_wordNat ,(snd (snd (reps d))))))
					(env0 (λ (d) (let ((e (λ path ((apply q (cons 'anr path)) d)))) `((1 ,(e 'anl 'anl) #f) (2 ,(e 'anl 'anr) #f) (3 ,(e 'anr 'anl) #f) (4 ,(e 'anr 'anr) #f)))))
					(ends (λ (t env d bit) (says-jump t 3 4 env d ((q 'anl 'anl) d) (world d) bit)))
					(means (λ (d) `(Lsyl lz_sameNo (iand ,(objects (+ d 1)) anr)))) (bit (λ (env d) (caar (env d)))))
				`(!! iald g (skr_sets
					,(bits-let k19 1 (eq-op 64 1 2 nv nw) env0
						(λ (k same? env d1)
							(branch k same? env d1
								(λ (k)
									(if (not same?)
										(ends 5 env d1 `(orrd (iand (mtd anr (exp ,(fst (means d1)))) ,refl)))
										(const-let k d1 64 (expt 2 31) env
											(λ (k env) (bits-let k d1 (ltu-op 64 1 (- (cadr k) 1) nv (λ (_) (lit-nat (expt 2 31)))) env
												(λ (k small? env d2)
													(branch k small? env d2
														(λ (k)
															(if (not small?)
																(ends (bit env d2) env d2 `(orrd (iand (mtd anr (exp ,(fst (snd (means d2))))) ,refl)))
																(uses '(r) `(Lsyl (ax_mp ,(bkM-lt 0 8) (ax_mp ,(bkM-nat 8) (!! word_remTotal r))) ,(nv d2))
																	(let* ((d3 (+ d2 1)) (nr (λ (e) `(Lsyl indNatCv ,(fst (at e d3))))) (rem (λ (e) (snd (at e d3))))
																			(prim (λ (e) `(Lsyl lz_wordPrim (iand ,(first e) (iand ,(nr e) (iand ,(at e d2) ,(rem e))))))))
																		(trunc-let k 3 d3 1 nv nr rem env
																			(λ (k env d)
																				(const-let k d 3 3 env
																					(λ (k env)
																						(bits-let k d (eq-op 3 (- (cadr k) 2) (- (cadr k) 1) nr (λ (_) (lit-nat 3))) env
																							(λ (k prim? env d4)
																								(branch k prim? env d4
																									(λ (k)
																										(if prim?
																											(const-let k d4 1 0 env
																												(λ (_ env) (ends (cadr k) env d4
																													`(orrd (iand (mtd (Lsyl notnot1 (mpbid ,(prim d4) anr)) (exp ,(snd (snd (means d4))))) ,refl)))))
																											(ends 5 env d4
																												`(orld (iand (Lsyl lz_sameYes (iand ,(objects d4) (iand ,(at d4 d1) (iand ,(at d4 d2)
																													(mtd anr (exp (mpbird (Lsyl ,(prim d4) anl) anr))))))) ,refl))))))))))))))))))))))))))))))
		(theorem F pub lz_same ((U I T P Y C L H M G W R class) (s c k z x y a b v w set)) given19 (named 'lzSameAt))
))
