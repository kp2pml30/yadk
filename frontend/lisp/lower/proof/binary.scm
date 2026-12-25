# The primitives of 2 arguments: the blocks `binary` and `typed`
(define-library (frontend lisp lower proof binary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) look enter word-of)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof rows) lit)
		(only (frontend lisp lower proof codes) any-of-set deeper by-iff names-in is-nat rem-of tag-lets)
		(only (frontend lisp lower proof tests) lit-nat const-let bits-let branch eq-op ltu-op trunc-let world-cont runtime-of)
		(prefix (only (frontend lisp lower proof pairs) F) frontend/lisp/lower/proof/pairs:)
		(only (frontend lisp lower proof same) table)
		(prefix (only (frontend lisp lower proof same) F) frontend/lisp/lower/proof/same:)
		(prefix (only (frontend lisp lower proof arith) F) frontend/lisp/lower/proof/arith:)
		(prefix (only (frontend lisp lower proof octet) F) frontend/lisp/lower/proof/octet:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/binary"))
		(import-unit F frontend/lisp/lower/proof/pairs:F)
		(import-unit F frontend/lisp/lower/proof/same:F)
		(import-unit F frontend/lisp/lower/proof/arith:F)
		(import-unit F frontend/lisp/lower/proof/octet:F)
		(define V 'xSetS)
		(define two31 (expt 2 31))

		# -- The rows of the numbers and of an octet alone

		(define allowed "(pr S (pr mz (lm_rt (lm_one v) E)) e. W /\\ lz_mayStop W (lm_rt (lm_one v) E))")
		(theorem F lzAsksFold ((W S E R class) (bound v set)) (str "lz_mayStop W S /\\ (A. v (v e. R -> " allowed ") /\\ (~ E. v v e. R -> lz_mayFail W S)) -> lz_asks W S E R") 'Lid)
		(theorem F lzAsksMoved ((W S E Q R class) (bound v set)) #"lz_asks W S E Q /\ A. v (v e. Q <-> v e. R) -> lz_asks W S E R"
			(note '(Lsyl (!! lzAsksStops v) anl)
				`(Lsyl (!! lzAsksFold v) (iand ,(fst 'anr) (iand
					(Lmpd ,(fst (snd 'anr)) (Lsyl (!! al2imi v (exp (exp (Lmpd (mpbird ,(fst (up 1)) anr) ,(snd (up 1)))))) anlr))
					(exp (Lmpd (mtd anr (Lsyl Lbi1 (Lsyl (!! exeq v) ,(snd (up 2))))) ,(snd (snd (snd (up 1)))))))))))
		(define either (table "i" "a" "b" "v"))
		(define ranges (str "(paLT i " (lit 13) " \\/ ~ paLT i " (lit 26) " /\\ paLT i " (lit 31) ")"))
		(define range (str "(~ paLT i " (lit 6) " /\\ " ranges ")"))
		(define octet #"E. y E. n E. e ((a = lp_bytes y /\ b = lp_nat n) /\ ((x_seq y /\ bytes_at y n e) /\ v = lp_nat e))")
		(define rows (str "(((i = lp_cons /\\ v = lm_pair a b) \\/ (i = lp_eq /\\ lp_says v (a = b /\\ lp_small a))) \\/ (i = lp_at /\\ " octet ")) \\/ (i = lp_type /\\ E. n (a = lp_sym n /\\ v = lp_typed a b))"))
		(theorem F lzBinaryRows ((i a b v set) (bound y n e set)) (str "lp_binary i a b v -> " rows) 'Lid)
		(theorem F lzBinaryFold ((i a b v set) (bound y n e set)) (str rows " -> lp_binary i a b v") 'Lid)
		(define (four p a b c d) `(Lmpd ,p (eord (eord (eord (exp ,a) (exp ,b)) (exp ,c)) (exp ,d))))
		(theorem F lzZeroBelow6 ((i set)) (str "i = mz -> paLT i " (lit 6)) (proof (by lia :cert ((0 1)))))
		(theorem F lzNotBelow13 ((i set)) (str "i = " (lit 20) " -> ~ paLT i " (lit 13)) (proof (by lia :cert ((0 -1)))))
		(theorem F lzAboveFive ((i set)) (str "pNat i /\\ ~ paLT i " (lit 6) " -> paLT " (lit 5) " i") (proof (by lia :cert ((0 1)))))
		(define (three p a b c) `(Lmpd ,p (eord (eord (exp ,a) (exp ,b)) (exp ,c))))
		(theorem F lzArithOnly ((i a b v set)) (str range " /\\ " either #" -> lp_arith i a b v \/ lp_bits i a b v")
			(let
				((low (λ (rule) `(sylc absurd ,(pth 'anl 'anl 'anl 'anl) (Lsyl ,rule anr))))
					(high (λ (rule below) (split (pth 'anl 'anl 'anl 'anr) `(sylc absurd ,(rule 'anlr) anr) `(sylc absurd ,(fst 'anr) ,(below 'anlr)))))
					(by (λ (rule) (λ (p) `(Lsyl ,rule ,p)))))
				(three 'anr (four '(Lsyl lzBinaryNums anr) (low 'lzZeroBelow6) (low 'lzBelow6) (high (by 'lzNotBelow13) (by 'lzIsBelow26At20)) (high (by 'lzNotBelow22) (by 'lzIsBelow26At22)))
					'(orld anr) '(orrd anr))))
		(theorem F lzAtOnly ((i a b v set) (bound y n e set)) (str "i = " (lit 20) " /\\ " either " -> " octet)
			(let ((other (λ (n) `(sylc absurd (La1i ,(ne n 20)) ,(tr2 (fst 'anr) (pth 'anl 'anl 'anl))))))
				(three 'anr
					(four '(Lsyl (!! lzBinaryRows y n e) anr) (other 0) (other 5) (snd 'anr) (other 22))
					`(sylc absurd (Lsyl lzNotBelow13 ,(fst 'anl)) ,(snd '(Lsyl lzArithRange anr)))
					`(sylc absurd ,(fst '(Lsyl lzBitsRange anr)) (Lsyl lzIsBelow26At20 ,(fst 'anl))))))
		(theorem F lzAtRow ((i a b v set) (bound y n e set)) (str "i = " (lit 20) " /\\ " octet " -> lp_binary i a b v") '(Lsyl (!! lzBinaryFold y n e) (orld (orrd Lid))))
		(theorem F lzAtIn ((A B class) (v set) (bound y n e u w set)) (str "E. y E. n E. e ((A = lp_bytes y /\\ B = lp_nat n) /\\ ((x_seq y /\\ bytes_at y n e) /\\ v = lp_nat e)) -> v e. lz_octetOf A B")
			`(Lsyl (!! sx_abI u w (!! lzOctetRowC y n e) ,V) Lid))
		(define (moved is q r)
			(let ((asks (λ (s) (str "lz_asks W S E (" s ")")))) (str is " /\\ " (asks q) " -> " (asks r))))
		(theorem F lzSumsAsks ((W S E class) (i a b set) (bound v z w set)) (moved range "lz_binaryOf i a b" "lz_sums i a b")
			`(Lsyl (!! lzAsksMoved v) (iand anr (!! iald v (ibid
				(exp (Lsyl (lzSumsI ,V) (Lsyl lzArithOnly (iand ,(fst 'anl) (Lsyl (!! lzBinaryHas z w) anr)))))
				(exp (Lsyl (lz_binaryIn ,V) ,(split '(Lsyl lzSumsE anr) '(orld (orrd anr)) '(orrd anr)))))))))
		(theorem F lzAtAsks ((W S E class) (i a b set) (bound v z w y n e u t set)) (moved (str "i = " (lit 20)) "lz_binaryOf i a b" "lz_octetOf a b")
			`(Lsyl (!! lzAsksMoved v) (iand anr (!! iald v (ibid
				(exp (Lsyl (!! lzAtIn y n e u t) (Lsyl (!! lzAtOnly y n e) (iand ,(fst 'anl) (Lsyl (!! lzBinaryHas z w) anr)))))
				(exp (Lsyl (lz_binaryIn ,V) (orld (orld (Lsyl (!! lzAtRow y n e) (iand ,(fst 'anl) (Lsyl (!! lzOctetE y n e) anr))))))))))))
		(theorem F lzNameAs ((G N T A B class)) #"A = B -> (skv_is G N (pr T A) <-> skv_is G N (pr T B))" (proof (by congr)))
		(theorem F lzTagAs ((A B class) (Q wff)) (str "A = B -> (pNat A /\\ (A = " (lit 21) " <-> Q) <-> pNat B /\\ (B = " (lit 21) " <-> Q))") (proof (by congr)))

		# -- To the block `two`

		(define asked "(lz_ready U I T P Y C L W /\\ lz_asks W s c (lz_binaryOf i a b))")
		(define slots "(lz_rep Y C H x a /\\ lz_rep Y C H y b)")
		(define names5 "(((skv_is G u1 (pr (yb_bv u40) N) /\\ skv_is G u2 (pr yo_any x)) /\\ skv_is G (Tb1 u1) (pr yo_any y)) /\\ (skv_is G u4 (pr yo_any k) /\\ skv_is G (Tb1 u2) (pr yo_any z)))")
		(theorem F lzGivesTwo ((U I T P Y C L H M G W N R class) (s c k z x y a b i set) (hN #"xSet N") (hR #"xSet R"))
			(str "((" asked " /\\ (lp_binary i a b R /\\ lz_isTwo N R a b)) /\\ ((" world-cont " /\\ " slots ") /\\ (pNat N /\\ paLT N word_mod64))) /\\ " names5 " -> lz_goes U I T P Y C L H M G lzb_17 s")
			(let ((asks `(iand ,(pth 'anl 'anl 'anl) (Lsyl (lz_binaryIn hR) (orld (orld ,(pth 'anl 'anl 'anr 'anl)))))))
				`(Lsyl (lz_asksGoes ,V hR ,V) (iand ,asks (Lsyl (lz_makesTwo hN hR) (iand (Lsyl (lz_asksStop hR ,V) ,asks)
					(iand (iand (iand ,(pth 'anl 'anr 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anr) ,(pth 'anl 'anr 'anl 'anr))) ,(pth 'anl 'anr 'anr)) anr)))))))

		# to block N with the names XS of the values VALS by RT, and there GO with the environment
		(define (to-block n xs vals rt env d go) (run-to n (map num xs) (map (λ (v) (look (env d) v)) xs) vals rt (all-of '(g) (go (enter vals)))))
		# to `two` with the word N at T for the value R by ROW, of the kind that WORD shows; the names XS are of the 2 objects, `k` and `rt`
		(define (to-two t n side word r row xs env d asks world reps)
			(to-block 17 (cons t xs) (list (word-of (lit-nat n)) any-of-set any-of-set any-of-set any-of-set) (runtime-of (fst asks)) env d
				(λ (e) `(Lsyl (lzGivesTwo ,(num n) ,r)
					(iand (iand (iand ,asks (iand ,row (,side (iand (La1i ,word) ,refl)))) (iand (iand ,world ,reps) (La1i (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 64)))))) ,(names-in e))))))
		# an error: the block that THM jumps to, where i has no row by NONE, FALSE in the context with 1 fact more
		(define (to-error thm b env d asks world none)
			(all-of '(g) `(Lsyl (,thm ,V ,(num b) ,V) (iand (iand ,(fst asks) (iand (Lsyl (!! lz_asksFail j) (iand ,(snd asks) (!! lz_binaryNone j ,none))) ,(fst world))) ,(look (env d) b)))))

		# -- `typed`

		(define object #"(lz_rep Y C H x a /\ lz_word H x v)")
		(define names16 "(((skv_is G u1 (pr yo_any x) /\\ skv_is G u2 (pr yo_any y)) /\\ skv_is G (Tb1 u1) (pr (yb_bv u40) v)) /\\ (skv_is G u4 (pr yo_any k) /\\ skv_is G (Tb1 u2) (pr yo_any z)))")
		(define given16 (str "((" asked " /\\ i = " (lit 22) ") /\\ (" world-cont " /\\ (" object " /\\ lz_rep Y C H y b))) /\\ " names16 " -> lz_goes U I T P Y C L H M G lzb_16 s"))
		(theorem F lzTypedAt ((U I T P Y C L H M G W class) (s c k z x y a b v i set) (bound g r j set)) given16
			(let*
				((q (λ path (λ (d) (apply pth (cons (up d) path))))) (asks (q 'anl 'anl 'anl)) (is (q 'anl 'anl 'anr)) (world (q 'anl 'anr 'anl)) (obj (q 'anl 'anr 'anr 'anl)) (second (q 'anl 'anr 'anr 'anr))
					(nv (λ (d) `(Lsyl lz_wordNat ,(snd (obj d))))) (known (λ (d) `(iand (Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(fst (world d))))) ,(obj d))))
					(env0 (λ (d) (let ((p (λ path ((apply q (cons 'anr path)) d)))) `((1 ,(p 'anl 'anl 'anl) #f) (2 ,(p 'anl 'anl 'anr) #f) (3 ,(p 'anl 'anr) #f) (4 ,(p 'anr 'anl) #f) (5 ,(p 'anr 'anr) #f)))))
					(wrong (λ (env d no) (to-error 'lz_toWrongArgument 5 env d (asks d) (world d) `(Lsyl lzNoType (iand (iand ,(deeper (is d)) ,(deeper no)) anr))))))
				`(!! iald g (skr_sets
					,(const-let (body-of 16) 1 64 two31 env0
						(λ (k env) (bits-let k 1 (ltu-op 64 3 (- (cadr k) 1) nv (λ (_) (lit-nat two31))) env
							(λ (k small? env d1)
								(uses '(r) (rem-of 'r (nv d1) 8)
									(let* ((d2 (+ d1 1)) (nr (λ (e) (is-nat (fst (at e d2))))) (rem (λ (e) (snd (at e d2)))))
										(trunc-let k 3 d2 3 nv nr rem env
											(λ (k env d) (const-let k d 3 1 env
												(λ (k env) (bits-let k d (eq-op 3 (- (cadr k) 2) (- (cadr k) 1) nr (λ (_) (lit-nat 1))) env
													(λ (k is? env d3)
														(let ((kind (by-iff is? `(Lsyl lzSymLow (iand ,(known d3) (iand ,(nr d3) (iand ,(at d3 d1) ,(rem d3))))))))
															(branch k small? env d3
																(λ (k)
																	(if small?
																		(branch k is? env d3
																			(λ (k)
																				(if is?
																					(const-let k d3 64 (+ two31 7) env
																						(λ (_ env)
																							(to-two (cadr k) (+ two31 7) 'orrd 'lzTypedNum (pS (num 11) V V) `(Lsyl lzRowType (iand ,(is d3) ,kind)) '(1 2 4 5) env d3
																								(asks d3) (world d3) `(iand ,(fst (obj d3)) ,(second d3)))))
																					(wrong env d3 kind))))
																		(wrong env d3 `(Lsyl lzSymHigh (iand ,(known d3) ,(at d3 d1))))))))))))))))))))))))
		(theorem F lzTypedGoes ((U I T P Y C L H M G W class) (s c k z x y a b v i set)) given16 (named '(!! lzTypedAt q1 q2 q3)))

		# -- `binary`

		(define objects #"((lz_rep Y C H x a /\ lz_word H x v) /\ (lz_rep Y C H y b /\ lz_word H y w))")
		(define names15 "(((skv_is G u1 (pr (yb_bv u40) i) /\\ skv_is G u2 (pr yo_any x)) /\\ (skv_is G (Tb1 u1) (pr yo_any y) /\\ skv_is G u4 (pr (yb_bv u40) v))) /\\ ((skv_is G (Tb1 u2) (pr (yb_bv u40) w) /\\ skv_is G (Tb0 (Tb1 u1)) (pr yo_any k)) /\\ skv_is G (Tb1 (Tb1 u1)) (pr yo_any z)))")
		(define given15 (str "(" asked " /\\ ((" world-cont " /\\ (lz_oneName Y /\\ lz_oneNumber Y)) /\\ (" objects " /\\ pNat i))) /\\ " names15 " -> lz_goes U I T P Y C L H M G lzb_15 s"))
		(theorem F lzBinaryRun ((U I T P Y C L H M G W class) (s c k z x y a b v w i set) (bound g h l t e n j u r a1 b1 c1 d1 e1 f1 set)) given15
			(let*
				((q (λ path (λ (d) (apply pth (cons (up d) path))))) (asks (q 'anl 'anl))
					(worlds (q 'anl 'anr 'anl)) (world (λ (d) (fst (worlds d)))) (objs (q 'anl 'anr 'anr 'anl)) (nat-i (q 'anl 'anr 'anr 'anr)) (reps (λ (d) `(iand ,(fst (fst (objs d))) ,(fst (snd (objs d))))))
					(nv (λ (d) `(Lsyl lz_wordNat ,(snd (fst (objs d)))))) (nw (λ (d) `(Lsyl lz_wordNat ,(snd (snd (objs d)))))) (rt (λ (d) (runtime-of (fst (asks d)))))
					(env0 (λ (d) (let ((p (λ path ((apply q (cons 'anr path)) d)))) `((1 ,(p 'anl 'anl 'anl) #f) (2 ,(p 'anl 'anl 'anr) #f) (3 ,(p 'anl 'anr 'anl) #f) (4 ,(p 'anl 'anr 'anr) #f)
									(5 ,(p 'anr 'anl 'anl) #f) (6 ,(p 'anr 'anl 'anr) #f) (7 ,(p 'anr 'anr) #f)))))
					# whether i is N, or below it
					(test (λ (op k d n env go)
							(const-let k d 64 n env (λ (k env) (bits-let k d (op 64 1 (- (cadr k) 1) nat-i (λ (_) (lit-nat n))) env (λ (k yes? env d) (branch k yes? env d (λ (k) (go k yes? env d)))))))))
					(count (λ (env d none) (to-error 'lz_toWrongCount 7 env d (asks d) (world d) none)))
					(says (λ (thm set d five) `(exp (Lsyl (lz_binaryIn ,set) (orld (orld (Lsyl ,thm (iand ,(deeper five) anr))))))))
					# to `arithmetic`, where i is in one of its RANGES
					(to-sums (λ (env d ranges)
						(let ((name (λ (n) (look (env d) n))))
							(all-of '(g) `(Lsyl (lz_arith ,V ,V ,V ,V ,@(map num '(1 4 5 6 7)))
								(iand (iand (iand ,(fst (asks d)) (Lsyl (!! lzSumsAsks e h l) (iand (iand ,(at d 4) ,ranges) ,(snd (asks d)))))
									(iand ,(world d) (iand ,(objs d) (iand ,(nat-i d) (iand (Lsyl lzAboveFive (iand ,(nat-i d) ,(at d 4))) ,ranges)))))
									(iand (iand (iand ,(name 1) ,(name 4)) ,(name 5)) (iand ,(name 6) ,(name 7))))))))))
				`(!! iald g (skr_sets
					,(test eq-op (body-of 15) 1 0 env0 (λ (k yes? env d)
						(if yes?
							(const-let k d 64 (+ two31 1) env
								(λ (_ env) (to-two (cadr k) (+ two31 1) 'orld 'lzPairNum (pS (num 2) V V) `(Lsyl lzRowCons ,(at d 2)) '(2 3 6 7) env d (asks d) (world d) (reps d))))
							(test ltu-op k d 5 env (λ (k yes? env d)
								(if yes?
									(count env d `(Lsyl lzNoLow (iand (iand ,(deeper (nat-i d)) (iand ,(deeper (at d 2)) ,(deeper (at d 3)))) anr)))
									(test ltu-op k d 6 env (λ (k yes? env d)
										(if yes?
											(let ((five `(Lsyl lzFive (iand ,(nat-i d) (iand ,(at d 3) ,(at d 4))))))
												(to-block 19 '(4 5 6 7) (list (word-of (nv d)) (word-of (nw d)) any-of-set any-of-set) (rt d) env d
													(λ (e) `(Lsyl lz_same (iand (iand (iand ,(asks d) (iand ,(says 'lzRowSame (pS (num 7) (num 0)) d five) ,(says 'lzRowOther (pS (num 1) (num 0)) d five)))
														(iand ,(worlds d) ,(objs d))) (iand (iand ,(look e 1) ,(look e 2)) (iand ,(look e 3) ,(look e 4))))))))
											(test ltu-op k d 13 env (λ (k yes? env d)
												(if yes? (to-sums env d `(orld ,(at d 5)))
													(test eq-op k d 20 env (λ (k yes? env d)
														(if yes?
															(tag-lets k d env 4 nv (λ (d) `(Lsyl lz_wordBelow ,(snd (fst (objs d)))))
																(λ (_ m env d2 ng parts)
																	# the number itself as a name
																	(let* ((d3 (+ d2 1)) (name (λ (n) (look (env d3) n))))
																		`(!! opsUse n (Lsyl abpD_natSet ,(ng d2)) ,(all-of '(g) `(Lsyl (!! lz_octetAt j ,V ,V ,V ,V ,@(map num (list 2 m 4 5 6 7)))
																			(iand
																				(iand (iand ,(fst (asks d3)) (Lsyl (!! lzAtAsks u r a1 b1 c1 d1 e1 f1) (iand ,(at d3 d) ,(snd (asks d3)))))
																					(iand ,(world d3) (iand ,(objs d3)
																						(mpbird (Lsyl lzTagAs anr) (iand ,(ng d3)
																							(Lsyl (!! lz_tagBytes j) (iand (iand (Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(fst (world d3))))) ,(fst (objs d3))) ,(parts d3))))))))
																				(iand (iand (iand ,(name 2) (mpbird (Lsyl lzNameAs anr) ,(name m))) (iand ,(name 4) ,(name 5))) (iand ,(name 6) ,(name 7))))))))))
															(test eq-op k d 22 env (λ (k yes? env d)
																(if yes?
																	(to-block 16 '(2 3 4 6 7) (list any-of-set any-of-set (word-of (nv d)) any-of-set any-of-set) (rt d) env d
																		(λ (e) `(Lsyl lzTypedGoes (iand (iand (iand ,(asks d) ,(at d 7)) (iand ,(world d) (iand ,(fst (objs d)) ,(fst (snd (objs d)))))) ,(names-in e)))))
																	(let
																		((none (λ (d case) `(Lsyl lzNoLast (iand (iand (iand (iand ,(deeper (at d 2)) ,(deeper (at d 4)))
																				(iand ,(deeper (at d 5)) (iand ,(deeper (at d 6)) ,(deeper (at d 7))))) ,(deeper case)) anr)))))
																		(test ltu-op k d 26 env (λ (k yes? env d)
																			(if yes? (count env d (none d `(orld ,(at d 8))))
																				(test ltu-op k d 31 env (λ (k yes? env d)
																					(if yes? (to-sums env d `(orrd (iand ,(at d 8) ,(at d 9))))
																						(count env d (none d `(orrd ,(at d 9)))))))))))))))))))))))))))))))))
		(theorem F pub lz_binary ((U I T P Y C L H M G W class) (s c k z x y a b v w i set)) given15 (named `(!! lzBinaryRun ,@(map (λ (n) (string->symbol (str "q" n))) (iota 1 1 16)))))
))
