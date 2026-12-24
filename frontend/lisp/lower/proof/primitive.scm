# The block `primitive`: the call of a primitive, by the number of its arguments
(define-library (frontend lisp lower proof primitive)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look run-let enter word-of)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof codes) any-of-set deeper names-in)
		(only (frontend lisp lower proof tests) stores put lit-nat const-let bits-let branch eq-op runtime-of)
		(prefix (only (frontend lisp lower proof args) F) frontend/lisp/lower/proof/args:)
		(prefix (only (frontend lisp lower proof asked) F) frontend/lisp/lower/proof/asked:)
		(prefix (only (frontend lisp lower proof unary) F) frontend/lisp/lower/proof/unary:)
		(prefix (only (frontend lisp lower proof binary) F) frontend/lisp/lower/proof/binary:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/primitive"))
		(import-unit F frontend/lisp/lower/proof/args:F)
		(import-unit F frontend/lisp/lower/proof/asked:F)
		(import-unit F frontend/lisp/lower/proof/unary:F)
		(import-unit F frontend/lisp/lower/proof/binary:F)
		(define V 'xSetS)

		# -- The block `say-text`, which is proved for the system calls

		(define (says h m s z x v)
			(str "(lz_tellsText W " s " " v " /\\ (lz_world U Y C L " h " " m " " z " /\\ lz_rep Y C " h " " x " " v ") -> lz_saying U I T P Y C L " h " " m " " x " " z " " s ")"))
		(def F lz_texts ((U I T P Y C L W class) (dummy h m s z x v set)) wff (str "A. h A. m A. s A. z A. x A. v " (says "h" "m" "s" "z" "x" "v")))
		(theorem F lzTextsC ((U I T P Y C L W H M class) (h m s z x v b c d e set))
			(str "(h = H /\\ m = M) /\\ ((s = b /\\ z = c) /\\ (x = d /\\ v = e)) -> (" (says "h" "m" "s" "z" "x" "v") " <-> " (says "H" "M" "b" "c" "d" "e") ")") (proof (by congr)))
		(theorem F lzTextsAt ((U I T P Y C L W H M class) (b c d e set) (bound h m s z x v set))
			(str "(xSet H /\\ xSet M) /\\ lz_texts U I T P Y C L W -> " (says "H" "M" "b" "c" "d" "e"))
			`(!! opsUse h ,(fst 'anl) (!! opsUse m (Lsyl ,(snd 'anl) anl)
				,(wits `((s ,V) (z ,V) (x ,V) (v ,V))
					`(mpbid (Lsyl lzTextsC (iand (iand ,(at 6 1) ,(at 6 2)) (iand (iand ,(at 6 3) ,(at 6 4)) (iand ,(at 6 5) ,(at 6 6)))))
						,(all-of '(h m s z x v) (snd (up 6))))))))

		# -- The block `count`, which makes octets of a list

		(define (lists h m s z x v k c i)
			(str "((" i " = Tb0 (Tb1 u4) /\\ lz_asks W " s " " c " (lz_unaryOf " i " " v ")) /\\ ((lz_world U Y C L " h " " m " " z " /\\ lz_cont Y C " h " " k " " c ") /\\ lz_rep Y C " h " " x " " v ") -> "
				"lz_listing U I T P Y C L " h " " m " " x " " k " " z " " s ")"))
		(def F lz_lists ((U I T P Y C L W class) (dummy h m s z x v k c i set)) wff (str "A. h A. m A. s A. z A. x A. v A. k A. c A. i " (lists "h" "m" "s" "z" "x" "v" "k" "c" "i")))
		(theorem F lzListsC ((U I T P Y C L W H M class) (h m s z x v k c i s1 z1 x1 v1 k1 c1 i1 set))
			(str "((h = H /\\ m = M) /\\ ((s = s1 /\\ z = z1) /\\ (x = x1 /\\ v = v1))) /\\ (k = k1 /\\ (c = c1 /\\ i = i1)) -> ("
				(lists "h" "m" "s" "z" "x" "v" "k" "c" "i") " <-> " (lists "H" "M" "s1" "z1" "x1" "v1" "k1" "c1" "i1") ")") (proof (by congr)))
		(theorem F lzListsAt ((U I T P Y C L W H M class) (s1 z1 x1 v1 k1 c1 i1 set) (bound h m s z x v k c i set))
			(str "(xSet H /\\ xSet M) /\\ lz_lists U I T P Y C L W -> " (lists "H" "M" "s1" "z1" "x1" "v1" "k1" "c1" "i1"))
			`(!! opsUse h ,(fst 'anl) (!! opsUse m (Lsyl ,(snd 'anl) anl)
				,(wits (map (λ (x) (list x V)) '(s z x v k c i))
					`(mpbid (Lsyl lzListsC (iand (iand (iand ,(at 9 1) ,(at 9 2)) (iand (iand ,(at 9 3) ,(at 9 4)) (iand ,(at 9 5) ,(at 9 6)))) (iand ,(at 9 7) (iand ,(at 9 8) ,(at 9 9)))))
						,(all-of '(h m s z x v k c i) (snd (up 9))))))))
		(theorem F lzListNotError ((i set)) #"i = Tb0 (Tb1 u4) -> ~ i = Tb1 (Tb0 (Tb0 (Tb1 u1)))" `(Lsyl inot (exp (sylc absurd (La1i ,(ne 18 25)) ,(tr2 'anl 'anr)))))

		(theorem F lzOfListRow ((i v y set)) #"i = Tb0 (Tb1 u4) /\ lp_octets v y -> lp_unary i v (lp_bytes y)" (proof (by decide)))
		(theorem F lzUnaryCases ((N X V class) (bound y n set)) (flat #"lp_unary N X V -> N = lp_car /\ E. y X = lm_pair V y \/ N = lp_cdr /\ E. y X = lm_pair y V \/
			N = lp_isNull /\ lp_says V (X = lm_nil) \/ N = lp_isPair /\ lp_says V (E. y E. n X = lm_pair y n) \/ N = lp_isInteger /\ lp_says V (lp_isInt X) \/
			N = lp_isSymbol /\ lp_says V (E. n X = lp_sym n) \/ N = lp_isBoolean /\ lp_says V (X = lp_true \/ X = lm_false) \/
			N = lp_isProcedure /\ lp_says V (lp_isProc X) \/ N = lp_isBytes /\ lp_says V (E. n X = lp_bytes n) \/ N = lp_ofList /\ E. y (lp_octets X y /\ V = lp_bytes y) \/
			N = lp_length /\ E. y E. n (X = lp_bytes y /\ (bytes_seq y n /\ V = lp_nat n)) \/ N = lp_isTyped /\ lp_says V (E. y E. n X = lp_typed y n) \/
			N = lp_typeName /\ E. y X = lp_typed V y \/ N = lp_inner /\ E. y X = lp_typed y V") 'Lid)
		(theorem F lzOfListOnly ((i v w set) (bound y n set)) #"i = Tb0 (Tb1 u4) /\ lp_unary i v w -> E. y (lp_octets v y /\ w = lp_bytes y)"
			(let ((row (λ (n) `(exp ,(if (= n 18) (snd 'anr) `(sylc absurd (La1i ,(ne 18 n)) ,(tr2 (pth 'anl 'anl) (fst 'anr))))))))
				`(Lmpd (Lsyl (!! lzUnaryCases y n) anr) ,(fold (λ (rows n) `(eord ,rows ,(row n))) (row 1) '(2 3 4 13 14 15 16 17 18 19 21 23 24)))))
		(theorem F lzOfListRows ((i v set) (bound y u w z set))
			#"i = Tb0 (Tb1 u4) -> A. y (lp_octets v y -> lp_bytes y e. lz_unaryOf i v) /\ (E. u u e. lz_unaryOf i v -> E. y lp_octets v y)"
			`(iand (!! iald y (exp (Lsyl (lz_unaryIn ,(pS (num 4) V)) lzOfListRow)))
				(com12 (!! eex u (com12 (exp ,(map-ex '(y) '(Lsyl (!! lzOfListOnly y w) (iand anl (Lsyl (!! lzUnaryHas w z) anr))) (fst 'anr))))))))
		(theorem F lzListsI ((U I T P Y C L W class) (bound h m s z x v k c i set))
			(str "A. h A. m A. s A. z A. x A. v A. k A. c A. i " (lists "h" "m" "s" "z" "x" "v" "k" "c" "i") " -> lz_lists U I T P Y C L W") 'Lid)
		(theorem F pub lz_listsFrom ((U I T P Y C L W class) (bound h m s z x v k c i y u set)
				(of #"((lz_ready U I T P Y C L W /\ lz_asks W s c (lz_unaryOf i v)) /\ (A. y (lp_octets v y -> lp_bytes y e. lz_unaryOf i v) /\ (E. u u e. lz_unaryOf i v -> E. y lp_octets v y))) /\ ((lz_world U Y C L h m z /\ lz_cont Y C h k c) /\ lz_rep Y C h x v) -> lz_listing U I T P Y C L h m x k z s"))
			"lz_ready U I T P Y C L W -> lz_lists U I T P Y C L W"
			`(Lsyl (!! lzListsI h m s z x v k c i)
				,(foldr (λ (x p) `(!! iald ,x ,p))
					`(exp (Lsyl of (iand (iand (iand anl ,(pth 'anr 'anl 'anr)) (Lsyl (!! lzOfListRows y u m h) ,(pth 'anr 'anl 'anl))) ,(snd 'anr))))
					'(h m s z x v k c i))))

		# -- The run

		(theorem F lzLinkedE ((Y C L class)) #"lz_linked Y C L -> (lz_codesOf C /\ lz_numbered C) /\ (lz_namesOf Y /\ lz_slotsOf L)" 'Lid)
		(theorem F lzNamesE ((Y class)) #"lz_namesOf Y -> (lz_oneName Y /\ lz_oneNumber Y) /\ ((lz_isNamed Y ln_utf8 mz /\ lz_isNamed Y ln_pure u1) /\ ((lz_isNamed Y ln_bind u2 /\ lz_isNamed Y ln_op (Tb1 u1)) /\ (lz_isNamed Y ln_write u4 /\ (lz_isNamed Y ln_read (Tb1 u2) /\ lz_isNamed Y ln_fail (Tb0 (Tb1 u1))))))" 'Lid)
		(theorem F lzPrimRepIn ((Y C H X P V class) (bound y set)) #"lz_repIn Y C H X P V -> E. y (lz_slot H X P y /\ lz_rep Y C H y V)" 'Lid)
		(define W "(ll_step lp_table O D)")
		(define given (str "((s = lm_ap (lm_prim i) a c /\\ ((lz_ready U I T P Y C L " W " /\\ (lz_texts U I T P Y C L " W " /\\ lz_lists U I T P Y C L " W ")) /\\ lz_linked Y C L)) /\\ "
			"(((lz_world U Y C L H M z /\\ lz_cont Y C H k c) /\\ lz_newArgs Y C H J x a) /\\ (pNat i /\\ ll_drop a n lm_nil))) /\\ "
			"(((skv_is G u1 (pr (yb_bv u40) i) /\\ skv_is G u2 (pr (yb_bv u40) n)) /\\ skv_is G (Tb1 u1) (pr yo_any x)) /\\ (skv_is G u4 (pr yo_any k) /\\ skv_is G (Tb1 u2) (pr yo_any z))) -> "
			"lz_goes U I T P Y C L J M G lzb_7 s"))
		(theorem F lzPrimitiveRun ((U I T P Y C L H J M G O D class) (s c k z x a i n set) (bound g p q y e v w h m r t l j b d f set)) given
			(let*
				((from (λ path (λ (d) (apply pth (cons (up d) path))))) (called (from 'anl 'anl 'anl)) (ready (from 'anl 'anl 'anr 'anl 'anl)) (texts (from 'anl 'anl 'anr 'anl 'anr 'anl)) (listing (from 'anl 'anl 'anr 'anl 'anr 'anr))
					(linked (from 'anl 'anl 'anr 'anr)) (args (from 'anl 'anr 'anl 'anr)) (nat-i (from 'anl 'anr 'anr 'anl)) (length (from 'anl 'anr 'anr 'anr))
					(nat-n (λ (d) `(Lsyl (ltkNatAt ,V ,V ,(pS (num 0) (num 0))) ,(length d))))
					(world (λ (d) (fst (at d 2)))) (conts (λ (d) `(iand ,(world d) ,(at d 3)))) (ok (λ (d) `(iand ,(stores d) (Lsyl anl (Lsyl lzWorldE ,(world d)))))) (rt (λ (d) (runtime-of (ready d))))
					(env0 (λ (d) (let ((p (λ path ((apply from (cons 'anr path)) d)))) `((1 ,(p 'anl 'anl 'anl) #f) (2 ,(p 'anl 'anl 'anr) #f) (3 ,(p 'anl 'anr) #f) (4 ,(p 'anr 'anl) #f) (5 ,(p 'anr 'anr) #f)))))
					# the let of the object in the slot at the name N, by the fact at R
					(slot-let (λ (k d n number r env go)
						(run-let k ANY `(Lsyl (lz_opSlot ,(num 3) ,(num n) ,(num number)) (iand ,(ok d) (iand (iand ,(look (env d) 3) ,(look (env d) n)) ,(fst (at d r)))))
							(go (cadddr k) (put (cadr k) (pS ANY V) env)))))
					# the let of the word of the object at the name N, by the fact at R
					(word-let (λ (k d n r env go)
						(run-let k BV64 `(Lsyl (lz_opWord ,(num n) ,(num 6) ,V) (iand ,(ok d) (iand (iand ,(look (env d) n) ,(look (env d) 6)) ,(at d r))))
							(go (cadddr k) (put (cadr k) (pS BV64 V) env)))))
					# the object of an argument, by P, and its word
					(open (λ (d y w p go) (uses (list y) `(Lsyl (!! lzPrimRepIn ,y) ,p) (uses (list w) `(Lsyl (!! lz_hasWord ,w) ,(snd 'anr)) (go (+ d 2))))))
					(to (λ (n xs vals env d go) (run-to n (map num xs) (map (λ (v) (look (env d) v)) xs) vals (rt d) (all-of '(g) (go (enter vals)))))))
				`(!! iald g (skr_sets
					,(note `(Lsyl lz_argsWorld (iand ,(pth (up 1) 'anl 'anr 'anl 'anl 'anl) ,(args 1)))
						(note `(Lmpd ,(pth (up 2) 'anl 'anr 'anl 'anl 'anr) (Lsyl lz_contKeep ,(snd 'anr)))
								(const-let (body-of 7) 3 64 0 env0 (λ (k env) (const-let k 3 64 1 env (λ (k env) (const-let k 3 64 2 env (λ (k env)
									(bits-let k 3 (eq-op 64 2 7 nat-n (λ (_) (lit-nat 1))) env (λ (k one? env d)
										(branch k one? env d (λ (k)
											(if one?
												(uses '(p) `(Lsyl (!! lz_argsOne p) (iand ,(args d) (iand ,(length d) ,(at d 4))))
													(open 5 'y 'v (snd 'anr) (λ (d)
														(slot-let k d 7 1 6 env (λ (k env) (word-let k d 10 7 env (λ (_ env)
															(let ((is (λ (e) `(iand ,(called e) ,(fst (at e 5))))) (nw `(Lsyl lz_wordNat ,(at d 7))) (rep (snd (at d 6))))
																(to 8 '(1 10 11 4 5) (list (word-of (nat-i d)) any-of-set (word-of nw) any-of-set any-of-set) env d (λ (e)
																	`(Lsyl lz_unary (iand (iand
																		(iand ,(ready d) (iand
																			(exp (Lsyl lz_unaryAsks (iand ,(is (+ d 1)) anr)))
																			(iand
																				(exp (Lmpd
																					(iand (iand anr (Lsyl lz_unaryAsks (iand ,(is (+ d 1)) (Lsyl lzListNotError anr)))) (iand ,(deeper (conts d)) ,(deeper rep)))
																					(Lsyl (!! lzListsAt h m r t l j b d f) (iand ,(stores (+ d 1)) ,(listing (+ d 1))))))
																				(exp (Lmpd
																				(iand (Lsyl lz_errorAsks (iand ,(is (+ d 1)) anr)) (iand ,(deeper (world d)) ,(deeper rep)))
																				(Lsyl (!! lzTextsAt h m r t l j) (iand ,(stores (+ d 1)) ,(texts (+ d 1)))))))))
																		(iand (iand ,(conts d) (iand ,rep ,(at d 7))) ,(nat-i d)))
																		,(names-in e)))))))))))))
												(bits-let k d (eq-op 64 2 8 nat-n (λ (_) (lit-nat 2))) env (λ (k two? env d)
													(branch k two? env d (λ (k)
														(if two?
															(uses '(p q) `(Lsyl (!! lz_argsTwo p q) (iand ,(args d) (iand ,(length d) ,(at d 5))))
																(open 6 'y 'v (pth 'anr 'anr 'anl) (λ (d)
																	(open d 'e 'w (snd (snd (at d 6))) (λ (d)
																		(slot-let k d 7 1 7 env (λ (k env) (slot-let k d 8 2 9 env (λ (k env)
																			(word-let k d 11 8 env (λ (k env) (word-let k d 12 10 env (λ (_ env)
																				(let ((nat (λ (r) `(Lsyl lz_wordNat ,(at d r)))))
																					(to 15 '(1 11 12 13 14 4 5) (list (word-of (nat-i d)) any-of-set any-of-set (word-of (nat 8)) (word-of (nat 10)) any-of-set any-of-set) env d (λ (e)
																						`(Lsyl lz_binary (iand (iand
																							(iand ,(ready d) (Lsyl lz_binaryAsks (iand ,(called d) ,(fst (at d 6)))))
																							(iand (iand ,(conts d) (Lsyl anl (Lsyl lzNamesE ,(fst `(Lsyl anr (Lsyl lzLinkedE ,(linked d)))))))
																								(iand (iand (iand ,(snd (at d 7)) ,(at d 8)) (iand ,(snd (at d 9)) ,(at d 10))) ,(nat-i d))))
																							(iand (iand (iand ,(look e 1) ,(look e 2)) (iand ,(look e 3) ,(look e 4))) (iand (iand ,(look e 5) ,(look e 6)) ,(look e 7)))))))))))))))))))))
															(note `(Lsyl (!! lz_argsOther p q) (iand ,(length d) (iand ,(at d 4) ,(at d 5))))
																(let ((d (+ d 1)))
																	(all-of '(g) `(Lsyl (lz_toWrongCount ,V ,(num 5) ,V)
																		(iand (iand ,(ready d) (iand (Lsyl (!! lz_otherFails p q) (iand (iand ,(called d) ,(fst 'anr)) ,(snd 'anr))) ,(world d))) ,(look (env d) 5))))))))))))))))))))))))))))
		(theorem F pub lz_primitive ((U I T P Y C L H J M G O D class) (s c k z x a i n set)) given (named 'lzPrimitiveRun))
))
