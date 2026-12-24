# The run of a call: the cut, then the word and the names of the arguments, and the jump to `apply`
(define-library (frontend lisp lower proof jumps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY from1 types-are)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof within) step-of)
		(only (frontend lisp lower proof ops) at-all)
		(prefix (only (frontend lisp lower proof argnames) F) frontend/lisp/lower/proof/argnames:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/jumps"))
		(import-unit F frontend/lisp/lower/proof/argnames:F)
		(define V 'xSetS)
		(define VALUE (pS (num 3) (num 0)))
		(define CONT (pS (num 5) (num 0)))
		(define object (pS (num 1) V))

		# -- The slots of the frame
		(def F lz_types4 () class #"sxd_from1 (sxd_cons yo_any (sxd_cons yo_any (sxd_cons yo_any (sxd_cons yo_any mz))))")
		(def F lz_toApply ((F2 K class)) class
			#"yb_jump lz_applyBlock (sxd_from1 (sxd_cons (lz_free F2) (sxd_cons u1 (sxd_cons (lz_free K) (sxd_cons u2 mz)))))")
		(theorem F lzArgsWord ((N class)) #"pNat N /\ paLT N u8000000 -> pNat (lz_isArgs N) /\ paLT (lz_isArgs N) word_mod64" (proof (by lia :cert (#false ((0 16))))))
		(theorem F lzArgsSize ((N class)) #"pNat N /\ paLT N u8000000 -> pNat (ms (ms N)) /\ paLT (ms (ms N)) word_mod64" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzInSize ((P N class)) #"(pNat P /\ pNat N) /\ paLT P (ms N) -> paLT P (ms (ms N))" (proof (by lia :cert ((0 1)))))
		(define kept #"(lz_named Y C H d N G /\ lz_keeps G E N)")
		(define kept-text #"E. z ((skv_is G (lz_free x) (pr yo_any z) /\ skv_is E (lz_free x) (pr yo_any z)) /\ lz_rep Y C H z v)")
		(def F local lzKeptOne ((Y C H G E class) (x v set) (dummy z set)) wff kept-text)
		(theorem F lzKeptOneI ((Y C H G E class) (x v set) (bound z set)) (str kept-text " -> lzKeptOne Y C H G E x v") 'Lid)
		(theorem F lzKeptOneE ((Y C H G E class) (x v set) (bound z set)) (str "lzKeptOne Y C H G E x v -> " kept-text) 'Lid)
		# a name of a value has an object in both environments
		(theorem F lzValueKept ((Y C H N G E class) (d x v set) (bound z set)) (str kept #" /\ yb_at d x ll_value v -> paLT x N /\ lzKeptOne Y C H G E x v")
			`(iand (Lsyl anl (Lsyl (lz_namedAtAt ,V ,VALUE ,V) (iand ,(fst 'anl) anr)))
				,(uses '(z) `(Lsyl (!! lz_valueAt z ,V ,V) (iand ,(fst 'anl) anr))
					`(Lsyl (!! lzKeptOneI z) ,(ex '(z) `(iand (iand ,(fst 'anr) (Lsyl (lz_keptAt ,V ,VALUE ,V ,(pS ANY V)) (iand ,(fst 'anl) (iand ,(snd 'anl) ,(fst 'anr))))) ,(snd 'anr)))))))
		(define args-text #"(lz_callArgs A L Q /\ ll_list d L a)")
		(theorem F lzArgsAble ((Y C H N G E A L Q class) (d a set) (bound p x v z z1 i t set) (hL #"xSet L"))
			(str kept " /\\ " args-text " -> lz_fillable A E N (ms (ms Q))")
			`(Lsyl (!! lzAbleI p x) (!! iald p (!! iald x (exp
				,(note `(Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal p) ,(fst (snd `(Lsyl (!! lzArgsInE p x) ,(fst (snd 'anl))))))))
					(uses '(v) `(Lmpd ,(at 2 1) (Lsyl (!! eal x) (Lsyl (!! eal p) (Lsyl anr (Lsyl (!! lz_argsAre i v t x p hL) ,(snd (up 2)))))))
						(note `(Lsyl (!! lzValueKept z1) (iand ,(fst (up 3)) anr))
							`(iand (iand ,(fst (at 4 2)) (Lsyl lzInSize (iand (iand ,(fst (fst (at 4 2))) ,(fst (fst `(Lsyl (!! lzArgsInE p x) ,(fst (snd (up 4))))))) ,(snd (at 4 2)))))
								(iand ,(fst 'anr) (Lsyl (!! lzHasAnyI z1) (Lsyl (!! eximi z1 ,(snd 'anl)) (Lsyl (!! lzKeptOneE z1) ,(snd 'anr))))))))))))))
		(theorem F lzInMember ((P X Y S class)) #"X = Y -> (pr P X e. S <-> pr P Y e. S)" (proof (by congr)))
		(theorem F lzPutC ((A G S P P2 X X2 class) (bound z set)) (flat #"P = P2 /\ X = X2 -> ((pr P X e. A -> E. z (skv_is G (lz_free X) (pr yo_any z) /\ skv_is S P z)) <->
				(pr P2 X2 e. A -> E. z (skv_is G (lz_free X2) (pr yo_any z) /\ skv_is S P2 z)))") (proof (by congr)))
		(theorem F lzPutAt ((A G S P class) (x set) (bound p x1 z set) (hP #"xSet P")) #"lz_slotsPut A G S -> pr P x e. A -> E. z (skv_is G (lz_free x) (pr yo_any z) /\ skv_is S P z)"
			(wits `((p hP) (x1 ,V)) `(mpbid (Lsyl (!! lzPutC z) (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! lzSavedPutE p x1 z) ,(up 2)))))
		(define slot-text #"E. z (pr (ms i) z e. S /\ lz_rep Y C H z v)")
		(def F local lzSlotHas ((Y C H S class) (i v set) (dummy z set)) wff slot-text)
		(theorem F lzSlotHasI ((Y C H S class) (i v set) (bound z set)) (str slot-text " -> lzSlotHas Y C H S i v") 'Lid)
		(theorem F lzSlotsRaw ((Y C H S class) (a set) (bound i v t z set))
			(str "A. i A. v A. t (ll_drop a i (lm_pair v t) -> lzSlotHas Y C H S i v) -> A. i A. v A. t (ll_drop a i (lm_pair v t) -> " slot-text ")") 'Lid)
		(theorem F lzArgsSlots ((Y C H N G E A L Q S class) (d a set) (bound i v t x p z z1 p1 x1 w set) (hL #"xSet L"))
			(str "(" kept " /\\ " args-text ") /\\ lz_slotsPut A E S -> A. i A. v A. t (ll_drop a i (lm_pair v t) -> lzSlotHas Y C H S i v)")
			`(!! iald i (!! iald v (!! iald t (exp
				,(uses '(x) `(Lmpd anr (Lsyl (!! eal t) (Lsyl (!! eal v) (Lsyl (!! eal i) (Lsyl ,(snd (fst '(!! lz_argsAre i v t x p hL))) ,(snd (fst 'anl)))))))
					(uses '(z) `(Lsyl (!! lzKeptOneE z) ,(snd `(Lsyl (!! lzValueKept z) (iand ,(fst (fst (up 2))) ,(snd 'anr)))))
						(uses '(z1) `(Lmpd ,(fst (at 2 1)) (Lsyl (!! lzPutAt p1 x1 z1 (ax_mp xSetS skvSucSet)) ,(snd (up 3))))
							`(Lsyl (!! lzSlotHasI z) ,(ex '(z) `(iand
								(mpbird (Lsyl lzInMember (Lsyl (!! lzAnySame w) (iand ,(snd (fst (at 2 1))) ,(fst 'anr)))) (Lsyl skv_val ,(snd 'anr)))
								,(snd (at 2 1)))))))))))))
		(define (new-text n) (str "(X = yo_ofObj o /\\ (lz_newIn H J o /\\ pNat o)) /\\ ((skv_obj J o (ms (ms " n ")) u8 s d /\\ (lz_storeOnce J /\\ lz_storeOk J)) /\\ "
			"(((paLT " n " u8000000 /\\ mem_raw_loadRel d mz u8 (lz_isArgs " n ")) /\\ ll_drop A " n " lm_nil) /\\ "
			"A. i A. v A. t (ll_drop A i (lm_pair v t) -> E. z (pr (ms i) z e. s /\\ lz_rep Y C H z v))))"))
		(def F local lzNew4 ((Y C H J X A N class) (o s d set) (dummy i v t z set)) wff (new-text "N"))
		(theorem F lzNew4I ((Y C H J X A N class) (o s d set) (bound i v t z set)) (str (new-text "N") " -> lzNew4 Y C H J X A N o s d") 'Lid)
		(theorem F lzNew4C ((Y C H J X A N M class) (o s d o1 s1 d1 set)) #"o1 = o /\ (s1 = s /\ (d1 = d /\ M = N)) -> (lzNew4 Y C H J X A M o1 s1 d1 <-> lzNew4 Y C H J X A N o s d)" (proof (by congr)))
		(theorem F lzNewOf ((Y C H J X A class) (bound o s d n i v t z set)) #"E. o E. s E. d E. n lzNew4 Y C H J X A n o s d -> lz_newArgs Y C H J X A" 'Lid)
		(theorem F lzNewIs ((Y C H J X A N class) (o s d set) (bound o1 s1 d1 n i v t z set) (hN #"xSet N")) #"lzNew4 Y C H J X A N o s d -> lz_newArgs Y C H J X A"
			`(Lsyl (!! lzNewOf o1 s1 d1 n i v t z) ,(put-as 'o1 V (put-as 's1 V (put-as 'd1 V (put-as 'n 'hN
				`(mpbird (Lsyl lzNew4C (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) ,(up 4))))))))
		(theorem F lzArgsFrame ((Y C H J N G E A L Q class) (d a o s d2 set) (bound i v t x p z z1 p1 x1 w o1 s1 d1 n set) (hL #"xSet L") (hQ #"xSet Q"))
			(str "((" kept " /\\ " args-text ") /\\ lz_slotsPut A E s) /\\ (((lz_newIn H J o /\\ pNat o) /\\ mem_raw_loadRel d2 mz u8 (lz_isArgs Q)) /\\ "
				"(skv_obj J o (ms (ms Q)) u8 s d2 /\\ (lz_storeOnce J /\\ lz_storeOk J))) -> lz_newArgs Y C H J (yo_ofObj o) a")
			`(Lsyl (!! lzNewIs o1 s1 d1 n i v t z hQ) (Lsyl (!! lzNew4I i v t z) (iand (iand ,refl ,(pth 'anr 'anl 'anl)) (iand ,(pth 'anr 'anr)
				(iand (iand (iand ,(pth '(Lsyl (!! lzArgsInE p x) (Lsyl anl (Lsyl anr (Lsyl anl anl)))) 'anl 'anr) ,(pth 'anr 'anl 'anr))
						,(fst (fst '(Lsyl (!! lz_argsAre i v t x p hL) (Lsyl anr (Lsyl anl anl))))))
					(Lsyl (!! lzSlotsRaw i v t z) (Lsyl (!! lzArgsSlots i v t x p z z1 p1 x1 w hL) anl))))))))

		# -- The jump
		(define (ap h j m z f x k v a c)
			(str "((lz_world U Y C L " h " " m " " z " /\\ lz_newArgs Y C " h " " j " " x " " a ") /\\ (lz_rep Y C " h " " f " " v " /\\ lz_cont Y C " h " " k " " c ")) /\\ "
				"(S = lm_ap " v " " a " " c " /\\ lz_enters P lz_applyBlock (lz_anys4 " f " " x " " k " " z ") " j " " m " A)"))
		(theorem F lzApC ((U P Y C L A S X class) (h j m z f k v a c h1 j1 m1 z1 f1 x1 k1 v1 a1 c1 set))
			(str "h1 = h /\\ (j1 = j /\\ (m1 = m /\\ (z1 = z /\\ (f1 = f /\\ (x1 = X /\\ (k1 = k /\\ (v1 = v /\\ (a1 = a /\\ c1 = c)))))))) -> (("
				(ap "h1" "j1" "m1" "z1" "f1" "x1" "k1" "v1" "a1" "c1") ") <-> (" (ap "h" "j" "m" "z" "f" "X" "k" "v" "a" "c") "))") (proof (by congr)))
		(theorem F lzApI ((U P Y C L A S class) (bound h1 j1 m1 z1 f1 x1 k1 v1 a1 c1 set))
			(str "E. h1 E. j1 E. m1 E. z1 E. f1 E. x1 E. k1 E. v1 E. a1 E. c1 (" (ap "h1" "j1" "m1" "z1" "f1" "x1" "k1" "v1" "a1" "c1") ") -> lz_atApply U P Y C L A S") 'Lid)
		(theorem F lzAtApply ((U P Y C L A S X class) (h j m z f k v a c set) (hX #"xSet X"))
			(str "(" (ap "h" "j" "m" "z" "f" "X" "k" "v" "a" "c") ") -> lz_atApply U P Y C L A S")
			`(Lsyl (!! lzApI h1 j1 m1 z1 f1 x1 k1 v1 a1 c1)
				,(foldr (λ (x p) (put-as x (if (eq? x 'x1) 'hX V) p)) `(mpbird ,(at-all 10 'lzApC 1 2 3 4 5 6 7 8 9 10) ,(up 10)) '(h1 j1 m1 z1 f1 x1 k1 v1 a1 c1))))
		(define (four a b c d) `(skxFromSet (skxConsSet ,a (skxConsSet ,b (skxConsSet ,c (skxConsSet ,d ,(num 0)))))))
		(define types4 (four ANY ANY ANY ANY))
		(define anyV (pS ANY V))
		(theorem F lzAnys4Types ((A X B D class) (hA #"xSet A") (hX #"xSet X") (hB #"xSet B") (hD #"xSet D")) #"T. -> yb_types (lz_anys4 A X B D) = lz_types4"
			(from1 'skv_typesFrom (types-are (map (λ (h) (cons ANY `(La1i ,h))) '(hA hX hB hD)))))
		(define F (fold (over-classes '(A O W)) F
			(list (list 'lz_applyStep '(s e t d f l c) (step-of "ll_apply f l c" "lz_applyTo t d f l c")))))
		(theorem F lzApplyToE ((T D F2 L K class) (bound k v a set))
			#"lz_applyTo T D F2 L K -> E. k E. v E. a (((yb_at D K ll_cont k /\ yb_at D F2 ll_value v) /\ ll_list D L a) /\ T = lm_ap v a k)" 'Lid)
		(theorem F lzWordSame ((V W class)) #"V = W -> (pNat V /\ paLT V word_mod64 <-> pNat W /\ paLT W word_mod64)" (proof (by congr)))
		(theorem F lzLoadSame ((D V W class)) #"V = W -> (mem_raw_loadRel D mz u8 V <-> mem_raw_loadRel D mz u8 W)" (proof (by congr)))
		(theorem F lzArgsLimit ((A L Q class) (bound p x set)) #"lz_callArgs A L Q -> pNat Q /\ paLT Q u8000000" '(Lsyl anl (!! lzArgsInE p x)))
		(theorem F pub lz_callRuns ((U I T A O W P Y C L N S M Z X G Q V F2 K J B class)
				(hN #"xSet N") (hS #"xSet S") (hM #"xSet M") (hZ #"xSet Z") (hG #"xSet G") (hQ #"xSet Q") (hV #"xSet V") (hF #"xSet F2") (hK #"xSet K")
				(hJ #"xSet J") (hB #"xSet B"))
			(flat #"((lz_inBody U I T A O W P Y C L N /\ lz_cutAt P N S M Z (lz_tag N V J)) /\
					((lz_callArgs X G Q /\ V = lz_isArgs Q) /\ lz_fills (lz_free N) X (lz_toApply F2 K) u1 J)) /\ skv_is P lz_applyBlock (pr lz_types4 B) ->
				lz_runs U I T P (lz_sim U P Y C L) Y C L N S (ll_apply F2 G K) (lz_new N (ms (ms Q)) M Z)")
			(let*
				# P of the premises and the state of the relation, with D facts behind them
				((of (λ (d . path) `(Lsyl ,(apply pth path) ,(up d)))) (part (λ (base) (λ (d . path) (apply of (append (cons d base) path)))))
					(body (part '(anl anl anl anl))) (cut (part '(anl anl anl anr))) (in (part '(anl anl anr anl anl))) (word (part '(anl anl anr anl anr)))
					(fills (part '(anl anl anr anr))) (block (part '(anl anr)))
					(nat (λ (d) (body d 'anr 'anl))) (world (λ (d) (of d 'anr 'anl))) (named (λ (d) (of d 'anr 'anr 'anl))) (rt (λ (d) (of d 'anr 'anr 'anr 'anl)))
					(typed (λ (d) (of d 'anr 'anr 'anr 'anr)))
					(limit (λ (d) `(Lsyl (!! lzArgsLimit p2 x2) ,(in d)))) (size (λ (d) `(Lsyl lzArgsSize ,(limit d)))) (slots '(ax_mp (ax_mp hQ skvSucSet) skvSucSet))
					# 3 and 4 the dialect, 5 the callee, 6 the continuation, 7 the cut, 8 the slots as a set, 9 the names, 10 the world
					(to (λ (d) (at d 4))) (new (λ (d . path) (apply pth (cons (at d 7) path)))) (made-9 (λ (d) (fst (fst (at d 9)))))
					(keeps (λ (d) `(Lsyl lzKeepsTrans (iand ,(new d 'anr 'anr) (Lsyl lzCarriesKeeps ,(snd (fst (at d 9))))))))
					(args (λ (d) `(iand (iand ,(named d) ,(new d 'anr 'anr)) (iand ,(in d) ,(snd (fst (to d)))))))
					(kept (λ (d hX type is-at is) `(Lsyl (lz_keptAt ,hX ,type ,V ,anyV) (iand (iand ,(named d) ,(keeps d)) (iand ,is-at ,is)))))
					(carried (λ (d rule hW is) `(Lsyl (,rule ,hW) (iand ,(snd (fst (at d 9))) ,is))))
					(is (list (kept 10 'hF VALUE (snd (fst (fst (to 10)))) (fst (at 10 5))) (carried 10 'lzCarriesOne `,(pS ANY object) (new 10 'anr 'anl 'anl))
						(kept 10 'hK CONT (fst (fst (fst (to 10)))) (fst (at 10 6))) (carried 10 'lzCarriesTwo anyV (new 10 'anr 'anl 'anr))))
					(anys4 (four anyV (pS ANY object) anyV anyV)) (state (pS V V anys4 'hB)) (after (tset '(2 v1 a1 . k1)))
					(types `(Lsyl (lzAnys4Types ,V ,object ,V ,V) (La1i tru))) (names (four 'ldrAddSet (num 1) 'ldrAddSet (num 2))))
				`(!! iald h (!! iald m (!! iald z (!! iald e (!! iald d (!! iald g (exp
					(!! lzBySeen d g s e1 t1 h1 y ,(pS (num 14) 'hF 'hG 'hK) ,(body 0 'anl 'anl)
						,(note `(Lsyl (lz_applyStepAt ,V ,V ,V ,V hF hG hK) (iand ,(snd 'anl) anr))
							(uses '(k1 v1 a1) `(Lsyl (!! lzApplyToE k1 v1 a1) ,(snd 'anr))
								(uses '(z1) `(Lsyl (!! lz_valueAt z1 hF ,V) (iand ,(named 4) ,(snd (fst (fst 'anr)))))
									(uses '(z2) `(Lsyl (!! lz_contAt z2 hK ,V) (iand ,(named 5) ,(fst (fst (fst (at 5 4))))))
										`(!! lz_newRun o1 i1 d1 f1 ,V hN ,slots hM hZ hS hJ hV ,V
											(iand (iand ,(typed 6) ,(rt 6)) (iand (iand ,(nat 6) (iand ,(fst (size 6)) (Lsyl skxBits ,(size 6))))
												(mpbird (Lsyl lzWordSame ,(word 6)) (Lsyl lzArgsWord ,(limit 6)))))
											,(cut 6 'anl)
											(iand ,(cut 6 'anr) ,(body 6 'anr 'anr))
											(Lsyl (!! lzTakes s e1 t1 g) (iand (iand ,(body 7 'anl 'anl) ,(at 7 2)) (iand ,(fst (at 7 3))
												(!! opsUse s1 ,(new 7 'anl 'anl 'anr 'anl 'anr 'anr 'anl)
													(!! lz_fillRun h3 s3 f3 ,V hN ,V ,(pS (num 8) (num 6) names) hJ
														(iand
															(iand (iand ,(new 8 'anr 'anl 'anl) (mpbird (Lsyl lzMakingSame anr) ,(new 8 'anl 'anl))) (iand ,(nat 8) ,(size 8)))
															(iand (Lsyl (!! lzArgsAble p2 x2 v2 z3 z4 i2 t2 hG) ,(args 8)) ,(fills 8)))
														,(note
															`(Lsyl lz_madeWorld (iand (iand ,(world 9) ,(made-9 9))
																(Lmpd
																	(mpbird (Lsyl lzSavedWholeSame ,(at 9 8)) (Lsyl lz_wholeNew (iand ,(fst (size 9)) ,(new 9 'anl 'anr 'anr))))
																	(Lsyl (!! lzFromWhole z3) ,(pth (at 9 9) 'anr 'anr)))))
															`(mpbird (Lsyl lzRunC (Lsyl lzMidC ,(snd (to 10))))
																(skr_jump ,(num 6) ,names ,types4 hB
																	(Lsyl skv_okFrom ,(foldr (λ (x r) `(Lsyl skv_okCons (iand ,x ,r))) '(La1i skv_okNil) is))
																	,(from1 'skv_argsFrom (foldr (λ (x r) `(mEqTrd (Lsyl skv_argsCons ,x) (sylc sxd_consEq ,refl ,r))) '(La1i skv_argsNil) is))
																	,types ,(block 10)
																	(exp (Lsyl (skr_in ,state ,(pS after V V)) (Lsyl (lz_simAt ,state ,after) (orrd
																		(Lsyl (lzAtApply ,object)
																			(iand
																				(iand
																					(iand ,(world 11) (Lsyl (!! lzArgsFrame i2 v2 t2 x2 p2 z3 z4 p3 x3 w3 o2 s2 d2 n2 hG hQ)
																						(iand (iand ,(args 11) ,(pth (at 11 9) 'anr 'anl))
																							(iand (iand (Lsyl anl ,(made-9 11)) (mpbid (Lsyl lzLoadSame ,(word 11)) ,(new 11 'anl 'anr 'anl)))
																								(iand (Lsyl anr ,(made-9 11)) (Lsyl anl (Lsyl lzWorldE (Lsyl anl ,(at 11 10)))))))))
																					(iand ,(snd (at 11 5)) ,(snd (at 11 6))))
																				(iand ,refl (Lsyl (lzEntersAt hB) (iand ,(block 11) ,types)))))))))))))))))
											(Lsyl (!! lzStopsHere s e1 t1 g) (iand ,(body 6 'anl 'anr) ,(at 6 2))))))))))))))))))
		))
