# The block `return` as a whole, for each kind of continuation
(define-library (frontend lisp lower proof returns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) set-of-body)
		(only (frontend sx source tac) meet)
		(only (frontend sx text terms) open)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof blocks) block-of)
		(prefix (only (frontend lisp lower proof fronts) F) frontend/lisp/lower/proof/fronts:)
		(prefix (only (frontend lisp lower proof turns) F) frontend/lisp/lower/proof/turns:)
		(prefix (only (frontend lisp lower proof leaves) F) frontend/lisp/lower/proof/leaves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/returns"))
		(import-unit F frontend/lisp/lower/proof/fronts:F)
		(import-unit F frontend/lisp/lower/proof/turns:F)
		(import-unit F frontend/lisp/lower/proof/leaves:F)
		(define V 'xSetS)
		(define VALUE-TYPE (pS (num 3) (num 0)))
		(define (goes k) (str "lz_leaves U I T P Y C L h m (lz_anys3 x k z) lzb_26 (lm_rt (lm_one v) " k ")"))
		(define (enters args block k) (str "lz_goes U I T P Y C L h m (lz_anys3 " args ") " block " (lm_rt (lm_one v) " k ")"))
		(define (given k) (str #"(lz_world U Y C L h m z /\ (lz_rep Y C h x v /\ lz_cont Y C h k " k "))"))

		# -- The premises
		(def F local lzRestBelow ((V T class) (dummy x u set)) wff #"A. x (paLT x V <-> E. u pr x u e. T)")
		(def F local lzRestOnly ((W B T K class) (dummy i set)) wff #"A. i (pr B (pr T i) e. W -> i = K)")
		(define (rest-of below only)
			(flat (str #"E. v E. s E. f E. j E. k (((lz_allAny s v /\ lz_runs U I T P (lz_sim U P Y C L) Y C L v s k f) /\
					(lz_loads v f u1 j /\ ((pNat v /\ ~ v = mz) /\ paLT v word_mod64))) /\
				((skv_is P q (pr lz_types3 j) /\ lz_onlyBlock C (lz_ofBlock b t) q) /\ (" below #" /\ " only ")))")))
		(define rest-if #"pr (lz_ofBlock b t) q e. C /\ pr mz ll_value e. t")
		(def F lz_restCodes ((U I T P Y C L W class) (dummy b t q v s f j k x u i set)) wff
			(str "A. b A. t A. q (" rest-if " -> " (rest-of #"A. x (paLT x v <-> E. u pr x u e. t)" #"A. i (pr b (pr t i) e. W -> i = k)") ")"))
		(theorem F lzRestCodesAt ((U I T P Y C L W class) (bound b t q v s f j k set))
			(str "lz_restCodes U I T P Y C L W -> " rest-if " -> " (rest-of "lzRestBelow v t" "lzRestOnly W b t k")) (all-of '(b t q) 'Lid))
		(theorem F lzRestOnlyAt ((W B T K class) (bound i set)) #"lzRestOnly W B T K -> pr B (pr T i) e. W -> i = K" (all-of '(i) 'Lid))
		(theorem F lzRestBelowC ((V T S class)) #"T = S -> (lzRestBelow V T <-> lzRestBelow V S)" (proof (by congr)))
		(define end-text (str #"lz_world U Y C L h m z /\ lz_cont Y C h k mz -> " (goes "mz")))
		(define run-text (str (given "(pr lm_kRun c)") " -> " (enters "k z x" "lzb_31" "(pr lm_kRun c)")))
		(define then-text (str (given "(pr (lm_kThen f) c)") " -> " (enters "k z x" "lzb_35" "(pr (lm_kThen f) c)")))
		(def F lz_endTurns ((U I T P Y C L class) (dummy h m z k x v set)) wff (str "A. h A. m A. z A. k A. x A. v (" end-text ")"))
		(def F lz_runTurns ((U I T P Y C L class) (dummy h m z k x v c set)) wff (str "A. h A. m A. z A. k A. x A. v A. c (" run-text ")"))
		(def F lz_thenTurns ((U I T P Y C L class) (dummy h m z k x v f c set)) wff (str "A. h A. m A. z A. k A. x A. v A. f A. c (" then-text ")"))
		(theorem F lzEndTurnsAt ((U I T P Y C L class) (bound h m z k x v set)) (str "lz_endTurns U I T P Y C L -> " end-text) (all-of '(h m z k x v) 'Lid))
		(theorem F lzRunTurnsAt ((U I T P Y C L class) (bound h m z k x v c set)) (str "lz_runTurns U I T P Y C L -> " run-text) (all-of '(h m z k x v c) 'Lid))
		(theorem F lzThenTurnsAt ((U I T P Y C L class) (bound h m z k x v f c set)) (str "lz_thenTurns U I T P Y C L -> " then-text) (all-of '(h m z k x v f c) 'Lid))
		(theorem F lzCodesEntered ((C W class) (bound b t q k set)) #"lz_entered C W -> pr (lz_ofBlock b t) q e. C -> pNat b /\ E. k pr b (pr t k) e. W" (all-of '(b t q) 'anr))

		# -- The kinds of a continuation
		(define block-row #"E. b E. d ((Q = lz_ofBlock b (lz_wants d) /\ T = lz_mCont X (pr b d)) /\ lz_mNames X u1 d e. I)")
		(define run-row #"E. e E. z ((Q = lz_atRun /\ T = lz_mCont X (pr lm_kRun e)) /\ (lz_slot H X u1 z /\ lz_mCont z e e. I))")
		(define then-row
			(flat #"E. f E. e E. u E. z ((Q = lz_atThen /\ T = lz_mCont X (pr (lm_kThen f) e)) /\
				((lz_slot H X u1 u /\ lz_mValue u f e. I) /\ (lz_slot H X u2 z /\ lz_mCont z e e. I)))"))
		(def F local lzRowIsBlock ((I T X Q class) (dummy b d set)) wff block-row)
		(def F local lzRowIsRun ((H I T X Q class) (dummy e z set)) wff run-row)
		(def F local lzRowIsThen ((H I T X Q class) (dummy f e u z set)) wff then-row)
		(theorem F lzRowIsBlockE ((I T X Q class) (bound b d set)) (str "lzRowIsBlock I T X Q -> " block-row) 'Lid)
		(theorem F lzRowIsRunE ((H I T X Q class) (bound e z set)) (str "lzRowIsRun H I T X Q -> " run-row) 'Lid)
		(theorem F lzRowIsThenE ((H I T X Q class) (bound f e u z set)) (str "lzRowIsThen H I T X Q -> " then-row) 'Lid)
		(theorem F lzContRowOut ((C H I T class) (bound x c q set))
			(flat #"lz_contRow C H I T -> E. x E. c E. q ((lz_word H x lz_isCont /\ (lz_slot H x mz c /\ lz_code C q c)) /\
				((q = lz_atEnd /\ T = lz_mCont x mz) \/ lzRowIsBlock I T x q \/ lzRowIsRun H I T x q \/ lzRowIsThen H I T x q))") 'Lid)
		(define (told k p) (cdr (assq 'c (meet '(2 x . c) (cons 2 (cons 'x1 k)) p))))
		(def F local lzKindBlock ((K class) (dummy b d set)) wff #"E. b E. d (pNat b /\ K = pr b d)")
		(def F local lzKindRun ((K class) (dummy e set)) wff #"E. e K = pr lm_kRun e")
		(def F local lzKindThen ((K class) (dummy f e set)) wff #"E. f E. e K = pr (lm_kThen f) e")
		(theorem F lzKindBlockE ((K class) (bound b d set)) #"lzKindBlock K -> E. b E. d (pNat b /\ K = pr b d)" 'Lid)
		(theorem F lzKindRunE ((K class) (bound e set)) #"lzKindRun K -> E. e K = pr lm_kRun e" 'Lid)
		(theorem F lzKindThenE ((K class) (bound f e set)) #"lzKindThen K -> E. f E. e K = pr (lm_kThen f) e" 'Lid)
		(theorem F lzContKinds ((Y C H class) (x c set) (bound b d f e x1 c1 q z u a q1 b1 t1 set))
			#"lz_numbered C /\ lz_cont Y C H x c -> (c = mz \/ lzKindBlock c) \/ (lzKindRun c \/ lzKindThen c)"
			(uses '(x1 c1 q) `(Lsyl (!! lzContRowOut x1 c1 q) (Lsyl (lz_contOpenAt ,V ,V) anr))
				(open '(Lsyl anr anr)
					(list '() `(orld (orld ,(told 0 (snd 'anr)))))
					(list '() `(orld (orrd ,(uses '(b d) '(Lsyl (!! lzRowIsBlockE b d) anr) (ex '(b d)
						`(iand (Lsyl (!! lzCodeNat a q1 b1 t1 ,V (lzWantsSet ,V)) (iand ,(fst (up 3))
								(Lsyl (!! lzWaitCodeI a ,V) (iand ,(pth (at 3 1) 'anl 'anr 'anl)
									(mpbid (Lsyl lzWaitCodeC ,(fst (fst 'anr))) ,(pth (at 3 1) 'anl 'anr 'anr))))))
							,(told '(b . d) (snd (fst 'anr)))))))))
					(list '() `(orrd (orld ,(uses '(e z) '(Lsyl (!! lzRowIsRunE e z) anr) (ex '(e) (told '((6 . 0) . e) (snd (fst 'anr))))))))
					(list '() `(orrd (orrd ,(uses '(f e u z) '(Lsyl (!! lzRowIsThenE f e u z) anr) (ex '(f e) (told '((7 . f) . e) (snd (fst 'anr)))))))))))

		# -- The dialect's step
		(theorem F lzResumeTypesTo ((D U W class) (p q set) (bound x y set) (hU #"xSet U") (hW #"xSet W")) #"pr p q e. yb_types (ll_resume D U) -> pr p q e. yb_types (ll_resume D W)"
			(uses '(x) '(bi1i (!! skvTypesAt x))
				(split `(Lsyl (bi1i (lzResumeAt ,(pS V V))) anr)
					`(Lsyl (bi2i (!! skvTypesAt y)) ,(put-as 'y 'hW
						`(Lsyl (bi2i (lzResumeAt ,(pS V V))) (orld (iand ,(fst (at 2 1)) ,(cong2 (cdr (assq 'q (meet '(q . x) '((3 . 0) . (the u hU)) (snd (at 2 1))))) 'anr))))))
					`(Lsyl (bi2i (!! skvTypesAt x)) (Lsyl (!! iex x) (Lsyl (bi2i (lzResumeAt ,(pS V V))) (orrd anr)))))))
		(theorem F lzResumeTypes ((D W class) (bound p q x y set) (hW #"xSet W")) #"T. -> yb_types (ll_resume D W) = lz_wants D"
			`(!! skvRelEq p q skvRelTypes skvRelTypes (La1i (ibii (!! lzResumeTypesTo x y hW ,(num 0)) (!! lzResumeTypesTo x y ,(num 0) hW)))))
		(theorem F lzPairInC ((A B D E G class)) #"A = D /\ B = E -> (pr A B e. G <-> pr D E e. G)" (proof (by congr)))
		(theorem F lzWantsValue ((D class) (bound i u y set)) #"T. -> pr mz ll_value e. lz_wants D"
			(wits `((i ,(num 0)) (u ,VALUE-TYPE))
				`(mpbid (Lsyl lzPairInC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (bi2i (!! skvTypesAt y))
					,(put-as 'y (num 0) `(Lsyl (bi2i (lzResumeAt ,(pS V V))) (orld (iand ,(at 3 1) ,(cong2 (at 3 2) (at 3 3))))))))))
		(theorem F lzValueInC ((T S class)) #"T = S -> (pr mz ll_value e. T <-> pr mz ll_value e. S)" (proof (by congr)))
		(define RESUME `(yl_setSet ,V ,(pS (num 0) VALUE-TYPE V)))
		(define RETURN (pS (num 1) (pS (num 2) V (num 0) (num 0)) V V))
		(define RESUMED (pS (num 0) RESUME V))
		(theorem F lzRestStepI ((W S T class) (bound v b d j set))
			#"E. v E. b E. d E. j (S = lm_rt (lm_one v) (pr b d) /\ (ll_enters W b (ll_resume d v) j /\ T = ll_run (ll_resume d v) j)) -> ll_rtStep W S T" 'Lid)
		(theorem F lzRestStepC ((W S T class) (v b d j v1 b1 d1 j1 set))
			(flat #"v1 = v /\ (b1 = b /\ (d1 = d /\ j1 = j)) ->
				(S = lm_rt (lm_one v1) (pr b1 d1) /\ (ll_enters W b1 (ll_resume d1 v1) j1 /\ T = ll_run (ll_resume d1 v1) j1) <->
					S = lm_rt (lm_one v) (pr b d) /\ (ll_enters W b (ll_resume d v) j /\ T = ll_run (ll_resume d v) j))") (proof (by congr)))
		(theorem F lzRestEdgeC ((M A B class) (s e t set)) #"s = A /\ (e = mz /\ t = B) -> (pr s (pr e t) e. M <-> pr A (pr mz B) e. M)" (proof (by congr)))
		(theorem F lzRestStep ((Q O W class) (v b d j set) (bound s e t v1 b1 d1 j1 set))
			#"ll_enters W b (ll_resume d v) j -> pr (lm_rt (lm_one v) (pr b d)) (pr mz (ll_run (ll_resume d v) j)) e. ll_step Q O W"
			(wits `((s ,RETURN) (e ,(num 0)) (t ,RESUMED))
				`(mpbid (Lsyl lzRestEdgeC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lzStepIn (orld (orld (iand ,(at 3 2) (orld (orrd (Lsyl (!! lzRestStepI v1 b1 d1 j1)
					,(foldr (λ (n p) (put-as n V p))
						`(mpbird (Lsyl lzRestStepC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4)))))
							(iand ,(at 7 1) (iand ,(up 7) ,(at 7 3))))
						'(v1 b1 d1 j1))))))))))))
		(theorem F lzEntersMade ((W B D K class)) #"pNat B /\ pr B (pr (yb_types D) K) e. W -> ll_enters W B D K" 'Lid)

		# -- Each kind
		(theorem F lzWorldStored ((U Y C L H M Z class)) #"lz_world U Y C L H M Z -> lz_storeOnce H /\ lz_storeOk H" (with-dummies (d1 d2 d3) 'anl))
		(theorem F lzOnlyRunner ((C class) (bound q set)) #"lz_codesOf C -> lz_onlyBlock C lz_atRun lz_runBlock" '(!! iald q (exp (mpbid (Lsyl (!! lzRunCode q) anl) anr))))
		(theorem F lzOnlyWaiter ((C class) (bound q set)) #"lz_codesOf C -> lz_onlyBlock C lz_atThen lz_thenBlock" '(!! iald q (exp (mpbid (Lsyl (!! lzThenCode q) anl) anr))))
		(define (runner-text turns k) (str #"((lz_hasRuntime P /\ (lz_codesOf C /\ lz_numbered C)) /\ " turns #" U I T P Y C L) /\ " (given k) " -> " (goes k)))
		(define (by-turns n has only at-cont turns)
			`(!! iald g (Lsyl (lz_turns ,(num n) ,(set-of-body (cadr (block-of n)))) (iand
				(iand (Lsyl lzWorldStored ,(fst 'anr))
					(iand (Lsyl anr (Lsyl anl (Lsyl ,at-cont (iand ,(pth 'anl 'anl 'anr 'anr) ,(pth 'anr 'anr 'anr))))) (Lsyl (!! ,only q) ,(pth 'anl 'anl 'anr 'anl))))
				(iand (Lsyl ,has ,(pth 'anl 'anl 'anl)) (Lsyl (!! eal g) (Lmpd anr (Lsyl ,turns ,(snd 'anl)))))))))
		(theorem F lzReturnRun ((U I T P Y C L class) (bound h m z x k v c g q set)) (runner-text "lz_runTurns" "(pr lm_kRun c)")
			(by-turns 31 'lzHas_31 'lzOnlyRunner 'lz_runAt '(!! lzRunTurnsAt h m z k x v c)))
		(theorem F lzReturnThen ((U I T P Y C L class) (bound h m z x k v f c g q set)) (runner-text "lz_thenTurns" "(pr (lm_kThen f) c)")
			(by-turns 35 'lzHas_35 'lzOnlyWaiter 'lz_thenAt '(!! lzThenTurnsAt h m z k x v f c)))

		(theorem F lzOnlyTypesC ((C B T S N class)) #"T = S -> (lz_onlyBlock C (lz_ofBlock B T) N <-> lz_onlyBlock C (lz_ofBlock B S) N)" (proof (by congr)))
		(theorem F lzReturnBlock ((U I T P Y C L Q O W class) (bound h m z x k v b d c1 q t w s f j k1 k2 g x2 t2 a p1 q1 m2 set))
			(str #"((lz_quiet T (ll_step Q O W) /\ (lz_entered C W /\ lz_restCodes U I T P Y C L W)) /\ pNat b) /\ " (given "(pr b d)") " -> " (goes "(pr b d)"))
			(let*
				((base (up 6)) (world (pth base 'anr 'anl)) (rep (pth base 'anr 'anr 'anl)) (nat-b (pth base 'anl 'anr))
					(at-block (λ (g) `(Lsyl lz_blockAt (iand ,(pth g 'anl 'anr) ,(pth g 'anr 'anr 'anr)))))
					# behind the statement: the slot, the code, the types, its place in `C`, the block, its entry in the dialect
					(types (at 6 3)) (code (at 6 4)) (block (at 6 5)))
				(uses '(c1) `(Lsyl (!! lzWaitCodeE c1) (Lsyl anr ,(at-block 'Lid)))
					(uses '(q) '(Lsyl (!! lzCodeE q) (Lsyl anr anr))
						`(!! opsUse t (La1i (lzWantsSet ,V))
							,(note `(mpbird (Lsyl lzCodeAtC (iand ,refl anr)) ,(fst (at 2 1)))
								(uses '(w s f j k1) `(Lmpd (iand anr (mpbird (Lsyl lzValueInC ,(at 2 1)) (La1i (ax_mp tru (!! lzWantsValue p1 q1 a)))))
										(Lsyl (!! lzRestCodesAt b t q w s f j k1) ,(pth (up 4) 'anl 'anl 'anr 'anr)))
									(uses '(k2) `(Lsyl anr (Lmpd ,(at 2 1) (Lsyl (!! lzCodesEntered b t q k2) ,(pth (up 5) 'anl 'anl 'anr 'anl))))
										`(!! iald g (Lsyl (lz_turns ,V ,V) (iand
											(iand (Lsyl lzWorldStored ,world)
												(iand (Lsyl anr ,(at-block base)) (mpbid (Lsyl lzOnlyTypesC ,types) ,(pth block 'anr 'anl 'anr))))
											(iand ,(pth block 'anr 'anl 'anl) (Lsyl (!! eal g) (Lsyl (lz_goesOn ,RETURN ,RESUMED) (iand
												(iand ,(pth base 'anl 'anl 'anl)
													(Lsyl (!! lzRestStep g x2 t2 p1 q1 a m2) (Lsyl lzEntersMade (iand ,nat-b (mpbid
														(Lsyl lzTypesC (iand (mEqTrd ,types (opsSym (La1i (ax_mp tru (!! lzResumeTypes p1 q1 x2 a ,V)))))
															(Lmpd anr (Lsyl (!! lzRestOnlyAt k2) ,(pth block 'anr 'anr 'anr)))))
														anr)))))
												(!! iald g (Lsyl (!! lz_restStarts g x2 t2 ,V ,V ,V ,V ,V ,V ,V ,V ,V ,V)
													(iand ,(fst block) (iand (iand ,world ,rep)
														(iand (iand ,nat-b ,(pth base 'anr 'anr 'anr)) (mpbid (Lsyl lzRestBelowC ,types) ,(pth block 'anr 'anr 'anl))))))))))))))))))))))

		# -- All
		(theorem F lzReturnSame ((U I T P Y C L D E class) (h m z x k v set))
			(str "D = E -> ((lz_cont Y C h k D -> " (goes "D") ") <-> (lz_cont Y C h k E -> " (goes "E") "))") (proof (by congr)))
		(define (all-text h m z x k v c)
			(flat (str #"(((lz_quiet T (ll_step Q O W) /\ lz_hasRuntime P) /\ ((lz_codesOf C /\ lz_entered C W) /\ lz_restCodes U I T P Y C L W)) /\
					(lz_endTurns U I T P Y C L /\ (lz_runTurns U I T P Y C L /\ lz_thenTurns U I T P Y C L))) /\
				(lz_world U Y C L " h " " m " " z #" /\ (lz_rep Y C " h " " x " " v #" /\ lz_cont Y C " h " " k " " c ")) ->
				lz_leaves U I T P Y C L " h " " m " (lz_anys3 " x " " k " " z ") lzb_26 (lm_rt (lm_one " v ") " c ")")))
		(theorem F lzReturnKinds ((U I T P Y C L Q O W class) (bound h m z x k v c b d f e x1 c1 q z1 u a q1 b1 t1 set)) (all-text "h" "m" "z" "x" "k" "v" "c")
			(let*
				((for (λ (n eq p) `(Lmpd ,(pth (up n) 'anr 'anr 'anr) (mpbird (Lsyl lzReturnSame ,eq) (exp ,p)))))
					(base (up 4)) (runtime (pth base 'anl 'anl 'anl 'anr)) (codes (pth base 'anl 'anl 'anr 'anl 'anl)) (entered (pth base 'anl 'anl 'anr 'anl 'anr))
					(now `(iand ,(pth base 'anr 'anl) (iand ,(pth base 'anr 'anr 'anl) anr)))
					(runner (λ (rule turns) `(Lsyl ,rule (iand (iand (iand ,runtime (iand ,codes (Lsyl lz_enteredNumbered ,entered))) ,turns) ,now)))))
				(split `(Lsyl (!! lzContKinds b d f e x1 c1 q z1 u a q1 b1 t1) (iand (Lsyl lz_enteredNumbered ,(pth 'anl 'anl 'anr 'anl 'anr)) ,(pth 'anr 'anr 'anr)))
					(split 'anr
						(for 2 'anr `(Lmpd (iand ,(pth (up 3) 'anr 'anl) anr) (Lsyl (!! lzEndTurnsAt h m z k x v) ,(pth (up 3) 'anl 'anr 'anl))))
						(uses '(b d) '(Lsyl (!! lzKindBlockE b d) anr) (for 3 (snd 'anr)
							`(Lsyl (!! lzReturnBlock h m z x k v b d c1 q t1 x1 z1 f a u e b1 d1 d2 d3 d4 d5 d6) (iand
								(iand (iand ,(pth base 'anl 'anl 'anl 'anl) (iand ,entered ,(pth base 'anl 'anl 'anr 'anr))) ,(fst (at 2 1))) ,now)))))
					(split 'anr
						(uses '(e) '(Lsyl (!! lzKindRunE e) anr) (for 3 'anr (runner '(!! lzReturnRun h m z x k v e x1 q) (pth base 'anl 'anr 'anr 'anl))))
						(uses '(f e) '(Lsyl (!! lzKindThenE f e) anr) (for 3 'anr (runner '(!! lzReturnThen h m z x k v f e x1 q) (pth base 'anl 'anr 'anr 'anr))))))))
		(theorem F lzReturnAllC ((U I T P Y C L Q O W class) (h m z x k v c h1 m1 z1 x1 k1 v1 c1 set))
			(str #"h1 = h /\ (m1 = m /\ (z1 = z /\ (x1 = x /\ (k1 = k /\ (v1 = v /\ c1 = c))))) -> ((" (all-text "h1" "m1" "z1" "x1" "k1" "v1" "c1") ") <-> ("
				(all-text "h" "m" "z" "x" "k" "v" "c") "))") (proof (by congr)))
		(theorem F pub lz_return ((U I T P Y C L Q O W class) (h m z x k v c set)) (all-text "h" "m" "z" "x" "k" "v" "c")
			`(ax_mp tru ,(wits (map (λ (n) (list n V)) '(h1 m1 z1 x1 k1 v1 c1))
				`(mpbid (Lsyl lzReturnAllC (iand ,(at 7 1) (iand ,(at 7 2) (iand ,(at 7 3) (iand ,(at 7 4) (iand ,(at 7 5) (iand ,(at 7 6) ,(at 7 7))))))))
					(La1i (!! lzReturnKinds h1 m1 z1 x1 k1 v1 c1 b d f e x2 c2 q z2 u a q1 b1 t1))))))
		))
