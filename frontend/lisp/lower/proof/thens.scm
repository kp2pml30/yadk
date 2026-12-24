# The blocks `then`, `then-args` and `then-run`: a new frame with 1 argument, a new runner, and the jump to `apply`
(define-library (frontend lisp lower proof thens)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY look run-let enter set-of-body set-of-types from1 types-are)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof makes) run-make body-of has)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof bound) OBJ any lit do-tag do-slot code-lets run-consts in-order)
		(prefix (only (frontend lisp lower proof callees) F) frontend/lisp/lower/proof/callees:)
		(prefix (only (frontend lisp lower proof bound) F) frontend/lisp/lower/proof/bound:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/thens"))
		(import-unit F frontend/lisp/lower/proof/callees:F)
		(import-unit F frontend/lisp/lower/proof/bound:F)
		(define V 'xSetS)
		(define NIL (pS (num 0) (num 0)))
		(define ONE (pS (num 2) V NIL))

		# -- A store without an object is a set

		(theorem F lzThsPick ((a d k set) (p wff)) #"(k es. a <-> k es. d /\ p) -> (p -> k es. d) -> (k ec. a <-> p)"
			'(exp (bitrd (La1i mMember) (bitrd anl (ibid (La1i anr) (exp (iand (Lmpd anr (Lsyl anr anl)) anr)))))))
		(theorem F lzThsRel ((H O class) (bound a v set)) #"skvRel (lz_less H O)" '(!! skvRelOf a v))
		(theorem F lzThsIn ((j o set) (bound k p q a v set)) #"k ec. lz_less j o -> k es. j"
			`(Lsyl (bi1i mMember) (ax_mp tru (!! skvRelSub k p q (!! lzThsRel a v) (La1i (Lsyl anl (bi1i lzLessAt)))))))
		(theorem F lz_lessSet ((j o set) (bound d k p q a v set)) #"xSet (lz_less j o)"
			`(ax_mp (! separate j d k #"k ec. lz_less j o") (!! eximi d (Lsyl (bi2i (!! df_cleq k))
				(!! alimi k (Lmpd (La1i (!! lzThsIn k p q a v)) lzThsPick))))))

		# -- The frame with 1 argument

		(define (row s) (str "A. i A. w A. t (ll_drop A i (lm_pair w t) -> E. z (pr (ms i) z e. " s " /\\ lz_rep Y C H z w))"))
		(define (frame o s d n args)
			(str "((X = yo_ofObj " o " /\\ (lz_newIn H J " o " /\\ pNat " o ")) /\\ ((skv_obj J " o " (ms (ms " n ")) u8 " s " " d " /\\ (lz_storeOnce J /\\ lz_storeOk J)) /\\ "
				"(((paLT " n " u8000000 /\\ mem_raw_loadRel " d " mz u8 (lz_isArgs " n ")) /\\ ll_drop A " n " lm_nil) /\\ " args ")))"))
		(define (in s) (str "lz_argsIn Y C H " s " A"))
		(theorem F lzThsFrameI ((Y C H J X A class) (bound o s d n i w t z set)) (str (frame "o" "s" "d" "n" (row "s")) " -> lz_newArgs Y C H J X A") (ex '(o s d n) 'Lid))
		(theorem F lzThsRows ((Y C H S A class) (bound i w t z set)) (str (in "S") " -> " (row "S")) 'Lid)
		(theorem F lzThsFrameC ((Y C H J X A S D N class) (o s d n r set))
			(str "o = r /\\ (s = S /\\ (d = D /\\ n = N)) -> (" (frame "o" "s" "d" "n" (in "s")) " <-> " (frame "r" "S" "D" "N" (in "S")) ")") (proof (by congr)))
		(theorem F lzThsFrame ((Y C H J X A S D N class) (r set) (bound o s d n i w t z set) (hN #"xSet N"))
			(str (frame "r" "S" "D" "N" (in "S")) " -> lz_newArgs Y C H J X A")
			(let ((part (λ (d . path) (apply pth `(,(up d) anr anl anl anl ,@path)))))
				`(!! opsUse o (La1i ,V) (!! opsUse s ,(part 1 'anr 'anr 'anl) (!! opsUse d ,(part 2 'anr 'anr 'anr) (!! opsUse n (La1i hN)
					(Lsyl (!! lzThsFrameI o s d n i w t z) ,(note `(mpbird ,(at-all 4 'lzThsFrameC 1 2 3 4) ,(up 4))
						`(iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (iand ,(pth 'anr 'anr 'anr 'anl) (Lsyl (!! lzThsRows i w t z) ,(pth 'anr 'anr 'anr 'anr)))))))))))))

		(theorem F lzThsZero () #"ms mz = u1" (proof (by lia)))
		(theorem F lzThsRestE ((A M R I V class) (bound s set)) #"ll_restItem A M R I V -> (paLT I M /\ E. s ll_drop A I (lm_pair V s)) \/ (I = M /\ V = R)" 'Lid)
		(theorem F lzThsItem ((a v i w t set) (bound w1 b1 j1 s1 y1 set)) #"a = lm_one v /\ ll_drop a i (lm_pair w t) -> i = mz /\ w = v"
			`(Lmpd (Lsyl (!! lzThsRestE s1) (Lsyl (!! ltkItem0 w1 b1 j1 s1 y1) (iand (iand ,refl anl) anr)))
				(eord (exp (sylc absurd (Lsyl skmNot0 (Lsyl (ltkNatAt ,V ,V ,(pS (num 2) V V)) ,(snd 'anl))) ,(fst 'anr))) (La1i Lid))))
		(theorem F lzThsSlotC ((Y C H S I J class) (z x w v set)) #"I = J /\ (z = x /\ w = v) -> (pr I z e. S /\ lz_rep Y C H z w <-> pr J x e. S /\ lz_rep Y C H x v)"
			(proof (by congr)))
		(theorem F lzThsArgsI ((Y C H S A class) (bound i w t z set)) (str (row "S") " -> " (in "S")) 'Lid)
		(theorem F lzThsArgs ((Y C H S class) (x v a set) (bound i w t z w1 b1 j1 s1 y1 set)) #"a = lm_one v /\ (skv_is S u1 x /\ lz_rep Y C H x v) -> lz_argsIn Y C H S a"
			`(Lsyl (!! lzThsArgsI i w t z) (!! iald i (!! iald w (!! iald t (exp
				,(note `(Lsyl (!! lzThsItem w1 b1 j1 s1 y1) (iand ,(fst 'anl) anr))
					(put-as 'z V `(mpbird (Lsyl lzThsSlotC (iand (mEqTrd (Lsyl Tsuceq ,(fst (at 2 1))) (La1i lzThsZero)) (iand anr ,(snd (at 2 1)))))
						(iand (Lsyl skv_val ,(pth (up 3) 'anr 'anl)) ,(pth (up 3) 'anr 'anr)))))))))))
		(theorem F lzThsArgsC ((Y C H S A B class)) #"A = B -> (lz_argsIn Y C H S A <-> lz_argsIn Y C H S B)" (proof (by congr)))
		(theorem F lzThsNums () #"Tb1 u1 = ms (ms u1) /\ Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u4000000)))) = pAdd u80000000 (pAdd (pMul u10 u1) (Tb1 u4))" (proof (by lia)))
		(theorem F lzThsObjC ((J O R T B S D class)) #"R = T -> (skv_obj J O R B S D <-> skv_obj J O T B S D)" (proof (by congr)))
		(theorem F lzThsLong ((v set)) #"ll_drop (lm_one v) u1 lm_nil"
			`(ax_mp (ax_mp (iani pZeroNat (ll_dropFirstAt ,NIL)) (ll_dropNextAt ,V ,NIL ,(num 0) ,NIL))
				(bi1i (ax_mp (iani mEqId (iani lzThsZero mEqId)) ldrDropC))))
		(define one-text (flat #"((lz_newIn H J o /\ pNat o) /\ (skv_obj J o (Tb1 u1) u8 S D /\ (lz_storeOnce J /\ lz_storeOk J))) /\
			((mem_raw_loadRel D mz u8 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u4000000))))) /\ skv_is S u1 x) /\ lz_rep Y C H x v) -> lz_newArgs Y C H J (yo_ofObj o) (lm_one v)"))
		(theorem F lzThsOne ((Y C H J S D class) (o x v set) (bound a o1 s d n i w t z w1 b1 j1 s1 y1 set)) one-text
			`(Lsyl (!! lzThsFrame o1 s d n i w t z ,(num 1)) (iand (iand ,refl ,(fst 'anl))
				(iand
					(iand (mpbid (La1i (ax_mp (anli lzThsNums) lzThsObjC)) ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr))
					(iand
						(iand (iand (La1i ,(bkM-lt 1 (expt 2 27))) (mpbid (La1i (ax_mp (anri lzThsNums) lzLoadV)) ,(pth 'anr 'anl 'anl))) (La1i lzThsLong))
						(!! opsUse a (La1i ,ONE) (mpbid (Lsyl lzThsArgsC anr)
							(Lsyl (!! lzThsArgs i w t z w1 b1 j1 s1 y1) (iand anr (iand ,(pth 'anl 'anr 'anl 'anr) ,(pth 'anl 'anr 'anr)))))))))))
		(theorem F lz_oneFrame ((Y C H J S D class) (o x v set)) one-text (named 'lzThsOne))

		# -- The step

		(define before "(lm_rt (lm_one v) (pr (lm_kThen f) c))")
		(define after "(lm_ap f (lm_one v) (pr lm_kRun c))")
		(define KRUN (pS (num 6) (num 0)))
		(define BEFORE (pS (num 1) ONE (pS (pS (num 7) V) V)))
		(define AFTER (pS (num 2) V ONE (pS KRUN V)))
		(theorem F lzThsStepC ((M A E B class) (s e t set)) #"s = A /\ (e = E /\ t = B) -> (pr s (pr e t) e. M <-> pr A (pr E B) e. M)" (proof (by congr)))
		(theorem F lzThsStopC ((M A class) (s set)) #"s = A -> (lz_mayStop M s <-> lz_mayStop M A)" (proof (by congr)))
		(theorem F lzThsGoes ((Q O W class) (s class) (bound e t set)) #"ll_go Q O W s e t -> ll_goes Q O W s" (ex '(e t) 'Lid))
		(theorem F lzThsStep ((Q O W class) (v f c set) (bound s e t set))
			(str "T. -> pr " before " (pr mz " after ") e. ll_step Q O W /\\ lz_mayStop (ll_step Q O W) " before)
			(wits `((s ,BEFORE) (e ,(num 0)) (t ,AFTER))
				(let ((go `(Lsyl lptThenIn (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))))
					`(iand (mpbid ,(at-all 3 'lzThsStepC 1 2 3) (Lsyl lzStepIn ,go))
						(mpbid (Lsyl lzThsStopC ,(at 3 1)) (Lsyl lz_mayStopAt (orld (Lsyl (!! lzThsGoes e t) ,go))))))))

		# -- The start of `apply` is a state of the relation

		(define (facts h j m z f x k v a c)
			(str "((lz_world U Y C L " h " " m " " z " /\\ lz_newArgs Y C " h " " j " " x " " a ") /\\ (lz_rep Y C " h " " f " " v " /\\ lz_cont Y C " h " " k " " c "))"))
		(define (call . names)
			(apply (λ (h j m z f x k v a c)
					(str "lz_hasRuntime P /\\ " (apply facts names) " -> lz_goes U I T P Y C L " j " " m " (lz_anys4 " f " " x " " k " " z ") lzb_6 (lm_ap " v " " a " " c ")"))
				names))
		(define small '("h" "j" "m" "z" "f" "x" "k" "v" "a" "c"))
		(define large '("H" "J" "M" "Z" "G" "X" "K" "V" "A" "D"))
		(define (meets p s names)
			(apply (λ (h j m z f x k v a c)
					(str (apply facts names) " /\\ (" s " = lm_ap " v " " a " " c " /\\ lz_enters P lz_applyBlock (lz_anys4 " f " " x " " k " " z ") " j " " m " " p ") -> lz_atApply U P Y C L " p " " s))
				names))
		(theorem F lzThsMeetS ((U P Y C L class) (p s set) (bound h j m z f x k v a c set)) (meets "p" "s" small) (ex '(h j m z f x k v a c) 'Lid))
		(theorem F lzThsMeetC ((U P Y C L B S class) (h j m z f x k v a c h1 j1 m1 z1 f1 x1 k1 v1 a1 c1 p s set))
			(str "h1 = h /\\ (j1 = j /\\ (m1 = m /\\ (z1 = z /\\ (f1 = f /\\ (x1 = x /\\ (k1 = k /\\ (v1 = v /\\ (a1 = a /\\ (c1 = c /\\ (p = B /\\ s = S)))))))))) -> (("
				(meets "p" "s" '("h1" "j1" "m1" "z1" "f1" "x1" "k1" "v1" "a1" "c1")) ") <-> (" (meets "B" "S" small) "))") (proof (by congr)))
		(theorem F lzThsMeetI ((U P Y C L B S class) (h j m z f x k v a c set) (hB #"xSet B") (hS #"xSet S")) (meets "B" "S" small)
			(let ((new '(h1 j1 m1 z1 f1 x1 k1 v1 a1 c1)))
				`(ax_mp tru ,(wits (append (map (λ (n) (list n V)) new) '((p hB) (s hS)))
					`(mpbid ,(at-all 12 'lzThsMeetC 1 2 3 4 5 6 7 8 9 10 11 12) (La1i (!! lzThsMeetS ,@new)))))))
		(define body6 (set-of-body (body-of 6)))
		(define after-set (pS (num 2) V V V))
		(define state6 (pS V V (set-of-types (list (pS ANY V) (pS ANY V) (pS ANY V) (pS ANY V))) body6))
		(theorem F lzThsMeet ((U I T P Y C L class) (h j m z f x k v a c set) (bound g set)) (apply call small)
			`(!! iald g (exp (Lsyl (skr_in ,state6 ,(pS after-set V V)) (Lsyl (lz_simAt ,state6 ,after-set) (orrd
				(Lsyl (lzThsMeetI ,state6 ,after-set)
					(iand ,(snd 'anl) (iand ,refl (Lsyl (lzEntersAt ,body6)
						(iand ,(has 6 (fst 'anl)) ,(from1 'skv_typesFrom (types-are (list any any any any))))))))))))))
		(theorem F lzThsCallC ((U I T P Y C L H J M Z G X K V A D class) (h j m z f x k v a c set))
			(str "h = H /\\ (j = J /\\ (m = M /\\ (z = Z /\\ (f = G /\\ (x = X /\\ (k = K /\\ (v = V /\\ (a = A /\\ c = D)))))))) -> ((" (apply call small) ") <-> (" (apply call large) "))")
			(proof (by congr)))
		(theorem F lzThsCall ((U I T P Y C L H J M Z G X K V A D class) (bound g h j m z f x k v a c set)
				(hH #"xSet H") (hJ #"xSet J") (hM #"xSet M") (hZ #"xSet Z") (hG #"xSet G") (hX #"xSet X") (hK #"xSet K") (hV #"xSet V") (hA #"xSet A") (hD #"xSet D"))
			(apply call large)
			`(ax_mp tru ,(wits '((h hH) (j hJ) (m hM) (z hZ) (f hG) (x hX) (k hK) (v hV) (a hA) (c hD))
				`(mpbid ,(at-all 10 'lzThsCallC 1 2 3 4 5 6 7 8 9 10) (La1i (!! lzThsMeet g))))))

		# -- `then-run`

		(define ARGS-W #x80000019)
		(define RUN-W #x8000000d)
		(define (env-text names) (str "(sxd_from1 " (foldr (λ (n r) (str "(sxd_cons (pr yo_any " n ") " r ")")) "mz" names) ")"))
		(define linked "(lz_ready U I T P Y C L (ll_step Q O W) /\\ lz_codesOf C)")
		# what the continuation Y has in its slots 1 and 2
		(define waits "((lz_slot K y u1 p /\\ lz_rep Y C K p f) /\\ (lz_slot K y u2 q /\\ lz_cont Y C K q c))")
		(define (goes-from j names block) (str "lz_goes U I T P Y C L " j " m " (env-text names) " " block " " before))
		(define text37
			(str linked " /\\ (((lz_world U Y C L K m z /\\ lz_making K G (Tb1 u1) S D o) /\\ "
				"(lz_whole (Tb1 u1) u8 S D /\\ (mem_raw_loadRel D mz u8 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u4000000))))) /\\ skv_is S u1 x))) /\\ "
				"(yo_makes G u2 u8 r j /\\ (lz_rep Y C K x v /\\ " waits "))) -> " (goes-from "j" '("(yo_ofObj r)" "(yo_ofObj o)" "y" "z") "lzb_37")))
		(define THREE (list ANY ANY ANY))
		(define code (pS (num 0) `(skxFromSet (skxConsSet ,ANY (skxConsSet ,ANY (skxConsSet ,ANY ,(num 0))))) (num 31)))
		(define here (λ (i set) `(La1i (ax_mp (iani ,(num i) ,set) skv_here))))
		(define (there i j p) `(Lsyl skv_there (iand (La1i ,(ne i j)) ,p)))
		(define (runtime-in ready) `(Lsyl anr (Lsyl lz_readyHas ,ready)))
		(define (store-of world) `(Lsyl anl (Lsyl lzWorldE ,world)))
		(define (st d) `(iand (La1i ,V) ,(snd (at d 1))))
		(define run-names '(g h1 h2 h3 d d1 k1 e gx hx jx mx zx fx xx kx vx ax cx s1 e1 t1 dl kl pl ql al vl))
		(theorem F lzThsRun ((U I T P Y C L K G S D Q O W class) (m o r j x y z v f c p q set) (bound g h1 h2 h3 d d1 k1 e gx hx jx mx zx fx xx kx vx ax cx s1 e1 t1 dl kl pl ql al vl set)) text37
			(let*
				((k37 (body-of 37)) (part (λ (path) (λ (d) (apply pth (cons (up d) path)))))
					(codes (part '(anl anr))) (ready (part '(anl anl))) (rt (λ (d) (runtime-in (ready d))))
					(world (part '(anr anl anl anl))) (frame (part '(anr anl anl anr))) (whole (part '(anr anl anr anl)))
					(word (part '(anr anl anr anr anl))) (slot1 (part '(anr anl anr anr anr))) (makes (part '(anr anr anl)))
					(arg (part '(anr anr anr anl))) (callee (λ (d . path) (apply pth (append (list (up d)) '(anr anr anr anr anl) path))))
					(next (λ (d . path) (apply pth (append (list (up d)) '(anr anr anr anr anr) path))))
					(before (λ (d) `(Lsyl lz_madeWorld (iand (iand ,(world d) ,(frame d)) ,(whole d)))))
					(object (cons ANY `(La1i ,OBJ)))
					(env (enter (list object object any any)))
					(HERE '(!! lz_lessSet dl kl pl ql al vl))
					# slot I of the continuation, at the store that ORDER, the fact N, is of
					(read (λ (k d env i n slot go)
						(run-let k ANY
							`(Lsyl (lz_opSlot ,(num 3) ,(num (+ 5 i)) ,(num i)) (iand (iand ,(st d) ,(store-of (fst (at d n))))
								(iand (iand ,(look env 3) ,(look env (+ 5 i))) (Lmpd ,slot (Lsyl lzSlotKeep (Lsyl lz_growsThen (iand ,(snd (before d)) ,(snd (at d n)))))))))
							(go (cadddr k) (cons (list (cadr k) `(La1i ,(pS ANY V)) #t) env))))))
				`(!! iald g (skr_sets ,(run-consts (list 0 1 2 RUN-W) k37 env 'anr (λ (env k)
					(do-tag k env 1 5 8 RUN-W `(Lsyl lzMakingNew (iand ,(makes 1) ,(lit 2))) (λ (k)
						(code-lets 31 k env (st 2) (rt 2) (λ (env k)
							(do-slot 'h2 k env 1 5 0 2 10 code (fst (fst (at 2 2))) (λ (k)
								(note (in-order 2 (list (cons 0 code)) (fst (before 3)) (at 3 3) (snd (at 3 2)))
									(read k 4 env 2 4 (next 4 'anl) (λ (k env)
										(do-slot 'h3 k env 1 6 1 2 11 V (at 4 3) (λ (k)
											(note (in-order 2 (list (cons 0 code) (cons 1 V)) (fst (before 5)) (at 5 5) (snd (at 5 2)))
												(read k 6 env 1 6 (callee 6 'anl) (λ (k env)
													(run-to 6 (list (num 12) (num 2) (num 1) (num 4)) (map (λ (x) (look env x)) '(12 2 1 4)) (list any object object any) (rt 6)
														(all-of '(g) `(Lsyl (lz_goesOn ,BEFORE ,AFTER) (iand
															(iand ,(fst `(Lsyl lz_readyHas ,(ready 6))) ,(fst '(La1i (ax_mp tru (!! lzThsStep s1 e1 t1)))))
															(Lsyl (!! lzThsCall gx hx jx mx zx fx xx kx vx ax cx ,HERE ,V ,V ,V ,V ,OBJ ,OBJ ,V ,ONE ,(pS KRUN V))
																,(note `(Lsyl lz_besideObject (iand ,(fst (fst (at 6 5))) ,(snd (frame 6))))
																	(note `(Lsyl lz_growsThen (iand (Lsyl lz_lessGrows ,(fst (fst (frame 7)))) (Lsyl lz_lessMore ,(snd (at 7 6)))))
																		(note `(Lsyl lz_lessObject (iand ,(snd (at 8 5)) (Lsyl inot (exp (sylc absurd ,(fst (at 9 7)) (opsSym anr))))))
																			(let*
																				((order (store-of (fst (at 9 6)))) (keep (λ (p rule) `(Lmpd ,p (Lsyl ,rule ,(at 9 8)))))
																					(slot (λ (i is) `(Lsyl lz_objectSlot (iand ,(at 9 9) (iand (La1i ,(bkM-lt i 2)) ,is))))))
																				`(iand ,(rt 9) (iand
																					(iand (Lsyl lz_worldKeep (iand (iand ,(world 9) ,(at 9 8)) (Lsyl lz_lessStore ,order)))
																						(Lsyl lz_oneFrame (iand
																							(iand (iand (La1i lz_lessNew) ,(snd (fst (frame 9)))) (iand ,(snd (at 9 7)) ,order))
																							(iand (iand ,(word 9) ,(slot1 9)) ,(keep (arg 9) 'lz_repKeep)))))
																					(iand ,(keep (callee 9 'anr) 'lz_repKeep)
																						(Lsyl (lz_runIs ,OBJ ,V) (iand
																							(iand
																								(Lsyl lz_objectWord (iand ,(at 9 9) (mpbid (La1i (ax_mp lzContNum lzLoadV)) ,(snd (fst (at 9 2))))))
																								(Lsyl (!! lzWaitCodeI e ,code) (iand ,(slot 0 (there 0 1 (here 0 code))) (Lsyl lz_runHere ,(codes 9)))))
																							(Lsyl (!! lzContInX k1 e ,V) (iand ,(slot 1 (here 1 V)) ,(keep (next 9 'anr) 'lz_contKeep)))))))))))))))))))))))))))))))))))))
		(theorem F lzThsRunAt ((U I T P Y C L K G S D Q O W class) (m o r j x y z v f c p q set)) text37 `(!! lzThsRun ,@run-names))

		# -- `then-args` and `then`

		(define (stops ready) (all-of '(g) `(Lsyl lz_stopsAt ,(snd `(Lsyl (!! lzReadyStop s9 ,BEFORE) (iand ,ready ,(snd '(La1i (ax_mp tru (!! lzThsStep s1 e1 t1))))))))))
		(define text36
			(str linked " /\\ ((lz_world U Y C L K m z /\\ yo_makes K (Tb1 u1) u8 o j) /\\ (lz_rep Y C K x v /\\ " waits ")) -> "
				(goes-from "j" '("(yo_ofObj o)" "y" "x" "z") "lzb_36")))
		(theorem F lzThsArgs36 ((U I T P Y C L K Q O W class) (m o j x y z v f c p q set)
				(bound g h1 h2 d e d1 s1 e1 t1 r2 j2 s9 set)) text36
			(let*
				((k36 (body-of 36)) (part (λ (path) (λ (d) (apply pth (cons (up d) path)))))
					(linked (part '(anl))) (ready (part '(anl anl))) (rt (λ (d) (runtime-in (ready d))))
					(world (part '(anr anl anl))) (makes (part '(anr anl anr))) (rest (part '(anr anr)))
					(object (cons ANY `(La1i ,OBJ))) (env (enter (list object any any any))))
				`(!! iald g (skr_sets ,(run-consts (list 0 1 2 8 ARGS-W) k36 env 'anr (λ (env k)
					(do-tag k env 1 5 9 ARGS-W `(Lsyl lzMakingNew (iand ,(makes 1) ,(lit 3))) (λ (k)
						(do-slot 'h2 k env 1 6 1 3 3 V (fst (fst (at 2 2))) (λ (k)
							(run-make 'r2 'j2 k env (num 2) (num 8) (list object any any) (set-of-body (body-of 37)) (has 37 (rt 3)) (has 1 (rt 3))
								(stops (ready 3))
								(all-of '(g) `(Lsyl lzThsRunAt (iand ,(linked 4) (iand
									(iand (iand ,(world 4) ,(at 4 3)) (iand
										(Lsyl (lz_wholeSet ,(num 1) ,V) (Lsyl lz_wholeNew (iand ,(lit 3) ,(snd (at 4 2)))))
										(iand ,(snd (fst (at 4 2))) ,(here 1 V))))
									(iand anr ,(rest 4)))))))))))))))))
		(define text35
			(str linked " /\\ (lz_world U Y C L K m z /\\ (lz_rep Y C K x v /\\ " waits ")) -> " (goes-from "K" '("y" "z" "x") "lzb_35")))
		(theorem F lzThsStart ((U I T P Y C L K Q O W class) (m x y z v f c p q set)
				(bound g h1 h2 d e d1 s1 e1 t1 r2 j2 s9 o3 j3 set)) text35
			(let* ((ready (λ (d) (pth (up d) 'anl 'anl))) (rt (λ (d) (runtime-in (ready d)))) (env (enter (list any any any))))
				`(!! iald g (skr_sets ,(run-consts (list 3 8) (body-of 35) env 'anr (λ (env k)
					(run-make 'o3 'j3 k env (num 3) (num 8) (list any any any) (set-of-body (body-of 36)) (has 36 (rt 1)) (has 1 (rt 1))
						(stops (ready 1))
						(all-of '(g) `(Lsyl (!! lzThsArgs36 g h1 h2 d e d1 s1 e1 t1 r2 j2 s9)
							(iand ,(fst (up 2)) (iand (iand ,(pth (up 2) 'anr 'anl) anr) ,(pth (up 2) 'anr 'anr))))))))))))

		# -- The continuation in the store

		(theorem F lzThsLinked ((Y C L class)) #"lz_linked Y C L -> (lz_codesOf C /\ lz_numbered C) /\ (lz_namesOf Y /\ lz_slotsOf L)" 'Lid)
		(theorem F lzThsRepE ((Y C H X P W class) (bound p set)) #"lz_repIn Y C H X P W -> E. p (lz_slot H X P p /\ lz_rep Y C H p W)" 'Lid)
		(define (goes-text m)
			(str "(lz_ready U I T P Y C L (ll_step Q O W) /\\ lz_linked Y C L) /\\ "
				"((lz_world U Y C L H " m " z /\\ lz_cont Y C H k (pr (lm_kThen f) c)) /\\ lz_rep Y C H x v) -> "
				"lz_goes U I T P Y C L H " m " (lz_anys3 k z x) lzb_35 " before))
		(theorem F lzThsGo ((U I T P Y C L H Q O W class) (m k z x v f c set)
				(bound p q g h1 h2 d e d1 s1 e1 t1 r2 j2 s9 o3 j3 set)) (goes-text "m")
			(let ((codes (λ (d) (fst `(Lsyl lzThsLinked ,(pth (up d) 'anl 'anr))))) (old (λ path (apply pth (cons (up 3) path)))))
				(note `(Lsyl lz_thenAt (iand ,(snd (codes 0)) ,(pth 'anr 'anl 'anr)))
					(uses '(p) `(Lsyl (!! lzThsRepE p) ,(pth 'anr 'anr 'anl))
						(uses '(q) `(Lsyl (!! lzContInE q) ,(snd (snd (at 2 1))))
							`(Lsyl (!! lzThsStart g h1 h2 d e d1 s1 e1 t1 r2 j2 s9 o3 j3) (iand
								(iand ,(old 'anl 'anl) ,(fst (codes 3)))
								(iand ,(old 'anr 'anl 'anl) (iand ,(old 'anr 'anr) (iand ,(at 3 2) ,(at 3 3)))))))))))
		(theorem F lzThsGoAt ((U I T P Y C L H Q O W class) (m k z x v f c set)) (goes-text "m") (named 'lzThsGo))
		(theorem F lzThsMemC ((U I T P Y C L H M Q O W class) (m k z x v f c set)) (str "m = M -> ((" (goes-text "m") ") <-> (" (goes-text "M") "))") (proof (by congr)))
		# a run has a set as its memory
		(theorem F lzThsMem ((U I T P Y C L H M Q O W class) (k z x v f c set) (bound g m set)) (goes-text "M")
			`(!! iald g (skr_sets (!! opsUse m ,(snd 'anr) ,(all-of '(g) `(Lmpd ,(fst (up 1)) (mpbid (Lsyl lzThsMemC anr) (La1i lzThsGoAt))))))))
		(theorem F pub lz_thenGoes ((U I T P Y C L H M Q O W class) (k z x v f c set)) (goes-text "M") (named 'lzThsMem))
))
