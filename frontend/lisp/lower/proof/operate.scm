# The block `operation`: which operation the runner carries out
(define-library (frontend lisp lower proof operate)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx text terms) eqs)
		(only (frontend sx baseline proof exec) ANY look enter set-of-body word-of)
		(only (frontend lisp lower proof makes) run-make body-of has)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof codes) deeper lift by-iff tag-lets)
		(only (frontend lisp lower proof tests) lit-nat const-let bits-let branch eq-op runtime-of)
		(prefix (only (frontend lisp lower proof codes) F) frontend/lisp/lower/proof/codes:)
		(prefix (only (frontend lisp lower proof tells) F) frontend/lisp/lower/proof/tells:)
		(prefix (only (frontend lisp lower proof carry) F) frontend/lisp/lower/proof/carry:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/operate"))
		(import-unit F frontend/lisp/lower/proof/codes:F)
		(import-unit F frontend/lisp/lower/proof/tells:F)
		(import-unit F frontend/lisp/lower/proof/carry:F)
		(define V 'xSetS)
		(define ONE (pS (num 2) V (num 0) (num 0)))
		(define any (cons ANY `(La1i ,V)))

		# -- The rows of the operations

		(def F local lzOperRow ((N Y class) (dummy a e w set)) wff #"E. a E. e E. w (Y = pr a (pr e w) /\ lp_operation N a e w)")
		(theorem F lzOperRowC ((n m y x set)) #"n = m /\ y = x -> (lzOperRow n y <-> lzOperRow m x)" (proof (by congr)))
		(theorem F lzOperRowAt ((n y set)) #"pr n y e. lp_operations <-> lzOperRow n y"
			`(bitr (ax_mp xEdge bicom) (!! relationAt q1 q2 (exp (Lsyl lzOperRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lzOperSame ((N A E W B D X class)) #"A = B /\ (E = D /\ W = X) -> (lp_operation N A E W <-> lp_operation N B D X)" (proof (by congr)))
		(theorem F lzOperHas ((n y a e w set)) #"lzOperRow n y /\ y = pr a (pr e w) -> lp_operation n a e w" (proof (by decide lp_operation (same lzOperSame))))
		(theorem F lzOperOut ((n a e w set) (bound y set)) #"pr n (pr a (pr e w)) e. lp_operations -> lp_operation n a e w"
			`(!! opsUse y (La1i ,(pS V V V)) (Lsyl lzOperHas (iand (Lsyl (bi1i lzOperRowAt) (sylc xElL ,(cong2 refl '(opsSym anr)) anl)) anr))))
		(theorem F lzOperRowI ((n y set) (bound a e w set)) #"y = pr a (pr e w) /\ lp_operation n a e w -> lzOperRow n y" (ex '(a e w) 'Lid))
		(theorem F lzOperIn ((n set) (bound a e w y set)) #"lp_operation n a e w -> pr n (pr a (pr e w)) e. lp_operations"
			`(!! opsUse y (La1i ,(pS V V V)) (sylc xElL ,(cong2 refl 'anr) (Lsyl (bi2i lzOperRowAt) (Lsyl (!! lzOperRowI a e w) (iand anr anl))))))

		(define none "~ E. e E. w lp_operation n (lm_one u) e w")
		(define act #"(lz_running s v c /\ v = la_op n (lm_one u))")
		(define machine "(ll_step A lp_operations W)")
		(theorem F lzOperRowsOf ((n a u set) (bound e w y set)) "a = lm_one u -> E. e E. w pr n (pr a (pr e w)) e. lp_operations -> E. e E. w lp_operation n (lm_one u) e w"
			(im-ex '(e w) `(mpbid (Lsyl lzOperSame (iand anl (iand ,refl ,refl))) (Lsyl (!! lzOperOut y) anr))))
		(theorem F lzOperActEq ((N A B class)) "A = B -> la_op N A = la_op N B" (proof (by congr)))
		(theorem F lzOperActC ((N V A B class)) #"V = la_op N A /\ B = A -> V = la_op N B" '(mEqTrd anl (Lsyl lzOperActEq (opsSym anr))))
		(theorem F lzOperFails ((A W class) (s v c n u set) (bound a e w y set)) (str act " /\\ " none " -> lz_mayFail " machine " s")
			(with-sets `((a (La1i ,ONE)))
				(λ (d lf rl eq) `(Lsyl (!! lz_failOp e w) (iand (iand ,(pth (up d) 'anl 'anl) (Lsyl lzOperActC (iand ,(pth (up d) 'anl 'anr) ,(at d 1))))
					(mtd ,(snd (up d)) (Lsyl (!! lzOperRowsOf e w y) ,(rl '(= a (lm_one u)) refl))))))))
		# no row from BODY, FALSE or the goal of `mtd`, in the context with a row
		(define (no-row false body) `(mtd ,false (com12 (!! eex e (!! eex w (com12 (exp ,body)))))))

		(theorem F lzOperBytes ((n u e w set)) #"(n = ln_write /\ ~ lzABytes u) /\ lp_operation n (lm_one u) e w -> mz = u1"
			'(:steps (by decide io_starts bytes_seq finiteNat)))
		(theorem F lzOperNoBytes ((n u set) (bound e w set)) (str #"n = ln_write /\ ~ lzABytes u -> " none) (no-row `(La1i ,(ne 0 1)) 'lzOperBytes))
		(theorem F lzOperUnknown ((n u e w set)) #"(~ n = ln_write /\ (~ n = ln_read /\ ~ n = ln_fail)) /\ lp_operation n (lm_one u) e w -> mz = u1"
			'(:steps (by decide io_starts bytes_seq finiteNat ln_write ln_read ln_fail)))
		(theorem F lzOperNoName ((n u set) (bound e w set)) (str #"~ n = ln_write /\ (~ n = ln_read /\ ~ n = ln_fail) -> " none) (no-row `(La1i ,(ne 0 1)) 'lzOperUnknown))

		# -- `fail`

		(define text #"E. t E. l (u = lp_utf8 t /\ bytes_seq t l)")
		(theorem F lzOperLast ((N A E X class) (bound t l set))
			#"lp_operation N A E X -> (N = ln_write \/ N = ln_read) \/ E. t E. l ((A = lm_one (lp_utf8 t) /\ bytes_seq t l) /\ E = lm_err t)"
			(with-dummies (d1 d2) '(eor (orld (eor (orld anl) (orrd anl))) (orrd anr))))
		(theorem F lzOperOther ((n set)) #"n = ln_fail /\ (n = ln_write \/ n = ln_read) -> mz = u1" '(:steps (by decide)))
		(theorem F lzOperArg ((u t set)) "lm_one u = lm_one (lp_utf8 t) -> u = lp_utf8 t" '(:steps (by decide)))
		(theorem F lzOperTextOf ((n u e w set) (bound t l set)) (str #"n = ln_fail /\ lp_operation n (lm_one u) e w -> " text)
			(split '(Lsyl (!! lzOperLast t l) anr)
				`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lzOperOther (iand ,(fst 'anl) anr)))
				`(Lsyl (!! eximi t (!! eximi l (iand (Lsyl lzOperArg (Lsyl anl anl)) (Lsyl anr anl)))) anr)))
		(theorem F lzOperNoText ((n u set) (bound e w t l set)) (str #"n = ln_fail /\ ~ " text " -> " none) (no-row 'anr `(Lsyl (!! lzOperTextOf t l) (iand ,(fst 'anl) anr))))
		(theorem F lzOperOne ((A B class)) "A = B -> lm_one A = lm_one B" (proof (by congr)))
		(theorem F lzOperFail ((n a e w u set) (bound t l set))
			#"((n = ln_fail /\ w = mz) /\ (a = lm_one u /\ e = lm_err t)) /\ (u = lp_utf8 t /\ bytes_seq t l) -> lp_operation n a e w"
			(with-dummies (d1 d2) `(orrd (iand ,(fst 'anl)
				,(ex '(t l) `(iand (iand (mEqTrd ,(pth 'anl 'anr 'anl) (Lsyl lzOperOne ,(fst 'anr))) ,(snd 'anr)) ,(pth 'anl 'anr 'anr)))))))
		(theorem F lzOperEndC ((O class) (n a e w set)) #"w = mz -> (pr n (pr a (pr e w)) e. O <-> pr n (pr a (pr e mz)) e. O)" (proof (by congr)))
		(theorem F lzOperTellsI ((W S X class) (bound t l set))
			#"lz_mayStop W S /\ (A. t A. l (X = lp_utf8 t /\ bytes_seq t l -> pr S (pr (lm_err t) mz) e. W) /\ (~ E. t E. l (X = lp_utf8 t /\ bytes_seq t l) -> lz_mayFail W S)) -> lz_tellsText W S X" 'Lid)
		(theorem F lzOperEnds ((A W class) (s v c n u set) (bound t l a e w y set))
			(str "(" act #" /\ n = ln_fail) /\ (u = lp_utf8 t /\ bytes_seq t l) -> pr s (pr (lm_err t) mz) e. " machine)
			(with-sets `((a (La1i ,ONE)) (e (La1i ,(pS (num 1) V))) (w (La1i ,(num 0))))
				(λ (d lf rl eq) (lf '(wcel (pr s (pr e mz)) (ll_step A lp_operations W))
					`(Lsyl lz_runOpEnds (iand (iand ,(pth (up d) 'anl 'anl 'anl) (Lsyl lzOperActC (iand ,(pth (up d) 'anl 'anl 'anr) ,(at d 1))))
						(mpbid (Lsyl lzOperEndC ,(at d 3)) (Lsyl (!! lzOperIn a e w y) (Lsyl (!! lzOperFail t l)
							(iand (iand (iand ,(pth (up d) 'anl 'anr) ,(at d 3)) (iand ,(at d 1) ,(at d 2))) ,(snd (up d))))))))))))
		(theorem F lzOperTells ((A W class) (s v c n u set) (bound t l a e w y set)) (str act #" /\ n = ln_fail -> lz_tellsText " machine " s u")
			`(Lsyl (!! lzOperTellsI t l) (iand (Lsyl lz_runStops ,(fst 'anl)) (iand
				(!! iald t (!! iald l (exp (!! lzOperEnds t l a e w y))))
				(exp (Lsyl (!! lzOperFails a e w y) (iand ,(fst (up 1)) (Lsyl (!! lzOperNoText e w t l) (iand ,(snd (up 1)) anr)))))))))

		# -- Each operation takes 1 argument

		(def F local lzOperArgs ((A class) (dummy x set)) wff "E. x A = lm_one x")
		(theorem F lzOperArgsE ((A class) (bound x set)) "lzOperArgs A -> E. x A = lm_one x" 'Lid)
		(theorem F lzOperMany ((n a e w set)) #"lp_operation n a e w /\ ~ lzOperArgs a -> mz = u1" '(:steps (by decide io_starts bytes_seq finiteNat)))
		(theorem F lzOfOneI ((O class) (bound n a e w x set)) #"A. n A. a A. e A. w (pr n (pr a (pr e w)) e. O -> E. x a = lm_one x) -> lz_ofOne O" 'Lid)
		(theorem F lzOperOfOne ((bound n a e w x y set)) "T. -> lz_ofOne lp_operations"
			`(Lsyl (!! lzOfOneI n a e w x) (!! iald n (!! iald a (!! iald e (!! iald w (La1i (Lsyl (!! lzOperArgsE x) (Lsyl (ax_3 (mtd (La1i ,(ne 0 1)) (com12 (exp lzOperMany)))) (!! lzOperOut y))))))))))
		(theorem F pub lz_operationsOfOne () "lz_ofOne lp_operations" (named '(ax_mp tru (!! lzOperOfOne q1 q2 q3 q4 q5 q6))))

		# -- The block

		(define goes "lz_goes U I T P Y C L ")
		(define (anys . xs) (foldr (λ (x r) (str "(sxd_cons (pr yo_any " x ") " r ")")) "mz" xs))
		(define env38 (str "(sxd_from1 (sxd_cons (pr (yb_bv u40) m) (sxd_cons (pr yo_any y) (sxd_cons (pr (yb_bv u40) w) " (anys "k" "z") "))))"))
		(theorem F pub lz_operate ((Q wff) (U I T P Y C L H M A W class) (s v c z k n u o m y w set) (bound b r j set)
				(is #"Q -> ((lz_ready U I T P Y C L (ll_step A lp_operations W) /\ lz_linked Y C L) /\ (lz_running s v c /\ v = la_op n (lm_one u))) /\ (((lz_world U Y C L H M z /\ lz_cont Y C H k c) /\ (lz_rep Y C H o n /\ lz_word H o m)) /\ (lz_rep Y C H y u /\ lz_word H y w))")
				(write #"Q /\ ((n = ln_write /\ u = lp_bytes b) /\ yo_makes H u2 u8 r j) -> lz_goes U I T P Y C L j M (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj r)) (sxd_cons (pr yo_any y) (sxd_cons (pr yo_any k) (sxd_cons (pr yo_any z) mz))))) lzb_39 s")
				(read #"Q /\ n = ln_read -> lz_goes U I T P Y C L H M (sxd_from1 (sxd_cons (pr (yb_bv u40) w) (sxd_cons (pr yo_any k) (sxd_cons (pr yo_any z) mz)))) lzb_44 s")
				(fail #"Q /\ (n = ln_fail /\ lz_tellsText (ll_step A lp_operations W) s u) -> lz_goes U I T P Y C L H M (sxd_from1 (sxd_cons (pr yo_any y) (sxd_cons (pr yo_any z) mz))) lzb_55 s"))
			(str "Q -> " goes "H M " env38 " lzb_38 s")
			(with-dummies () (let*
				((part (λ path (λ (d) (apply pth `((Lsyl is ,(up d)) ,@path)))))
					(ready (part 'anl 'anl 'anl)) (linked (part 'anl 'anl 'anr)) (action (part 'anl 'anr)) (world (part 'anr 'anl 'anl 'anl))
					(name (part 'anr 'anl 'anr)) (arg (part 'anr 'anr)) (rt (λ (d) (runtime-of (ready d))))
					(once (λ (d) `(Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(world d))))))
					(nat-m (λ (d) `(Lsyl lz_wordNat ,(snd (name d))))) (nat-w (λ (d) `(Lsyl lz_wordNat ,(snd (arg d)))))
					(env0 (λ (d) (enter (list (word-of (nat-m d)) any (word-of (nat-w d)) any any))))
					(fails (λ (env d none) (all-of '(g) `(Lsyl (lz_toWrongArgument ,V ,(num 5) ,V)
						(iand (iand ,(ready d) (iand (Lsyl (!! lzOperFails a1 e1 w1 y1) (iand ,(action d) ,none)) ,(world d))) ,(look (env d) 5))))))
					(to-block (λ (n xs vals env d go) (run-to n (map num xs) (map (λ (x) (look (env d) x)) xs) vals (rt d) (all-of '(g) go))))
					# the constant N, whether the number at R, a natural by NAT, is N, and the branch by it: IFF says what this means
					(test-let (λ (k d n r nat iff env go)
						(const-let k d 64 n env (λ (k env)
							(bits-let k d (eq-op 64 r (- (cadr k) 1) nat (λ (_) (lit-nat n))) env (λ (k yes? env d0)
								(branch k yes? env d0 (λ (k) (go k yes? env d0 (λ (d) (lift (- d d0) (by-iff yes? (iff d0)))))))))))))
					(name-let (λ (k d n rule env go)
						(test-let k d n 1 nat-m (λ (d) `(Lsyl ,rule (iand ,(fst (snd (linked d))) (iand ,(once d) ,(name d))))) env go)))
					(writes (λ (k env d octets write?)
						(uses '(b) `(Lsyl (!! lzTagOpen b) ,(octets d))
							(let ((d (+ d 1)))
								(const-let k d 64 2 env (λ (k env) (const-let k d 64 8 env (λ (k env)
									(run-make 'r 'j k (env d) (num 2) (num 8) (list any any any) (set-of-body (body-of 39)) (has 39 (rt d)) (has 1 (rt d))
										(all-of '(g) `(Lsyl lz_stopsAt ,(snd `(Lsyl (!! lzReadyStop s1 ,V) (iand ,(ready d) (Lsyl lz_runStops ,(fst (action d))))))))
										(all-of '(g) `(Lsyl write (iand ,(up (+ d 1)) (iand (iand ,(write? (+ d 1)) ,(at (+ d 1) d)) anr))))))))))))))
				`(!! iald g (skr_sets ,(name-let (body-of 38) 1 33 'lz_wordWrite env0
					(λ (k yes? env d0 write?)
						(if yes?
							(tag-lets k d0 env 3 nat-w (λ (d) `(Lsyl lz_wordBelow ,(snd (arg d))))
								(λ (k g env d ng parts)
									(test-let k d 21 g ng (λ (d) `(Lsyl lzTagIs (iand (iand ,(once d) ,(arg d)) ,(parts d)))) env
										(λ (k yes? env d octets)
											(if yes? (writes k env d octets write?)
												(fails env d `(Lsyl (!! lzOperNoBytes e1 w1) (iand ,(write? d) ,(octets d)))))))))
							(name-let k d0 41 'lz_wordRead env
								(λ (k yes? env d read?)
									(if yes?
										(to-block 44 (caddr k) (list (word-of (nat-w d)) any any) env d `(Lsyl read (iand ,(up d) ,(read? d))))
										(name-let k d 49 'lz_wordFail env
											(λ (k yes? env d fail?)
												(if yes?
													(to-block 55 (caddr k) (list any any) env d
														`(Lsyl fail (iand ,(up d) (iand ,(fail? d) (Lsyl (!! lzOperTells t1 l1 a1 e1 w1 y1) (iand ,(action d) ,(fail? d)))))))
													(fails env d `(Lsyl (!! lzOperNoName e1 w1) (iand ,(write? d) (iand ,(read? d) ,(fail? d)))))))))))))))))))
))
