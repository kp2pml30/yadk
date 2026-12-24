# A run of the program that the pushing gives for a small text, from its end back to the start
(define-library (frontend lisp push example-run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp source ground) F) frontend/lisp/source/ground:)
		(prefix (only (frontend lisp push correct-example) F) frontend/lisp/push/correct-example:)
		(prefix (only (frontend lisp push walk) F) frontend/lisp/push/walk:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/example-run"))
		(import-unit F frontend/lisp/push/correct-example:F)
		(import-unit F frontend/lisp/push/walk:F)
		(import-unit F frontend/lisp/source/ground:F)

		# -- That the tuples are sets, `(the p LEMMA)` in a tree for a part with a lemma of its own
		(define (both a b) `(xSetP ,a ,b))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define zero (tset 0))
		(define nil (tset '(0 . 0)))
		(define make (tset '(6 . 22)))
		(define pure-tree '(10 2 (8 . 112) 2 (8 . 117) 2 (8 . 114) 2 (8 . 101) 0 . 0))
		(define pure (tset pure-tree))
		(define status (tset '(8 . 0)))
		(define action (tset `(11 ,pure-tree 8 . 0)))
		(define runner (tset '((6 . 0) . 0)))
		(define count (tset '(0 . 1)))
		(define value (tset '(3 . 0)))
		(define env (tset '(4 . 0)))
		(define cont (tset '(5 . 0)))
		# the list of the values XS before the list REST
		(define (listed xs rest) (foldr (λ (x r) (both (tset 2) (both x r))) rest xs))
		(define (one v) (listed (list v) nil))
		(define body-set (cons-set env (cons-set cont zero)))
		(theorem F lphArgsSet () #"xSet lphArgs" `(ax_mp ,(foldr cons-set zero (map num-set '(0 1 2))) sxd_from1Set))
		(theorem F lphRestSet () #"xSet lphRest" (foldr cons-set zero (list value env cont value)))
		(define body0
			`(5 2 (15 2 (0 . 1) 1 . 0) 5 3 (15 4 2 . (the p lphArgsSet)) 5 4 (15 0 6 . 22) 5 5 (15 0 . ,pure-tree) 5 6 (15 0 8 . 0) 14 4 (5 6 . 0) . 3))
		(define body1 '(5 2 (15 1 0 0 . 0) 13 1 . 2))
		(theorem F lphJ0Set () #"xSet lphJ0" (tset body0))
		(theorem F lphJ1Set () #"xSet lphJ1" (tset body1))
		(theorem F lphJ2Set () #"xSet lphJ2" (tset '(14 3 (0 . 0) . 2)))

		# -- The values of the run: the closure that takes `main`, the action, the environment of its body, what the frame keeps
		(def F local lphClo () class "lm_clo (ll_count mz u1) u1 mz lm_nil")
		(def F local lphAction () class "la_pure (lp_nat mz)")
		(def F local lphEnv () class "lm_one (ll_args (lm_one lphAction))")
		(def F local lphKeeps () class
			"yb_set (yb_set (yb_set mz u1 (pr ll_env lm_nil)) u2 (pr ll_cont (pr lm_kRun mz))) (Tb1 u1) (pr ll_value lphClo)")
		(def F local lphThen () class "pr u2 lphKeeps")
		(define (args v) (both zero (one v)))
		(theorem F lphCloSet () #"xSet lphClo" (tset '(3 ((0 . 1) . 1) 0 0 . 0)))
		(theorem F lphActionSet () #"xSet lphAction" action)
		(theorem F lphEnvSet () #"xSet lphEnv" (one (args 'lphActionSet)))

		# -- Names: a list of `(NAME TYPE VALUE)`, the last bound first, the last 2 by their proofs
		(define (names-set names) (foldr (λ (n rest) `(smSetSet ,rest ,(both (tset (car n)) (both (cadr n) (caddr n))))) zero names))
		(define (value-of names i) (caddr (assv i names)))
		(define (look names i)
			(let ((n (car names)) (of (assv i names)))
				(if (= (car n) i)
					`(lphNew ,(num-set i) ,(cadr n) ,(caddr n))
					`(lphOld ,(num-set i) ,(cadr of) ,(caddr of) ,(ne i (car n)) ,(look (cdr names) i)))))
		(define (entry g k) (list (list 1 cont k) (list 0 env g)))
		(define kept (list (list 3 value 'lphCloSet) (list 2 cont runner) (list 1 env nil)))
		(theorem F lphKeepsSet () #"xSet lphKeeps" (names-set kept))
		(theorem F lphThenSet () #"xSet lphThen" (both (tset 2) 'lphKeepsSet))

		# -- The blocks: LATER is how many are added behind block N
		(define (in-program later n types j)
			(let ((add `(bi2i (lnAddAt ,(both (tset n) (both types j))))))
				`(iani ,(nat n) ,(fold (λ (p i) `(ax_mp (orl ,p) ,add)) `(ax_mp (orr mEqId) ,add) (iota 0 1 later)))))
		(theorem F lphB0 () #"lpg_block lphP mz lpd_body lphJ0" (in-program 0 0 body-set 'lphJ0Set))
		(theorem F lphB1 () #"lpg_block lphP u1 lpd_body lphJ1" (in-program 1 1 body-set 'lphJ1Set))
		(theorem F lphB2 () #"lpg_block lphP u2 lphRest lphJ2" (in-program 2 2 'lphRestSet 'lphJ2Set))
		(define (enters block g k) `(ax_mp ,block (lphEntry ,g ,k)))

		# -- Lists as maps, whose entries are added from the first on
		(define (mapped m a v) `(Lsyl smSetC (iand (iand ,m ,a) ,v)))
		(define (last-of l) (car (reverse l)))
		(define (but-last l) (reverse (cdr (reverse l))))
		# `sxd_cons X M` for the map M of XS, by the lemma for a map with 1 entry more
		(define (consed x xs)
			(if (null? xs)
				(tr '(La1i lcsFirst) (mapped '(La1i sxd_from1Z) refl refl))
				(let ((n (- (length xs) 1)))
					(tr `(La1i (lcsConsAt ,x ,(num-set n) ,(last-of xs))) (mapped (consed x (but-last xs)) `(La1i ,(suc n)) refl)))))
		(define (as-map xs) (if (null? xs) refl (tr `(Lsyl lcsUnderC ,(as-map (cdr xs))) (consed (car xs) (cdr xs)))))
		(define (raised xs)
			(if (null? xs) '(La1i sxd_from1Z)
				(let ((n (- (length xs) 1)))
					(tr `(La1i (lcsRaiseAt ,(num-set n) ,(last-of xs))) (mapped (raised (but-last xs)) `(La1i ,(suc n)) refl)))))
		(define (from1 xs) (tr `(Lsyl lcsFromC ,(as-map xs)) (raised xs)))
		(define (closed p) `(ax_mp tru ,p))
		(theorem F lphArgsIs () #"lphArgs = yb_set (yb_set (yb_set mz u1 mz) u2 u1) (Tb1 u1) u2" (closed (from1 (map num-set '(0 1 2)))))
		(define types "yb_set (yb_set (yb_set mz u1 ll_env) u2 ll_cont) (Tb1 u1) ll_value")
		(theorem F lphRestIs () (str "lphRest = yb_set (" types ") mz ll_value") (closed (tr '(La1i lcsFirst) (mapped (from1 (list env cont value)) refl refl))))
		(theorem F lphKeepsTypes () (str "yb_types lphKeeps = " types)
			(closed
				(let loop ((names kept))
					(let ((sets (cdar names)))
						(if (null? (cdr names)) `(La1i (lpfTypesOne . ,sets)) (tr `(La1i (lpoTypesSet . ,sets)) (mapped (loop (cdr names)) refl refl)))))))
		# the block behind the frame, with any value
		(theorem F lphEntersRest ((V class) (hv #"xSet V")) #"ll_enters lphP u2 (ll_resume lphKeeps V) lphJ2"
			(let ((same (tr '(La1i lphRestIs) (sym (tr `(La1i (lpoTypesSet ,value hv)) (mapped '(La1i lphKeepsTypes) refl refl))))))
				`(iani (ax_mp lphB2 anl) (ax_mp (ax_mp lphB2 anr) (ax_mp ,(closed `(sylc xPairEq ,refl (sylc xPairEq ,same ,refl))) xElL)))))

		# -- What the steps ask for
		# a call with 1 argument of what takes 1
		(theorem F lphPlusC ((A B class)) #"A = B -> pAdd A u1 = pAdd B u1" (proof (by congr)))
		(theorem F lphTakesOne ((a n v set)) #"a = lm_one v /\ n = ll_count mz u1 -> ll_takes a n a"
			(let* ((z (sym (at 3 2))) (pair (tr (fst (up 3)) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 3 3)))))))
				`(!! opsUse m1 (La1i ,(tset '(0 . 0))) (!! opsUse z1 (La1i ,zero) (!! opsUse e1 (La1i ,nil)
					(Lsyl lqaTakesMore (iand
						(iand ,pair (iand
							(iand ,(tr (at 3 1) `(sylc xPairEq ,z ,z))
								,(tr (snd (up 3)) `(sylc xPairEq ,z ,(sym (tr `(Lsyl lphPlusC ,(at 3 2)) `(La1i (Tadd01 ,(nat 1))))))))
							,pair))
						(Lsyl lqaTakesNone (iand ,(at 3 3) ,(at 3 1))))))))))
		(theorem F lphTakesOneAt ((V class) (hv #"xSet V")) #"ll_takes (lm_one V) (ll_count mz u1) (lm_one V)"
			`(ax_mp tru (!! opsUse a1 (La1i ,(one 'hv)) (!! opsUse n1 (La1i ,count) (!! opsUse v1 (La1i hv)
				(mpbid (Lsyl lptTakesC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 1))))
					(Lsyl lphTakesOne (iand ,(tr (at 3 1) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 3 3)) ,refl))) ,(at 3 2)))))))))
		# an op: its proof from the names before it, the type and the value that it gives
		(define (constant v) (list (λ (names) `(ax_mp mEqId (lphConstAt ,(names-set names) ,v))) value v))
		# the variable 0 of the frame 0, which has the argument V, before REST
		(define (argument v rest)
			(let ((g (listed (list (args v)) rest)))
				(list
					(λ (names)
						`(ax_mp
							(iani ,(look names 0) (ax_mp (iani (lphHereAt ,g) (lphHereAt ,(one v))) (lphArgAt ,g ,(one v) ,rest ,zero ,v ,nil ,zero)))
							(lphVarAt ,(names-set names) ,zero ,zero ,zero ,g ,v)))
					value v)))
		# the body TREE from its first op on, then LAST of all names
		(define (walk tree names ops last)
			(if (null? ops) (last names)
				(lets ((x (cadr tree)) (f (caddr tree)) (j (cdddr tree)) (op (car ops)) (type (cadr op)) (v (caddr op)))
					`(ax_mp (iani ,((car op) names) ,(walk j (cons (list x type v) names) (cdr ops) last))
						(lphLetAt ,(names-set names) ,(num-set x) ,(tset f) ,(tset j) ,(both type v))))))
		# the call of the name F with the names XS, then RUN
		(define (call names f xs k run)
			(let ((values (map (λ (x) (value-of names x)) xs)))
				`(ax_mp
					(iani
						(iani ,(look names k) (iani ,(look names f)
							,(let loop ((xs xs) (vs values))
								(if (null? xs) 'lplNone
									`(ax_mp (iani ,(look names (car xs)) ,(loop (cdr xs) (cdr vs)))
										(lphMoreAt ,(num-set (car xs)) ,(tset (foldr cons 0 (cdr xs))) ,(car vs) ,(listed (cdr vs) nil)))))))
						,run)
					(lphApplyAt ,(names-set names) ,(num-set f) ,(tset (foldr cons 0 xs)) ,(num-set k) ,(value-of names k) ,(value-of names f) ,(listed values nil)))))

		# -- The end: the runner gets `pure`
		(theorem F lphRunEnd () #"lphWell lphP (lm_rt (lm_one lphAction) (pr lm_kRun mz))"
			`(ax_mp (ax_mp mEqId (lphStopAt ,status)) (lphPureAt ,status ,zero)))
		# the block 1, whose argument is the value of `main`
		(theorem F lphRun1 () #"lphWell lphP (ll_run (ll_entry lphEnv (pr lm_kRun mz)) lphJ1)"
			(walk body1 (entry 'lphEnvSet runner) (list (argument 'lphActionSet nil))
				(λ (names) `(ax_mp (iani (iani ,(look names 1) ,(look names 2)) lphRunEnd) (lphReturnAt ,(names-set names) ,(num-set 1) ,(num-set 2) ,runner lphActionSet)))))
		(theorem F lphRun2 () #"lphWell lphP (ll_run (ll_resume lphKeeps lphAction) lphJ2)"
			(call (cons (list 0 value 'lphActionSet) kept) 3 '(0) 2
				`(ax_mp
					(iani (iani (iani (lphTakesOneAt lphActionSet) (orl (iani mEqId mEqId))) ,(enters 'lphB1 'lphEnvSet runner)) lphRun1)
					(lphEnterAt ,count ,(num-set 1) ,zero ,nil ,(one 'lphActionSet) ,runner ,(one 'lphActionSet) ,nil lphJ1Set))))
		(theorem F lphMadeBy () #"pr lp_type (pr (lp_two ln_pure (lp_nat mz)) (pr mz (lm_one (la_pure (lp_nat mz))))) e. lp_table" (proof (by ground)))
		(theorem F lphMade () #"lphWell lphP (lm_ap (lm_prim lp_type) (lp_two ln_pure (lp_nat mz)) lphThen)"
			`(ax_mp
				(iani (iani lphMadeBy (xPairNe ,(tset 2)))
					(ax_mp (iani (lphEntersRest lphActionSet) lphRun2) (lphOnAt lphActionSet ,(num-set 2) lphKeepsSet lphJ2Set)))
				(lphPrimAt ,(num-set 22) ,(listed (list pure status) nil) ,(one 'lphActionSet) lphThenSet)))

		# -- The block 0
		(define (fresh-to n p) `(mpbi (ax_mp ,(suc n) lpfFreshC) (ax_mp ,p lpnFreshSet)))
		(theorem F lphFresh3 () "lpm_fresh (yb_set ll_first u2 (pr ll_value lphClo)) (Tb1 u1)" (foldr fresh-to 'lphFreshNone '(2 1 0)))
		(define (keeps names)
			(fold
				(λ (p x) `(ax_mp (iani (iani lphFresh3 ,(look names x)) (iani ,p ,(ne 0 (+ x 1)))) (lphKeptAt ,(num-set x) ,(apply both (cdr (assv x names))))))
				'lpfKeptNone '(0 1 2)))
		(define save
			(list
				(λ (names)
					`(ax_mp (iani (mpbir (ax_mp lphArgsIs lqwKeptC) ,(keeps names)) (lphEntersRest ,zero))
						(lphFrameAt ,(names-set names) ,(num-set 2) lphArgsSet lphKeepsSet lphJ2Set)))
				cont 'lphThenSet))
		(define behind
			(list
				(λ (names)
					`(ax_mp (iani ,(look names 0) ,(enters 'lphB1 zero zero))
						(lphClosureAt ,(names-set names) ,zero ,count ,(num-set 1) ,nil lphJ1Set)))
				value 'lphCloSet))
		(theorem F lphRun0 () #"lphWell lphP (ll_run ll_first lphJ0)"
			(walk body0 (entry nil runner) (list behind save (constant make) (constant pure) (constant status)) (λ (names) (call names 4 '(5 6) 3 'lphMade))))

		# -- The whole run, for the output of the pushing
		(theorem F lphEndsBy ((j set)) #"j = lphJ0 -> lphDone lphP"
			`(Lsyl lphEnds (iand
				(mpbird (Lsyl lptEntersC (iand ,refl (iand ,refl (iand ,refl Lid)))) (La1i ,(enters 'lphB0 nil runner)))
				(mpbird (Lsyl lphWellC (sylc xPairEq ,refl (sylc xPairEq ,refl Lid))) (La1i lphRun0)))))
		(theorem F lphDoneP () #"lphDone lphP" '(ax_mp tru (!! opsUse j (La1i lphJ0Set) (Lsyl lphEndsBy anr))))
		(theorem F lphStepC ((P R class)) #"P = R -> ll_step lp_table lp_operations P = ll_step lp_table lp_operations R" (proof (by congr)))
		(theorem F lphTracesC ((A B P R class)) #"A = B /\ P = R -> traces A P = traces B R" (proof (by congr)))
		(theorem F lphStartC ((P R class)) #"P = R -> ll_start P = ll_start R" (proof (by congr)))
		(theorem F lphRunsC ((P R class)) #"P = R -> ll_traces lp_table lp_operations P = ll_traces lp_table lp_operations R"
			'(Lsyl lphTracesC (iand lphStartC lphStepC)))
		(def F local lphEndsIn ((T class) (dummy h k set)) wff #"E. h E. k (h = pr lm_ok k /\ h ec. T)")
		(theorem F lphEndsInC ((T U class)) #"T = U -> (lphEndsIn T <-> lphEndsIn U)" (proof (by congr)))
		(theorem F lphDoneIn () #"lphDone lphP -> lphEndsIn (ll_traces lp_table lp_operations lphP)" 'Lid)
		(theorem F lphDoneBack ((P class) (bound h k set)) #"lphEndsIn P -> E. h E. k (h = pr lm_ok k /\ h ec. P)" 'Lid)
		(theorem F pub lph_exampleEnds ((Q class) (bound h k set))
			#"lps_text lph_main = sx_Some Q -> E. h E. k (h = pr lm_ok k /\ h ec. ll_traces lp_table lp_operations (lpd_prog Q))"
			'(Lsyl (!! lphDoneBack h k) (mpbird (Lsyl lphEndsInC (Lsyl lphRunsC lphProgIs)) (La1i (ax_mp lphDoneP lphDoneIn)))))))
