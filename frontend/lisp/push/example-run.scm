# A run of the program that the pushing gives for a small text, from its end back to the start
(define-library (frontend lisp push example-run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp push correct-example) F) frontend/lisp/push/correct-example:)
		(prefix (only (frontend lisp push walk) F) frontend/lisp/push/walk:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/example-run"))
		(import-unit F frontend/lisp/push/correct-example:F)
		(import-unit F frontend/lisp/push/walk:F)

		# -- That the tuples are sets, `(the p LEMMA)` in a tree for a part with a lemma of its own
		(define (both a b) `(xSetP ,a ,b))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define zero (tset 0))
		(define nil (tset '(0 . 0)))
		(define sys (tset '(11 . 0)))
		(define exit (tset '(6 . 19)))
		(define status (tset '(8 . 0)))
		(define value (tset '(3 . 0)))
		(define env (tset '(4 . 0)))
		(define cont (tset '(5 . 0)))
		# the list of the values XS before the list REST
		(define (listed xs rest) (foldr (λ (x r) (both (tset 2) (both x r))) rest xs))
		(define (one v) (listed (list v) nil))
		(define body-set (cons-set env (cons-set cont zero)))
		(theorem F lphArgsSet () #"xSet lphArgs" `(ax_mp ,(foldr cons-set zero (map num-set '(0 1 2 3))) sxd_from1Set))
		(theorem F lphLamsSet () #"xSet lphLams" (cons-set (tset '(1 . 2)) zero))
		(theorem F lphRestSet () #"xSet lphRest" (foldr cons-set zero (list value env cont value value)))
		(define body0 '(5 2 (15 2 1 1 . 0) 5 3 (15 3 (the p lphLamsSet) . 0) 5 4 (15 1 3 0 . 0) 14 2 (4 . 0) . 1))
		(define body1 '(5 2 (15 0 6 . 19) 5 3 (15 1 0 1 . 0) 5 4 (15 4 . (4 . (the p lphArgsSet))) 5 5 (15 1 0 0 . 0) 5 6 (15 1 0 1 . 0) 14 5 (6 . 0) . 4))
		(define body2 '(5 2 (15 0 8 . 0) 13 1 . 2))
		(theorem F lphJ0Set () #"xSet lphJ0" (tset body0))
		(theorem F lphJ1Set () #"xSet lphJ1" (tset body1))
		(theorem F lphJ2Set () #"xSet lphJ2" (tset body2))
		(theorem F lphJ4Set () #"xSet lphJ4" (tset '(14 3 (4 0 . 0) . 2)))

		# -- The values of the run: the closures of the whole program and of `main`, the environments of their bodies, what the frame keeps
		(def F local lphInner () class "lm_pair (ll_group lphLams) lphMain")
		(def F local lphOuter () class "lm_clo u1 u1 mz lphMain")
		(def F local lphMade () class "lm_clo u1 u2 lphLams lphMain")
		(def F local lphEnv1 () class "lm_pair (ll_args (lm_one lphMade)) lphMain")
		(def F local lphEnv2 () class "lm_pair (ll_args (lm_one lp_sys)) lphInner")
		(def F local lphKeeps () class
			"yb_set (yb_set (yb_set (yb_set mz u1 (pr ll_env lphEnv1)) u2 (pr ll_cont mz)) (Tb1 u1) (pr ll_value (lm_prim lp_exit))) u4 (pr ll_value lp_sys)")
		(def F local lphThen () class "pr u4 lphKeeps")
		(define (args v) (both zero (one v)))
		(theorem F lphMainSet () #"xSet lphMain" (one (args sys)))
		(theorem F lphInnerSet () #"xSet lphInner" (listed (list (tset '(1 . (the p lphLamsSet)))) 'lphMainSet))
		(theorem F lphOuterSet () #"xSet lphOuter" (tset '(3 (1 . 1) 0 . (the p lphMainSet))))
		(theorem F lphMadeSet () #"xSet lphMade" (tset '(3 (1 . 2) (the p lphLamsSet) . (the p lphMainSet))))
		(theorem F lphEnv1Set () #"xSet lphEnv1" (listed (list (args 'lphMadeSet)) 'lphMainSet))
		(theorem F lphEnv2Set () #"xSet lphEnv2" (listed (list (args sys)) 'lphInnerSet))

		# -- Names: a list of `(NAME TYPE VALUE)`, the last bound first, the last 2 by their proofs
		(define (names-set names) (foldr (λ (n rest) `(smSetSet ,rest ,(both (tset (car n)) (both (cadr n) (caddr n))))) zero names))
		(define (value-of names i) (caddr (assv i names)))
		(define (look names i)
			(let ((n (car names)) (of (assv i names)))
				(if (= (car n) i)
					`(lphNew ,(num-set i) ,(cadr n) ,(caddr n))
					`(lphOld ,(num-set i) ,(cadr of) ,(caddr of) ,(ne i (car n)) ,(look (cdr names) i)))))
		(define (entry g k) (list (list 1 cont k) (list 0 env g)))
		(define kept (list (list 4 value sys) (list 3 value exit) (list 2 cont zero) (list 1 env 'lphEnv1Set)))
		(theorem F lphKeepsSet () #"xSet lphKeeps" (names-set kept))
		(theorem F lphThenSet () #"xSet lphThen" (both (tset 4) 'lphKeepsSet))

		# -- The blocks: LATER is how many are added behind block N
		(define (in-program later n types j)
			(let ((add `(bi2i (lnAddAt ,(both (tset n) (both types j))))))
				(fold (λ (p i) `(ax_mp (orl ,p) ,add)) `(ax_mp (orr mEqId) ,add) (iota 0 1 later))))
		(theorem F lphB0 () #"pr mz (pr lpd_body lphJ0) e. lphP" (in-program 0 0 body-set 'lphJ0Set))
		(theorem F lphB1 () #"pr u1 (pr lpd_body lphJ1) e. lphP" (in-program 1 1 body-set 'lphJ1Set))
		(theorem F lphB4 () #"pr u4 (pr lphRest lphJ4) e. lphP" (in-program 2 4 'lphRestSet 'lphJ4Set))
		(theorem F lphB2 () #"pr u2 (pr lpd_body lphJ2) e. lphP" (in-program 3 2 body-set 'lphJ2Set))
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
		(theorem F lphArgsIs () #"lphArgs = yb_set (yb_set (yb_set (yb_set mz u1 mz) u2 u1) (Tb1 u1) u2) u4 (Tb1 u1)" (closed (from1 (map num-set '(0 1 2 3)))))
		(theorem F lphLamsIs () #"lphLams = yb_set mz mz (pr u1 u2)" (closed (as-map (list (tset '(1 . 2))))))
		(define types "yb_set (yb_set (yb_set (yb_set mz u1 ll_env) u2 ll_cont) (Tb1 u1) ll_value) u4 ll_value")
		(theorem F lphRestIs () (str "lphRest = yb_set (" types ") mz ll_value") (closed (tr '(La1i lcsFirst) (mapped (from1 (list env cont value value)) refl refl))))
		(theorem F lphKeepsTypes () (str "yb_types lphKeeps = " types)
			(closed
				(let loop ((names kept))
					(let ((sets (cdar names)))
						(if (null? (cdr names)) `(La1i (lpfTypesOne . ,sets)) (tr `(La1i (lpoTypesSet . ,sets)) (mapped (loop (cdr names)) refl refl)))))))
		# the block behind the frame, with any value
		(theorem F lphEntersRest ((V class) (hv #"xSet V")) #"ll_enters lphP u4 (ll_resume lphKeeps V) lphJ4"
			(let ((same (tr '(La1i lphRestIs) (sym (tr `(La1i (lpoTypesSet ,value hv)) (mapped '(La1i lphKeepsTypes) refl refl))))))
				`(ax_mp lphB4 (ax_mp ,(closed `(sylc xPairEq ,refl (sylc xPairEq ,same ,refl))) xElL))))

		# -- The group of `main`
		(theorem F lphLamsHas () #"pr mz (pr u1 u2) e. lphLams" `(ax_mp (lpnHere ,zero ,(tset '(1 . 2))) (ax_mp (ax_mp lphLamsIs Teqcom) xElR)))
		(theorem F lphLamsNot () #"~ lphLams = mz" '(ax_mp tru (Lsyl inot (exp (Lsyl xNone (iand anr (La1i lphLamsHas)))))))
		(theorem F lphLamsOf ((i n b set)) #"pr i (pr n b) e. lphLams -> b = u2"
			(cases* `(Lsyl (lpnSetOf xSetS (xSetP xSetS xSetS)) (sylc xElR (La1i lphLamsIs) Lid))
				(snd `(xInjD xSetS xSetS ,(tset 1) ,(tset 2) ,(snd 'anr)))
				`(Lsyl xNone (iand ,refl ,(snd 'anr)))))
		(theorem F lphLamsEnter () #"lpoAllEnter lphP lphLams"
			`(!! ax_gen i (!! ax_gen n (!! ax_gen b (!! xPut k lphJ2Set
				(mpbird (Lsyl lptEntersC (iand ,refl (iand (Lsyl lphLamsOf anl) (iand ,refl anr)))) (La1i ,(enters 'lphB2 zero zero))))))))

		# -- What the steps ask for. `ll_drop` of N from the values XS before REST
		(define (drop n xs rest)
			(if (= n 0) `(lphHereAt ,(listed xs rest))
				(let ((m (- n 1)))
					`(mpbi (ax_mp (iani mEqId (iani ,(suc m) mEqId)) lptDropC)
						(ax_mp (iani ,(nat m) ,(drop m (cdr xs) rest)) (lphBehindAt ,(car xs) ,(listed (cdr xs) rest) ,(num-set m) ,(listed (list-tail xs n) rest)))))))
		# an op: its proof from the names before it, the type and the value that it gives
		(define (constant v) (list (λ (names) `(ax_mp mEqId (lphConstAt ,(names-set names) ,v))) value v))
		(define (variable g i j v at)
			(list (λ (names) `(ax_mp (iani ,(look names g) ,at) (lphVarAt ,(names-set names) ,(num-set g) ,(num-set i) ,(num-set j) ,(value-of names g) ,v))) value v))
		# the variable `I 0` of the frames FRAMES before REST, each of 1 argument
		(define (argument i frames rest)
			(let ((v (list-ref frames i)) (sets (map args frames)))
				(variable 0 i 0 v
					`(ax_mp (iani ,(drop i sets rest) ,(drop 0 (list v) nil))
						(lphArgAt ,(listed sets rest) ,(one v) ,(listed (list-tail sets (+ i 1)) rest) ,(num-set i) ,v ,nil ,zero)))))
		# the body TREE from its first op on, then LAST of all names
		(define (walk tree names ops last)
			(if (null? ops) (last names)
				(lets ((x (cadr tree)) (f (caddr tree)) (j (cdddr tree)) (op (car ops)) (type (cadr op)) (v (caddr op)))
					`(ax_mp (iani ,((car op) names) ,(walk j (cons (list x type v) names) (cdr ops) last))
						(lphLetAt ,(names-set names) ,(num-set x) ,(tset f) ,(tset j) ,(both type v))))))
		# the call of the name F with the name X alone, then RUN
		(define (call names f x k k-set run)
			(let ((v (value-of names x)))
				`(ax_mp
					(iani (iani ,(look names k) (iani ,(look names f) (ax_mp (iani ,(look names x) lplNone) (lphMoreAt ,(num-set x) ,zero ,v ,nil)))) ,run)
					(lphApplyAt ,(names-set names) ,(num-set f) ,(tset (cons x 0)) ,(num-set k) ,k-set ,(value-of names f) ,(one v)))))
		# a closure of 1 parameter with the body J, called with V
		(define (enter b r g v k h j within block run)
			`(ax_mp (iani (iani (iani ,(drop 1 (list v) nil) ,within) ,(enters block (listed (list (args v)) h) k)) ,run)
				(lphEnterAt ,(num-set 1) ,(num-set b) ,r ,g ,(one v) ,k ,h ,j)))

		# -- `(exit sys 0)`, behind the frame
		(theorem F lphRun4 () #"lphWell lphP (ll_run (ll_resume lphKeeps (lp_nat mz)) lphJ4)"
			(let* ((names (cons (list 0 value status) kept))
					(more (λ (x rest v vs p) `(ax_mp (iani ,(look names x) ,p) (lphMoreAt ,(num-set x) ,(tset rest) ,v ,(listed vs nil))))))
				`(ax_mp
					(iani (iani ,(look names 2) (iani ,(look names 3) ,(more 4 '(0 . 0) sys (list status) (more 0 0 status '() 'lplNone)))) (lphExitAt ,zero))
					(lphApplyAt ,(names-set names) ,(num-set 3) ,(tset '(4 0 . 0)) ,(num-set 2) ,zero ,exit ,(listed (list sys status) nil)))))
		# the body of `main`
		(theorem F lphRun2 () #"lphWell lphP (ll_run (ll_entry lphEnv2 lphThen) lphJ2)"
			(walk body2 (entry 'lphEnv2Set 'lphThenSet) (list (constant status))
				(λ (names)
					`(ax_mp
						(iani (iani ,(look names 1) ,(look names 2)) (ax_mp (iani (lphEntersRest ,status) lphRun4) (lphOnAt ,status ,(num-set 4) lphKeepsSet lphJ4Set)))
						(lphReturnAt ,(names-set names) ,(num-set 1) ,(num-set 2) lphThenSet ,status)))))
		# the body of the program, whose argument is the value of `main`
		(define (fresh-to n p) `(mpbi (ax_mp ,(suc n) lpfFreshC) (ax_mp ,p lpnFreshSet)))
		(theorem F lphFresh4 ()
			"lpm_fresh (yb_set (yb_set (ll_entry lphEnv1 mz) u2 (pr ll_value (lm_prim lp_exit))) (Tb1 u1) (pr ll_value lp_sys)) u4"
			(foldr fresh-to 'lphFreshNone '(3 2 1 0)))
		(define (keeps names)
			(fold
				(λ (p x) `(ax_mp (iani (iani lphFresh4 ,(look names x)) (iani ,p ,(ne 0 (+ x 1)))) (lphKeptAt ,(num-set x) ,(apply both (cdr (assv x names))))))
				'lpfKeptNone '(0 1 2 3)))
		(define save
			(list
				(λ (names)
					`(ax_mp (iani (mpbir (ax_mp lphArgsIs lqwKeptC) ,(keeps names)) (lphEntersRest ,zero))
						(lphFrameAt ,(names-set names) ,(num-set 4) lphArgsSet lphKeepsSet lphJ4Set)))
				cont 'lphThenSet))
		(theorem F lphRun1 () #"lphWell lphP (ll_run (ll_entry lphEnv1 mz) lphJ1)"
			(lets ((frames (list 'lphMadeSet sys)) (of-sys (argument 1 frames nil)))
				(walk body1 (entry 'lphEnv1Set zero) (list (constant exit) of-sys save (argument 0 frames nil) of-sys)
					(λ (names)
						(call names 5 6 4 'lphThenSet
							(enter 2 'lphLamsSet 'lphMainSet sys 'lphThenSet 'lphInnerSet 'lphJ2Set '(orr (iani lphLamsNot mEqId)) 'lphB2 'lphRun2))))))
		(define outer
			(list
				(λ (names)
					`(ax_mp (iani ,(look names 0) ,(enters 'lphB1 zero zero))
						(lphClosureAt ,(names-set names) ,zero ,(num-set 1) ,(num-set 1) lphMainSet lphJ1Set)))
				value 'lphOuterSet))
		(define group (list (λ (names) `(ax_mp (iani ,(look names 0) lphLamsEnter) (lphRecAt ,(names-set names) ,zero lphMainSet lphLamsSet))) env 'lphInnerSet))
		(define of-main
			(variable 3 0 0 'lphMadeSet
				`(ax_mp (iani (iani (lphHereAt lphInnerSet) lphLamsHas) mEqId)
					(lphGroupAt lphInnerSet lphLamsSet lphMainSet ,zero ,zero ,(num-set 1) ,(num-set 2) lphMadeSet))))
		(theorem F lphRun0 () #"lphWell lphP (ll_run (ll_entry lphMain mz) lphJ0)"
			(walk body0 (entry 'lphMainSet zero) (list outer group of-main)
				(λ (names) (call names 2 4 1 zero (enter 1 zero 'lphMainSet 'lphMadeSet zero 'lphMainSet 'lphJ1Set '(orl (iani mEqId mEqId)) 'lphB1 'lphRun1)))))

		# -- The whole run, for the output of the pushing
		(theorem F lphEndsBy ((j set)) #"j = lphJ0 -> lphDone lphP"
			`(Lsyl lphEnds (iand
				(mpbird (Lsyl lptEntersC (iand ,refl (iand ,refl (iand ,refl Lid)))) (La1i ,(enters 'lphB0 'lphMainSet zero)))
				(mpbird (Lsyl lphWellC (sylc xPairEq ,refl (sylc xPairEq ,refl Lid))) (La1i lphRun0)))))
		(theorem F lphDoneP () #"lphDone lphP" '(ax_mp tru (!! opsUse j (La1i lphJ0Set) (Lsyl lphEndsBy anr))))
		(theorem F lphStepC ((A B P R class)) #"A = B /\ P = R -> ll_step A P = ll_step B R" (proof (by congr)))
		(theorem F lphTracesC ((A B P R class)) #"A = B /\ P = R -> traces A P = traces B R" (proof (by congr)))
		(theorem F lphStartC ((P R class)) #"P = R -> ll_start lm_world P = ll_start lm_world R" (proof (by congr)))
		(theorem F lphRunsC ((P R class)) #"P = R -> ll_traces lp_table lm_world P = ll_traces lp_table lm_world R"
			`(Lsyl lphTracesC (iand lphStartC (Lsyl lphStepC (iand ,refl Lid)))))
		(def F local lphEndsIn ((T class) (dummy h k set)) wff #"E. h E. k (h = pr lm_ok k /\ h ec. T)")
		(theorem F lphEndsInC ((T U class)) #"T = U -> (lphEndsIn T <-> lphEndsIn U)" (proof (by congr)))
		(theorem F lphDoneIn () #"lphDone lphP -> lphEndsIn (ll_traces lp_table lm_world lphP)" 'Lid)
		(theorem F lphDoneBack ((P class) (bound h k set)) #"lphEndsIn P -> E. h E. k (h = pr lm_ok k /\ h ec. P)" 'Lid)
		(theorem F pub lph_exampleEnds ((Q class) (bound h k set))
			#"lps_text lph_main = sx_Some Q -> E. h E. k (h = pr lm_ok k /\ h ec. ll_traces lp_table lm_world (lpd_prog Q))"
			'(Lsyl (!! lphDoneBack h k) (mpbird (Lsyl lphEndsInC (Lsyl lphRunsC lphProgIs)) (La1i (ax_mp lphDoneP lphDoneIn)))))))
