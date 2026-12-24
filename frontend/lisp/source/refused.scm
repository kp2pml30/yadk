# Texts that are refused: the reader stops at a state that is no end, or the datums are no program
(define-library (frontend lisp source refused)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(except (frontend sx text terms) pair pair*)
		(only (frontend sx source tac) tcong)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source reader) chars read-step text->chars)
		(only (frontend lisp source text-example) expand-all expr fact give? group lambdas reading sequence-text show start term-set texts)
		(prefix (only (frontend lisp source text-example) F) frontend/lisp/source/text-example:)
		(prefix (only (frontend lisp source one-program) F) frontend/lisp/source/one-program:))
	(export F defs)
	(begin
		(define F (unit "frontend/lisp/source/refused"))
		(import-unit F frontend/lisp/source/text-example:F)
		(import-unit F frontend/lisp/source/one-program:F)
		(define (name s) (cons 10 (text->chars s)))
		(define (pair* . xs) (let ((r (reverse xs))) (fold (λ (t x) `(sylc xPairEq ,x ,t)) (car r) (cdr r))))

		# -- The texts, `(NAME OCTETS)`
		(define unread
			(cons (list 'lrn_note '(35 32 128)) (map (λ (t) (list (car t) (string->bytes (cadr t)))) '((lrn_word "#foo") (lrn_ratio "1/2") (lrn_byte "#u8(256)")))))
		(define no-programs
			(map (λ (t) (list (car t) (string->bytes (cadr t))))
				'((lrn_bare "(define main 5)")
					(lrn_car "(define car (#quote 0))(define main car)")
					(lrn_twice "(define main (#quote 0))(define main (#quote 1))")
					(lrn_main "(define a (#quote 0))")
					(lrn_forward "(define h (#lambda () a))(define f (#lambda () (#quote 1)))(define a (f))(define main a)"))))
		(define defs (map (λ (t) (list (car t) '() (sequence-text (cadr t)))) (append unread no-programs)))
		(define F (put F 'decls (append (reverse (map (λ (d) (list 'def (car d) 'pub (def-text (car d) '() 'class (caddr d)) #false)) defs)) (get F 'decls '()))))
		(define (stuck? os m k) (not (read-step (ilist os m k))))
		# what is generated for the reading of TS: for each text `(R IS ENDS STATE)`, STATE the last one
		(define (read-all g ts stop?)
			(if (null? ts) (values g '())
				(lets
					((os (cadr (car ts))) (g rs is (texts g os)) (g ends s (reading g (append os '(10)) rs stop?)) (state (expand-all g s))
						(g l (read-all g (cdr ts) stop?)))
					(values g (cons (list (car rs) is ends state) l)))))
		(define nil '(0 . 0))
		# the lambdas of `lrn_forward`, by a derivation where `a` is bound
		(define scope (list 'add 0 (name "a")))
		(define forward-map (list 'set (list 'set 0 (name "f") (ilist nil 1 '(8 . 1))) (name "h") (ilist nil 0 (name "a"))))
		(define generated
			(lets
				((g a (read-all (start "lrn") unread stuck?)) (g b (read-all g no-programs give?))
					(g l rest is-group (group g (cdr (cadr (cadddr (list-ref b 4)))))) (g is-map (lambdas expr g scope l forward-map)))
				(tuple g a b (list l rest is-group is-map))))
		(define F (put F 'decls (append (get (ref generated 1) 'decls '()) (get F 'decls '()))))

		# -- A state without a next one that is no end
		(theorem F lrnRunsC ((K L D class)) #"K = L -> (loRuns K D <-> loRuns L D)" (proof (by congr)))
		(theorem F lrnRead ((bound l1 m1 o1 set) (I R class) (d set) (hr #"xSet R") (o #"lteIs R I")) #"lr_reads I d -> loRuns R d"
			(open '(Lsyl anr loReadsAt)
				(list '(l1)
					`(!! opsUse o1 (Lsyl loTextSet (Lsyl anl (Lsyl loReadsAt anl)))
						(!! opsUse m1 (La1i hr)
							(mpbid
								(Lsyl lrnRunsC
									,(tr
										`(Lsyl (!! loOctOnce l1 m1 o1)
											(iand (mpbird (Lsyl loOctetsC ,(down 'anr)) ,(downs 2 (fst 'anr)))
												(mpbird (Lsyl lteOctetsC (iand anr ,(down 'anr))) (La1i (ax_mp o anr)))))
										'anr))
								,(downs 2 (snd 'anr))))))))
		(theorem F lrnStuck ((bound y x l1 m1 o1 s1 t1 n1 s2 n2 set) (I R T class) (d set) (hr #"xSet R") (ht #"xSet T") (o #"lteIs R I")
				(h #"y = T -> sm_ends lr_step (lr_at3 R lr_none (pr (lr_open u1 lm_nil) mz)) y")
				(n #"y = T /\ (y = lr_at3 lm_nil (lr_give d) mz \/ loStep y x) -> mz = u1"))
			#"~ lr_reads I d"
			(let ((run (at 4 1)))
				`(ax_mp ,(ne 0 1) (ax_mp
						,(open '(!! lrnRead l1 m1 o1 hr o)
							(list '(s1 t1 n1)
								`(!! opsUse y (La1i ht)
									,(open '(Lsyl h anr)
										(list '(s2)
											(open (snd 'anr)
												(list '(n2)
													(note
														`(Lsyl (bi1i loReachAt)
															(sylc foldInduction
																(Lsyl loReachStable
																	(iand ,(snd (fst run))
																		(mpbid (Lsyl loChainAt ,(to (fst (fst run)) (fst (at 4 3)))) (Lsyl (!! iex n1) ,(snd run)))))
																anr))
														(open '(Lsyl (!! io_chainHead x) anr)
															(list '() `(Lsyl n (iand ,(at 6 2) (orld ,(tr (sym 'anr) (snd (fst (at 6 1))))))))
															(list '(x) `(Lsyl n (iand ,(at 6 2) (orrd (Lsyl (bi1i loStepAt) ,(fst 'anr)))))))))))))))
						con3))))
		(define (chars-text . cs) (show (chars cs)))
		(define slash (chars-text 47 50 10))
		(define bad (chars-text 128 10))
		(theorem F lrnSlashOf ((c r set) (L class)) (str "L = " slash #" /\ luRune c L r -> c = " (show 47)) (proof (by decide)))
		(theorem F lrnBadOf ((c r set) (L class)) (str "L = " bad #" /\ luRune c L r -> mz = u1") (proof (by decide)))
		(define (rune of) `(Lsyl ,of (iand anl (Lsyl luRuneOf anr))))
		(theorem F lrnSlash ((c l r set)) (str "l = " slash #" /\ lp_rune c l r -> pNat c /\ c = " (show 47)) `(iand (Lsyl luRuneNat anr) ,(rune 'lrnSlashOf)))
		(theorem F lrnBad ((c l r set)) (str "l = " bad #" /\ lp_rune c l r -> mz = u1") (rune 'lrnBadOf))
		# STEP is for the last step of a derivation by the rule R, which is AT, and for what is proved from the steps before it
		(define (step-text r step y rest) (str "((A. z (z es. i -> z ec. sxuOf " r ") /\\ " step " i y) /\\ y = " y ") /\\ " rest " -> mz = u1"))
		(define (last mono at step) `(imp (!! sxuInv x1 j1 z1 ,mono (exp (Lsyl (!! ,step z1) (anim1 (anim1 (anim2 (bi1i ,at)))))))))
		(theorem F lrnBelow ((b set)) (str #"paLT b word_mod8 /\ b = " (show 256) " -> mz = u1")
			`(sylc absurd (La1i (ordIrrefl ,(nat 256))) (mpbid (Lsyl word_ltCongL anr) anl)))
		(define big (str "l = lp_c " (show 256) " lm_nil"))
		(theorem F lrnBigNamed ((i y l s set)) (str #"loNamed i y /\ (y = pr l s /\ " big ") -> mz = u1") (proof (by decide lrnBelow sxrSeq)))
		(theorem F lrnBigStep ((i y l s set) (bound z l2 s2 set)) (step-text "lp_octetsRule" "loOct" "pr l s" big)
			`(Lsyl lrnBigNamed
				(iand (Lsyl (!! loName l2 s2 (Lsyl (Lsyl loOctSeq sxuOfAt) (sylc (!! sxuSub z) anl anr))) (Lsyl anl anl)) (iand (Lsyl anr anl) anr))))
		(theorem F lrnBig ((l s set)) (str #"lp_octets l s /\ " big " -> mz = u1")
			'(imp (!! sxuInv x1 j1 z1 loOctMono (exp (Lsyl (!! lrnBigStep z1 l2 s2) (anim1 (anim1 (anim2 (bi1i loOctAt)))))))))
		(define (stuck-text i) (str "y = " (show (cadddr (list-ref (ref generated 2) i))) #" /\ (y = lr_at3 lm_nil (lr_give d) mz \/ loStep y x) -> mz = u1"))
		(theorem F lrnNoteStop ((y x d set)) (stuck-text 0) (proof (by decide lrnBad)))
		(theorem F lrnWordStop ((y x d set)) (stuck-text 1) (proof (by decide)))
		(theorem F lrnRatioStop ((y x d set)) (stuck-text 2) (proof (by decide lrnSlash)))
		(theorem F lrnByteStop ((y x d set)) (stuck-text 3) (proof (by decide lrnBig)))
		(define (unread-text i) (str "~ lr_reads " (car (list-ref unread i)) " d"))
		(define (unread-proof i stop)
			(lets ((t (list-ref (ref generated 2) i)))
				`(!! lrnStuck y x l1 m1 o1 s1 t1 n1 s2 n2 ,(term-set (car t)) ,(term-set (cadddr t)) ,(cadr t) ,(caddr t) ,stop)))
		(theorem F pub lrn_noNote ((d set)) (unread-text 0) (unread-proof 0 'lrnNoteStop))
		(theorem F pub lrn_noWord ((d set)) (unread-text 1) (unread-proof 1 'lrnWordStop))
		(theorem F pub lrn_noRatio ((d set)) (unread-text 2) (unread-proof 2 'lrnRatioStop))
		(theorem F pub lrn_noByte ((d set)) (unread-text 3) (unread-proof 3 'lrnByteStop))

		# -- What the first form of a program says
		(theorem F lrnElC ((X S T class)) #"S = T -> (X e. S <-> X e. T)" '(ibid xElR (Lsyl xElR (opsSym Lid))))
		(theorem F lrnLambdaC ((A B class)) #"A = B -> (lt_isLambda A <-> lt_isLambda B)" (proof (by congr)))
		# G -> P from NO: G /\ ~ P -> mz = u1
		(define (otherwise no) `(Lmpd (La1i ,(ne 0 1)) (Lsyl con1 (exp ,no))))
		(define last-of '(iand (Lsyl anl anl) (iand (Lsyl anr anl) anr)))
		(define (forms-text rest) (step-text "lt_formsRule" "loForms" "pr s (pr d p)" rest))
		(theorem F lrnNilStep ((i y s d p set) (bound z set)) (forms-text #"(d = lm_nil /\ ~ lt_main e. s)") (proof (by decide loGroupNil)))
		(theorem F lrnNil ((s d p set)) #"sx_ind lt_formsRule (pr s (pr d p)) /\ (d = lm_nil /\ ~ lt_main e. s) -> mz = u1"
			(last 'loFormsMono 'loFormsAt 'lrnNilStep))
		# X is defined as A behind the names S, and the forms E are behind it: A is a value, or it starts a group
		(def F local lrnValue ((S X A E class) (dummy e f set)) wff
			#"(~ X e. lt_taken S /\ E. e lt_expr S A e) /\ E. f sx_ind lt_formsRule (pr (lt_add S X) (pr E f))")
		(def F local lrnGroup ((S X A E class) (dummy q g r set)) wff
			#"E. q E. g E. r (lt_group (lm_pair (lt_l3 lt_define X A) E) q g /\ lt_lambdas (lt_both S (lt_names r)) q r)")
		(define same4 #"S = T /\ (X = Y /\ (A = B /\ E = G)) -> ")
		(theorem F lrnValueC ((S X A E T Y B G class)) (str same4 "(lrnValue S X A E <-> lrnValue T Y B G)") (proof (by congr)))
		(theorem F lrnGroupC ((S X A E T Y B G class)) (str same4 "(lrnGroup S X A E <-> lrnGroup T Y B G)") (proof (by congr)))
		(theorem F lrnValueI ((s x a d e f set))
			(flat #"((~ x ec. lt_taken s /\ lt_expr s a e) /\ sx_ind lt_formsRule (pr (lt_add s x) (pr d f))) /\ ~ lrnValue s x a d -> mz = u1")
			`(sylc absurd anr
				(!! opsUse e1 (La1i xSetS) (!! opsUse f1 (La1i xSetS)
						(iand
							(iand (mpbid (La1i (ax_mp (ibii sx_elOf sx_elAt) noteq)) ,(downs 2 (fst (fst 'anl))))
								(Lsyl (!! iex e1) (mpbird (Lsyl sx_indCong ,(pair* refl refl refl (at 2 1))) ,(downs 2 (snd (fst 'anl))))))
							(Lsyl (!! iex f1) (mpbird (Lsyl sx_indCong ,(pair* refl refl 'anr)) ,(downs 2 (snd 'anl)))))))))
		(theorem F lrnGroupI ((s d q g r x a e t set))
			(flat #"(lt_group d q g /\ lt_lambdas (lt_both s (lt_names r)) q r) /\
				((d = lm_pair t e /\ t = lt_l3 lt_define x a) /\ ~ lrnGroup s x a e) -> mz = u1")
			(let ((eqs (downs 3 (fst 'anr))))
				`(sylc absurd ,(snd 'anr)
					(!! opsUse q1 (La1i xSetS) (!! opsUse g1 (La1i xSetS) (!! opsUse r1 (La1i xSetS)
								,(ex '(q1 g1 r1)
									`(iand
										(mpbird (Lsyl sx_indCong ,(pair* (sym (tr (fst eqs) (pair* refl (snd eqs) refl))) (at 3 1) (at 3 2))) ,(downs 3 (fst 'anl)))
										(mpbird (Lsyl sx_indCong ,(pair* refl `(Lsyl lnBothC (iand ,refl (Lsyl lnNamesC anr))) (at 3 1) 'anr))
											,(downs 3 (snd 'anl)))))))))))
		# what a value at the start says, by parts
		(theorem F lrnValueFree ((S X A E class)) #"lrnValue S X A E -> ~ X e. lt_taken S" (with-dummies (n1 n2) '(Lsyl anl anl)))
		(theorem F lrnValueExpr ((S X A E class) (bound e set)) #"lrnValue S X A E -> E. e lt_expr S A e" (with-dummies (n1) '(Lsyl anr anl)))
		(theorem F lrnValueNext ((S X A E class) (bound f set)) #"lrnValue S X A E -> E. f sx_ind lt_formsRule (pr (lt_add S X) (pr E f))"
			(with-dummies (n1) 'anr))
		(define (defined kind) (str #"(d = lm_pair t e /\ (t = lt_l3 lt_define x a /\ " kind "))"))
		(theorem F lrnValueStep ((i y s d p t x a e set) (bound z set)) (forms-text (str "(" (defined "~ lt_isLambda a") #" /\ ~ lrnValue s x a e)"))
			(proof (by decide lrnValueI loGroupValue lrnValue lt_isLambda lt_free (same lrnValueC lrnLambdaC))))
		(theorem F lrnGroupStep ((i y s d p t x a e set) (bound z set)) (forms-text (str "(" (defined "lt_isLambda a") #" /\ ~ lrnGroup s x a e)"))
			(proof (by decide lrnGroupI lrnGroup lt_isLambda lt_expr lt_free (same lrnGroupC lrnLambdaC))))
		(define (first-text kind out) (str #"sx_ind lt_formsRule (pr s (pr d p)) /\ " (defined kind) " -> " out " s x a e"))
		(theorem F lrnValueS ((s d p t x a e set)) (first-text "~ lt_isLambda a" "lrnValue")
			(otherwise `(Lsyl ,(last 'loFormsMono 'loFormsAt 'lrnValueStep) ,last-of)))
		(theorem F lrnGroupS ((s d p t x a e set)) (first-text "lt_isLambda a" "lrnGroup")
			(otherwise `(Lsyl ,(last 'loFormsMono 'loFormsAt 'lrnGroupStep) ,last-of)))
		(define define-name (name "define"))
		# FIRST, whose names are S1 ..., for the classes that the hypotheses say are sets, by CONG; KIND of A
		(define (first-of first cong kind)
			(lets
				((list-set (λ (a b) `(xSetP ,(num-set 2) (xSetP ,a ,b)))) (t-set (list-set (term-set define-name) (list-set 'hx (list-set 'ha (term-set nil))))) (is (λ (x) (at 6 (cdr (assq x '((s1 . 1) (x1 . 2) (a1 . 3) (e1 . 4) (t1 . 5) (d1 . 6)))))))
					(as (λ (x tree) (tr (is x) (tcong tree (λ (y) (sym (is y))))))))
				(foldr (λ (x p) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,p))
					`(mpbid (Lsyl ,cong (iand ,(is 's1) (iand ,(is 'x1) (iand ,(is 'a1) ,(is 'e1)))))
						(Lsyl ,first
							(iand (mpbird (Lsyl sx_indCong ,(pair* (is 's1) (is 'd1) refl)) ,(up 6))
								(iand ,(as 'd1 '(2 t1 . e1)) (iand ,(as 't1 (ilist 2 define-name 2 'x1 2 'a1 nil)) ,kind)))))
					(list '(s1 hs) '(x1 hx) '(a1 ha) '(e1 he) (list 't1 t-set) (list 'd1 (list-set t-set 'he))))))
		(define (of-text out) (str "sx_ind lt_formsRule (pr S (pr (lm_pair (lt_l3 lt_define X A) E) p)) -> " out " S X A E"))
		(theorem F lrnValueOf ((S X A E class) (p set) (hs #"xSet S") (hx #"xSet X") (ha #"xSet A") (he #"xSet E") (k #"~ lt_isLambda A")) (of-text "lrnValue")
			(first-of 'lrnValueS 'lrnValueC `(mpbird (Lsyl noteq (Lsyl lrnLambdaC ,(at 6 3))) (La1i k))))
		(theorem F lrnGroupOf ((S X A E class) (p set) (hs #"xSet S") (hx #"xSet X") (ha #"xSet A") (he #"xSet E") (k #"lt_isLambda A")) (of-text "lrnGroup")
			(first-of 'lrnGroupS 'lrnGroupC `(mpbird (Lsyl lrnLambdaC ,(at 6 3)) (La1i k))))

		# -- The name that is the body of a lambda is bound
		(def F local lrnBound ((S X class)) wff #"X e. S \/ X e. lt_names lt_globals")
		(theorem F lrnBoundC ((S X T Y class)) #"S = T /\ X = Y -> (lrnBound S X <-> lrnBound T Y)" (proof (by congr)))
		(theorem F lrnGlobal ((x v set)) #"pr x v e. lt_globals -> x e. lt_names lt_globals"
			`(Lsyl (bi2i (!! lnNamesAt w xSetS)) (!! xPut w xSetS (sylc xElL ,(pair* refl (sym 'anr)) anl))))
		(define (expr-step d) (step-text "lt_exprRule" "loExpr" "lt_isE s d e" d))
		(define (expr-last step) (last 'loExprMono 'loExprAt step))
		(theorem F lrnBareStep ((i y s d e n set) (bound z set)) (expr-step "d = lp_nat n") (proof (by decide)))
		(theorem F lrnBare ((s d e n set)) #"lt_expr s d e /\ d = lp_nat n -> mz = u1" (expr-last 'lrnBareStep))
		(theorem F lrnNameStep ((i y s d e l set) (bound z set)) (expr-step #"(d = lp_sym l /\ ~ lrnBound s d)")
			(proof (by decide lrnGlobal lt_free)))
		(theorem F lrnNameS ((s d e l set)) #"lt_expr s d e /\ d = lp_sym l -> lrnBound s d" (otherwise `(Lsyl ,(expr-last 'lrnNameStep) ,last-of)))
		(theorem F lrnName ((S class) (d e l set) (hs #"xSet S")) #"lt_expr S d e /\ d = lp_sym l -> lrnBound S d"
			`(!! opsUse s1 (La1i hs)
				(mpbid (Lsyl lrnBoundC (iand anr ,refl))
					(Lsyl lrnNameS (iand (mpbird (Lsyl sx_indCong ,(pair* refl 'anr refl)) ,(down 'anl)) ,(down 'anr))))))
		(theorem F lrnNoParams () #"lt_params lm_nil lm_qEnd mz" (proof (by ground)))
		(theorem F lrnNoNames ((c q t set)) #"lt_params c q t /\ c = lm_nil -> t = mz"
			(let ((nil-set (term-set nil)))
				`(!! opsUse c1 (La1i ,nil-set) (!! opsUse q1 (La1i ,nil-set) (!! opsUse t1 (La1i ,(num-set 0))
							,(tr
								(snd
									`(Lsyl loParamsFun
										(iand (iand ,(downs 3 'anl) (mpbird (Lsyl sx_indCong ,(pair* (at 3 1) (at 3 2) (at 3 3))) (La1i lrnNoParams)))
											,(to (downs 3 'anr) (at 3 1)))))
								(at 3 3)))))))
		(theorem F lrnBoundBoth ((s t b set)) #"lrnBound (lt_both s t) b /\ t = mz -> lrnBound s b"
			(cases* 'anl
				(cases* '(Lsyl (bi1i (lnBothAt xSetS)) anr) '(orld anr) `(sylc absurd (La1i lnNot0) (mpbid (Lsyl lrnElC ,(downs 2 'anr)) anr)))
				'(orrd anr)))
		(theorem F lrnBody ((s t c q b f l set))
			#"(lt_params c q t /\ sx_ind lt_exprRule (lt_isE (lt_both s t) b f)) /\ (c = lm_nil /\ b = lp_sym l) -> lrnBound s b"
			`(Lsyl lrnBoundBoth
				(iand (Lsyl (lrnName (lnBothSet xSetS xSetS)) (iand ,(snd 'anl) ,(snd 'anr))) (Lsyl lrnNoNames (iand ,(fst 'anl) ,(fst 'anr))))))
		(define (thunk d) (str "(" d #" = lt_l3 lt_lambda lm_nil b /\ b = lp_sym l)"))
		(theorem F lrnThunkStep ((i y s d e b l set) (bound z set)) (expr-step (str "(" (thunk "d") #" /\ ~ lrnBound s b)"))
			(proof (by decide lrnBody loCallInd)))
		(theorem F lrnThunkS ((s d e b l set)) (str #"lt_expr s d e /\ " (thunk "d") " -> lrnBound s b") (otherwise `(Lsyl ,(expr-last 'lrnThunkStep) ,last-of)))
		(theorem F lrnThunk ((s d b l set) (E class)) (str #"(sx_ind lt_exprRule (lt_isE s d E) /\ " (thunk "d") #") /\ xSet E -> lrnBound s b")
			`(!! opsUse e1 anr
				(Lsyl lrnThunkS (iand (mpbird (Lsyl sx_indCong ,(pair* refl refl refl 'anr)) ,(down (fst 'anl))) ,(down (snd 'anl))))))
		(theorem F lrnBindStep ((i y s d r x a c b l set) (bound z set))
			(step-text "lt_exprRule" "loExpr" "lt_isR s d r" (str #"((d = lm_pair (lp_two x a) c /\ " (thunk "a") #") /\ ~ lrnBound s b)"))
			(proof (by decide lrnThunk lt_free)))
		(theorem F lrnBindS ((s d r x a c b l set)) (str #"lt_lambdas s d r /\ (d = lm_pair (lp_two x a) c /\ " (thunk "a") ") -> lrnBound s b")
			(otherwise `(Lsyl ,(last 'loExprMono 'loExprAt 'lrnBindStep) ,last-of)))
		(define lambda-name (name "#lambda"))
		(theorem F lrnBind ((S X L C class) (d r set) (hs #"xSet S") (hx #"xSet X") (hl #"xSet L") (hc #"xSet C"))
			#"lt_lambdas S d r /\ d = lm_pair (lp_two X (lt_l3 lt_lambda lm_nil (lp_sym L))) C -> lrnBound S (lp_sym L)"
			(lets
				((two (num-set 2)) (nil-set (term-set nil)) (list-set (λ (a b) `(xSetP ,two (xSetP ,a ,b)))) (sym-set `(xSetP ,(num-set 10) hl))
					(is (λ (x) (at 6 (cdr (assq x '((s1 . 1) (x1 . 2) (l1 . 3) (c1 . 4) (b1 . 5) (a1 . 6)))))))
					(named (λ (tree) (tcong tree (λ (y) (sym (is y)))))))
				(foldr (λ (x p) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,p))
					`(mpbid (Lsyl lrnBoundC (iand ,(is 's1) ,(is 'b1)))
						(Lsyl lrnBindS
							(iand (mpbird (Lsyl sx_indCong ,(pair* refl (is 's1) refl)) ,(downs 6 'anl))
								(iand ,(tr (downs 6 'anr) (named (ilist 2 (ilist 2 'x1 2 'a1 nil) 'c1)))
									(iand ,(tr (is 'a1) (named (ilist 2 lambda-name 2 nil 2 'b1 nil))) ,(tr (is 'b1) (named '(10 . l1))))))))
					(list '(s1 hs) '(x1 hx) '(l1 hl) '(c1 hc) (list 'b1 sym-set)
						(list 'a1 (list-set (term-set lambda-name) (list-set nil-set (list-set sym-set nil-set))))))))

		# -- The texts that are no program
		(define zero (num-set 0))
		(define (datum i) (cdr (cadr (cadddr (list-ref (ref generated 3) i)))))
		(define (forms-text-of i) (str "sx_ind lt_formsRule (pr mz (pr " (show (datum i)) " p)) -> mz = u1"))
		# what is defined by the first of the forms D, and as what
		(define (first-name d) (cadr (cddr (cadr d))))
		(define (first-value d) (cadr (cddr (cddr (cadr d)))))
		(define (kind-text i no) (str no "lt_isLambda " (show (first-value (datum i)))))
		# what OF says of the forms D behind the names of the set S
		(define (first-form of d s kind) `(,of ,s ,(term-set (first-name d)) ,(term-set (first-value d)) ,(term-set (cddr d)) ,kind))
		(define (taken-text x s) (str (show x) " e. lt_taken " (show s)))

		(theorem F lrnBareKind () (kind-text 0 "~ ") (proof (by ground)))
		(theorem F lrnBareNone ((p set)) (forms-text-of 0)
			(open `(Lsyl (!! lrnValueExpr e1) ,(first-form 'lrnValueOf (datum 0) zero 'lrnBareKind))
				(list '(e1)
					`(!! opsUse s1 (La1i ,zero) (!! opsUse d1 (La1i ,(term-set '(8 . 5))) (!! opsUse n1 (La1i ,(num-set 5))
								(Lsyl lrnBare (iand (mpbird (Lsyl sx_indCong ,(pair* refl (at 3 1) (at 3 2) refl)) ,(downs 3 'anr)) ,(tr (at 3 2) (pair* refl (sym 'anr)))))))))))

		(theorem F lrnCarKind () (kind-text 1 "~ ") (proof (by ground)))
		(theorem F lrnCarTaken () (taken-text (name "car") 0) (proof (by ground)))
		(theorem F lrnCarNone ((p set)) (forms-text-of 1)
			`(sylc absurd (Lsyl lrnValueFree ,(first-form 'lrnValueOf (datum 1) zero 'lrnCarKind)) (La1i lrnCarTaken)))

		(define twice-scope (list 'add 0 (name "main")))
		(theorem F lrnTwiceKind () (kind-text 2 "~ ") (proof (by ground)))
		(theorem F lrnAgainKind () (str "~ lt_isLambda " (show (first-value (cddr (datum 2))))) (proof (by ground)))
		(theorem F lrnTwiceTaken () (taken-text (name "main") twice-scope) (proof (by ground)))
		(theorem F lrnTwiceNone ((p set)) (forms-text-of 2)
			(open `(Lsyl (!! lrnValueNext f1) ,(first-form 'lrnValueOf (datum 2) zero 'lrnTwiceKind))
				(list '(f1)
					`(sylc absurd (Lsyl lrnValueFree (Lsyl ,(first-form 'lrnValueOf (cddr (datum 2)) `(lnAddSet ,zero ,(term-set (name "main"))) 'lrnAgainKind) anr))
						(La1i lrnTwiceTaken)))))

		(theorem F lrnMainKind () (kind-text 3 "~ ") (proof (by ground)))
		(theorem F lrnMainNot () (str "~ lt_main e. " (show scope)) (proof (by ground)))
		(theorem F lrnMainNone ((p set)) (forms-text-of 3)
			(open `(Lsyl (!! lrnValueNext f1) ,(first-form 'lrnValueOf (datum 3) zero 'lrnMainKind))
				(list '(f1)
					`(!! opsUse s1 (La1i (lnAddSet ,zero ,(term-set (name "a")))) (!! opsUse d1 (La1i ,(term-set nil))
							(Lsyl lrnNil
								(iand (mpbird (Lsyl sx_indCong ,(pair* (at 2 1) (at 2 2) refl)) ,(downs 2 'anr))
									(iand anr (mpbird (Lsyl noteq (Lsyl lrnElC ,(at 2 1))) (La1i lrnMainNot))))))))))

		(define group-facts (ref generated 4))
		(define forward-group (car group-facts))
		(theorem F lrnGroupIs ((D P G class) (q g set) (hd #"xSet D") (hp #"xSet P") (hg #"xSet G") (h #"lt_group D P G")) #"lt_group D q g -> q = P"
			`(!! opsUse d1 (La1i hd) (!! opsUse p1 (La1i hp) (!! opsUse g1 (La1i hg)
						,(tr
							(fst
								`(Lsyl loGroupFun
									(iand
										(iand (mpbird (Lsyl sx_indCong ,(pair* (at 3 1) refl refl)) ,(up 3))
											(mpbird (Lsyl sx_indCong ,(pair* (at 3 1) (at 3 2) (at 3 3))) (La1i h)))
										,refl)))
							(at 3 2))))))
		(theorem F lrnNamesAre ((S T P W class) (q r set) (hs #"xSet S") (ht #"xSet T") (hp #"xSet P") (hw #"xSet W") (h #"lt_lambdas T P W"))
			#"lt_lambdas S q r /\ q = P -> lt_names r = lt_names W"
			`(!! opsUse p1 (La1i hp) (!! opsUse w1 (La1i hw)
					,(tr
						`(Lsyl loLambdaNames
							(iand (iand (iand ,(downs 2 'anl) (mpbird (Lsyl sx_indCong ,(pair* refl refl (at 2 1) (at 2 2))) (La1i h))) (La1i (iani hs ht)))
								,(to (downs 2 'anr) (at 2 1))))
						`(Lsyl lnNamesC ,(at 2 2))))))
		(theorem F lrnForwardKind () (kind-text 4 "") (proof (by ground)))
		(theorem F lrnForwardOut () (str "~ " (show (name "a")) " e. " (show (list 'both 0 (list 'names forward-map)))) (proof (by ground)))
		(theorem F lrnForwardFree () (str "~ " (show (name "a")) " e. lt_names lt_globals") (proof (by ground)))
		(theorem F lrnForwardNone ((p set)) (forms-text-of 4)
			(open (first-form 'lrnGroupOf (datum 4) zero 'lrnForwardKind)
				(list '(q1 g1 r1)
					(lets
						((d (datum 4)) (group-set (term-set forward-group)) (scope-set `(lnBothSet ,zero (lnNamesAll xSetS)))
							(map-set (let of ((r forward-map)) (if (equal? r 0) zero `(smSetSet ,(of (cadr r)) ,(term-set (cons (caddr r) (cadddr r)))))))
							(is `(Lsyl (lrnGroupIs ,(term-set d) ,group-set ,(term-set (cadr group-facts)) ,(caddr group-facts)) ,(fst 'anr)))
							(names
								`(Lsyl (lrnNamesAre ,scope-set (lnAddSet ,zero ,(term-set (name "a"))) ,group-set ,map-set ,(cadddr group-facts)) (iand ,(snd 'anr) ,is))))
						`(sylc absurd (La1i (ax_mp (iani lrnForwardOut lrnForwardFree) (bi2i notor)))
							(mpbid (Lsyl lrnBoundC (iand (Lsyl lnBothC (iand ,refl ,names)) ,refl))
								(Lsyl (lrnBind ,scope-set ,(term-set (name "h")) ,(term-set (cdr (name "a"))) ,(term-set (cddr forward-group)))
									(iand ,(snd 'anr) ,is))))))))

		(theorem F lrnNoProgram ((bound d1 d2 y l1 s1 n1 set) (I R D class) (p set) (hr #"xSet R") (hd #"xSet D") (o #"lteIs R I")
				(h #"y = lr_at3 lm_nil (lr_give D) mz -> sm_ends lr_step (lr_at3 R lr_none (pr (lr_open u1 lm_nil) mz)) y")
				(n #"sx_ind lt_formsRule (pr mz (pr D p)) -> mz = u1"))
			#"lm_text I p -> mz = u1"
			(open 'Lid
				(list '(d1)
					`(!! opsUse d2 (La1i hd)
						(Lsyl n
							(mpbid
								(Lsyl sx_indCong
									,(pair* refl
										(tr `(Lsyl loReadsOnce (iand ,(down (fst 'anr)) (mpbird (Lsyl lteReadsC anr) (La1i (!! lteReads y l1 s1 n1 hr hd o h))))) 'anr)
										refl))
								,(down (snd 'anr))))))))
		(define (none-text i) (str "~ lm_text " (car (list-ref no-programs i)) " p"))
		(define (none-proof i none)
			(let ((t (list-ref (ref generated 3) i)))
				`(ax_mp ,(ne 0 1) (ax_mp (!! lrnNoProgram d1 d2 y l1 s1 n1 ,(term-set (car t)) ,(term-set (datum i)) ,(cadr t) ,(caddr t) ,none) con3))))
		(theorem F pub lrn_noBare ((p set)) (none-text 0) (none-proof 0 'lrnBareNone))
		(theorem F pub lrn_noCar ((p set)) (none-text 1) (none-proof 1 'lrnCarNone))
		(theorem F pub lrn_noTwice ((p set)) (none-text 2) (none-proof 2 'lrnTwiceNone))
		(theorem F pub lrn_noMain ((p set)) (none-text 3) (none-proof 3 'lrnMainNone))
		(theorem F pub lrn_noForward ((p set)) (none-text 4) (none-proof 4 'lrnForwardNone))))
