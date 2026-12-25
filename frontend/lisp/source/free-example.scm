# 1 text with all that the claims on free runs ask for: what is generated for its reading, and its eager run by the states of eval.scm
(define-library (frontend lisp source free-example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(except (frontend sx text terms) pair pair*)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source ground) differ)
		(only (frontend lisp source reader) program read-text)
		(only (frontend lisp source eval) step calm)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp source text-example) fact give? reading sequence-text show start term-set texts)
		(prefix (only (frontend lisp source text-example) F) frontend/lisp/source/text-example:)
		(prefix (only (frontend lisp source example) F) frontend/lisp/source/example:)
		(prefix (only (frontend lisp source free-leads) F) frontend/lisp/source/free-leads:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-example"))
		(import-unit F frontend/lisp/source/free-leads:F)
		(import-unit F frontend/lisp/source/text-example:F)
		(import-unit F frontend/lisp/source/example:F)
		(define octets (string->bytes "(define main (typed (#quote pure) (#quote 0)))"))
		(define well "(lf_wellStep lp_table lp_operations)")
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(define (the x h) (list 'the x h))
		(define main "(lp_sym (lp_c3 lt_m sxt_a sxt_i (lp_c sxt_n lm_nil)))")
		(define F
			(put F 'decls
				(append
					(map (λ (d) (list 'def (car d) 'pub (def-text (car d) '() 'class (cadr d)) #false))
						(list
							(list 'lfi_program
								(str "lt_let " main " (lm_call (lm_arg (lm_const (lm_prim lp_type)) (lm_arg (lm_const ln_pure) (lm_arg (lm_const (lp_nat mz)) lm_end)))) (lm_var " main ")"))
							(list 'lfi_text (sequence-text octets))))
					(get F 'decls '()))))

		# -- The text is the program
		(define (name-of s) (cons 10 (foldr (λ (c l) (ilist 2 (cons 8 c) l)) '(0 . 0) (string->list s))))
		(define before
			'("values" "call-with-values" "apply" "cons" "car" "cdr" "null?" "pair?" "eq?" "eqv?" "+" "-" "*" "quotient" "remainder" "=" "<" "integer?" "symbol?"
				"boolean?" "procedure?" "bytevector?" "list->bytevector" "bytevector-length" "bytevector-u8-ref" "typed?"))
		(theorem F lfiTyped () (str "pr " (show (name-of "typed")) " (lm_prim lp_type) e. lt_globals")
			(lets ((x (name-of "typed")) (hx (term-set x)) (hv (term-set '(6 . 22))))
				(foldr (λ (other p) `(lteCarNext ,hx ,hv ,(differ x (name-of other)) ,p)) `(lteCarFirst ,hx ,hv) before)))
		(define datums (read-text octets))
		(define e (program octets))
		(define (items d) (if (= (car d) 0) '() (cons (cadr d) (items (cddr d)))))
		# names, quoted datums and calls
		(define (expr g s d e)
			(define (is rel l e) (str "sx_ind lt_exprRule (" rel " " (show s) " " (show l) " " (show e) ")"))
			(define (list-of g l e)
				(if (= (car l) 0) (fact g (is "lt_isA" l e))
					(lets ((g a (expr g s (cadr l) (cadr e))) (g b (list-of g (cddr l) (cddr e)))) (fact g (is "lt_isA" l e) a b))))
			(cond
				((= (car d) 10) (fact g (is "lt_isE" d e) 'lfiTyped))
				((equal? (cadr d) (name-of "#quote")) (fact g (is "lt_isE" d e)))
				(else (lets ((g a (list-of g d (cdr e)))) (fact g (is "lt_isE" d e) a)))))
		(define generated
			(lets
				((form (λ (s d e) (str "sx_ind lt_formsRule (pr " (show s) " (pr " (show d) " " (show e) "))")))
					(g rs is (texts (start "lfi") octets)) (g ends s (reading g (append octets '(10)) rs give?))
					(c (cdr e)) (f (cadr c)) (x (cadr (cadr f))) (a (cadr (cddr c)))
					(g h (expr g 0 (caddr (items (cadr datums))) a)) (g r (fact g (form (list 'add 0 x) (cddr datums) (cddr f))))
					(g whole (fact g (form 0 datums e) h r)))
				(tuple g (car rs) ends (cdr (if (symbol? (cadr s)) (car (car (filter (λ (n) (eq? (cdr n) (cadr s))) (get g 'names '())))) (cadr s))) is whole)))
		(define F (put F 'decls (append (get (ref generated 1) 'decls '()) (get F 'decls '()))))
		(theorem F pub lfi_isText () "lm_text lfi_text lfi_program"
			(lets ((all generated) (hd (term-set (ref all 4))))
				`(ax_mp tru (!! opsUse d1 (La1i ,hd)
					,(ex '(d1)
						`(iand (mpbird (Lsyl lteReadsC ,(at 1 1)) (La1i (!! lteReads y l1 s1 n1 ,(term-set (ref all 2)) ,hd ,(ref all 5) ,(ref all 3))))
							(mpbird (Lsyl sx_indCong ,(pair refl (pair (at 1 1) refl))) (La1i ,(ref all 6)))))))))

		# -- A step of the eager run, with the history
		(def F local lfiTakes ((S class) (v w set) (dummy s h e t k set)) wff
			#"E. s E. h E. e E. t E. k ((v = pr s h /\ w = pr t k) /\ (pr s (pr e t) e. S /\ (e = mz /\ k = h \/ ~ e = mz /\ k = pr e h) \/ run_ub S s /\ (t = s /\ k = pr e h)))")
		(theorem F lfiTakesC ((S class) (v w x y set)) #"v = x /\ w = y -> (lfiTakes S v w <-> lfiTakes S x y)" (proof (by congr)))
		(theorem F lfiTakesAt ((S class) (v w set)) #"iterEdge v w (run_step S) <-> lfiTakes S v w"
			(with-dummies (d1 d2 d3 d4 d5) `(!! relationAt a1 b1 (exp (Lsyl lfiTakesC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lfiTakesIn ((S class) (v w set) (bound s h e t k set))
			#"(v = pr s h /\ w = pr t k) /\ (pr s (pr e t) e. S /\ (e = mz /\ k = h \/ ~ e = mz /\ k = pr e h)) -> iterEdge v w (run_step S)"
			`(Lsyl (bi2i lfiTakesAt) ,(ex '(s h e t k) '(iand anl (orld anr)))))
		(theorem F lfiIsWellIn ((s y set) (bound e t set)) #"y = pr e t /\ (lm_go lp_table lp_operations s e t /\ ~ lm_primStep lp_table s e mz) -> lfaIsWell s y"
			(ex '(e t) 'Lid))
		(theorem F lfiStep ((s set) (bound e t set)) (str "lm_go lp_table lp_operations s e t /\\ ~ lm_primStep lp_table s e mz -> pr s (pr e t) e. " well)
			`(!! opsUse y1 (La1i (xSetP xSetS xSetS))
				(sylc xElL ,(pair refl 'anr) (Lsyl (bi1i xEdge) (Lsyl (bi2i lfaIsWellAt) (Lsyl (!! lfiIsWellIn e t) (iand anr anl)))))))
		(define F (add-theorem F 'lfiRowReal '((n y a e v set)) #"(rwRow n y /\ y = pr a (pr e v)) /\ (v = mz /\ e = mz) -> mz = u1" '(:steps (by decide lp_pure bytes_seq))))
		(theorem F lfiRow ((n a e v set)) #"pr n (pr a (pr e v)) e. lp_table /\ (v = mz /\ e = mz) -> mz = u1"
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS)))
				(Lsyl lfiRowReal (iand (iand (Lsyl (bi1i rwRowAt) (Lsyl (bi2i xEdge) (sylc xElL ,(pair refl (sym 'anr)) ,(fst 'anl)))) anr) ,(snd 'anl)))))
		# only an error is a step of a primitive to the end
		(theorem F lfiNoError ((s e set)) #"e = mz -> ~ lm_primStep lp_table s e mz"
			`(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1))
				,(open 'anr
					(list '(n a v k)
						(cases* (snd 'anr)
							`(Lsyl lfiRow (iand ,(snd (fst (at 2 1))) (iand ,(fst 'anr) ,(fst (up 2)))))
							`(sylc absurd (La1i (xPairNe ,(num-set 1))) ,(sym (snd 'anr))))))))))
		(define F (add-theorem F 'lfiRtNoPrim '((s e v k set)) #"s = lm_rt v k /\ lm_primStep lp_table s e mz -> mz = u1" '(:steps (by decide lp_table))))

		(theorem F lfiEndNoPrim ((V class) (s e set) (hv #"xSet V")) #"s = lm_rt (lm_one V) mz /\ lm_primStep lp_table s e mz -> mz = u1"
			`(!! opsUse v (La1i ,(tset `(2 ,(the 'V 'hv) 0 . 0))) (!! opsUse k (La1i ,(num-set 0))
				(Lsyl lfiRtNoPrim (iand ,(tr (fst (up 2)) (pair refl (pair (sym (at 2 1)) (sym (at 2 2))))) ,(snd (up 2)))))))

		# -- That S comes to the end, with the event `lm_ok` alone
		(def F local lfiWell ((S class) (dummy x y set)) wff
			(str "E. x E. y ((x = pr S mz /\\ y = pr mz (pr lm_ok mz)) /\\ io_chain x (run_step " well ") y)"))
		(theorem F lfiWellIn ((S class) (bound x y set)) (str "(x = pr S mz /\\ y = pr mz (pr lm_ok mz)) /\\ io_chain x (run_step " well ") y -> lfiWell S") (ex '(x y) 'Lid))
		(theorem F lfiBack ((S T class) (bound e s t set) (hs #"xSet S") (ht #"xSet T") (go #"s = S /\ (e = mz /\ t = T) -> lm_go lp_table lp_operations s e t"))
			#"lfiWell T -> lfiWell S"
			(open 'Lid
				(list '(x y)
					`(!! opsUse s (La1i hs) (!! opsUse t (La1i ht) (!! opsUse e (La1i ,(num-set 0)) (!! opsUse l (La1i ,(num-set 0)) (!! opsUse k (La1i ,(num-set 0))
						(!! opsUse v (La1i (xSetP xSetS xSetS))
							(Lsyl (!! lfiWellIn v y)
								(iand (iand ,(tr 'anr (pair (at 6 1) (at 6 4))) ,(snd (fst (at 7 1))))
									(Lsyl io_chainCons
										(iand
											(Lsyl (!! lfiTakesIn s l e t k)
												(iand
													(iand anr ,(tr (fst (fst (at 7 1))) (pair (sym (at 6 2)) (sym (at 6 5)))))
													(iand (Lsyl (!! lfiStep e t) (iand (Lsyl go (iand ,(at 6 1) (iand ,(at 6 3) ,(at 6 2)))) (Lsyl lfiNoError ,(at 6 3))))
														(orld (iand ,(at 6 3) ,(tr (at 6 5) (sym (at 6 4))))))))
											,(snd (at 7 1)))))))))))))))
		(theorem F lfiEnd ((V class) (hv #"xSet V")) #"lfiWell (lm_rt (lm_one V) mz)"
			(let ((is (λ (i) (at 7 i))))
				`(ax_mp tru (!! opsUse s (La1i ,(tset `(1 (2 ,(the 'V 'hv) 0 . 0) . 0))) (!! opsUse t (La1i ,(num-set 0)) (!! opsUse e (La1i ,(tset '(0 . 0)))
					(!! opsUse l (La1i ,(num-set 0)) (!! opsUse k (La1i (xSetP xSetS xSetS)) (!! opsUse v (La1i (xSetP xSetS xSetS)) (!! opsUse y (La1i (xSetP xSetS xSetS))
						(Lsyl (!! lfiWellIn v y)
							(iand (iand ,(tr (is 6) (pair (is 1) (is 4))) ,(tr (is 7) (pair (is 2) (tr (is 5) (pair (is 3) (is 4))))))
								(Lsyl ioRS (iand (La1i (ax_mp mEqId ioR0))
									(Lsyl (!! lfiTakesIn s l e t k)
										(iand (iand ,(is 6) ,(is 7))
											(iand
												(Lsyl (!! lfiStep e t)
													(iand (mpbird (Lsyl (lmRtEnd hv) ,(is 1)) (iand ,(is 3) ,(is 2)))
														(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl (lfiEndNoPrim hv) (iand ,(down (is 1)) anr)))))))
												(orrd (iand (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfaOkReal (iand ,(down (is 3)) anr))))) ,(is 5))))))))))))))))))))

		# -- A call of `typed`
		(define F
			(add-theorem F 'lfiPure '((n a x y m v set)) #"((n = lp_type /\ a = lp_two x y) /\ x = lp_sym m) /\ v = lp_typed x y -> lp_pure n a v" '(:steps (by decide lp_pure))))
		(theorem F lfiMakes ((s e t x y k m set))
			#"(x = lp_sym m /\ s = lm_ap (lm_prim lp_type) (lp_two x y) k) /\ (e = mz /\ t = lm_rt (lm_one (lp_typed x y)) k) -> lm_go lp_table mz s e t"
			(let ((is (λ (i) (at 4 i))) (g (up 4)))
				`(!! opsUse n (La1i ,(num-set 22)) (!! opsUse a (La1i ,(tset '(2 x 2 y 0 . 0))) (!! opsUse v (La1i ,(tset `(11 x . y))) (!! opsUse u (La1i ,(tset '(2 v 0 . 0)))
					(Lsyl lfzMoveCalls (iand ,(fst (snd g))
						(Lsyl lfzToAPrim (iand
							(iand ,(tr (snd (fst g)) (pair refl (pair (pair refl (sym (is 1))) (pair (sym (is 2)) refl))))
								(iand ,(is 4) (Lsyl lfzRow (iand (Lsyl rwPureOf (Lsyl lfiPure (iand (iand (iand ,(is 1) ,(is 2)) ,(fst (fst g))) ,(is 3)))) ,(is 4)))))
							,(tr (snd (snd g)) (pair refl (pair (sym (tr (is 4) (pair refl (pair (is 3) refl)))) refl)))))))))))))
		(theorem F lfiMade ((M Y K class) (s e t set) (hm #"xSet M") (hy #"xSet Y") (hk #"xSet K"))
			#"s = lm_ap (lm_prim lp_type) (lp_two (lp_sym M) Y) K /\ (e = mz /\ t = lm_rt (lm_one (lp_typed (lp_sym M) Y)) K) -> lm_go lp_table lp_operations s e t"
			(let ((is (λ (i) (sym (at 4 i)))) (g (up 4)))
				`(!! opsUse m (La1i hm) (!! opsUse x (La1i ,(tset `(10 . ,(the 'M 'hm)))) (!! opsUse y (La1i hy) (!! opsUse k (La1i hk)
					(Lsyl lfdGoOps (Lsyl lfiMakes (iand
						(iand ,(tr (at 4 2) (pair refl (is 1))) ,(tr (fst g) (pair refl (pair refl (pair (pair refl (pair (is 2) (pair refl (pair (is 3) refl)))) (is 4))))))
						(iand ,(fst (snd g)) ,(tr (snd (snd g)) (pair refl (pair (pair refl (pair (pair refl (pair (is 2) (is 3))) refl)) (is 4))))))))))))))

		# -- The run
		# the empty map, as a lambda has it that no other one sees
		(define empty-env (the '(rec 0 0) `(lmSetEq lmRecNil ,(num-set 0))))
		(define (known t)
			(cond
				((not (pair? t)) t)
				((eq? (car t) 'set)
					(lets ((g (known (cadr t))) (x (caddr t)) (v (known (cadddr t)))) (the (list 'set g x v) `(smSetSet ,(tset g) ,(tset (cons x v))))))
				((equal? t '(rec 0 0)) empty-env)
				(else (cons (known (car t)) (known (cdr t))))))
		(define (both name . ts) `(mpbird (Lsyl (,name ,@(map tset ts)) anl) anr))
		# the step from S to T
		(define (rule-for s t)
			(lets ((a (cadr s)) (b (caddr s)) (k (cdddr s)) (x (cdr a)))
				(case (car s)
					((0)
						(case (car a)
							# the name that was bound last
							((0) (let ((v (cadddr (cadr b)))) `(mpbird (Lsyl (!! lmVar a1 ,@(map tset (list x b k v)) (lmHit ,(tset x))) anl) anr)))
							((1) (both 'lmConst x b k))
							((2) (both 'lmLam (car x) (cdr x) b k))
							((5) (both 'lmCall x b k))
							((6) (both 'lmEnd b k))
							(else (both 'lmArg (car x) (cdr x) b k))))
					((1)
						(lets ((y (cdr b)) (v (cadr a)))
							(case (car b)
								((0) (both 'lmRtCall (cadr v) (cddr v) k))
								((2) (both 'lmRtArg v (car y) (cdr y) k))
								((3) (both 'lmRtRest y v k))
								(else (both 'lmRunPure (cddr v) k)))))
					(else
						(if (= (car a) 3)
							# a lambda with 1 parameter
							(let ((q (caar x)))
								`(mpbird (Lsyl (!! lmClo h1 ,@(map tset (list q (cdar x) 0 (cddr x) b k (caddr t))) (lmBind1 ,(tset (cadr q)) ,(tset (cadr b)) ,(tset empty-env))) anl) anr))
							`(lfiMade ,@(map tset (list (cdr (cadr b)) (cadr (cddr b)) k))))))))
		(define (states s) (let ((r (step s calm))) (if (equal? (cdr r) 0) (list s) (cons s (states (cdr r))))))
		(define (run l)
			(if (null? (cdr l)) `(lfiEnd ,(tset (cadr (cadr (car l)))))
				`(ax_mp ,(run (cdr l)) (!! lfiBack e1 s1 t1 ,(tset (car l)) ,(tset (cadr l)) ,(rule-for (car l) (cadr l))))))
		(theorem F lfiRun () #"lfiWell (lm_ev lfi_program mz (pr lm_kRun mz))" (run (map known (states `(0 ,e 0 (6 . 0) . 0)))))
		(theorem F lfiEndsIn ((bound x y set) (E class))
			(str "(x = pr (lm_ev E mz (pr lm_kRun mz)) mz /\\ y = pr mz (pr lm_ok mz)) /\\ io_chain x (run_step " well ") y -> "
				"lf_endsWell lp_table lp_operations E (pr lm_ok mz)")
			(ex '(x y) 'Lid))
		(theorem F lfiWellIs ((bound x y set) (E class)) #"lfiWell (lm_ev E mz (pr lm_kRun mz)) -> lf_endsWell lp_table lp_operations E (pr lm_ok mz)"
			(open 'Lid (list '(x y) '(Lsyl (!! lfiEndsIn x y) anr))))
		(theorem F pub lfi_endsWell () #"lf_endsWell lp_table lp_operations lfi_program (pr lm_ok mz)" '(ax_mp lfiRun (!! lfiWellIs x y)))
		(theorem F pub lfi_noUb ((s set)) (str "s = mz -> ~ run_ub " well " s") 'lfgUbEnd)
		(theorem F lfiTextC ((I J E D class)) #"I = J /\ D = E -> (lm_text I D <-> lm_text J E)" (proof (by congr)))
		(theorem F lfiEndsC ((E D H K class)) #"D = E /\ H = K -> (lf_endsWell lp_table lp_operations D H <-> lf_endsWell lp_table lp_operations E K)" (proof (by congr)))
		(theorem F lfiSeqSet ((S class)) #"x_seq S -> xSet S" '(Lsyl (!! seq_materialize s) (bi1i seq_bytes)))
		(theorem F lfiTextSet () #"xSet lfi_text" `(ax_mp (ax_mp ,(ref generated 5) anl) lfiSeqSet))
		(theorem F pub lfi_isAll ((p h j set)) #"(p = lfi_program /\ h = pr lm_ok mz) /\ j ec. lf_limited lp_table lp_operations p -> lf_follows h j"
			`(!! opsUse i (La1i lfiTextSet)
				(Lsyl lfgIsAllAt (iand
					(iand (mpbird (Lsyl lfiTextC (iand anr ,(fst (fst (up 1))))) (La1i lfi_isText)) (mpbird (Lsyl lfiEndsC ,(fst (up 1))) (La1i lfi_endsWell)))
					,(snd (up 1))))))
	))
