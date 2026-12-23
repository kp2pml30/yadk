# The relation `sks_sim` by the form of what the compiler does, backwards and forwards
(define-library (frontend sx baseline proof sim-state)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof queue-loop) clash-nodes facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) renamed)
		(only (frontend sx baseline proof sim-steps) show add subst split-facts prove thm-name)
		(except (frontend sx baseline proof tac) renamed)
		(prefix (only (frontend sx baseline proof sim-steps) F) frontend/sx/baseline/proof/sim-steps:)
		(prefix (only (frontend sx baseline proof sim-params) F) frontend/sx/baseline/proof/sim-params:))
	(export F state-of)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-state"))
		(import-unit F frontend/sx/baseline/proof/sim-steps:F)
		(import-unit F frontend/sx/baseline/proof/sim-params:F)

		# what is left matches as the pattern does; the block for a failure
		(def F local sksSame ((O U G S W H class) (dummy y set)) wff #"A. y (sxm_binds O U G y <-> sxm_binds S W H y)")
		(def F local sksOnFail ((Q A F X M P B U G C class) (dummy d y set)) wff
			#"natv F = Tb1 (Tb1 (Tb1 u1)) \/ E. d E. y (skq_placed Q A (natv F) d y /\ sks_row Q A d X M (ms P) B U G C)")
		(define F (congr-lemmas F '((sxm_ev 3 #f) (sxm_rt 2 #f) (sks_past 4 #t) (sks_from 3 #t) (sks_row 10 #t) (sxm_nth 3 #t) (sks_asks 5 #t)
			(sksSame 6 #t) (sksOnFail 10 #t))))

		# -- The forms: `(NAME HEAD ORDER D S BODY)`, HEAD the parameters of the relation NAME, ORDER its bound names; D and S are
		# what the body has for them

		(define sim '(Q A D Z S))
		(define evals '(sxm_ev (srd_exp e) g c))
		(define matching '(sxm_rt u (pr (sxm_kMatch m b g) c)))
		(define forms
			`((sks_eval ,sim (e v k g c) (sx_dEval e v k) ,evals (and (and D S) (and (sks_env v g Z) (sks_kont Q A k v Z c))))
				(sks_spine ,sim (e v o h k g y d c) (sx_dArgs e v o h k) ,evals
					(and (and D S) (and (sks_args A v o h g Z (natv (sk_count_args e)) y d c) (sks_kont Q A k o y d))))
				(sks_give ,sim (v k u y c) (sx_dGive (sx_vAnon v) k) (sxm_rt u c) (and (and D S) (and (= Z (pr (skd_val u) y)) (sks_kont Q A k v y c))))
				(sks_row (Q A D Z M P B U G C) (r e v n y) (sx_dRows r e (sx_vAnon v) n) #false
					(and (and (and D (= B (srd_exp e))) (and (= Z (pr (skd_val U) y)) (sks_env v G y))) (and (sks_from M P (srd_rows r)) (sks_kont Q A (sx_kRet n) v y C))))
				(sks_pats ,sim (m p b u g c l v n a f e q j h r w o) (sx_dPats l v n a f e) ,matching
					(and (and (and D S) (and (and (sks_past m p u g) (skv_is m p (pr q j))) (sxm_nth j b (srd_exp e))))
						(and (and (and (sks_env v h Z) (sks_kont Q A (sx_kRet n) v Z c)) (and (sks_asks v Z l r w) (sksSame q u g r w h)))
							(and (skd_drop (natv a) Z o) (sksOnFail Q A f o m p b u g c)))))
				(sks_rows ,sim (m p b u g c) #false ,matching (and S (and (sks_past m p u g) (sks_row Q A D Z m p b u g c))))))
		# BODY with the equations of D and S in place of these
		(define (whole body d s)
			(cond ((eq? body 'D) (list '= 'D d)) ((eq? body 'S) (list '= 'S s)) ((and (pair? body) (eq? (car body) 'and)) (cons 'and (map (λ (b) (whole b d s)) (cdr body)))) (else body)))
		# BODY without D and without S
		(define (conditions body)
			(cond ((memq body '(D S)) #false)
				((eq? (car body) 'and) (let ((l (conditions (cadr body))) (r (conditions (caddr body)))) (cond ((not l) r) ((not r) l) (else (list 'and l r))))) (else body)))
		(define (replaced t to)
			(cond ((symbol? t) (let ((b (assq t to))) (if b (cdr b) t))) ((pair? t) (cons (car t) (map (λ (x) (replaced x to)) (cdr t)))) (else t)))
		(define (exs names) (foldr (λ (x s) (string-append "E. " (symbol->string x) " " s)) "" names))
		(define (with l) (λ (x) (thm-name x l)))
		(define (joined ws) (fold (λ (l r) (list 'and l r)) (car ws) (cdr ws)))

		# the bound names inside `sksSame` and `sksOnFail` are left to choose
		(define (unfolds name p) (if (eq? name 'sks_pats) (with-dummies (d2 y2) p) p))

		# Forwards, from the conditions on classes `e0` ..
		(define (forwards F form)
			(lets ((name (car form)) (head (lref form 1)) (order (lref form 2)) (d (lref form 3)) (s (lref form 4)) (body (lref form 5))
					(full (whole body d s)) (cap (λ (l) (λ (t) (subst t order l)))) (cong (thm-name name "_cong"))
					(values (append (if d (list (cons 'D ((cap "0") d))) '()) (if s (list (cons 'S ((cap "0") s))) '())))
					(places (filter (λ (x) (not (assq x values))) head))
					(cond0 ((cap "0") (conditions body)))
					(at-head (λ (t) (replaced t values)))
					(hyps (map (λ (x) (list (thm-name "h" x) (string-append "xSet " (symbol->string x) "0"))) order))
					(known (append (map (λ (v) (cons (list '= (cdr v) (cdr v)) refl)) values) (split-facts (at-head cond0) 'Lid))))
				(let ((F (add F cong `((,@head ,@(map (with "0") order) ,@(map (with "1") order) class))
							(string-append (show (joined (map (λ (x) (list '= ((with "1") x) ((with "0") x))) order))) " -> (" (show ((cap "1") full)) " <-> " (show ((cap "0") full)) ")")
							'(:steps (by congr)))))
					(add F (thm-name name "I") `((,@places ,@(map (with "0") order) class) (bound ,@(map (with "1") order) set) ,@hyps)
						(string-append (show (at-head cond0)) " -> " (show (at-head (cons name head))))
						(unfolds name (exists (map (with "1") order) cong (map (λ (h) `(La1i ,(car h))) hyps) (prove (at-head ((cap "0") full)) known)))))))
		(define F (fold forwards F forms))
		# the theorem of the form NAME forwards, SETS the proofs that the parts are sets, in ORDER
		(define (state-of name . sets) `(!! ,(thm-name name "I") ,@(map (with "9") (lref (assq name forms) 2)) ,@sets))

		# Backwards: with the arguments ARGS of D as sets of the same names, the other names are bound. An argument that is a term is
		# a set WHOLE there, with its equation
		(define (backwards F form)
			(lets ((name (car form)) (head (lref form 1)) (order (lref form 2)) (d (lref form 3)) (s (lref form 4)) (body (lref form 5))
					(args (map (λ (a) (if (symbol? a) a 't)) (if d (cdr d) '()))) (rest (filter (λ (x) (not (memq x args))) order))
					(places (filter (λ (x) (not (memq x '(D Z S)))) head))
					(at-head (λ (t) (replaced t `((D . ,(if d (cons (car d) args) 'D)) (Z . z) (S . s)))))
					(is-term (if d (any (λ (a) (and (pair? a) a)) (cdr d)) #false))
					(goal (let* ((c (conditions body)) (c (if is-term (list 'and (list '= 't is-term) c) c))) (at-head (if s (list 'and (list '= 'S s) c) c))))
					(n (length rest)) (down (λ (p) `(Lsyl ,p ,(up n))))
					(all (split-facts (whole body (or d 'D) s) 'Lid))
					(d-is (if d (cdr (assoc (list '= 'D d) all)) #false))
					(inj (λ (a) (let loop ((as args) (i 1)) (if (eq? a (car as)) `(Lsyl ,(thm-name (car d) "_inj" (string->symbol (number->string i))) ,d-is) (loop (cdr as) (+ i 1))))))
					(known (append (if is-term (list (cons (list '= 't is-term) (inj 't))) '()) (map (λ (f) (cons (at-head (car f)) (cdr f))) all)))
					(given (append (zip (λ (x i) (cons x (at n i))) rest (iota 1 1 (+ n 1))) (map (λ (a) (cons a (down (inj a)))) (filter (λ (a) (not (eq? a 't))) args)))))
				(add F (thm-name name "E") `((,@places ,@(if d '() '(D)) class) (,@args z ,@(if s '(s) '()) set) (bound ,@rest set))
					(string-append (show (at-head (cons name head))) " -> " (exs rest) (show goal))
					(unfolds name (foldr (λ (x p) `(!! eex ,((with "1") x) ,p))
						(foldr (λ (x p) `(!! xPut ,x (! xSetS ,((with "1") x)) ,p)) (renamed given (λ (lf rl eq) (rl goal (down (prove goal known))))) rest)
						order)))))
		(define F (fold backwards F forms))

		# -- Which form it is

		(define ctors '((sks_eval dEval 3) (sks_spine dArgs 5) (sks_give dGive 2) (sks_rows dRows 4) (sks_pats dPats 6)))
		(define (order-of name) (map (with "1") (lref (assq name forms) 2)))
		(define (apart own other)
			(let* ((name (car other)) (no (λ (p) (clash-nodes (cadr own) (cadr other) p))) (ex-all (λ (names p) (foldr (λ (x p) `(!! eex ,x ,p)) p names))))
				(cond
					((eq? (car own) name) 'Lid)
					((eq? name 'sks_rows) (ex-all (order-of 'sks_rows) `(Lsyl ,(ex-all (map (with "3") (lref (assq 'sks_row forms) 2)) (no (pth 'Lid 'anl 'anl 'anl))) ,(pth 'Lid 'anr 'anr))))
					((eq? name 'sks_pats) (ex-all (order-of name) (no (pth 'Lid 'anl 'anl 'anl))))
					(else (ex-all (order-of name) (no (pth 'Lid 'anl 'anl)))))))
		(define (or-tree ps) (let ((p (λ (i) (lref ps i)))) `(eori (eori ,(p 0) ,(p 1)) (eori ,(p 2) (eori ,(p 3) ,(p 4))))))
		(define arg-names '(D1 D2 D3 D4 D5 D6))
		(define (first n l) (if (= n 0) '() (cons (car l) (first (- n 1) (cdr l)))))
		(define F
			(fold (λ (F own)
				(let ((d (cons (thm-name "sx_" (cadr own)) (first (caddr own) arg-names))))
					(add F (thm-name (car own) "_only") `((Q A Z S ,@(cdr d) class))
						(string-append (show (list 'sks_sim 'Q 'A d 'Z 'S)) " -> " (show (list (car own) 'Q 'A d 'Z 'S))) 
						(let ((p (or-tree (map (λ (other) (apart own other)) ctors)))) (if (eq? (car own) 'sks_pats) p (unfolds 'sks_pats p))))))
				F ctors))
		(theorem F sksOfEval ((Q A D Z S class)) #"sks_eval Q A D Z S -> sks_sim Q A D Z S" '(orld (orld Lid)))
		(theorem F sksOfSpine ((Q A D Z S class)) #"sks_spine Q A D Z S -> sks_sim Q A D Z S" '(orld (orrd Lid)))
		(theorem F sksOfGive ((Q A D Z S class)) #"sks_give Q A D Z S -> sks_sim Q A D Z S" '(orrd (orld Lid)))
		(theorem F sksOfRows ((Q A D Z S class)) #"sks_rows Q A D Z S -> sks_sim Q A D Z S" '(orrd (orrd (orld Lid))))
		(theorem F sksOfPats ((Q A D Z S class)) #"sks_pats Q A D Z S -> sks_sim Q A D Z S" '(orrd (orrd (orrd Lid))))
		(define F (congr-lemmas F '((sks_sim 5 #t))))))
