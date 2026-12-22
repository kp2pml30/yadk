# Conversions on S-expression terms, no store: the store unfolds silently, so the conversions of an
# elaborated proof are rebuilt here once its metavariables are resolved (ELABORATOR.md ER2).
# A conversion has MMU's shape: a term (reflexive, or congruence through its arguments),
# (:sym C), or (:unfold D ARGS DUMMIES C) where D ARGS, its dummies named DUMMIES, unfolds to the
# left side of C. conversion follows mm0-rs's unify: the later declared side unfolds first, a
# definition unfolds before a term constant, and an app of a definition unfolds on the right as
# (:sym (:unfold ...)); the dummies of an unfolding are placeholders ?%N until they meet a variable.
# locate-clash follows the store's unify instead (ya/store.scm), with ?i symbols as metavariables,
# to say where 2 statements part: paths of argument indices, (unfold D) entering an unfolding

(define-library (core conv)
	(import (owl toplevel) (core context) (mm0 env))
	(export subst unfold-app conversion conv-sides conv-dummy-clash locate-clash)
	(begin
		# e with variables replaced through sub, an ff
		(define (subst e sub)
			(if (symbol? e)
				(get sub e e)
				(cons (car e) (map (λ (x) (subst x sub)) (cdr e)))))

		# the value of definition name at args, its dummies named dums, or #false
		(define (unfold-at c name args dums)
			(let ((d (ctx-def c name)))
				(and d (cadr d) (not (eq? (cadr d) ':closed)) (= (length args) (length (car d))) (= (length dums) (length (caddr d)))
					(subst (cadr d)
						(fold (λ (sub nx) (put sub (car nx) (cdr nx)))
							empty
							(zip cons (append (map binder-name (car d)) (map car (caddr d))) (append args dums)))))))

		# the value of the definition at the head of app e with its arguments, its dummies ?dN, or #false
		(define (unfold-app c e)
			(let ((d (and (pair? e) (ctx-def c (car e)))))
				(and d (cadr d)
					(unfold-at c (car e) (cdr e)
						(map (λ (x) (string->symbol (string-append "?d" (symbol->string (car x))))) (caddr d))))))

		(define (unfoldable? c e) (and (pair? e) (let ((d (ctx-def c (car e)))) (and d (cadr d)))))

		(define (placeholder? x)
			(and (symbol? x)
				(let ((s (symbol->string x)))
					(and (> (string-length s) 2) (eq? (string-ref s 0) #\?) (eq? (string-ref s 1) #\%)))))

		# a conversion e1 = e2: 'fail, or (CONV . LEFT) with CONV #false when they are equal; the
		# dummies of unfoldings take the variables they meet, LEFT are those that met none, as
		# (PLACEHOLDER SORT), still in CONV
		(define (conversion c e1 e2)
			# st: (BINDS N SORTS), BINDS placeholder → term
			(define (deref x st)
				(let ((b (and (placeholder? x) (get (car st) x #f))))
					(if b (deref b st) x)))
			(define (bind p x st) (list (put (car st) p x) (cadr st) (caddr st)))
			(call/cc
				(λ (k)
					(define (walk e1 e2 st)
						(let ((e1 (deref e1 st)) (e2 (deref e2 st)))
							(cond
								# equal terms that are not 1 object go down to here, once, not compared whole at each level
								((eq? e1 e2) (values #f st))
								((placeholder? e1) (values #f (bind e1 e2 st)))
								((placeholder? e2) (values #f (bind e2 e1 st)))
								((and (pair? e1) (pair? e2) (eq? (car e1) (car e2)))
									(if (not (= (length e1) (length e2)))
										(k 'fail)
										(let loop ((as (cdr e1)) (bs (cdr e2)) (out '()) (any #f) (st st))
											(if (null? as)
												(values (and any (cons (car e1) (reverse out))) st)
												(lets ((x st (walk (car as) (car bs) st)))
													(loop (cdr as) (cdr bs) (cons (or x (car as)) out) (or any x) st))))))
								(else
									(let ((d1 (unfoldable? c e1)) (d2 (unfoldable? c e2)))
										(cond
											((and d2 (or (symbol? e1) (< (ctx-rank c (car e1)) (ctx-rank c (car e2)))))
												(lets ((x st (unfold e2 e1 st))) (values (list ':sym x) st)))
											(d1 (unfold e1 e2 st))
											(d2 (lets ((x st (unfold e2 e1 st))) (values (list ':sym x) st)))
											(else (k 'fail))))))))
					(define (unfold e other st)
						(lets ((dummies (caddr (ctx-def c (car e))))
								(n (cadr st))
								(dums (map (λ (i) (string->symbol (string-append "?%" (number->string (+ n i) 10)))) (iota 0 1 (length dummies))))
								(st (list (car st) (+ n (length dums))
										(fold (λ (s px) (put s (car px) (cdr px))) (caddr st) (zip cons dums (map cadr dummies)))))
								(u (or (unfold-at c (car e) (cdr e) dums) (k 'fail)))
								(inner st (walk u other st)))
							(values (list ':unfold (car e) (cdr e) dums (or inner u)) st)))
					(lets ((x st (walk e1 e2 (list empty 0 empty))))
						(define (zonk x)
							(cond
								((placeholder? x) (let ((y (deref x st))) (if (eq? y x) x (zonk y))))
								((pair? x) (map zonk x))
								(else x)))
						(define (left x acc)
							(cond
								((placeholder? x) (if (assq x acc) acc (cons (list x (get (caddr st) x #f)) acc)))
								((pair? x) (fold (λ (acc y) (left y acc)) acc x))
								(else acc)))
						(let ((x (zonk x)))
							(cons x (reverse (left x '()))))))))

		# a message when a dummy of an unfolding D ARGS DUMMIES is a variable an argument uses, as
		# mm0-c's CMD_UNIFY_DUMMY refuses it, else #false; deps gives the bound variables of a term
		(define (dummy-clash d args dums deps)
			(let ((x (find (λ (v) (any (λ (a) (memq v (deps a))) args)) dums)))
				(and x
					(fold (λ (acc y) (string-append acc (if (string? y) y (list->string (render y '())))))
						"" (list "dummy " x " of " d " is a variable its arguments use: " (cons d args))))))

		# the first dummy-clash of an unfolding in conversion x, or #false
		(define (conv-dummy-clash x deps)
			(cond
				((not (pair? x)) #f)
				((eq? (car x) ':sym) (conv-dummy-clash (cadr x) deps))
				((eq? (car x) ':unfold)
					(or (dummy-clash (list-ref x 1) (list-ref x 2) (list-ref x 3) deps) (conv-dummy-clash (list-ref x 4) deps)))
				(else (any (λ (y) (conv-dummy-clash y deps)) (cdr x)))))

		# (lhs . rhs) of conversion x, or a string saying what is wrong; dummy? says whether a
		# variable may be the dummy of an unfolding at the given sort, deps gives the bound
		# variables of a term
		(define (conv-sides c x dummy? deps)
			(cond
				((symbol? x) (cons x x))
				((not (and (pair? x) (list? x) (symbol? (car x)))) "not a conversion")
				((eq? (car x) ':sym)
					(if (= (length x) 2)
						(let ((s (conv-sides c (cadr x) dummy? deps))) (if (string? s) s (cons (cdr s) (car s))))
						"not a conversion"))
				((eq? (car x) ':unfold)
					(lets ((ok (and (= (length x) 5) (symbol? (list-ref x 1)) (list? (list-ref x 2)) (list? (list-ref x 3))))
							(d (and ok (list-ref x 1))) (args (and ok (list-ref x 2))) (dums (and ok (list-ref x 3)))
							(def (and ok (ctx-def c d)))
							(lhs (cons d args))
							(u (and def (unfold-at c d args dums)))
							(s (and u (conv-sides c (list-ref x 4) dummy? deps))))
						(cond
							((not ok) "not a conversion")
							((not u) (string-append "no definition to unfold at these arguments and dummies: " (symbol->string d)))
							((not (all (λ (vs) (and (symbol? (car vs)) (dummy? (car vs) (cdr vs)))) (zip cons dums (map cadr (caddr def)))))
								(string-append "a dummy of " (symbol->string d) " that is not a bound variable of its sort"))
							((not (= (length dums) (length (fold (λ (acc v) (if (memq v acc) acc (cons v acc))) '() dums))))
								(string-append "the same variable for 2 dummies of " (symbol->string d)))
							((dummy-clash d args dums deps) => (λ (m) m))
							((string? s) s)
							((not (equal? (car s) u)) (string-append "a wrong unfolding of " (symbol->string d)))
							(else (cons lhs (cdr s))))))
				(else
					(let loop ((xs (cdr x)) (ls '()) (rs '()))
						(if (null? xs)
							(cons (cons (car x) (reverse ls)) (cons (car x) (reverse rs)))
							(let ((s (conv-sides c (car xs) dummy? deps)))
								(if (string? s) s (loop (cdr xs) (cons (car s) ls) (cons (cdr s) rs)))))))))

		(define (rank c e)
			(if (unfoldable? c e) (ctx-rank c (car e)) 0))

		# where e1 and e2 part, as the store would find it: #false when they unify, else
		# (clash X PATH-IN-E1 Y PATH-IN-E2) or (occurs META PATH T PATH)
		(define (locate-clash c e1 e2)
			(define (deref x binds)
				(let ((b (and (meta-symbol? x) (get binds x #f))))
					(if b (deref b binds) x)))
			(define (occurs? m t binds)
				(let ((t (deref t binds)))
					(cond
						((eq? t m) #t)
						((pair? t) (any (λ (x) (occurs? m x binds)) (cdr t)))
						(else #f))))
			(let loop ((todo (list (list e1 '() e2 '()))) (binds empty))
				(if (null? todo)
					#f
					(lets ((px (list-ref (car todo) 1)) (py (list-ref (car todo) 3))
							(x (deref (list-ref (car todo) 0) binds))
							(y (deref (list-ref (car todo) 2) binds))
							(todo (cdr todo)))
						(cond
							((equal? x y) (loop todo binds))
							((meta-symbol? x)
								(if (occurs? x y binds) (list 'occurs x (reverse px) y (reverse py)) (loop todo (put binds x y))))
							((meta-symbol? y)
								(if (occurs? y x binds) (list 'occurs y (reverse py) x (reverse px)) (loop todo (put binds y x))))
							((and (pair? x) (pair? y) (eq? (car x) (car y)) (= (length x) (length y)))
								(loop
									(let args ((as (cdr x)) (bs (cdr y)) (i 1))
										(if (null? as)
											todo
											(cons (list (car as) (cons i px) (car bs) (cons i py)) (args (cdr as) (cdr bs) (+ i 1)))))
									binds))
							(else
								(let ((rx (rank c x)) (ry (rank c y)))
									(cond
										((> rx ry) (loop (cons (list (unfold-app c x) (cons (list 'unfold (car x)) px) y py) todo) binds))
										((> ry 0) (loop (cons (list x px (unfold-app c y) (cons (list 'unfold (car y)) py)) todo) binds))
										(else (list 'clash x (reverse px) y (reverse py)))))))))))))
