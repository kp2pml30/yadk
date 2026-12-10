# Conversions on S-expression terms, no store: the store unfolds silently, so the conversions of an
# elaborated proof are rebuilt here once its metavariables are resolved (ELABORATOR.md ER2).
# A conversion has MMU's shape: a term (reflexive, or congruence through its arguments),
# (:sym C), or (:unfold D ARGS () C) where D ARGS unfolds to the left side of C. conversion
# follows mm0-rs's unify: the later declared side unfolds first, a definition unfolds before a term
# constant, and an app of a definition unfolds on the right as (:sym (:unfold ...)).
# locate-clash follows the store's unify instead (ya/store.scm), with ?i symbols as metavariables,
# to say where 2 statements part: paths of argument indices, (unfold D) entering an unfolding

(define-library (core conv)
	(import (owl toplevel) (core context) (mm0 env))
	(export subst unfold-app conversion conv-sides locate-clash)
	(begin
		# e with variables replaced through sub, an ff
		(define (subst e sub)
			(if (symbol? e)
				(get sub e e)
				(cons (car e) (map (λ (x) (subst x sub)) (cdr e)))))

		# the value of the definition at the head of app e with its arguments, or #false
		(define (unfold-app c e)
			(let ((d (and (pair? e) (ctx-def c (car e)))))
				(and d (cadr d)
					(subst (cadr d)
						(fold (λ (sub bx) (put sub (binder-name (car bx)) (cdr bx))) empty (zip cons (car d) (cdr e)))))))

		(define (unfoldable? c e) (and (pair? e) (let ((d (ctx-def c (car e)))) (and d (cadr d)))))

		# a conversion e1 = e2, #false when they are equal, or 'fail
		(define (conversion c e1 e2)
			(define (unfold e other)
				(let* ((u (unfold-app c e)) (inner (conversion c u other)))
					(if (eq? inner 'fail) 'fail (list ':unfold (car e) (cdr e) '() (or inner u)))))
			(define (sym x) (if (eq? x 'fail) 'fail (list ':sym x)))
			(cond
				((equal? e1 e2) #f)
				((or (symbol? e1) (symbol? e2)) 'fail)
				((eq? (car e1) (car e2))
					(if (not (= (length e1) (length e2)))
						'fail
						(let loop ((as (cdr e1)) (bs (cdr e2)) (out '()) (any #f))
							(if (null? as)
								(and any (cons (car e1) (reverse out)))
								(let ((x (conversion c (car as) (car bs))))
									(if (eq? x 'fail) 'fail (loop (cdr as) (cdr bs) (cons (or x (car as)) out) (or any x))))))))
				(else
					(let ((d1 (unfoldable? c e1)) (d2 (unfoldable? c e2)))
						(cond
							((and d2 (< (ctx-head c (car e1)) (ctx-head c (car e2)))) (sym (unfold e2 e1)))
							(d1 (unfold e1 e2))
							(d2 (sym (unfold e2 e1)))
							(else 'fail))))))

		# (lhs . rhs) of conversion x, or a string saying what is wrong
		(define (conv-sides c x)
			(cond
				((symbol? x) (cons x x))
				((not (and (pair? x) (list? x) (symbol? (car x)))) "not a conversion")
				((eq? (car x) ':sym)
					(if (= (length x) 2)
						(let ((s (conv-sides c (cadr x)))) (if (string? s) s (cons (cdr s) (car s))))
						"not a conversion"))
				((eq? (car x) ':unfold)
					(lets ((ok (and (= (length x) 5) (symbol? (list-ref x 1)) (list? (list-ref x 2))))
							(d (and ok (list-ref x 1))) (args (and ok (list-ref x 2)))
							(def (and ok (ctx-def c d)))
							(lhs (cons d args))
							(u (and def (= (length args) (length (car def))) (unfold-app c lhs)))
							(s (and u (conv-sides c (list-ref x 4)))))
						(cond
							((not ok) "not a conversion")
							((not (null? (list-ref x 3))) "an unfolding with dummies")
							((not u) (string-append "no definition to unfold at these arguments: " (symbol->string d)))
							((string? s) s)
							((not (equal? (car s) u)) (string-append "a wrong unfolding of " (symbol->string d)))
							(else (cons lhs (cdr s))))))
				(else
					(let loop ((xs (cdr x)) (ls '()) (rs '()))
						(if (null? xs)
							(cons (cons (car x) (reverse ls)) (cons (car x) (reverse rs)))
							(let ((s (conv-sides c (car xs))))
								(if (string? s) s (loop (cdr xs) (cons (car s) ls) (cons (cdr s) rs)))))))))

		(define (rank c e)
			(if (unfoldable? c e) (ctx-head c (car e)) 0))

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
