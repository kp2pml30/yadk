# The reader of texts (frontend/sx/text) against the reader of checked programs (frontend/sx/source/read.scm): for each program
# its text, joined with that of its deps, gives the same functions, up to the numbers of functions, constructors and variables.
# `main` calls every function, so none is left out. A program with function parameters has to be refused for the `->` of their
# types, which is no datum of a text, and another one with `sx-equal?` as a program
# Usage: ya-elab -I . THIS FILE NAME [FILE NAME ...]: NAME is a `define-sx` in FILE, by its path from the root

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend sx source read) (frontend sx source eval) (frontend sx text read)
	(frontend sx text program) (frontend sx text join))

(define (sx-list l) (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil l))
(define (octets s) (string->bytes s))

# -- S is (FUNCTIONS CONSTRUCTORS), the pairs of numbers found equal, or #false after a difference

(define (pair-up l a b)
	(let ((p (assoc a l)) (q (find (λ (p) (equal? (cdr p) b)) l)))
		(cond ((and (not p) (not q)) (cons (cons a b) l)) ((and p q (equal? (cdr p) b) (equal? (car q) a)) l) (else #false))))
(define (same-function s a b) (let ((l (and s (pair-up (car s) a b)))) (and l (list l (cadr s)))))
(define (same-tag s a b) (let ((l (and s (pair-up (cadr s) a b)))) (and l (list (car s) l))))
(define (same-variable? env a b)
	(let ((p (find (λ (p) (or (equal? (car p) a) (equal? (cdr p) b))) env))) (and p (equal? (car p) a) (equal? (cdr p) b))))
# to (values ENV S)
(define (same-pattern a b env s)
	(cond
		((not s) (values env s))
		((or (symbol? a) (symbol? b)) (values env (and (eq? a b) s)))
		((not (eq? (car a) (car b))) (values env #false))
		((eq? (car a) 'pVar) (values (cons (cons (cadr a) (cadr b)) env) s))
		((eq? (car a) 'pCon) (same-pattern (caddr a) (caddr b) env (same-tag s (cadr a) (cadr b))))
		(else (lets ((env s (same-pattern (cadr a) (cadr b) env s))) (same-pattern (caddr a) (caddr b) env s)))))
(define (nth-of spine j) (if (eq? j 'Z) (cadr spine) (nth-of (caddr spine) (number->nat (- (nat->number j) 1)))))
(define (count spine) (if (symbol? spine) 0 (+ 1 (count (caddr spine)))))
(define (same a b env s)
	(cond
		((not s) s)
		((or (symbol? a) (symbol? b)) (and (eq? a b) s))
		((not (eq? (car a) (car b))) #false)
		(else
			(case (car a)
				((eVar) (and (same-variable? env (cadr a) (cadr b)) s))
				((eLet) (same (cadddr a) (cadddr b) (cons (cons (cadr a) (cadr b)) env) (same (caddr a) (caddr b) env s)))
				((eCon) (same (caddr a) (caddr b) env (same-tag s (cadr a) (cadr b))))
				((eCall) (same (caddr a) (caddr b) env (same-function s (cadr a) (cadr b))))
				((eArg) (same (caddr a) (caddr b) env (same (cadr a) (cadr b) env s)))
				((eMatch)
					(let ((rows (from-list (caddr a))) (others (from-list (caddr b))))
						(if (not (and (= (length rows) (length others)) (= (count (cadddr a)) (count (cadddr b))))) #false
							(fold
								(λ (s rs)
									(lets ((r (car rs)) (o (cdr rs)) (env s (same-pattern (cadr r) (cadr o) env s)))
										(and s (equal? (caddr r) (caddr o)) (same (nth-of (cadddr a) (caddr r)) (nth-of (cadddr b) (caddr o)) env s))))
								(same (cadr a) (cadr b) env s) (zip cons rows others)))))
				(else #false)))))
# the number of functions if programs P and Q, lists, are the same from function I of P and J of Q on, else #false
(define (same-programs p q i j)
	(define (fun l n) (list-ref l (nat->number n)))
	(let loop ((s (list (list (cons i j)) '())) (done '()))
		(let ((next (and s (find (λ (f) (not (member f done))) (car s)))))
			(cond
				((not s) #false)
				((not next) (length done))
				(else
					(lets ((f (fun p (car next))) (g (fun q (cdr next))) (env s (same-pattern (cadr f) (cadr g) '() s)))
						(loop (same (caddr f) (caddr g) env s) (cons next done))))))))

# -- The programs

(define (cores c) (if (pair? c) (cons c (foldr append '() (map cores c))) '()))
(define (equal-in? f) (any (λ (c) (eq? (car c) 'equal)) (cores (sx-fn-body f))))
(define (arrow-in? x) (or (eq? x '->) (and (pair? x) (or (arrow-in? (car x)) (arrow-in? (cdr x))))))
(define (args f of) (map (λ (_) of) (sx-fn-params f)))
# a `main` of the program itself is `own-main` here
(define (rename-main l)
	(let ((main (octets "(main")))
		(let loop ((l l))
			(cond
				((null? l) l)
				((and (>= (length (take l 5)) 5) (equal? (take l 5) main)) (append (octets "(own-main") (loop (drop l 5))))
				(else (cons (car l) (loop (cdr l))))))))

(define (main sys)
	(define (say . l) (write-stdout sys (string-append (foldr string-append "" (map (λ (x) (if (string? x) x (str x))) l)) "\n")))
	(define (check file name)
		(lets ((text (rename-main (sx-join (sys-fs sys) '("." "elab/tests/sx") file name)))
				(data (force-ll (read-ll (list->string text))))
				(fns (sx-program-fns (sx-checked '() data)))
				(calls (foldr (λ (f r) (list 'Cons (list 'unquote (cons (sx-fn-name f) (args f 'input))) r)) 'Nil fns))
				(all (append text (octets (str (list 'define-fn '(main (input Input)) 'Output (list 'quasiquote calls))))))
				(d (rd-text (sx-list all))))
			(lets ((q (if (eq? d 'None) d (ex-program (cadr d))))
					(step (cond ((eq? d 'None) 'datums) ((eq? q 'None) 'program) (else #false)))
					(want (cond ((arrow-in? data) 'datums) ((any equal-in? fns) 'program) (else #false))))
				(cond
					((not (eq? step want)) (error "sx-text: the step that refuses: " (list name 'wants want 'gets step)))
					(step (say name ": refused, " step ": it has " (if (eq? step 'datums) "->" "sx-equal?")))
					(else
						(lets ((body (foldr (λ (f r) (list 'con 'Cons (cons 'call (cons (sx-fn-name f) (args f '(var input)))) r)) '(con Nil) fns))
								(m (list 'fn 'main '() '((input Input)) 'Output '() body #false))
								(want (sx-source-of (list 'sx-program '() '() (cons m fns) '()) 'main))
								(got (from-list (cadr q)))
								(n (same-programs (from-list want) got 'Z (cadr (caddr (car got))))))
							(if (not n) (error "sx-text: another program:" name))
							(if (not (= n (+ 1 (length fns)))) (error "sx-text: functions not compared:" name))
							(say name ": OK, " (length all) " octets, " n " functions")))))))
	(let loop ((l (cdr (command-line sys))))
		(if (null? l) 0 (begin (check (car l) (string->symbol (cadr l))) (loop (cddr l))))))
