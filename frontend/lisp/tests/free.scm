# The machine of ../source/free.mm0, on top of that of ../source/eval.scm: all runs of the programs of free-cases.scm. Each has to have the
# ends that are written there, and where the eager run ends without an error it has to be the only end. The same with the arguments of
# a call side by side, a step of any of them at a time, and with rules that are wrong, of which each has to show
#   free.scm [SEED COUNT]: COUNT random programs besides, from SEED; 1 and 300 if not given
# Side by side are only programs with less than FEW states, and for the wrong rules those with less than 10 times that
(import (owl toplevel) (ya sys) (only (frontend lisp source reader) program) (only (frontend lisp source eval) start step behind one name)
	(only (frontend lisp expand program) expand-files) (only (frontend lisp expand print) print-program) (only (frontend lisp tests cases) written)
	(frontend lisp tests free-cases))

(define (sus e g) (ilist 12 e g))
(define (sus? v) (and (pair? v) (eq? (car v) 12)))
(define (pair-value? v) (and (pair? v) (eq? (car v) 2)))
(define (one? v) (and (pair-value? v) (equal? (cddr v) '(0 . 0))))
(define (typed? v) (and (pair? v) (eq? (car v) 11)))
(define false '(1 . 0))
(define utf8 (name "utf8"))
(define op-type (name "op"))
(define makers '(0 22))
(define of-list '(6 . 18))
(define apply-value '(5 . 2))

# -- free.mm0. The places where something looks at a suspension: (SUSPENSION . F), F putting a value there
(define (around f ps) (map (λ (p) (cons (car p) (λ (v) (f ((cdr p) v))))) ps))
(define (here v f) (if (sus? v) (list (cons v f)) '()))
(define (in-list l)
	(append (here l self)
		(if (pair-value? l) (append (here (cadr l) (λ (v) (ilist 2 v (cddr l)))) (around (λ (d) (ilist 2 (cadr l) d)) (in-list (cddr l)))) '())))
(define (in-args a)
	(append (in-list a)
		(if (and (one? a) (typed? (cadr a)) (equal? (cadr (cadr a)) utf8)) (here (cddr (cadr a)) (λ (v) (one (ilist 11 utf8 v)))) '())))
(define (in-call f a)
	(append
		(cond
			((and (equal? f of-list) (one? a)) (around one (in-list (cadr a))))
			((and (equal? f apply-value) (pair-value? a) (one? (cddr a))) (around (λ (l) (ilist 2 (cadr a) (one l))) (in-list (cadr (cddr a)))))
			(else '()))
		(if (eq? (car f) 6) (in-args a) '())))
(define (in-action v)
	(if (typed? v)
		(lets ((n (cadr v)) (x (cddr v)) (again (λ (x) (ilist 11 n x))))
			(append (here x again)
				(if (and (equal? n op-type) (pair-value? x))
					(append (here (cadr x) (λ (m) (again (ilist 2 m (cddr x))))) (around (λ (a) (again (ilist 2 (cadr x) a))) (in-args (cddr x))))
					'())))
		'()))
(define (frame k) (and (pair? k) (caar k)))
(define (looks s)
	(lets ((x (cadr s)) (y (cddr s)))
		(case (car s)
			((2) (append (here x (λ (v) (ilist 2 v y))) (around (λ (a) (ilist 2 x a (cdr y))) (in-call x (car y)))))
			((1) (if (and (eq? (frame y) 6) (one? x)) (around (λ (v) (ilist 1 (one v) y)) (in-action (cadr x))) '()))
			(else '()))))

(define (holds? a) (pair? (in-list a)))
(define (given s) (and (eq? (car s) 1) (one? (cadr s)) (cadr (cadr s))))
# MODE is the name of a wrong rule or something else
(define (early? s mode)
	(lets ((x (cadr s)) (y (cddr s)))
		(case (car s)
			((1)
				(or (and (sus? (given s)) (or (and (eq? (frame y) 1) (not (eq? mode 'test))) (and (eq? (frame y) 5) (not (eq? mode 'seq)))))
					(and (eq? (frame y) 6) (typed? (given s)) (equal? (cadr (given s)) op-type) (pair-value? (cddr (given s))) (holds? (cddr (cddr (given s)))))))
			((2) (and (eq? (car x) 6) (not (memv (cdr x) makers)) (not (eq? mode 'kind)) (holds? (car y))))
			(else #false))))
# a constant or a lambda, which gives a value in 1 step: only the mode `all` passes it as a suspension too, as that takes long
(define (at-once? e) (or (eq? (car e) 1) (eq? (car e) 2)))
(define (lazy s mode)
	(lets ((x (cadr s)) (y (cddr s)))
		(append
			(cond
				((and (eq? (car s) 0) (eq? (car x) 7) (or (eq? mode 'all) (not (at-once? (cadr x))))) (list (ilist 0 (cddr x) (car y) (cons 3 (sus (cadr x) (car y))) (cdr y))))
				((and (eq? (car s) 1) (sus? (given s))) (let ((v (given s))) (list (ilist 0 (cadr v) (cddr v) y))))
				((and (eq? (car s) 1) (eq? (frame y) 8))
					(lets ((r (cadar y)) (t (cddar y))) (map (λ (p) ((cdr p) (given s))) (filter (λ (p) (equal? (car p) r)) (looks t)))))
				(else '()))
			(map (λ (p) (let ((v (car p))) (ilist 0 (cadr v) (cddr v) (ilist 8 v s) 0))) (looks s)))))

# What follows a state is a list of `(EVENT . STATE)`; the event of an error of pure code is `error`, whatever its message
(define dead '(error . 0))

# -- Interleaving: the state (20 SLOTS . K) of a call, each slot (0 . STATE), an argument that is evaluated, or (1 . VALUE). What is left
# to evaluate may be passed as a suspension at any time. AFTER is `after` below
(define (slots e g) (if (eq? (car e) 7) (cons (ilist 0 0 (cadr e) g 0) (slots (cddr e) g)) '()))
(define (list-value l) (foldr (λ (x l) (ilist 2 (cdr x) l)) '(0 . 0) l))
(define (slot-steps after x world)
	(if (eq? (car x) 1) '()
		(let ((s (cdr x)))
			(append
				(if (and (eq? (car s) 0) (equal? (cdddr s) 0) (not (at-once? (cadr s)))) (list (cons 1 (sus (cadr s) (caddr s)))) '())
				(if (and (given s) (equal? (cddr s) 0)) (list (cons 1 (given s))) '())
				(if (and (eq? (car s) 1) (equal? (cddr s) 0) (not (sus? (given s))))
					(if (given s) '() (list #false))
					(map (λ (r) (and (not (eq? (car r) 'error)) (cons 0 (cdr r)))) (remove (λ (r) (equal? (car r) '(0 . 0))) (after s world 'together))))))))
(define (side-by-side after s world)
	(lets ((l (cadr s)) (k (cddr s)))
		(if (all (λ (x) (eq? (car x) 1)) l)
			(list (cons 0 (ilist 2 (cdar l) (list-value (cdr l)) k)))
			(let loop ((before '()) (l l))
				(if (null? l) '()
					(append
						(map (λ (x) (if x (cons 0 (ilist 20 (append (reverse before) (cons x (cdr l))) k)) dead)) (slot-steps after (car l) world))
						(loop (cons (car l) before) (cdr l))))))))

# -- Rules that are wrong: an arm of `#if` before the test; `eq?` that may see that 2 pairs are 1 object; and `test`, `kind` and `seq`
# above, which take a suspension for a value
(define (wrong s mode)
	(lets ((x (cadr s)) (y (cddr s)))
		(cond
			((and (eq? mode 'arm) (eq? (car s) 0) (eq? (car x) 4)) 
				(list (ilist 0 (caddr x) (car y) (ilist 5 (cadr x) (car y)) (ilist 1 (caddr x) (cdddr x) (car y)) (cdr y))))
			((and (eq? mode 'place) (eq? (car s) 2) (equal? x '(6 . 5)) (pair-value? (car y)) (pair-value? (cadr (car y))) (equal? (cadr (car y)) (cadr (cddr (car y)))))
				(list (ilist 1 (one '(7 . 0)) (cdr y))))
			(else '()))))

(define (after s world mode)
	(cond
		((eq? (car s) 20) (side-by-side after s world))
		((and (eq? mode 'together) (eq? (car s) 0) (eq? (caadr s) 5)) (list (cons 0 (ilist 20 (slots (cdr (cadr s)) (caddr s)) (cdddr s)))))
		(else
			(lets ((own (if (or (early? s mode) (and (eq? (car s) 1) (eq? (frame (cddr s)) 8))) #false (step s world)))
					(own (cond ((not own) '()) ((and (eq? (car s) 2) (equal? (cdr own) 0)) (list dead)) (else (list own))))
					(all (if (eq? mode 'eager) own (append own (map (λ (t) (cons 0 t)) (append (lazy s mode) (wrong s mode)))))))
				(if (null? all) (list dead) all)))))

# -- All runs. A node is (EVENTS WORLD . STATE), the events the last first
# 24 bits, as a map looks for its keys with `eq?`
(define (mix h x) (band (+ (* h 31) x) 16777215))
(define (hash x)
	(car (let loop ((x x) (h 7) (n 400))
		(cond
			((= n 0) (cons h 0))
			((pair? x) (lets ((r (loop (car x) (mix h 3) (- n 1)))) (loop (cdr x) (car r) (cdr r))))
			((number? x) (cons (mix h (band x 65535)) (- n 1)))
			(else (cons (mix h 5) (- n 1)))))))
(define (mark-of seen h node) (let loop ((l (get seen h '()))) (cond ((null? l) #false) ((equal? (caar l) node) (cdar l)) (else (loop (cdr l))))))
(define (add x l) (if (mem equal? l x) l (cons x l)))
(define (next node r) (let ((e (car r))) (ilist (if (equal? e 0) (car node) (cons e (car node))) (behind (cadr node) e) (cdr r))))
# whether each run without an end passes such a state again and again
(define (on-loops? s) (or (eq? (car s) 20) (and (eq? (car s) 2) (eq? (caadr s) 3))))
# (ENDS . COUNT): the ends of all runs, `more` for one that is too long to follow; a run that comes back to a node never ends. Nodes
# with 1 next one are not kept
(define (ends-of e world mode limit)
	(define (visit node seen ends n)
		(let ((s (cddr node)))
			(cond
				((equal? s 0) (values seen (add (car node) ends) n))
				((> n limit) (values seen (add '(more) ends) n))
				(else
					(let ((l (after s (cadr node) mode)))
						(if (and (null? (cdr l)) (not (on-loops? s)))
							(visit (next node (car l)) seen ends (+ n 1))
							(lets ((h (hash node)) (mark (mark-of seen h node)))
								(cond
									((eq? mark 'done) (values seen ends n))
									((eq? mark 'open) (values seen (add (cons 'endless (car node)) ends) n))
									(else
										(let loop ((l l) (seen (put seen h (cons (cons node 'open) (get seen h '())))) (ends ends) (n (+ n 1)))
											(if (null? l)
												(values (put seen h (map (λ (p) (if (equal? (car p) node) (cons node 'done) p)) (get seen h '()))) ends n)
												(lets ((seen ends n (visit (next node (car l)) seen ends n)))
													(loop (cdr l) seen ends n)))))))))))))
	(lets ((seen ends n (visit (ilist '() world (start e)) empty '() 0)))
		(cons ends n)))

# -- An end as it stands in free-cases.scm: what was written, `<` and what was read, then `.` for a good end, `#` for `fail`, `!` for an
# error of pure code, `~` for a run that never ends
(define (show events)
	(foldr str ""
		(map
			(λ (e)
				(cond
					((eq? e 'error) "!") ((eq? e 'endless) "~") ((eq? e 'more) "?") ((equal? e '(0 . 0)) ".") ((eq? (car e) 1) "#")
					((eq? (car e) 2) (bytes->string (cdddr e))) ((eq? (car e) 3) (str "<" (bytes->string (cddr e)))) (else "<!")))
			(reverse events))))
(define (shown r) (sort string<? (map show (car r))))
(define (settled? s) (not (or (has? (string->list s) #\!) (has? (string->list s) #\~))))
# whether all ENDS but those cut off begin with what the eager run did before it failed or went on forever; the whole of a good run
(define (led? one ends)
	(let ((before (if (settled? one) one (substring one 0 (- (string-length one) 1)))))
		(all (λ (x) (or (equal? x "?") (and (<= (string-length before) (string-length x)) (equal? before (substring x 0 (string-length before)))))) ends)))

# -- Random programs: an expression of the kind WANT, with now and then an error, a loop or another kind
(define (stir s k) (modulo (+ (* (+ s k 1) 6364136223846793005) 1442695040888963407) 18446744073709551616))
(define kinds '(int bool list fun act typed))
(define (random s d env want)
	(define (r k n) (modulo (quotient (stir s k) 4294967296) n))
	(define (pick k l) (list-ref l (r k (length l))))
	(define (sub k env want) (random (stir s (+ 100 k)) (- d 1) env want))
	(define (leaf)
		(let ((l (map car (filter (λ (b) (eq? (cdr b) want)) env))))
			(if (and (pair? l) (< 0 (r 2 4))) (pick 3 l)
				(pick 3
					(case want
						((int) '(0 1 2 536870912)) ((bool) '(#t #f)) ((list) '('() '(1) '(a 2))) ((fun) '(car (lambda (z) z) (lambda (z) (cons z z))))
						((typed) '((typed 'a 1))) (else '((typed 'op '(write #u8(65))) (typed 'op '(write #u8(66))) (typed 'pure 0) (typed 'op '(read 1)) (typed 'op '(fail "f")))))))))
	(cond
		((= (r 1 25) 0) (pick 4 '((car 5) (error "e") (5 1) (letrec ((loop (lambda () (loop)))) (loop)))))
		((= (r 5 25) 0) (random (stir s 99) d env (pick 6 kinds)))
		((eq? want 'any) (random (stir s 98) d env (pick 6 kinds)))
		((= d 0) (leaf))
		((= (r 7 4) 0)
			(lets ((x (pick 8 '(x y))) (t (pick 9 kinds)))
				(list (list 'lambda (list x) (sub 0 (cons (cons x t) (remove (λ (b) (eq? (car b) x)) env)) want)) (sub 1 env t))))
		((= (r 7 12) 1) (list 'if (sub 0 env 'bool) (sub 1 env want) (sub 2 env want)))
		((= (r 7 12) 2) (list 'begin (sub 0 env 'any) (sub 1 env want)))
		((= (r 7 12) 3) (list 'apply (list 'lambda '(x . y) (sub 0 (ilist '(x . int) '(y . list) env) want)) (list 'cons (sub 1 env 'int) (sub 2 env 'list))))
		((= (r 7 12) 5) (list (list 'lambda '(y) (sub 0 (cons '(y . list) env) want)) (list 'cons (sub 1 env 'any) (sub 2 env 'any))))
		(else
			(case want
				((int) (pick 10 (list (list '+ (sub 0 env 'int) (sub 1 env 'int)) (list '- (sub 0 env 'int) (sub 1 env 'int)) (list 'car (sub 0 env 'list)) (list 'inner (sub 0 env 'typed)))))
				((bool) (pick 10 (list (list 'eq? (sub 0 env 'any) (sub 1 env 'any)) (list (pick 11 '(null? pair? integer? procedure? typed?)) (sub 0 env 'any)) (list '< (sub 0 env 'int) (sub 1 env 'int)))))
				((list) (pick 10 (list (list 'cons (sub 0 env 'any) (sub 1 env 'list)) (list 'cdr (sub 0 env 'list)))))
				((fun) (list 'lambda '(z) (sub 0 (cons '(z . int) env) 'any)))
				((typed) (list 'typed ''a (sub 0 env 'any)))
				(else
					(pick 10
						(list (list 'typed ''bind (list 'cons (sub 0 env 'act) (list 'lambda '(z) (sub 1 env 'act)))) (list 'typed ''bind (list 'cons (list 'typed ''pure (sub 0 env 'int)) (list 'lambda '(z) (sub 1 (cons '(z . int) env) 'act))))
							(list 'typed ''op (list 'cons ''write (list 'cons (list 'list->bytevector (list 'cons 67 (sub 0 env 'list))) ''()))) (list 'typed ''pure (sub 0 env 'any)))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (few 300) (limit 200000) (random-limit 2000) (fs (sys-fs sys))
			(seed (if (null? args) 1 (string->number (car args) 10))) (random-count (if (null? args) 300(string->number (cadr args) 10)))
			(library (map (λ (f) (cons f (string->bytes (read-file-string fs f)))) '("frontend/lisp/library/list.scm" "frontend/lisp/library/io.scm"))))
		(define (compiled c)
			(program (string->bytes (print-program (expand-files (append library (list (cons "case" (string->bytes
				(foldr (λ (d t) (str (written d) "\n" t)) "" (append (cddr c) (list (list 'define 'main (cadr c)))))))))) #true))))
		# (EXPRESSION ENDS INPUT MAIN DEFINITION ...)
		(define programs (map (λ (c) (cons (compiled (cdr c)) c)) cases))
		(define (ends p mode) (ends-of (car p) (cons (caddr p) '()) mode limit))
		# what is wrong with P by the ends L, #f for nothing
		(define (bad p l)
			(let ((want (cadr p)))
				(cond
					((not (mem equal? l (car want))) "the eager run is not allowed")
					((and (settled? (car want)) (not (equal? l (list (car want))))) "it has not only the end of the eager run")
					((not (led? (car want) l)) "a run leaves the eager one before that fails")
					((not (equal? l (sort string<? want))) "the ends differ")
					(else #false))))
		(define (tell p what l) (debug-print (str what ": " (written (cadddr p)) " " (map written (cddddr p)) ": " l)))
		(define (checked p mode)
			(lets ((r (ends p mode)) (l (shown r)) (b (bad p l)))
				(if b (tell p (str mode ": " b) l))
				(cons b (cdr r))))
		(define (count rs) (length (filter car rs)))
		(define eager (map (λ (p) (let ((l (shown (ends p 'eager)))) (if (equal? l (list (car (cadr p)))) 0 (begin (tell p "the eager run ends otherwise" l) 1)))) programs))
		(define free (map (λ (p) (checked p 'free)) programs))
		# those with few runs, for what takes longer
		(define (below n) (map cdr (filter (λ (x) (< (cdar x) n)) (zip cons free programs))))
		(define small (below few))
		(define middle (below (* 10 few)))
		(define together (map (λ (p) (checked p 'together)) small))
		(define all-of-them (map (λ (p) (checked p 'all)) small))
		# by LE4.2 alone, and by the ends that are written
		(define (caught mode)
			(let ((bs (filter self (map (λ (p) (bad p (shown (ends p mode)))) middle))))
				(debug-print (str "the wrong rule " mode ": " (length (filter (λ (b) (equal? b "it has not only the end of the eager run")) bs)) " programs break the theorem, " (length bs) " differ"))
				(null? bs)))
		(define missed (filter caught '(test kind arm place seq)))
		(define failed (+ (+ (fold + 0 eager) (count all-of-them)) (+ (count free) (count together))))
		(debug-print (str "free: " (length programs) " programs, " (length (filter (λ (p) (settled? (car (cadr p)))) programs)) " with a good eager run, "
			(fold + 0 (map cdr free)) " states; " (length small) " of them with suspended constants, " (fold + 0 (map cdr all-of-them)) " states, and with arguments side by side, "
			(fold + 0 (map cdr together))))
		(if (or (< 0 failed) (pair? missed)) (error "free: wrong:" (list failed 'missed missed)))
		# random ones, as far as RANDOM-LIMIT states show their ends, and side by side those with few states
		(define (at-random i good cut)
			(lets ((e (random (stir seed i) (+ 1 (modulo i 3)) '() 'act)) (p (compiled (list '() e))) (ends (λ (mode) (ends-of p '(((49) (50)) . ()) mode random-limit)))
					(one (shown (ends 'eager))) (good? (settled? (car one))) (r (ends 'free)) (l (shown r)) (cut? (mem equal? l "?")))
				(define (right? l)
					(let ((known (remove (λ (x) (equal? x "?")) l)))
						(cond ((equal? one '("?")) #true) (good? (all (λ (x) (equal? x (car one))) known)) (else (and (led? (car one) l) (or (mem equal? l "?") (mem equal? l (car one))))))))
				(if (not (and (right? l) (or (< few (cdr r)) (let ((t (shown (ends 'together)))) (and (right? t) (or (mem equal? t "?") (equal? t l)))))))
					(error "free: random:" (list (written e) 'eager one 'free l)))
				(values (if good? (+ good 1) good) (if cut? (+ cut 1) cut))))
		(let loop ((i 0) (good 0) (cut 0))
			(if (= i random-count)
				(debug-print (str random-count " random programs, " good " with a good eager run, " cut " with more than " random-limit " states"))
				(lets ((good cut (at-random i good cut))) (loop (+ i 1) good cut))))
		# a rewrite is allowed if what it gives has no end that is not one of what it takes
		(define (ends-now e) (shown (ends-of (compiled (list '() e)) '(() . ()) 'free limit)))
		(define (allowed? p) (let ((l (ends-now (car p)))) (all (λ (x) (and (not (equal? x "?")) (mem equal? l x))) (ends-now (cadr p)))))
		(for-each
			(λ (r)
				(let ((bad (remove allowed? (cddr r))))
					(debug-print (str "the rewrite " (car r) ": " (length (cddr r)) " programs, " (length bad) " not allowed"))
					(if (not (eq? (null? bad) (eq? (cadr r) 'right))) (error "free: the rewrite:" (cons (car r) (map written bad))))))
			rewrites)
		(debug-print "free: OK")
		0))
