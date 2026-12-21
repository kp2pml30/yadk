# A checked SX program (bootstrap/sx/lang/sx) to the compiler's input (frontend/sx/core). Untrusted:
#   (sx-core P F)     the functions that F reaches, F first, as a value of type `CProg`; F takes 1 value
#   (core-octets C K) that value as the octets that `sxc-main` reads, for an arena of 2^K octets
#   (core-counts C)   the numbers of its functions, continuations, terms and constants
# A function is made once per function its parameters stand for. Its body becomes code over numbered variables, with the
# steps of a match, a join for what goes on after one, and a call's continuation in place; then joins and continuations
# become functions of their own, and variables get the cells they live in. Whatever saves a step of the compiler or an
# octet of its output is done here, where it costs no proof

(define-library (frontend sx lift)
	(import (owl toplevel) (owl ff) (bootstrap sx lang sx))
	(export sx-core core-octets core-counts)
	(begin
		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))
		(define (to-list l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))
		(define num number->nat)
		(define (position x l) (let loop ((l l) (i 0)) (cond ((null? l) #false) ((equal? (car l) x) i) (else (loop (cdr l) (+ i 1))))))
		(define (cup a b) (foldr (λ (x r) (if (memv x r) r (cons x r))) b a))
		(define (minus a b) (filter (λ (x) (not (memv x b))) a))

		# --Constructors: the numbers of frontend/sx/core.scm, then the others in the order of the program's types

		(define fixed '((False . 0) (True . 1) (Z . 2) (B0 . 3) (B1 . 4) (Nil . 5) (Cons . 6) (ok . 7) (err . 8)))
		(define (constructors p)
			(let ((heads (append-map (λ (q) (append-map (λ (t) (map car (sx-type-shapes t))) (sx-program-types q)))
						(append (sx-program-deps p) (list p)))))
				(fold (λ (all h) (if (assq h all) all (append all (list (cons h (length all)))))) fixed heads)))

		# --Code. Variables are integers, KEY names a function and D is a closed core term
		#   (ret X) (tail KEY XS) (call X KEY XS E) (con X TAG XS E) (lit X D E) (get X Y I E) (tag G Y E) (is G TAG A B)
		#   (join J XS B A): A, in which (go J YS) is B with YS for XS

		# after joins and continuations are lifted there is also (ccall KEY XS NAME YS), which goes on in the function NAME
		# with the value and YS, and there is no `call`, `join` or `go`

		# the last part of a step: `call`, `con`, `get`, `lit` or `tag`
		(define (rest e) (list-ref e (- (length e) 1)))
		(define (with-rest e r) (append (take e (- (length e) 1)) (list r)))
		# the variables a step reads
		(define (reads e)
			(case (car e)
				((call con) (cadddr e))
				((get tag) (list (caddr e)))
				(else '())))
		(define (free e)
			(case (car e)
				((ret) (cdr e))
				((tail go) (cup (caddr e) '()))
				((ccall) (cup (caddr e) (cup (list-ref e 4) '())))
				((is) (cup (list (cadr e)) (cup (free (cadddr e)) (free (list-ref e 4)))))
				((join) (cup (minus (free (cadddr e)) (caddr e)) (free (list-ref e 4))))
				(else (cup (reads e) (minus (free (rest e)) (list (cadr e)))))))

		# M maps variables to variables
		(define (rename e m)
			(define (v x) (let ((p (assv x m))) (if p (cdr p) x)))
			(define (r e) (rename e m))
			(case (car e)
				((ret) (list 'ret (v (cadr e))))
				((tail go) (list (car e) (cadr e) (map v (caddr e))))
				((call con) (list (car e) (cadr e) (caddr e) (map v (cadddr e)) (r (list-ref e 4))))
				((lit) (list 'lit (cadr e) (caddr e) (r (cadddr e))))
				((get) (list 'get (cadr e) (v (caddr e)) (cadddr e) (r (list-ref e 4))))
				((tag) (list 'tag (cadr e) (v (caddr e)) (r (cadddr e))))
				((is) (list 'is (v (cadr e)) (caddr e) (r (cadddr e)) (r (list-ref e 4))))
				(else (list 'join (cadr e) (caddr e) (r (cadddr e)) (r (list-ref e 4))))))

		(define (jumps e j)
			(case (car e)
				((go) (if (eqv? (cadr e) j) 1 0))
				((ret tail) 0)
				((is join) (+ (jumps (cadddr e) j) (jumps (list-ref e 4) j)))
				(else (jumps (rest e) j))))
		# E with (go J YS) replaced by B
		(define (inline e j xs b)
			(define (r e) (inline e j xs b))
			(case (car e)
				((go) (if (eqv? (cadr e) j) (rename b (zip cons xs (caddr e))) e))
				((ret tail) e)
				((is join) (append (take e 3) (list (r (cadddr e)) (r (list-ref e 4)))))
				(else (with-rest e (r (rest e))))))

		# the step S, which binds x and does nothing else, before E in place of its rest: left out if x is not used, and in
		# the only case of a test that uses it if there is one
		(define (step s x e)
			(define (sunk e)
				(case (car e)
					((is)
						(let ((a (memv x (free (cadddr e)))) (b (memv x (free (list-ref e 4)))))
							(cond
								((eqv? (cadr e) x) #false)
								((and a b) #false)
								(a (list 'is (cadr e) (caddr e) (step s x (cadddr e)) (list-ref e 4)))
								(else (list 'is (cadr e) (caddr e) (cadddr e) (step s x (list-ref e 4)))))))
					((lit get tag con) (and (not (memv x (reads e))) (let ((r (sunk (rest e)))) (and r (with-rest e r)))))
					(else #false)))
			(if (memv x (free e)) (or (sunk e) (with-rest s e)) e))

		(define (short? e) (or (memq (car e) '(ret go)) (and (eq? (car e) 'lit) (memq (car (cadddr e)) '(ret go)))))
		(define (simple e)
			(case (car e)
				((ret tail go) e)
				((call) (with-rest e (simple (rest e))))
				((con get lit tag) (step e (cadr e) (simple (rest e))))
				((is) (list 'is (cadr e) (caddr e) (simple (cadddr e)) (simple (list-ref e 4))))
				(else
					(let* ((j (cadr e)) (b (simple (cadddr e))) (a (simple (list-ref e 4))) (n (jumps a j)))
						(cond
							((= n 0) a)
							# a step can go further into the tests now
							((or (= n 1) (short? b)) (simple (inline a j (caddr e) b)))
							(else (list 'join j (caddr e) b a)))))))

		# --Core expressions to code. ENV is ((X . VARIABLE) ...), FS ((FUNCTION-PARAMETER . KEY) ...), N the next variable or
		# join. K takes a variable and N and gives the code after it, or is #false at the end of a function

		(define (constant? c) (and (eq? (car c) 'con) (all constant? (cddr c))))
		(define (pat-vars p)
			(case (car p)
				((pvar) (list (cadr p)))
				((pcon) (append-map pat-vars (cddr p)))
				((por) (pat-vars (cadr p)))
				(else '())))
		(define (function-param? p) (and (pair? (cadr p)) (eq? (car (cadr p)) '->)))

		# a row of a match: ((VARIABLE . PATTERN) ...) to hold, the first of them tested first, the variables bound, the arm
		(define (rows-of cols binds arm)
			(let loop ((cs cols) (done '()) (binds binds))
				(if (null? cs) (list (list (reverse done) binds arm))
					(let ((x (car (car cs))) (p (cdr (car cs))))
						(case (car p)
							((pany) (loop (cdr cs) done binds))
							((pvar) (loop (cdr cs) done (cons (cons (cadr p) x) binds)))
							((por) (append-map (λ (q) (rows-of (append (reverse done) (cons (cons x q) (cdr cs))) binds arm)) (cdr p)))
							(else (loop (cdr cs) (cons (car cs) done) binds)))))))
		# ARMS maps an arm to its join and variables, TAGS a variable to that of its tag
		(define (match-code rows arms tags n)
			(lets ((row (car rows)) (cols (car row)))
				(if (null? cols)
					(let ((arm (list-ref arms (caddr row))))
						(values (list 'go (car arm) (map (λ (v) (cdr (assq v (cadr row)))) (cdr arm))) n))
					(lets ((x (car (car cols))) (head (cadr (cdr (car cols)))) (k (length (cddr (cdr (car cols)))))
							(fields (iota n 1 (+ n k))) (n (+ n k))
							(col (λ (r) (assv x (car r))))
							(yes
								(append-map
									(λ (r)
										(let ((c (col r)))
											(cond
												((not c) (list r))
												((eq? (cadr (cdr c)) head)
													(rows-of (append (zip cons fields (cddr (cdr c))) (remove (λ (d) (eq? d c)) (car r))) (cadr r) (caddr r)))
												(else '()))))
									rows))
							(no (filter (λ (r) (let ((c (col r))) (not (and c (eq? (cadr (cdr c)) head))))) rows))
							(a n (match-code yes arms tags n))
							(a (foldr (λ (f a) (list 'get f x (- f (car fields)) a)) a fields)))
						(if (null? no) (values a n)
							(let ((g (assv x tags)))
								(if g
									(lets ((b n (match-code no arms tags n))) (values (list 'is (cdr g) head a b) n))
									(lets ((b m (match-code no arms (cons (cons x n) tags) (+ n 1))))
										(values (list 'tag n x (list 'is n head a b)) m)))))))))

		(define (coder fn-of)
			(define (done x n k) (if k (k x n) (values (list 'ret x) n)))
			(define (code c env fs n k)
				(case (car c)
					((var) (done (cdr (assq (cadr c) env)) n k))
					((con)
						(if (constant? c)
							(lets ((e m (done n (+ n 1) k))) (values (list 'lit n c e) m))
							(codes (cddr c) env fs n
								(λ (xs n) (lets ((e m (done n (+ n 1) k))) (values (list 'con n (cadr c) xs e) m))))))
					((call)
						(let ((params (sx-fn-params (fn-of (cadr c)))))
							(call
								(cons (cadr c)
									(filter pair?
										(zip (λ (p a) (and (function-param? p) (cons (car p) (if (eq? (car a) 'fn) (list (cadr a)) (cdr (assq (cadr a) fs))))))
											params (cddr c))))
								(filter (λ (a) a) (zip (λ (p a) (and (not (function-param? p)) a)) params (cddr c))) env fs n k)))
					((pcall) (call (cdr (assq (cadr c) fs)) (cddr c) env fs n k))
					((equal) (call '(=) (cdr c) env fs n k))
					((let) (code (list-ref c 3) env fs n (λ (x n) (code (list-ref c 4) (cons (cons (cadr c) x) env) fs n k))))
					((if)
						(code (list 'match (cadr c) 'Bool (list '(pcon True) (caddr c)) (list '(pany) (cadddr c))) env fs n k))
					((match)
						(code (cadr c) env fs n
							(λ (x n)
								(if k
									(lets ((b m (k n (+ n 2))) (a m (arms x (cdddr c) env fs m (λ (y n2) (values (list 'go (+ n 1) (list y)) n2)))))
										(values (list 'join (+ n 1) (list n) b a) m))
									(arms x (cdddr c) env fs n #false)))))
					(else (error "sx-core: not a core" c))))
			(define (codes cs env fs n k)
				(if (null? cs) (k '() n)
					(code (car cs) env fs n (λ (x n) (codes (cdr cs) env fs n (λ (xs n) (k (cons x xs) n)))))))
			(define (call key args env fs n k)
				(codes args env fs n
					(λ (xs n) (if k (lets ((e m (k n (+ n 1)))) (values (list 'call n key xs e) m)) (values (list 'tail key xs) n)))))
			(define (arms x as env fs n k)
				(let loop ((bs as) (n n) (known '()))
					(if (pair? bs)
						(lets ((vars (pat-vars (car (car bs)))) (ps (iota n 1 (+ n (length vars))))
								(b m (code (cadr (car bs)) (append (zip cons vars ps) env) fs (+ n (+ 1 (length vars))) k)))
							(loop (cdr bs) m (cons (list (+ n (length vars)) ps b vars) known)))
						(lets ((known (reverse known))
								(rows (append-map (λ (a) (rows-of (list (cons x (car (cdr a)))) '() (car a))) (zip cons (iota 0 1 (length as)) as)))
								(a n (match-code rows (map (λ (h) (cons (car h) (cadddr h))) known) '() n)))
							(values (fold (λ (a h) (list 'join (car h) (cadr h) (caddr h) a)) a known) n)))))
			code)

		# structural equality of the variables 0 and 1, SHAPES being ((HEAD . FIELDS) ...); the last field by a tail call. Each
		# shape has variables of its own, as a continuation is named by its function and variable
		(define (equality shapes)
			(define (truth t) (list 'lit 4 (list 'con t) '(ret 4)))
			(define (fields b i k)
				(let* ((n (+ b (* 4 i))) (xs (list n (+ n 1))))
					(list 'get n 0 i (list 'get (+ n 1) 1 i
						(if (= (+ i 1) k) (list 'tail '(=) xs)
							(list 'call (+ n 2) '(=) xs
								(list 'tag (+ n 3) (+ n 2) (list 'is (+ n 3) 'True (fields b (+ i 1) k) (truth 'False)))))))))
			(list 'tag 2 0
				(list 'tag 3 1
					(let loop ((ss shapes) (b 5))
						(if (null? ss) (truth 'False)
							(let ((h (car (car ss))) (k (cdr (car ss))))
								(list 'is 2 h (list 'is 3 h (if (= k 0) (truth 'True) (fields b 0 k)) (truth 'False))
									(loop (cdr ss) (+ b (* 4 k))))))))))

		# --Joins and continuations as functions (NAME KIND PARAMS CODE). JS maps a join to its function's name and the
		# variables it takes besides its parameters
		(define (lift name kind params e)
			(define (walk e js)
				(case (car e)
					((ret tail) (values e '()))
					((go) (let ((j (cdr (assv (cadr e) js)))) (values (list 'tail (car j) (append (caddr e) (cdr j))) '())))
					((call)
						(lets ((x (cadr e)) (b fns (walk (list-ref e 4) js)) (ys (minus (free b) (list x))) (f (list name x)))
							(values (list 'ccall (caddr e) (cadddr e) f ys) (cons (list f 'back (cons x ys) b) fns))))
					((is)
						(lets ((a fns (walk (cadddr e) js)) (b more (walk (list-ref e 4) js)))
							(values (list 'is (cadr e) (caddr e) a b) (append fns more))))
					((join)
						(lets ((b fns (walk (cadddr e) js)) (ys (minus (free b) (caddr e))) (f (list name (cadr e)))
								(a more (walk (list-ref e 4) (cons (cons (cadr e) (cons f ys)) js))))
							(values a (cons (list f 'fun (append (caddr e) ys) b) (append fns more)))))
					(else (lets ((b fns (walk (rest e) js))) (values (with-rest e b) fns)))))
			(lets ((b fns (walk e '()))) (cons (list name kind params b) fns)))

		# --Cells: a variable gets one that no variable used later has, that of the argument it will be if it can

		(define (wish x e)
			(define (at xs) (let ((i (position x xs))) (and i (+ i 5))))
			(case (car e)
				((ret) (at (cdr e)))
				((tail ccall) (at (caddr e)))
				((is) (or (wish x (cadddr e)) (wish x (list-ref e 4))))
				(else (wish x (rest e)))))
		(define (cells e m)
			(define (c x) (cdr (assv x m)))
			(define (cs xs) (map c xs))
			# the cell of the variable that the step E binds, not one of AVOID, and the code after E
			(define (bound avoid)
				(lets ((x (cadr e)) (r (rest e)) (used (append avoid (cs (minus (free r) (list x))))) (w (wish x r))
						(cell (if (and w (not (memv w used))) w (let loop ((i 5)) (if (memv i used) (loop (+ i 1)) i)))))
					(values cell (cells r (cons (cons x cell) m)))))
			(case (car e)
				((ret) (list 'ret (c (cadr e))))
				((tail) (list 'tail (cadr e) (cs (caddr e))))
				((ccall) (list 'ccall (cadr e) (cs (caddr e)) (cadddr e) (cs (list-ref e 4))))
				((is) (list 'is (c (cadr e)) (caddr e) (cells (cadddr e) m) (cells (list-ref e 4) m)))
				((con) (lets ((x r (bound '()))) (list 'con x (caddr e) (cs (cadddr e)) r)))
				((lit) (lets ((x r (bound '()))) (list 'lit x (caddr e) r)))
				# not the cell read from: the lowering would need 1 more
				((get) (lets ((y (c (caddr e))) (x r (bound (list y)))) (list 'get x y (cadddr e) r)))
				(else (lets ((y (c (caddr e))) (x r (bound (list y)))) (list 'tag x y r)))))

		# --Constants: a table from closed core terms, by constructor and the numbers of the fields, so each is there once

		(define (octet c)
			(let loop ((c c) (w 1))
				(cond
					((> w 256) #false)
					((eq? (cadr c) 'Z) 0)
					((memq (cadr c) '(B0 B1)) (let ((r (loop (caddr c) (* 2 w)))) (and r (+ r (if (eq? (cadr c) 'B1) w 0)))))
					(else #false))))
		(define (all-of intern cs table len)
			(if (null? cs) (values '() table len)
				(lets ((j table len (intern (car cs) table len)) (js table len (all-of intern (cdr cs) table len)))
					(values (cons j js) table len))))
		# TABLE is ((HEAD FIELD ...) ...), the latest first, of LEN entries
		(define (intern c table len)
			(let ((o (octet c)))
				(if (and o (< o 256)) (values o table len)
					(lets ((js table len (all-of intern (cddr c) table len)) (e (cons (cadr c) js)))
						(let loop ((t table) (i (- len 1)))
							(cond
								((null? t) (values (+ 256 len) (cons e table) (+ len 1)))
								((equal? (car t) e) (values (+ 256 i) table len))
								(else (loop (cdr t) (- i 1)))))))))
		(define (literals e)
			(case (car e)
				((ret tail ccall) '())
				((lit) (cons (caddr e) (literals (cadddr e))))
				((is) (append (literals (cadddr e)) (literals (list-ref e 4))))
				(else (literals (rest e)))))

		# --Programs

		(define (keys e)
			(case (car e)
				((ret) '())
				((tail ccall) (list (cadr e)))
				((is) (append (keys (cadddr e)) (keys (list-ref e 4))))
				(else (keys (rest e)))))

		(define (sx-core p f)
			(lets ((fns (append (append-map sx-program-fns (sx-program-deps p)) (sx-program-fns p)))
					(fn-of (λ (g) (or (find (λ (h) (eq? (sx-fn-name h) g)) fns) (error "sx-core: no function" g))))
					(tags (constructors p)) (tag (λ (h) (cdr (assq h tags))))
					(shapes
						(map (λ (h) (cons (car h) (or (any (λ (q) (any (λ (t) (let ((s (assq (car h) (sx-type-shapes t)))) (and s (length (cdr s)))))
													(sx-program-types q))) (append (sx-program-deps p) (list p))) 0)))
							tags))
					(code (coder fn-of)))
				(if (not (= 1 (length (sx-fn-params (fn-of f))))) (error "sx-core: not a function of 1 parameter:" f))
				(define (compiled key)
					(if (equal? key '(=)) (lift key 'fun '(0 1) (simple (equality shapes)))
						(lets ((h (fn-of (car key))) (xs (map car (remove function-param? (sx-fn-params h)))) (ps (iota 0 1 (length xs)))
								(e n (code (sx-fn-body h) (zip cons xs ps) (cdr key) (length xs) #false)))
							(lift key 'fun ps (simple e)))))
				(define lifted
					(let loop ((todo (list (list f))) (seen (list (list f))) (out '()))
						(if (null? todo) (append-map (λ (x) x) (reverse out))
							(let* ((fs (compiled (car todo)))
									(new (fold (λ (l k) (if (or (member k seen) (member k l)) l (append l (list k)))) '()
											(append-map (λ (g) (keys (cadddr g))) fs)))
									# a join's or continuation's name starts with that of its function
									(new (filter (λ (k) (not (pair? (car k)))) new)))
								(loop (append (cdr todo) new) (append seen new) (cons fs out))))))
				(define placed
					(map (λ (g) (list (car g) (cadr g) (length (caddr g)) (cells (cadddr g) (zip cons (caddr g) (iota 5 1 (+ 5 (length (caddr g))))))))
						lifted))
				(define numbers (zip (λ (g i) (cons (car g) i)) placed (iota 2 1 (+ 2 (length placed)))))
				(define (number key) (num (cdr (assoc key numbers))))
				(lets ((js table len (all-of intern (append-map (λ (g) (literals (cadddr g))) placed) '() 0)))
					(define (nums l) (to-list (map num l)))
					(define (core e)
						(case (car e)
							((ret) (list 'cRet (num (cadr e))))
							((tail) (list 'cTail (number (cadr e)) (nums (caddr e))))
							((ccall) (list 'cCall (number (cadr e)) (nums (caddr e)) (number (cadddr e)) (nums (list-ref e 4))))
							((con) (list 'cCon (num (cadr e)) (num (tag (caddr e))) (nums (cadddr e)) (core (list-ref e 4))))
							((lit) (lets ((j t l (intern (caddr e) table len))) (list 'cLit (num (cadr e)) (num j) (core (cadddr e)))))
							((get) (list 'cGet (num (cadr e)) (num (caddr e)) (num (cadddr e)) (core (list-ref e 4))))
							((tag) (list 'cTag (num (cadr e)) (num (caddr e)) (core (cadddr e))))
							(else (list 'cIs (num (cadr e)) (num (tag (caddr e))) (core (cadddr e)) (core (list-ref e 4))))))
					(list 'cProg
						(to-list (map (λ (t) (list 'cTree (num (tag (car t))) (nums (cdr t)))) (reverse table)))
						(to-list
							(map
								(λ (g)
									(if (eq? (cadr g) 'fun) (list 'cFun (num (caddr g)) (core (cadddr g)))
										(list 'cBack (num (- (caddr g) 1)) (core (cadddr g)))))
								placed))))))

		# --The compiler's input

		(define (from-list l) (if (eq? l 'Nil) '() (cons (cadr l) (from-list (caddr l)))))
		(define (core-octets c k)
			(define (o x) (let ((n (nat->number x))) (if (< n 256) n (error "sx-core: above 255:" n))))
			(define (o2 x) (let ((n (nat->number x))) (if (< n 65536) (list (remainder n 256) (quotient n 256)) (error "sx-core: above 65535:" n))))
			(define (vars xs) (append-map (λ (x) (list 0 (o x))) (reverse (from-list xs))))
			(define (term e)
				(define (at i) (list-ref e i))
				(case (car e)
					((cRet) (list 3 (o (at 1))))
					((cTail) (append (vars (at 2)) (cons 4 (o2 (at 1)))))
					((cCall) (append (vars (at 4)) '(2) (vars (at 2)) '(5) (o2 (at 1)) (o2 (at 3))))
					((cCon) (append (term (at 4)) (vars (at 3)) (list 6 (o (at 1)) (o (at 2)))))
					((cLit) (append (term (at 3)) (list 7 (o (at 1))) (o2 (at 2))))
					((cGet) (append (term (at 4)) (list 8 (o (at 1)) (o (at 2)) (o (at 3)))))
					((cTag) (append (term (at 3)) (list 9 (o (at 1)) (o (at 2)))))
					(else (append (term (at 4)) (term (at 3)) (list 10 (o (at 1)) (o (at 2)))))))
			(append
				(append-map (λ (t) (append (append-map (λ (j) (cons 1 (o2 j))) (reverse (from-list (caddr t)))) (list 13 (o (cadr t)))))
					(reverse (from-list (cadr c))))
				(append-map (λ (f) (append (term (caddr f)) (list (if (eq? (car f) 'cFun) 11 12) (o (cadr f))))) (reverse (from-list (caddr c))))
				(list 14 k)))

		(define (core-counts c)
			(define (terms e)
				(case (car e)
					((cRet cTail cCall) 1)
					((cIs) (+ 1 (+ (terms (cadddr e)) (terms (list-ref e 4)))))
					(else (+ 1 (terms (rest e))))))
			(let ((fs (from-list (caddr c))))
				(list (length (filter (λ (f) (eq? (car f) 'cFun)) fs)) (length (filter (λ (f) (eq? (car f) 'cBack)) fs))
					(fold + 0 (map (λ (f) (terms (caddr f))) fs)) (length (from-list (cadr c))))))))
