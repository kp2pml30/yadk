# Functions of `define-sx` as definitions of the new Lisp, made from what the checker of SX gives. A definition is `(NAME E)`, E of
# names, `(quote DATUM)`, `(lambda (X ...) E)`, `(if E E E)` and calls. How a value of SX is one of the Lisp, by its type:
#   - 'True and 'False are #t and #f; a Nat is an integer below 2^28, else `(N mod 2^28 . N div 2^28)`
#   - a type with constants only: the constructor's place in the type
#   - 1 constant and 1 constructor with fields: () and the fields, so a List is a list; 1 field is in a list of its own
#   - 1 constructor: its fields, `(A B . C)`
#   - all others: `(PLACE . FIELDS)`, a constant has () there
# The functions BY-HAND are left out: nat.core has them, and `same?`, which is `sx-equal?`

(define-library (frontend lisp self print)
	(import (owl toplevel) (bootstrap sx lang sx))
	(export definitions datum-of by-hand)
	(begin
		(define by-hand
			'(nat-inc nat-dbl nat-add nat-mul nat-cmp nat-le nat-eq nat-pred nat-subb nat-lt nat-sub nat-half nat-pow2 nat-shr nat-shl nat-mod2k nat-low))
		# names that a variable may not have: those of primitives, of nat.core and of the 2 forms
		(define taken '(cons car cdr error inner typed same? nat-odd? nat-odd quote lambda if))
		(define digit 268435456)

		(define (append-map f l) (foldr (λ (x r) (append (f x) r)) '() l))
		(define (programs p) (append (sx-program-deps p) (list p)))
		(define (places l) (zip cons l (iota 0 1 (length l))))

		# -- Values

		# HEAD -> (KIND PLACE FIELDS CONSTRUCTORS), KIND is nat, bool, enum, maybe, single or sum
		(define (layouts ps)
			(define (kind name shapes)
				(let ((constants (length (filter (λ (s) (null? (cdr s))) shapes))) (n (length shapes)))
					(cond
						((eq? name 'Nat) 'nat)
						((eq? name 'Bool) 'bool)
						((= constants n) 'enum)
						((= n 1) 'single)
						((and (= n 2) (= constants 1)) 'maybe)
						(else 'sum))))
			(define (of-type t)
				(let* ((shapes (sx-type-shapes t)) (k (kind (sx-type-name t) shapes)))
					(map (λ (s) (list (car (car s)) k (cdr s) (length (cdr (car s))) (length shapes))) (places shapes))))
			(fold
				(λ (all l) (let ((old (assq (car l) all))) (if (and old (not (equal? old l))) (error "self: a constructor of 2 types:" (car l)) (cons l all))))
				'() (append-map (λ (p) (append-map of-type (sx-program-types p))) ps)))
		(define (layout-of h ls) (let ((l (assq h ls))) (if l (cdr l) (error "self: no type has the constructor" h))))

		(define (quoted x) (list 'quote x))
		(define (quoted? e) (and (pair? e) (eq? (car e) 'quote)))
		(define (pairing a b) (if (and (quoted? a) (quoted? b)) (quoted (cons (cadr a) (cadr b))) (list 'cons a b)))
		(define (fields es) (if (null? (cdr es)) (car es) (pairing (car es) (fields (cdr es)))))
		(define (number n) (if (< n digit) n (cons (remainder n digit) (number (quotient n digit)))))
		(define (value-of x) (cond ((pair? x) (+ (value-of (car x)) (* digit (value-of (cdr x))))) (else x)))
		(define (constructed h es ls)
			(let* ((l (layout-of h ls)) (tag (quoted (cadr l))))
				(case (car l)
					((nat)
						(cond
							((null? es) (quoted 0))
							((quoted? (car es)) (quoted (number (+ (* 2 (value-of (cadr (car es)))) (cadr l) -1))))
							(else (list (if (eq? h 'B0) 'nat-dbl 'nat-odd) (car es)))))
					((bool) (quoted (eq? h 'True)))
					((enum) tag)
					((single) (fields es))
					((maybe) (cond ((null? es) (quoted '())) ((null? (cdr es)) (pairing (car es) (quoted '()))) (else (fields es))))
					(else (pairing tag (if (null? es) (quoted '()) (fields es)))))))

		# the datum that a value of the program P is
		(define (datum-of p)
			(let ((ls (layouts (programs p))))
				(define (e x)
					(cond
						((symbol? x) (constructed x '() ls))
						((memq (car x) '(B0 B1)) (quoted (number (nat->number x))))
						(else (constructed (car x) (map e (cdr x)) ls))))
				(λ (x) (cadr (e x)))))

		# -- Expressions

		(define (occurs x e)
			(cond ((eq? x e) 1) ((not (pair? e)) 0) ((eq? (car e) 'quote) 0) ((eq? (car e) 'lambda) (occurs x (caddr e))) (else (fold (λ (n a) (+ n (occurs x a))) 0 e))))
		(define (replaced e m)
			(cond
				((symbol? e) (let ((p (assq e m))) (if p (cdr p) e)))
				((or (not (pair? e)) (eq? (car e) 'quote)) e)
				((eq? (car e) 'lambda) (list 'lambda (cadr e) (replaced (caddr e) m)))
				(else (map (λ (a) (replaced a m)) e))))
		# BODY with the names XS for the values ES: in place of a name that is there once, or whose value is one or a constant
		(define (bound xs es body)
			(let* ((bs (filter (λ (b) (< 0 (occurs (car b) body))) (zip cons xs es)))
					(in-place? (λ (b) (or (symbol? (cdr b)) (quoted? (cdr b)) (= (occurs (car b) body) 1)))) (body (replaced body (filter in-place? bs)))
					(kept (remove in-place? bs)))
				(if (null? kept) body (cons (list 'lambda (map car kept) body) (map cdr kept)))))
		(define (size e) (if (and (pair? e) (not (eq? (car e) 'quote))) (fold (λ (n a) (+ n (size a))) 1 e) 1))
		(define (test c a b) (if (equal? c (quoted #t)) a (list 'if c a b)))

		# the names in E for the fields of the value named X
		(define (parts x l)
			(let ((rest (if (eq? (car l) 'sum) (list 'cdr x) x)) (n (caddr l)))
				(cond
					((and (eq? (car l) 'maybe) (= n 1)) (list (list 'car x)))
					(else (let loop ((i 1) (e rest)) (cond ((> i n) '()) ((= i n) (list e)) (else (cons (list 'car e) (loop (+ i 1) (list 'cdr e))))))))))

		(define (pat-vars p)
			(case (car p)
				((pvar) (cdr p)) ((pcon) (append-map pat-vars (cddr p))) ((por) (pat-vars (cadr p))) (else '())))
		(define (wild? p) (memq (car p) '(pany pvar)))
		# the number that P is, or #f
		(define (numeral p)
			(and (eq? (car p) 'pcon)
				(if (eq? (cadr p) 'Z) 0 (and (memq (cadr p) '(B0 B1)) (let ((n (numeral (caddr p)))) (and n (+ (* 2 n) (if (eq? (cadr p) 'B1) 1 0))))))))
		# P where the number is not 0
		(define (positive p) (and (eq? (car p) 'por) (equal? (map (λ (q) (and (eq? (car q) 'pcon) (cadr q) )) (cdr p)) '(B0 B1)) (all (λ (q) (wild? (caddr q))) (cdr p))))

		# a row of a match: ((NAME . PATTERN) ...) to hold, the names ((VARIABLE . NAME) ...), the arm
		(define (rows-of cols binds arm)
			(let loop ((cs cols) (done '()) (binds binds))
				(if (null? cs) (list (list (reverse done) binds arm))
					(let ((x (car (car cs))) (p (cdr (car cs))))
						(case (car p)
							((pany) (loop (cdr cs) done binds))
							((pvar) (loop (cdr cs) done (cons (cons (cadr p) x) binds)))
							((por)
								(if (positive p) (loop (cdr cs) (cons (cons x '(positive)) done) binds)
									(append-map (λ (q) (rows-of (append (reverse done) (cons (cons x q) (cdr cs))) binds arm)) (cdr p))))
							(else (loop (cdr cs) (cons (car cs) done) binds)))))))

		# the definition of 1 function. NEW makes a name that the function doesn't have yet; it counts by the names given so far
		(define (definition f ls)
			(define (name hint used)
				(let loop ((i 0)) (let ((s (if (= i 0) hint (string->symbol (str hint "_" i))))) (if (or (memq s used) (memq s taken)) (loop (+ i 1)) s))))
			(define (names hints used) (if (null? hints) (values '() used) (lets ((x (name (car hints) used)) (xs used (names (cdr hints) (cons x used)))) (values (cons x xs) used))))

			# (values TEST-TREE USED): leaves are (go ARM NAME ...). KNOWN maps a name to what it is not, TAGS to the name of its tag
			(define (tree rows arms known tags u)
				(lets ((row (car rows)) (cols (car row)))
					(if (null? cols) (values (cons 'go (cons (caddr row) (map (λ (v) (cdr (assq v (cadr row)))) (list-ref arms (caddr row))))) u)
						(let* ((x (car (car cols))) (p (cdr (car cols))) (not-x (append-map (λ (k) (if (eq? (car k) x) (list (cdr k)) '())) known)))
							(define (others r) (remove (λ (c) (eq? (car c) x)) (car r)))
							(define (col r) (let ((c (assq x (car r)))) (and c (cdr c))))
							(define (keep f) (append-map f rows))
							(define (without r) (list (others r) (cadr r) (caddr r)))
							(define (both c yes no tags u)
								(if (null? no) (tree yes arms known tags u)
									(lets ((a u (tree yes arms known tags u)) (b u (tree no arms (cons (cons x (car c)) known) tags u))) (values (list 'if (cdr c) a b) u))))
							(define (nat? q) (or (eq? (car q) 'positive) (memq (cadr q) '(Z B0 B1))))
							(cond
								((nat? p)
									(let ((n (if (eq? (car p) 'positive) 0 (numeral p))))
										(cond
											((and n (memv n not-x))
												# only `positive` is here: it holds
												(tree (append-map (λ (r) (let ((q (col r))) (cond ((not q) (list r)) ((equal? q '(positive)) (list (without r))) ((eqv? (numeral q) n) '()) (else (list r))))) rows)
													arms known tags u))
											(n
												(lets
													((yes (keep (λ (r) (let ((q (col r))) (cond ((not q) (list r)) ((eq? (car q) 'positive) (if (= n 0) '() (list (without r)))) (else (numbered r q n (others r))))))))
														(no (keep (λ (r) (let ((q (col r))) (cond ((not q) (list r)) ((and (eq? (car q) 'positive) (= n 0)) (list (without r))) ((eqv? (numeral q) n) '()) (else (list r))))))))
													(if (null? yes) (tree no arms known tags u) (both (cons n (list 'eq? x (quoted n))) yes no tags u))))
											((not (memv 0 not-x))
												# 0 first, as a half says nothing about it
												(lets
													((yes (keep (λ (r) (let ((q (col r))) (cond ((not q) (list r)) ((eq? (car q) 'positive) '()) (else (numbered r q 0 (others r))))))))
														(no (keep (λ (r) (let ((q (col r))) (cond ((not q) (list r)) ((equal? q '(positive)) (list (without r))) ((eqv? (numeral q) 0) '()) (else (list r))))))))
													(if (null? yes) (tree no arms (cons (cons x 0) known) tags u) (both (cons 0 (list 'eq? x (quoted 0))) yes no tags u))))
											(else
												(lets ((h (name 'half u)) (u (cons h u))
														(side (λ (head) (keep (λ (r) (let ((q (col r))) (cond ((not q) (list r)) ((equal? q '(positive)) (list (without r)))
																((eq? (cadr q) head) (rows-of (cons (cons h (caddr q)) (others r)) (cadr r) (caddr r))) (else '())))))))
														(even (side 'B0)) (odd (side 'B1)))
													(cond
														((null? odd) (lets ((a u (tree even arms (cons (cons h 0) known) tags u))) (values (bound (list h) (list (list 'nat-half x)) a) u)))
														((null? even) (lets ((a u (tree odd arms known tags u))) (values (bound (list h) (list (list 'nat-half x)) a) u)))
														(else
															(lets ((a u (tree odd arms known tags u)) (b u (tree even arms (cons (cons h 0) known) tags u)) (c (λ (e) (bound (list h) (list (list 'nat-half x)) e))))
																(values (list 'if (list 'nat-odd? x) (c a) (c b)) u)))))))))
								(else
									(lets ((head (cadr p)) (l (layout-of head ls)) (hints (map (λ (i) (string->symbol (str "f" i))) (iota 1 1 (+ (caddr l) 1))))
											(fs u (names hints u))
											(yes
												(keep
													(λ (r)
														(let ((q (col r)))
															(cond ((not q) (list r)) ((eq? (cadr q) head) (rows-of (append (zip cons fs (cddr q)) (others r)) (cadr r) (caddr r))) (else '()))))))
											(no (keep (λ (r) (let ((q (col r))) (if (and q (eq? (cadr q) head)) '() (list r))))))
											# all other constructors are out
											(only (= (length not-x) (- (cadddr l) 1)))
											(field (λ (a) (bound fs (parts x l) a))))
										(cond
											((or only (null? no)) (lets ((a u (tree yes arms known tags u))) (values (field a) u)))
											((eq? (car l) 'bool)
												(lets ((a u (tree yes arms known tags u)) (b u (tree no arms (cons (cons x head) known) tags u)))
													(values (if (eq? head 'True) (list 'if x a b) (list 'if x b a)) u)))
											((eq? (car l) 'maybe)
												(lets ((a u (tree yes arms known tags u)) (b u (tree no arms (cons (cons x head) known) tags u)))
													(values (if (= (caddr l) 0) (list 'if (list 'null? x) a b) (list 'if (list 'null? x) b (field a))) u)))
											((eq? (car l) 'enum)
												(lets ((a u (tree yes arms known tags u)) (b u (tree no arms (cons (cons x head) known) tags u)))
													(values (list 'if (list 'eq? x (quoted (cadr l))) a b) u)))
											(else
												(lets ((old (assq x tags)) (t (if old (cdr old) (name 'tag u))) (u (if old u (cons t u))) (tags (if old tags (cons (cons x t) tags)))
														(a u (tree yes arms known tags u)) (b u (tree no arms (cons (cons x head) known) tags u))
														(e (list 'if (list 'eq? t (quoted (cadr l))) (field a) b)))
													(values (if old e (bound (list t) (list (list 'car x)) e)) u)))))))))))
			# the row R, where the pattern Q of a Nat meets the number N
			(define (numbered r q n cols)
				(define (meets q n)
					(cond ((wild? q) '()) ((eq? (car q) 'por) (let ((ms (filter (λ (m) m) (map (λ (a) (meets a n)) (cdr q))))) (and (pair? ms) (car ms))))
						((eq? (cadr q) 'Z) (and (= n 0) '()))
						((= n 0) #f)
						(else (and (= (remainder n 2) (if (eq? (cadr q) 'B1) 1 0)) (meets (caddr q) (quotient n 2))))))
				(if (pair? (pat-vars q)) (if (numeral-fits? q n) (error "self: a variable in a pattern beside a number:" q) '()) (if (meets q n) (list (list cols (cadr r) (caddr r))) '())))
			(define (numeral-fits? q n)
				(cond ((wild? q) #t) ((eq? (car q) 'por) (any (λ (a) (numeral-fits? a n)) (cdr q))) ((eq? (cadr q) 'Z) (= n 0)) ((= n 0) #f)
					(else (and (= (remainder n 2) (if (eq? (cadr q) 'B1) 1 0)) (numeral-fits? (caddr q) (quotient n 2))))))

			(define (uses e i) (cond ((not (pair? e)) 0) ((eq? (car e) 'quote) 0) ((eq? (car e) 'go) (if (= (cadr e) i) 1 0)) (else (fold (λ (n a) (+ n (uses a i))) 0 e))))
			(define (leaves e f) (cond ((not (pair? e)) e) ((eq? (car e) 'quote) e) ((eq? (car e) 'go) (f (cadr e) (cddr e))) (else (map (λ (a) (leaves a f)) e))))

			# (values E' USED)
			(define (code c env u)
				(case (car c)
					((var) (values (cdr (assq (cadr c) env)) u))
					((con) (lets ((es u (codes (cddr c) env u))) (values (constructed (cadr c) es ls) u)))
					((call) (lets ((es u (codes (cddr c) env u))) (values (cons (cadr c) es) u)))
					((equal) (lets ((es u (codes (cdr c) env u))) (values (cons 'same? es) u)))
					((if) (lets ((es u (codes (cdr c) env u))) (values (cons 'if es) u)))
					((let)
						(lets ((x (name (cadr c) u)) (a u (code (list-ref c 3) env (cons x u))) (b u (code (list-ref c 4) (cons (cons (cadr c) x) env) u)))
							(values (bound (list x) (list a) b) u)))
					((match) (cases c env u))
					(else (error "self: not a core:" c))))
			(define (codes cs env u)
				(if (null? cs) (values '() u) (lets ((e u (code (car cs) env u)) (es u (codes (cdr cs) env u))) (values (cons e es) u))))
			(define (cases c env u)
				(lets ((e u (code (cadr c) env u)) (x (if (symbol? e) e (name 'it u))) (u (if (symbol? e) u (cons x u))) (as (cdddr c)) (vars (map (λ (a) (pat-vars (car a))) as))
						(bodies u
							(let loop ((as as) (vs vars) (u u))
								(if (null? as) (values '() u)
									(lets ((xs u (names (car vs) u)) (b u (code (cadr (car as)) (append (zip cons (car vs) xs) env) u)) (bs u (loop (cdr as) (cdr vs) u)))
										(values (cons (cons xs b) bs) u)))))
						(rows (append-map (λ (a) (rows-of (list (cons x (car (car a)))) '() (cdr a))) (places as)))
						(t u (tree rows vars '() '() u))
						(shared (filter (λ (i) (and (< 1 (uses t i)) (< 12 (size (cdr (list-ref bodies i)))))) (iota 0 1 (length as))))
						(js u (names (map (λ (i) 'go_on) shared) u)) (js (zip cons shared js))
						(t
							(leaves t
								(λ (i xs)
									(let ((j (assv i js)) (b (list-ref bodies i))) (if j (cons (cdr j) (if (null? xs) (list (quoted 0)) xs)) (bound (car b) xs (cdr b)))))))
						(t (if (null? js) t
								(cons (list 'lambda (map cdr js) t)
									(map (λ (j) (let ((b (list-ref bodies (car j)))) (list 'lambda (if (null? (car b)) '(none) (car b)) (cdr b)))) js)))))
					(values (if (symbol? e) t (bound (list x) (list e) t)) u)))

			(lets ((params (map car (sx-fn-params f))) (xs u (names params '())) (e _ (code (sx-fn-body f) (zip cons params xs) u))) (list (sx-fn-name f) (list 'lambda xs e))))

		(define (calls c) (if (pair? c) (append (if (and (eq? (car c) 'call) (pair? (cdr c))) (list (cadr c)) '()) (append-map calls c)) '()))
		# those of the functions ROOTS and of all that they call, of the programs PS
		(define (definitions ps roots)
			(let* ((ps (append-map programs ps)) (ls (layouts ps)) (fns (append-map sx-program-fns ps)))
				(let loop ((l roots) (seen by-hand) (out '()))
					(cond
						((null? l) (reverse out))
						((memq (car l) seen) (loop (cdr l) seen out))
						(else
							(let ((f (find (λ (f) (eq? (sx-fn-name f) (car l))) fns)))
								(if (not f) (error "self: no function" (car l)))
								(loop (append (calls (sx-fn-body f)) (cdr l)) (cons (car l) seen) (cons (definition f ls) out)))))))) ))
