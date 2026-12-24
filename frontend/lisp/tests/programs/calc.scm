# A calculator: each line of stdin is an expression, `let NAME = EXPRESSION`, `fn NAME(NAME, ...) = EXPRESSION`, or a note behind #.
# It prints the value of each expression, or what is wrong and where. Integers of 30 bits with a sign, `/` rounds to 0

# -- Results: `(Ok VALUE)` or `(Err TEXT)`

(define (ok x) (list 'Ok x))
(define (err . xs) (list 'Err (text-of xs)))
(define-syntax try
	(syntax-rules (<-)
		((_ e) e)
		((_ (<- x e) rest ...) (let ((r e)) (if (eq? (car r) 'Ok) (let ((x (cadr r))) (try rest ...)) r)))))

# -- Words: `(num N)`, `(name TEXT)`, `(sign OCTET)`, each in a token with its column

(define-record-type token (token kind value column) token? (kind kind-of) (value value-of) (column column-of))

(define (within? c a b) (and (<= a c) (<= c b)))
(define (digit? c) (within? c #\0 #\9))
(define (letter? c) (or (within? c #\a #\z) (within? c #\A #\Z) (= c #\_)))
(define (space? c) (or (= c #\space) (= c #\tab) (= c #\return)))
(define signs (string->bytes "+-*/%^()=<>,?:!"))
(define biggest 536870911)

# (K TAKEN REST) for the octets that L begins with and that are OK
(define (span ok? l k)
	(let loop ((l l) (taken '())) (if (and (pair? l) (ok? (car l))) (loop (cdr l) (cons (car l) taken)) (k (reverse taken) l))))

# products and quotients by sums, as the compiled ones give up; #f where a result has more than 30 bits
(define (add a b)
	(cond ((and (> a 0) (> b (- biggest a))) #f) ((and (< a 0) (< b (- (- 0 biggest) a))) #f) (else (+ a b))))
(define (negate a) (- 0 a))
(define (absolute a) (if (< a 0) (negate a) a))
(define (multiply a b)
	(define (times a b)
		(if (= b 0) 0
			(let* ((half (halve b)) (t (times a (car half))) (double (and t (add t t)))) (if (and double (cdr half)) (add double a) double))))
	(cond ((< (absolute a) (absolute b)) (multiply b a)) ((< b 0) (let ((p (times a (negate b)))) (and p (negate p)))) (else (times a b))))
# half of B from 0 on, and whether 1 is left
(define (halve b) (let ((d (divide b 2))) (cons (car d) (= (cdr d) 1))))
# quotient and remainder of A by B, A from 0 on and B from 1 on: by B, 2 B, 4 B, ...
(define (divide a b)
	(if (< a b) (cons 0 a)
		(let* ((d (if (<= b (- a b)) (divide a (+ b b)) (cons 0 a))) (q (+ (car d) (car d)))) (if (< (cdr d) b) (cons q (cdr d)) (cons (+ q 1) (- (cdr d) b))))))
(define (quotient-of a b) (let ((q (car (divide (absolute a) (absolute b))))) (if (eq? (< a 0) (< b 0)) q (negate q))))
(define (remainder-of a b) (let ((r (cdr (divide (absolute a) (absolute b))))) (if (< a 0) (negate r) r)))

(define (number l)
	(let loop ((l l) (n 0))
		(if (null? l) n
			(let* ((ten (multiply n 10)) (m (and ten (add ten (- (car l) #\0))))) (and m (loop (cdr l) m))))))

(define (tokens l)
	(let loop ((l l) (column 1) (ts '()))
		(cond
			((or (null? l) (= (car l) 35)) (ok (reverse (cons (token 'end #f column) ts))))
			((space? (car l)) (loop (cdr l) (+ column 1) ts))
			((digit? (car l))
				(span digit? l
					(lambda (ds rest)
						(let ((n (number ds))) (if n (loop rest (+ column (length ds)) (cons (token 'num n column) ts)) (err "column " column ": a number of more than 30 bits"))))))
			((letter? (car l))
				(span (lambda (c) (or (letter? c) (digit? c))) l
					(lambda (cs rest) (loop rest (+ column (length cs)) (cons (token 'name (bytes->string cs) column) ts)))))
			((member (car l) signs) (loop (cdr l) (+ column 1) (cons (token 'sign (car l) column) ts)))
			(else (err "column " column ": no such sign")))))

# -- Expressions: `(num N)`, `(var TEXT)`, `(neg E)`, `(not E)`, `(call TEXT E ...)`, `(if E E E)`, `(OP E E)` with the octet of the sign.
# A parser takes the tokens and gives a result, a pair of what it read and the tokens that are left

(define (sign? t c) (and (eq? (kind-of t) 'sign) (= (value-of t) c)))
(define (shown t) (case (kind-of t) ((num) (str (value-of t))) ((name) (value-of t)) ((sign) (bytes->string (list (value-of t)))) (else "the end")))
(define (unexpected t want) (err "column " (column-of t) ": " (shown t) " where " want " has to be"))
(define (eat c ts) (if (sign? (car ts) c) (ok (cdr ts)) (unexpected (car ts) (bytes->string (list c)))))

(define levels (map string->bytes '("<>=" "+-" "*/%")))
(define (parse-expression ts)
	(try
		(<- a (parse-level levels ts))
		(if (sign? (cadr a) #\?)
			(try (<- b (parse-expression (cddr a))) (<- ts (eat #\: (cdr b))) (<- c (parse-expression ts)) (ok (cons (list 'if (car a) (car b) (car c)) (cdr c))))
			(ok a))))
# signs of 1 level go from the left
(define (parse-level levels ts)
	(if (null? levels) (parse-unary ts)
		(try
			(<- a (parse-level (cdr levels) ts))
			(let loop ((a (car a)) (ts (cdr a)))
				(if (and (eq? (kind-of (car ts)) 'sign) (member (value-of (car ts)) (car levels)))
					(try (<- b (parse-level (cdr levels) (cdr ts))) (loop (list (value-of (car ts)) a (car b)) (cdr b)))
					(ok (cons a ts)))))))
(define (parse-unary ts)
	(cond
		((sign? (car ts) #\-) (try (<- a (parse-unary (cdr ts))) (ok (cons (list 'neg (car a)) (cdr a)))))
		((sign? (car ts) #\!) (try (<- a (parse-unary (cdr ts))) (ok (cons (list 'not (car a)) (cdr a)))))
		(else (parse-power ts))))
(define (parse-power ts)
	(try
		(<- a (parse-atom ts))
		(if (sign? (cadr a) #\^) (try (<- b (parse-unary (cddr a))) (ok (cons (list #\^ (car a) (car b)) (cdr b)))) (ok a))))
(define (parse-atom ts)
	(let ((t (car ts)))
		(cond
			((eq? (kind-of t) 'num) (ok (cons (list 'num (value-of t)) (cdr ts))))
			((eq? (kind-of t) 'name)
				(if (sign? (cadr ts) #\()
					(try (<- as (parse-list parse-expression (cddr ts))) (ok (cons (cons 'call (cons (value-of t) (car as))) (cdr as))))
					(ok (cons (list 'var (value-of t)) (cdr ts)))))
			((sign? t #\() (try (<- a (parse-expression (cdr ts))) (<- ts (eat #\) (cdr a))) (ok (cons (car a) ts))))
			(else (unexpected t "a value")))))
# what stands between commas up to a closing parenthesis
(define (parse-list parse ts)
	(if (sign? (car ts) #\)) (ok (cons '() (cdr ts)))
		(let loop ((ts ts) (l '()))
			(try
				(<- a (parse ts))
				(let ((l (cons (car a) l)) (ts (cdr a)))
					(if (sign? (car ts) #\,) (loop (cdr ts) l) (try (<- ts (eat #\) ts)) (ok (cons (reverse l) ts)))))))))
(define (parse-name ts) (if (eq? (kind-of (car ts)) 'name) (ok (cons (value-of (car ts)) (cdr ts))) (unexpected (car ts) "a name")))
(define (whole a) (if (eq? (kind-of (cadr a)) 'end) (ok (car a)) (unexpected (cadr a) "the end")))

# `(none)`, `(value E)`, `(let TEXT E)` or `(fn TEXT PARAMETERS E)`
(define (parse-line ts)
	(define (word? w) (and (eq? (kind-of (car ts)) 'name) (equal? (value-of (car ts)) w)))
	(define (after-equals ts) (try (<- ts (eat #\= ts)) (<- e (parse-expression ts)) (whole e)))
	(cond
		((eq? (kind-of (car ts)) 'end) (ok '(none)))
		((word? "let") (try (<- x (parse-name (cdr ts))) (<- e (after-equals (cdr x))) (ok (list 'let (car x) e))))
		((word? "fn")
			(try
				(<- x (parse-name (cdr ts)))
				(<- open (eat #\( (cdr x)))
				(<- ps (parse-list parse-name open))
				(<- e (after-equals (cdr ps)))
				(ok (list 'fn (car x) (car ps) e))))
		(else (try (<- e (parse-expression ts)) (<- e (whole e)) (ok (list 'value e))))))

# -- Meaning. `globals` has the values and functions, `locals` the arguments; DEPTH is how many calls may still go on

(define-record-type function (function parameters body) function? (parameters parameters-of) (body body-of))

(define (small x) (if x (ok x) (err "more than 30 bits")))
(define (power a b)
	(cond
		((= b 0) 1)
		(else (let* ((h (halve b)) (p (power a (car h))) (s (and p (multiply p p)))) (if (and s (cdr h)) (multiply s a) s)))))
(define (truth b) (if b 1 0))
(define (operate op a b)
	(case op
		((#\+) (small (add a b))) ((#\-) (small (add a (negate b)))) ((#\*) (small (multiply a b)))
		((#\/ #\%) (if (= b 0) (err "division by 0") (ok (if (eq? op #\/) (quotient-of a b) (remainder-of a b)))))
		((#\^) (if (< b 0) (err "a negative exponent") (small (power a b))))
		((#\<) (ok (truth (< a b)))) ((#\>) (ok (truth (> a b)))) ((#\=) (ok (truth (= a b))))
		(else (error "calc: no such operator"))))

(define (evaluate e locals globals depth)
	(let ((go (lambda (e) (evaluate e locals globals depth))))
		(case (car e)
			((num) (ok (cadr e)))
			((var)
				(let ((x (or (assoc (cadr e) locals) (assoc (cadr e) globals))))
					(cond ((not x) (err "no value " (cadr e))) ((function? (cdr x)) (err (cadr e) " is a function")) (else (ok (cdr x))))))
			((neg) (try (<- a (go (cadr e))) (ok (negate a))))
			((not) (try (<- a (go (cadr e))) (ok (truth (= a 0)))))
			((if) (try (<- a (go (cadr e))) (go (if (= a 0) (cadddr e) (caddr e)))))
			((call)
				(let ((f (assoc (cadr e) globals)))
					(cond
						((not (and f (function? (cdr f)))) (err "no function " (cadr e)))
						((= depth 0) (err "calls too deep"))
						((not (= (length (parameters-of (cdr f))) (length (cddr e)))) (err (cadr e) " takes " (length (parameters-of (cdr f))) " arguments"))
						(else
							(let loop ((es (cddr e)) (ps (parameters-of (cdr f))) (bound '()))
								(if (null? es) (evaluate (body-of (cdr f)) bound globals (- depth 1))
									(try (<- a (go (car es))) (loop (cdr es) (cdr ps) (cons (cons (car ps) a) bound)))))))))
			(else (try (<- a (go (cadr e))) (<- b (go (caddr e))) (operate (car e) a b))))))

# -- Lines

(define (lines l)
	(let loop ((l l) (ls '()))
		(if (null? l) (reverse ls) (span (lambda (c) (not (= c #\newline))) l (lambda (line rest) (loop (if (pair? rest) (cdr rest) '()) (cons line ls)))))))
# what a line gives, a value or #f, and the globals behind it
(define (run line globals)
	(try
		(<- ts (tokens line))
		(<- s (parse-line ts))
		(case (car s)
			((none) (ok (cons #f globals)))
			((fn) (ok (cons #f (cons (cons (cadr s) (function (caddr s) (cadddr s))) globals))))
			((let) (try (<- v (evaluate (caddr s) '() globals 1000)) (ok (cons #f (cons (cons (cadr s) v) globals)))))
			(else (try (<- v (evaluate (cadr s) '() globals 1000)) (ok (cons v globals)))))))

(define main
	(do
		(<- input read-all)
		(let loop ((ls (lines input)) (globals '()) (n 1) (bad 0))
			(if (null? ls) (if (= bad 0) (pure '()) (fail (str bad " bad lines")))
				(let ((r (run (car ls) globals)))
					(if (eq? (car r) 'Ok)
						(do (when-do (car (cadr r)) (print (car (cadr r)))) (loop (cdr ls) (cdr (cadr r)) (+ n 1) bad))
						(do (print "line " n ": " (cadr r)) (loop (cdr ls) globals (+ n 1) (+ bad 1)))))))))
