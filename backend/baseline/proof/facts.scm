# The theorems on blocks of walk-*.mm0 as data, and what follows from facts on numbers, for ../tests/shape.scm: a check on the host, not a proof
#
# A term is a number, a symbol or a list (NAME TERM ...), with `wi wa wn wceq wcel` for the connectives. A block is #(NAME PARAMETERS HYPOTHESES), where
# HYPOTHESES are (KIND CONDITIONS STATEMENT NAME) in their order; that of an end is #(TARGET ARGUMENTS WINDOWS WORDS), each window (ADDRESS SIZE) and each word
# (ADDRESS SIZE VALUE), and TARGET is `exit` or the variable of the block for a jump to a word
#
# A sum is (NUMBER (ATOM . FACTOR) ...). An atom is a symbol, (W . SUM), the word of the memory at an address, or (OP K SUM ...) for what an op gives that isn't
# a sum. A fact is (le SUM), i.e. SUM is not negative, or one of those in `holds?`
(define-library (backend baseline proof facts)
	(import (owl toplevel)
		(only (backend baseline proof terms) mm0-name)
		(only (backend baseline proof code) compiler-numbers))
	(export walked tokens formula-by field number-of
		sum sum+ sum- sum* sum=? sum-number the-atom word-at word-atom? atoms-of substituted
		context with-fact with-facts with-condition made term->sum provable? certificate true? false? holds? kind-of residue multiple? linear ops own-facts known-of bit?)
	(begin
		(define str string-append)
		(define at vector-ref)

		# --The text
		(define numbers (fold (λ (ff n) (put ff (string->symbol (mm0-name (car n))) (cdr n))) empty compiler-numbers))
		(define (number-of name) (or (get numbers (string->symbol (mm0-name name)) #false) (error "facts: no number " name)))
		(define (field name) (number-of (str "blf_" name)))
		# the words of the characters CS, where each parenthesis is one
		(define (tokens cs)
			(define (ended w r) (if (null? w) r (cons (list->string (reverse w)) r)))
			(let loop ((cs cs) (w '()) (r '()))
				(cond
					((null? cs) (reverse (ended w r)))
					((memv (car cs) '(#\( #\))) (loop (cdr cs) '() (cons (if (eqv? (car cs) #\() "(" ")") (ended w r))))
					((memv (car cs) '(#\space #\newline #\tab)) (loop (cdr cs) '() (ended w r)))
					(else (loop (cdr cs) (cons (car cs) w) r)))))
		(define (atom-of s)
			(define cs (string->list s))
			(define n (and (eqv? (car cs) #\u) (pair? (cdr cs)) (string->number (list->string (cdr cs)) 16)))
			(cond (n n) ((equal? s "mz") 0) (else (let ((x (string->symbol s))) (get numbers x x)))))
		(define (applied head args)
			(cond
				((null? args) head)
				((eq? head 'Tb0) (* 2 (car args)))
				((eq? head 'Tb1) (+ 1 (* 2 (car args))))
				(else (cons head args))))
		# the formula in front of TS, and what is behind it. ATOM-OF makes a word a term, and APPLIED one with its arguments
		(define (formula-by atom-of applied ts)
			(define (is? ts s) (and (pair? ts) (equal? (car ts) s)))
			(define (primary ts)
				(if (is? ts "(") (lets ((x ts (formula-by atom-of applied (cdr ts)))) (values x (cdr ts))) (values (atom-of (car ts)) (cdr ts))))
			(define (term ts)
				(lets ((head ts (primary ts)))
					(let loop ((ts ts) (args '()))
						(if (or (null? ts) (has? '(")" "→" "∨" "∧" "=" "∈" "$") (car ts))) (values (applied head (reverse args)) ts)
							(lets ((x ts (primary ts))) (loop ts (cons x args)))))))
			(define (relation ts)
				(if (is? ts "¬") (lets ((x ts (relation (cdr ts)))) (values (list 'wn x) ts))
					(lets ((a ts (term ts)))
						(cond
							((is? ts "=") (lets ((b ts (term (cdr ts)))) (values (list 'wceq a b) ts)))
							((is? ts "∈") (lets ((b ts (term (cdr ts)))) (values (list 'wcel a b) ts)))
							(else (values a ts))))))
			(define (both ts) (lets ((a ts (relation ts))) (if (is? ts "∧") (lets ((b ts (both (cdr ts)))) (values (list 'wa a b) ts)) (values a ts))))
			(define (either ts) (lets ((a ts (both ts))) (let loop ((a a) (ts ts)) (if (is? ts "∨") (lets ((b ts (both (cdr ts)))) (loop (list 'or a b) ts)) (values a ts)))))
			(lets ((a ts (either ts))) (if (is? ts "→") (lets ((b ts (formula-by atom-of applied (cdr ts)))) (values (list 'wi a b) ts)) (values a ts))))
		(define (formula ts) (formula-by atom-of applied ts))

		(define (form? x h) (and (pair? x) (eq? (car x) h)))
		(define (parts x) (if (form? x 'wa) (append (parts (cadr x)) (parts (caddr x))) (list x)))
		(define (prefix? p s) (let loop ((p (string->list p)) (s (string->list s))) (or (null? p) (and (pair? s) (eqv? (car p) (car s)) (loop (cdr p) (cdr s))))))
		(define (list-of x) (if (form? x 'sxd_from1) (list-of (cadr x)) (if (form? x 'sxd_cons) (cons (cadr x) (list-of (caddr x))) '())))
		(define (windows-of x) (if (form? x 'union_class) (cons (cdr (cadr x)) (windows-of (caddr x))) '()))
		# an end from what holds there, its conditions without the memory
		(define (end-of ps state)
			(define pr (cadr state))
			(define exit? (eq? (caddr state) 'F))
			(vector (if exit? 'exit (cadr pr)) (if exit? '() (map (λ (a) (caddr a)) (list-of (cadr (caddr pr)))))
				(foldr (λ (p r) (if (form? p 'ya_same_but) (append (windows-of (cadddr p)) r) r)) '() ps)
				(foldr (λ (p r) (if (form? p 'ya_word) (cons (cddr p) r) r)) '() ps)))
		(define (memory? p) (or (form? p 'yi_memory) (form? p 'ya_same_but) (and (form? p 'ya_word) (eq? (cadr p) 'n))))
		(define (hypothesis name x)
			(lets ((ps (if (form? x 'wi) (cdr (parts (cadr x))) '())) (s (if (form? x 'wi) (caddr x) x)) (to? (prefix? "to_" name)) (conds (filter (λ (p) (not (memory? p))) ps)))
				(list (if to? 'to (string->symbol (list->string (list (car (string->list name)))))) conds (if to? (end-of ps s) s) name)))
		(define (parameters hs)
			(define ps (map caddr (filter (λ (h) (and (eq? (car h) 'p) (form? (caddr h) 'yz_is))) hs)))
			(map (λ (i) (list-ref (find (λ (p) (= (caddr p) i)) ps) 4)) (iota 1 1 (+ 1 (length ps)))))
		# the blocks of the text S of a walk-*.mm0
		(define (walked s)
			(let loop ((ts (tokens (string->list s))) (name #false) (hs '()) (r '()))
				(define (done) (if name (cons (vector name (parameters hs) (reverse hs)) r) r))
				(cond
					((null? ts) (reverse (done)))
					((equal? (car ts) "theorem") (loop (cddr ts) (list->string (cdddr (string->list (cadr ts)))) '() (done)))
					((and name (pair? (cdr ts)) (equal? (cadr ts) "$") (not (equal? (car ts) ":")) (eqv? #\: (last (string->list (car ts)) #false)))
						(lets ((cs (string->list (car ts))) (h (list->string (take cs (- (length cs) 1)))) (x rest (formula (cddr ts))))
							(loop (cdr rest) name (if (has? '("has" "e" "m" "links") h) hs (cons (hypothesis h x) hs)) r)))
					(else (loop (cdr ts) name hs r)))))

		# --Sums
		(define (sum n) (list n))
		(define (sum-number s) (and (null? (cdr s)) (car s)))
		(define (the-atom a) (list 0 (cons a 1)))
		(define (sum=? s t)
			(define (atom=? a b)
				(cond
					((symbol? a) (eq? a b))
					((symbol? b) #false)
					((not (eq? (car a) (car b))) #false)
					((eq? (car a) 'W) (sum=? (cdr a) (cdr b)))
					(else (and (equal? (cadr a) (cadr b)) (all (λ (x) x) (zip sum=? (cddr a) (cddr b)))))))
			(and (= (car s) (car t)) (= (length s) (length t)) (all (λ (p) (any (λ (q) (and (= (cdr p) (cdr q)) (atom=? (car p) (car q)))) (cdr t))) (cdr s))))
		(define (atom=? a b) (if (or (symbol? a) (symbol? b)) (eq? a b) (sum=? (the-atom a) (the-atom b))))
		(define (factor s a) (let ((p (find (λ (p) (atom=? (car p) a)) (cdr s)))) (if p (cdr p) 0)))
		(define (with-atom ps a k)
			(cond
				((null? ps) (if (= k 0) '() (list (cons a k))))
				((atom=? (caar ps) a) (let ((n (+ k (cdar ps)))) (if (= n 0) (cdr ps) (cons (cons a n) (cdr ps)))))
				(else (cons (car ps) (with-atom (cdr ps) a k)))))
		(define (sum+ s t) (cons (+ (car s) (car t)) (fold (λ (ps p) (with-atom ps (car p) (cdr p))) (cdr s) (cdr t))))
		(define (sum* s k) (if (= k 0) (sum 0) (cons (* k (car s)) (map (λ (p) (cons (car p) (* k (cdr p)))) (cdr s)))))
		(define (sum- s t) (sum+ s (sum* t -1)))
		(define (word-at s) (the-atom (cons 'W s)))
		(define (word-atom? a) (and (pair? a) (eq? (car a) 'W)))
		# all atoms of S, also those inside of others
		(define (atoms-of s)
			(foldr (λ (p r) (let ((a (car p))) (cons a (cond ((symbol? a) r) ((word-atom? a) (append (atoms-of (cdr a)) r)) (else (append (foldr (λ (s r) (append (atoms-of s) r)) '() (cddr a)) r)))))) '() (cdr s)))
		# S where each symbol and each word is what F makes of it, a sum; an op's sums are made by REBUILD
		(define (substituted s f rebuild)
			(define (go s) (fold (λ (r p) (sum+ r (sum* (atom (car p)) (cdr p)))) (sum (car s)) (cdr s)))
			(define (atom a)
				(cond
					((symbol? a) (f a))
					((word-atom? a) (f (cons 'W (go (cdr a)))))
					(else (rebuild (car a) (cadr a) (map go (cddr a))))))
			(go s))

		# --What is known: `facts` that are not negative, `others`, `nes`, sums that are not 0, `vars`, the sums of variables, and `known`, pairs of an address and the
		# word there
		(define context (list->ff '((facts) (others) (nes) (vars) (known))))
		(define word-top (- (expt 2 64) 1))
		(define (add cx k v) (put cx k (cons v (get cx k '()))))
		# what is known of the atom A by itself, besides that it is a word
		(define (own-facts a)
			(define x (the-atom a))
			(define (below n) (sum- (sum n) x))
			(define s (and (pair? a) (not (word-atom? a)) (pair? (cddr a)) (caddr a)))
			(if (not s) '()
				(let ((m (cadr a)))
					(case (car a)
						((trunc) (list (below (- (expt 2 m) 1)) (sum- s x)))
						((lshr) (list (sum- s (sum* x (expt 2 m))) (sum- (sum+ (sum* x (expt 2 m)) (sum (- (expt 2 m) 1))) s)))
						((eq lt) (list (below 1)))
						(else '())))))

		# A column is a list of (ROW . NUMBER), with the rows ascending. P * K + Q
		(define (column+ p k q)
			(cond
				((null? p) q)
				((null? q) (map (λ (x) (cons (car x) (* k (cdr x)))) p))
				((< (caar p) (caar q)) (cons (cons (caar p) (* k (cdar p))) (column+ (cdr p) k q)))
				((> (caar p) (caar q)) (cons (car q) (column+ p k (cdr q))))
				(else (let ((n (+ (* k (cdar p)) (cdar q)))) (if (= n 0) (column+ (cdr p) k (cdr q)) (cons (cons (caar p) n) (column+ (cdr p) k (cdr q))))))))
		(define (entry c row) (cond ((or (null? c) (> (caar c) row)) 0) ((= (caar c) row) (cdar c)) (else (entry (cdr c) row))))
		# The simplex method: whether the target, less a sum of COLUMNS with factors that aren't negative, gets above -1. Row 0 has what a column adds to it, and in RIGHT the
		# negative of the target. A column is (TAG . COLUMN), and BASIS has (ROW . TAG) of the one that each row starts with. The factors as (TAG . FACTOR), or #false
		(define (factors columns basis right)
			(define (now basis right) (foldr (λ (p r) (let ((k (entry right (car p)))) (if (= k 0) r (cons (cons (cdr p) k) r)))) '() basis))
			(let loop ((columns columns) (basis basis) (right right) (n 60))
				(if (< (entry right 0) 1) (now basis right)
					(lets
						# (GAIN COLUMN RATIO . ENTRY) of the column with the largest gain, (any COLUMN) if there is no end to it
						((best
								(fold
									(λ (r tc)
										(define c (cdr tc))
										(if (or (and r (eq? (car r) 'any)) (null? c) (not (= (caar c) 0)) (<= (cdar c) 0)) r
											(let ((out (fold (λ (r p) (if (> (cdr p) 0) (let ((x (/ (entry right (car p)) (cdr p)))) (if (or (not r) (< x (car r))) (cons x p) r)) r)) #false (cdr c))))
												(if (not out) (list 'any tc)
													(let ((gain (* (car out) (cdar c)))) (if (or (not r) (> gain (car r))) (ilist gain tc out) r))))))
									#false columns)))
						(cond
							((or (not best) (= n 0)) #false)
							((eq? (car best) 'any)
								# as much of it as it takes
								(lets ((tc (cadr best)) (c (cdr tc)) (k (/ (entry right 0) (cdar c))))
									(cons (cons (car tc) k) (now basis (column+ c (- 0 k) right)))))
							(else
								(lets
									((tc (cadr best)) (row (cadddr best)) (v (cdr (cdddr best))) (step (column+ (list (cons row -1)) 1 (cdr tc)))
										(go (λ (c) (let ((t (entry c row))) (if (= t 0) c (column+ step (- 0 (/ t v)) c))))))
									(loop (map (λ (tc) (cons (car tc) (go (cdr tc)))) columns) (map (λ (p) (if (= (car p) row) (cons row (car tc)) p)) basis) (go right) (- n 1)))))))))
		# ATOMS has (ATOM . ROW). S as a column, and ATOMS with those of S
		(define (as-column atoms s)
			(let loop ((ps (cdr s)) (atoms atoms) (c (if (= 0 (car s)) '() (list (cons 0 (car s))))))
				(if (null? ps) (values atoms c)
					(let ((p (find (λ (p) (atom=? (car p) (caar ps))) atoms)))
						(if p (loop (cdr ps) atoms (column+ (list (cons (cdr p) (cdar ps))) 1 c))
							(let ((row (+ 1 (length atoms)))) (loop (cdr ps) (cons (cons (caar ps) row) atoms) (column+ (list (cons row (cdar ps))) 1 c))))))))
		# whether S is not negative by the facts of CX and MORE, and as all atoms are words: a sum of facts with factors that aren't negative is less than S + 1. These are
		# ((FACT . FACTOR) ...), without those that an atom isn't negative, or #false
		(define (certificate cx s more)
			(lets
				((atoms target (as-column (get cx 'atoms '()) s))
					(atoms columns
						(let loop ((fs more) (atoms atoms) (cs (zip cons (get cx 'facts '()) (get cx 'columns '()))))
							(if (null? fs) (values atoms cs) (lets ((atoms c (as-column atoms (car fs)))) (loop (cdr fs) atoms (cons (cons (car fs) c) cs))))))
					(below-top (λ (p) (list word-top (cons (car p) -1))))
					# the rows that start with their atom at its highest value, and with the sign turned
					(high (filter (λ (p) (and (> (car p) 0) (< (cdr p) 0))) target)) (low? (λ (row) (not (assv row high)))))
				(define (start c)
					(let ((d (fold (λ (d p) (if (or (= 0 (car p)) (low? (car p))) d (- d (* word-top (cdr p))))) (- 0 (entry c 0)) c)))
						(let ((c (foldr (λ (p r) (if (= 0 (car p)) r (cons (if (low? (car p)) p (cons (car p) (- 0 (cdr p)))) r))) '() c))) (if (= d 0) c (cons (cons 0 d) c)))))
				(define right
					(let ((z (- (fold (λ (n p) (- n (* word-top (cdr p)))) 0 high) (entry target 0))) (c (foldr (λ (p r) (if (= 0 (car p)) r (cons (cons (car p) (abs (cdr p))) r))) '() target)))
						(if (= z 0) c (cons (cons 0 z) c))))
				(define found
					(factors
						(append (map (λ (tc) (cons (car tc) (start (cdr tc)))) columns)
							(foldr
								(λ (p r)
									(let ((row (cdr p)))
										(if (low? row) (ilist (list #false (cons row 1)) r)
											(ilist (list (below-top p) (cons row 1)) (list #false (cons 0 (- 0 word-top)) (cons row -1)) r))))
								'() atoms))
						(map (λ (p) (cons (cdr p) (if (low? (cdr p)) #false (below-top p)))) atoms)
						right))
				(and found (filter car found))))
		(define (follows? cx s more) (and (certificate cx s more) #true))
		# facts on the ops in S, and on those in these facts
		(define (known-of cx s)
			(define facts (get cx 'facts '()))
			# what is at most N is at most N >> K behind the shift
			(define (shifted a)
				(define of (and (pair? a) (eq? (car a) 'lshr) (caddr a)))
				(foldr (λ (f r) (let ((n (and (= (length f) (length of)) (sum-number (sum+ f of))))) (if (and n (>= n 0)) (cons (sum- (sum (quotient n (expt 2 (cadr a)))) (the-atom a)) r) r))) '() (if of facts '())))
			(define (of-atoms s) (foldr (λ (p r) (append (shifted (car p)) (append (own-facts (car p)) r))) '() (cdr s)))
			(let ((own (of-atoms s))) (foldr (λ (f r) (append (of-atoms f) r)) own own)))
		(define (provable? cx s)
			(define facts (get cx 'facts '()))
			(cond
				((null? (cdr s)) (or (>= (car s) 0) (get cx 'false #false)))
				((and (>= (car s) 0) (all (λ (p) (> (cdr p) 0)) (cdr s))) #true)
				((any (λ (f) (and (>= (car s) (car f)) (sum=? (cons (car f) (cdr s)) f))) facts) #true)
				((and (null? (cddr s)) (= -1 (cdadr s)) (>= (car s) word-top)) #true)
				(else (follows? cx s (known-of cx s)))))
		(define (equal-in? cx a b) (or (sum=? a b) (and (provable? cx (sum- a b)) (provable? cx (sum- b a)))))

		(define (small? cx s) (provable? cx (sum- (sum word-top) s)))
		(define (op name k . ss) (the-atom (ilist name k ss)))
		# S modulo 2^K, with factors below that
		(define (residue s k)
			(define m (expt 2 k))
			(define (of-atom a)
				(if (symbol? a) (the-atom a)
					(case (car a)
						((add) (sum+ (residue (caddr a) k) (residue (cadddr a) k)))
						((sub) (sum- (residue (caddr a) k) (residue (cadddr a) k)))
						((shl) (if (>= (cadr a) k) (sum 0) (sum* (residue (caddr a) k) (expt 2 (cadr a)))))
						((trunc) (if (>= (cadr a) k) (residue (caddr a) k) (the-atom a)))
						(else (the-atom a)))))
			(let ((r (fold (λ (r p) (if (= 0 (modulo (cdr p) m)) r (sum+ r (sum* (of-atom (car p)) (cdr p))))) (sum 0) (cdr s))))
				(cons (modulo (+ (car s) (car r)) m) (foldr (λ (p r) (let ((n (modulo (cdr p) m))) (if (= n 0) r (cons (cons (car p) n) r)))) '() (cdr r)))))
		(define (divisible? s n) (all (λ (k) (= 0 (modulo k n))) (cons (car s) (map cdr (cdr s)))))
		# the value of the op NAME with the number K of the sums SS, as a sum if it is one
		(define (made cx)
			(λ (name k ss)
				(lets ((a (car ss)) (b (if (null? (cdr ss)) #false (cadr ss))))
					(define (else-op) (the-atom (ilist name k ss)))
					(case name
						((add) (let ((s (sum+ a b))) (cond ((sum-number s) => (λ (n) (sum (modulo n (+ word-top 1))))) ((and (small? cx s) (provable? cx s)) s) (else (else-op)))))
						((sub) (let ((s (sum- a b))) (cond ((sum-number s) => (λ (n) (sum (modulo n (+ word-top 1))))) ((and (provable? cx s) (small? cx s)) s)
							((provable? cx (sum- (sum -1) s)) (sum+ s (sum (+ word-top 1)))) (else (else-op)))))
						((shl) (let ((s (sum* a (expt 2 k)))) (if (small? cx s) s (else-op))))
						((lshr)
							(let ((n (sum-number a)) (m (expt 2 k)))
								(cond (n (sum (quotient n m))) ((divisible? a m) (cons (quotient (car a) m) (map (λ (p) (cons (car p) (quotient (cdr p) m))) (cdr a)))) (else (else-op)))))
						((trunc)
							(let ((r (residue a k)))
								(cond ((sum-number r) r) ((provable? cx (sum- (sum (- (expt 2 k) 1)) a)) a) (else (the-atom (list 'trunc k r))))))
						((eq lt) (let ((x (sum-number a)) (y (sum-number b))) (if (and x y) (sum (if (if (eq? name 'eq) (= x y) (< x y)) 1 0)) (else-op))))
						(else (else-op))))))
		(define (term->sum cx t)
			(define (go t) (term->sum cx t))
			(define (make name k . ts) ((made cx) name k (map go ts)))
			(cond
				((number? t) (sum t))
				((symbol? t) (let ((v (assq t (get cx 'vars '())))) (if v (cdr v) (the-atom t))))
				((and (memq (car t) '(yw_shl yw_lshr yw_trunc)) (not (number? (caddr t)))) (op (car t) (cdr t)))
				(else
					(case (car t)
						((pAdd) (sum+ (go (cadr t)) (go (caddr t))))
						((pMul) (let ((a (go (cadr t))) (b (go (caddr t)))) (if (sum-number b) (sum* a (car b)) (sum* b (car a)))))
						((yw_add) (make 'add (cadr t) (caddr t) (cadddr t)))
						((yw_sub) (make 'sub (cadr t) (caddr t) (cadddr t)))
						((yw_shl) (make 'shl (caddr t) (cadddr t)))
						((yw_lshr) (make 'lshr (caddr t) (cadddr t)))
						((yw_trunc) (make 'trunc (caddr t) (cadddr t)))
						((yw_eq) (make 'eq #false (caddr t) (cadddr t)))
						((yw_ltu) (make 'lt #false (caddr t) (cadddr t)))
						((yw_word) (the-atom (caddr t)))
						(else (op (car t) (cdr t)))))))

		(define (kind-of cx s) ((made cx) 'trunc 8 (list s)))

		# --Facts
		# CX with the fact F. A fact (when S F) holds if S isn't 0, and (unless S F) if it is. `false` says that the facts contradict each other
		(define (with-fact cx f)
			(define (with cx s)
				(if (any (λ (g) (sum=? g s)) (get cx 'facts '())) cx
					(lets ((atoms c (as-column (get cx 'atoms '()) s))) (fold (λ (cx p) (fold with cx (own-facts (car p)))) (put (add (add cx 'facts s) 'columns c) 'atoms atoms) (cdr s)))))
			(case (car f)
				((le) (with cx (cadr f)))
				((ne) (add cx 'nes (cadr f)))
				(else (add cx 'others f))))
		# whether all in S is a multiple of N, maybe by facts (div N SUM)
		(define (multiple? cx n s)
			(define fs (filter (λ (f) (and (eq? (car f) 'div) (= 0 (modulo (cadr f) n)))) (get cx 'others '())))
			(let go ((s s) (depth 2)) (or (divisible? s n) (and (> depth 0) (any (λ (f) (or (go (sum- s (caddr f)) (- depth 1)) (go (sum+ s (caddr f)) (- depth 1)))) fs)))))
		# S - N is not negative, for the largest N that all in S is a multiple of
		(define (positive cx s) (let ((n (fold (λ (n f) (if (and (eq? (car f) 'div) (> (cadr f) n) (multiple? cx (cadr f) s)) (cadr f) n)) 1 (get cx 'others '())))) (list 'le (sum- s (sum n)))))
		(define (not-0? cx s) (or (provable? cx (sum- s (sum 1))) (provable? cx (sum- (sum* s -1) (sum 1))) (any (λ (t) (or (sum=? s t) (sum=? s (sum* t -1)))) (get cx 'nes '()))))
		(define (bit? s) (and (= 0 (car s)) (pair? (cdr s)) (null? (cddr s)) (= 1 (cdadr s)) (pair? (caadr s)) (memq (car (caadr s)) '(eq lt)) #true))
		# whether S isn't 0, if WANTED, or is 0
		(define (truth? cx s wanted)
			(or (if wanted (not-0? cx s) (equal-in? cx s (sum 0)))
				(and (bit? s)
					(lets ((a (caadr s)) (x (caddr a)) (y (cadddr a)))
						(cond
							((eq? 'lt (car a)) (provable? cx (if wanted (sum- (sum- y x) (sum 1)) (sum- x y))))
							((and (bit? x) (equal? y (sum 0))) (truth? cx x (not wanted)))
							(else (if wanted (equal-in? cx x y) (not-0? cx (sum- x y)))))))))
		(define (true? cx s) (truth? cx s #true))
		(define (false? cx s) (truth? cx s #false))
		# the ops that a record in rank 0 may have, as ranges
		(define ops '((0 . 36) (117 . 120) (125 . 127) (140 . 140)))
		# what is known by the conditions of CX now: the side on which a number that isn't 0 is, and the facts under a condition that holds
		(define (settled cx)
			(let loop ((cx cx) (rounds 4))
				(lets
					((n (length (get cx 'facts '()))) (cx (if (follows? cx (sum -1) '()) (put cx 'false #true) cx))
						(cx
							(fold
								(λ (cx s)
									(cond
										((provable? cx s) (if (provable? cx (sum* s -1)) (put cx 'false #true) (with-fact cx (positive cx s))))
										((provable? cx (sum* s -1)) (with-fact cx (positive cx (sum* s -1))))
										(else cx)))
								cx (get cx 'nes '())))
						(cx
							(fold
								(λ (cx f)
									(define (is n) (equal-in? cx (if (eq? 'kind (car f)) (kind-of cx (cadr f)) (cadr f)) (sum n)))
									(case (car f)
										((when) (if (true? cx (cadr f)) (with-fact cx (caddr f)) cx))
										((unless) (if (false? cx (cadr f)) (with-fact cx (caddr f)) cx))
										((op)
											(let ((left (filter (λ (r) (not (or (provable? cx (sum- (cadr f) (sum (+ (cdr r) 1)))) (provable? cx (sum- (sum (- (car r) 1)) (cadr f)))))) ops)))
												(if (null? left) (put cx 'false #true)
													(with-fact (with-fact cx (list 'le (sum- (cadr f) (sum (caar left))))) (list 'le (sum- (sum (cdr (last left #false))) (cadr f)))))))
										((kind)
											(cond
												((is 1) (with-fact cx (list 'le (sum- (sum 15) (caddr f)))))
												((provable? cx (sum- (kind-of cx (cadr f)) (sum 3))) (with-fact cx (list 'le (sum- (sum- (the-atom 'Count) (sum 1)) (caddr f)))))
												(else cx)))
										(else cx)))
								cx (get cx 'others '()))))
					(if (or (= rounds 0) (get cx 'false #false) (= n (length (get cx 'facts '())))) cx (loop cx (- rounds 1))))))
		(define (with-facts cx fs) (settled (fold with-fact cx fs)))		(define (equality s holds) (if holds (list (list 'le s) (list 'le (sum* s -1))) (list (list 'ne s))))
		(define (less a b holds) (list 'le (if holds (sum- (sum- b a) (sum 1)) (sum- a b))))
		# what a word of 1 bit says that is 1 or 0
		(define (of-bit s holds)
			(let ((a (and (= (car s) 0) (pair? (cdr s)) (null? (cddr s)) (= 1 (cdadr s)) (caadr s))))
				(append (equality (if holds (sum- s (sum 1)) s) #true)
					(cond
						((not (pair? a)) '())
						((eq? (car a) 'eq) (append (equality (sum- (caddr a) (cadddr a)) holds) (if (sum-number (cadddr a)) (if (= 0 (car (cadddr a))) (of-bit (caddr a) (not holds)) '()) '())))
						((eq? (car a) 'lt) (list (less (caddr a) (cadddr a) holds)))
						(else '())))))
		# A - B is below C, all but A numbers, and B + C at most 2^64: then it doesn't wrap
		(define (unwrapped a c)
			(let ((x (and (= 0 (car a)) (pair? (cdr a)) (null? (cddr a)) (= 1 (cdadr a)) (caadr a))))
				(if (and (pair? x) (eq? (car x) 'sub) (sum-number c) (sum-number (cadddr x)) (<= (+ (car c) (car (cadddr x))) (+ word-top 1)))
					(let ((s (sum- (caddr x) (cadddr x)))) (list (list 'le s) (less s c #true)))
					'())))
		# the result R of a call of Linux for K octets: at most K, or an error, above 2^63
		(define (result k r) (list (list 'when (the-atom (list 'lt #false r (sum (expt 2 63)))) (list 'le (sum- k r)))))
		(define (with-condition cx c)
			(define (go c holds)
				(define (of t) (term->sum cx t))
				(case (car c)
					((wn) (go (cadr c) (not holds)))
					((paLT) (let ((a (of (cadr c))) (b (of (caddr c)))) (cons (less a b holds) (if holds (unwrapped a b) '()))))
					((yi_result) (result (of (cadr c)) (of (caddr c))))
					((wa) (append (go (cadr c) #true) (go (caddr c) #true)))
					((yw_got) (result (of (cadddr c)) (of (list-ref c 5))))
					((wceq)
						(let ((a (of (cadr c))) (b (of (caddr c))))
							(append (equality (sum- a b) holds) (if (and holds (bit? a) (memv (sum-number b) '(0 1))) (of-bit a (= 1 (car b))) '()))))
					(else '())))
			(with-facts cx (go c #true)))

		# S where nothing carries
		(define (linear s)
			(substituted s (λ (a) (the-atom a))
				(λ (name k ss)
					(case name ((add) (sum+ (car ss) (cadr ss))) ((sub) (sum- (car ss) (cadr ss))) ((shl) (sum* (car ss) (expt 2 k))) (else (the-atom (ilist name k ss)))))))

		# the facts: (le S); (when S F), (unless S F); (div N S); (kind K V), a value V may stand with the kind K, modulo 256, in a place: that of a register, 1, is
		# below 16, that of a label, neither 0, 1 nor 2, below Count; (op S), a record may have the op S; (names S N), the first N words at S are below 4096
		(define (holds? cx f)
			(define (same? g)
				(and (eq? (car f) (car g)) (= (length f) (length g))
					(all (λ (x) x) (zip (λ (x y) (cond ((and (pair? x) (number? (car x))) (and (pair? y) (number? (car y)) (equal-in? cx x y))) ((and (pair? x) (symbol? (car x))) #false) (else (equal? x y)))) (cdr f) (cdr g)))))
			(if (get cx 'false #false) #true (case (car f)
				((le)
					(let ((s (cadr f)))
						(or (provable? cx s)
							# or the contrary makes the condition of a fact true that contradicts it
							(and (pair? (cdr s)) (null? (cddr s)) (any (λ (g) (and (memq (car g) '(when unless)) (any (λ (p) (any (λ (q) (atom=? (car p) (car q))) (cdr s))) (cdr (cadr g))))) (get cx 'others '()))
								(get (with-facts cx (list (list 'le (sum- (sum -1) s)))) 'false #false)))))
				((when) (or (false? cx (cadr f)) (holds? (with-facts cx (if (bit? (cadr f)) (of-bit (cadr f) #true) (list (list 'ne (cadr f))))) (caddr f))))
				((unless) (or (true? cx (cadr f)) (holds? (with-facts cx (if (bit? (cadr f)) (of-bit (cadr f) #false) (equality (cadr f) #true))) (caddr f))))
				((div) (multiple? cx (cadr f) (caddr f)))
				((kind)
					(lets
						((k (kind-of cx (cadr f))) (v (caddr f)) (is (λ (n) (equal-in? cx k (sum n))))
							(register (λ () (provable? cx (sum- (sum 15) v)))) (label (λ () (provable? cx (sum- (sum- (the-atom 'Count) (sum 1)) v)))))
						(or (is 0) (is 2)
							(cond ((is 1) (register)) ((provable? cx (sum- k (sum 3))) (label)) (else (and (register) (label))))
							(any (λ (g) (and (eq? (car g) 'kind) (equal-in? cx v (caddr g)) (sum=? k (kind-of cx (cadr g))))) (get cx 'others '())))))
				((names)
					(lets ((from (cadr f)) (n (caddr f)) (less (sum- n (sum 1))))
						(define (first? m) (any (λ (g) (and (eq? (car g) 'names) (sum=? from (cadr g)) (provable? cx (sum- (caddr g) m)))) (get cx 'others '())))
						(or (provable? cx (sum* n -1)) (first? n)
							(and (or (provable? cx (sum* less -1)) (first? less)) (provable? cx (sum- (sum 4095) (word-at (sum+ from (sum* less 8)))))))))
				((op) (or (any same? (get cx 'others '())) (any (λ (r) (and (provable? cx (sum- (cadr f) (sum (car r)))) (provable? cx (sum- (sum (cdr r)) (cadr f))))) ops)))
				(else (any same? (get cx 'others '()))))))
))
