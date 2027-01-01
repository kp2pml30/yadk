# Proofs of linear facts as MMU, by the theorems of linear.scm: no search, but the factors that `certificate` of facts.scm gives
#
# A sum is that of facts.scm, a side of a fact one without negative numbers whose atoms ascend. SEEN is that of number-proofs.scm, and also has the proofs from here, so that
# each equation of sums is proved 1 time. Each procedure of these gives the name of a proof and SEEN with it
(define-library (backend baseline proof certificates)
	(import (owl toplevel)
		(backend baseline proof facts)
		(only (backend baseline proof number-proofs) num power-of-2? number-proof))
	(export sorted with-pointers sides side-term merged scaled plus-proof times-proof le-proof absurd-proof with-proof proof-of name-of nat-proof start-proofs all-lets)
	(begin
		(define str string-append)
		(define start-proofs (cons empty '()))
		# the name of the proof with this KEY, or #false
		(define (proof-of seen key) (get (car seen) key #false))
		(define (with-proof seen key p)
			(lets ((n (get (car seen) '%count 0)) (name (string->symbol (str "k" (number->string n)))))
				(values name (cons (put (put (car seen) '%count (+ n 1)) key name) (cons (cons name p) (cdr seen))))))
		# BODY behind all of SEEN that it needs
		(define (all-lets seen body)
			(define (named ff p) (cond ((symbol? p) (put ff p #true)) ((pair? p) (named (named ff (car p)) (cdr p))) (else ff)))
			(let loop ((ls (cdr seen)) (needed (named empty body)) (body body))
				(cond
					((null? ls) body)
					((get needed (caar ls) #false) (loop (cdr ls) (named needed (cdar ls)) (list ':let (caar ls) (cdar ls) body)))
					(else (loop (cdr ls) needed body)))))
		(define (nat-proof n seen) (number-proof 'nat (list n) seen))
		(define (hex n) (number->string n 16))

		# --Sums
		(define (compare x y) # -1, 0 or 1 for atoms and what they consist of
			(define (rank x) (cond ((number? x) 0) ((symbol? x) 1) ((null? x) 2) ((pair? x) 3) (else 4)))
			(define (sign a b) (cond ((< a b) -1) ((> a b) 1) (else 0)))
			(cond
				((not (= (rank x) (rank y))) (sign (rank x) (rank y)))
				((number? x) (sign x y))
				((symbol? x) (if (eq? x y) 0 (let loop ((a (string->list (symbol->string x))) (b (string->list (symbol->string y)))) (cond ((null? a) -1) ((null? b) 1) ((= (car a) (car b)) (loop (cdr a) (cdr b))) (else (sign (car a) (car b)))))))
				((pair? x) (let ((c (compare (car x) (car y)))) (if (= c 0) (compare (cdr x) (cdr y)) c)))
				(else 0)))
		(define (atom<? a b) (< (compare a b) 0))
		# S with its atoms in their order, also those inside of an atom
		(define (sorted s)
			(define (inner a) (cond ((symbol? a) a) ((word-atom? a) (cons 'W (sorted (cdr a)))) (else (ilist (car a) (cadr a) (map sorted (cddr a))))))
			(cons (car s) (sort (λ (p q) (atom<? (car p) (car q))) (map (λ (p) (cons (inner (car p)) (cdr p))) (cdr s)))))
		# FACTS behind those that say what each of PS, (PARAMETER . ADDRESS), is. Called where the addresses are made: a library that negates a large number of another one isn't cached
		(define (with-pointers ps facts)
			(foldr (λ (p r) (ilist (list 'le (sorted (sum- (car p) (cdr p)))) (list 'le (sorted (sum- (cdr p) (car p)))) r)) facts ps))
		# the sides N and P of the fact that S isn't negative: N is at most P
		(define (sides s)
			(define (side f) (cons (max 0 (f (car s))) (foldr (λ (p r) (if (> (f (cdr p)) 0) (cons (cons (car p) (f (cdr p))) r) r)) '() (cdr s))))
			(values (side (λ (n) (- 0 n))) (side (λ (n) n))))
		# the term of the side S, where TERM gives that of an atom
		(define (side-term term s) (foldr (λ (p r) (list 'yl_m (num (cdr p)) (term (car p)) r)) (num (car s)) (cdr s)))
		(define (merged s t)
			(cons (+ (car s) (car t))
				(let loop ((s (cdr s)) (t (cdr t)))
					(cond ((null? s) t) ((null? t) s)
						(else (let ((c (compare (caar s) (caar t)))) (cond ((< c 0) (cons (car s) (loop (cdr s) t))) ((> c 0) (cons (car t) (loop s (cdr t)))) (else (cons (cons (caar s) (+ (cdar s) (cdar t))) (loop (cdr s) (cdr t)))))))))))
		(define (scaled k s) (cons (* k (car s)) (map (λ (p) (cons (car p) (* k (cdr p)))) (cdr s))))
		(define (name-of prefix . xs) (string->symbol (list->string (append (string->list prefix) (foldr (λ (x r) (cons #\_ (render x r))) '() xs)))))

		# yl_sum S T (S + T)
		(define (plus-proof term s t seen)
			(define name (name-of "plus" s t))
			(define (of s) (side-term term s))
			(define (tail s) (cons (car s) (cddr s)))
			(if (proof-of seen name) (values (proof-of seen name) seen)
				(let ((c (cond ((and (null? (cdr s)) (null? (cdr t))) #false) ((null? (cdr s)) 1) ((null? (cdr t)) -1) (else (compare (caadr s) (caadr t))))))
					(cond
						((not c)
							(lets ((a (car s)) (b (car t)) (p seen (nat-proof a seen)) (q seen (nat-proof b seen)) (e seen (number-proof 'add (list a b) seen)))
								(with-proof seen name (list 'yl_sum_n (list (num a) (num b) (num (+ a b))) p q e))))
						((= c 0)
							(lets ((s1 (tail s)) (t1 (tail t)) (j (cdadr s)) (k (cdadr t)) (p seen (nat-proof j seen)) (q seen (nat-proof k seen)) (e seen (number-proof 'add (list j k) seen)) (h seen (plus-proof term s1 t1 seen)))
								(with-proof seen name (list 'yl_sum_two (list (num j) (num k) (num (+ j k)) (term (caadr s)) (of s1) (of t1) (of (merged s1 t1))) p q e h))))
						((< c 0)
							(lets ((s1 (tail s)) (k (cdadr s)) (p seen (nat-proof k seen)) (h seen (plus-proof term s1 t seen)))
								(with-proof seen name (list 'yl_sum_left (list (num k) (term (caadr s)) (of s1) (of t) (of (merged s1 t))) p h))))
						(else
							(lets ((t1 (tail t)) (k (cdadr t)) (p seen (nat-proof k seen)) (h seen (plus-proof term s t1 seen)))
								(with-proof seen name (list 'yl_sum_right (list (num k) (term (caadr t)) (of s) (of t1) (of (merged s t1))) p h))))))))
		# pMul K J = K * J
		(define (product-proof k j seen)
			(define name (name-of "product" k j))
			(define h (quotient j 2))
			(cond
				((proof-of seen name) => (λ (p) (values p seen)))
				((power-of-2? j) (number-proof 'mul (list k j) seen))
				((= j 0) (lets ((p seen (nat-proof k seen))) (with-proof seen name (list 'yl_mul_none (list (num k)) p))))
				(else
					(lets ((p seen (nat-proof k seen)) (q seen (nat-proof h seen)) (e seen (product-proof k h seen)))
						(if (even? j) (with-proof seen name (list 'yk_mul0 (list (num k) (num h) (num (* k h))) p q e))
							(lets
								((c (* k h)) (a seen (number-proof 'add (list (* 2 c) k) seen)) (stmt (λ (x) (list 'wceq (list 'pAdd x (num k)) (num (* k j)))))
									(open (list 'Tb0 (num c))) (a (if (power-of-2? c) (list ':conv (stmt open) (stmt (list ':sym (list ':unfold (car (num (* 2 c))) '() '() open))) a) a)))
								(with-proof seen name (list 'yl_mul1 (list (num k) (num h) (num c) (num (* k j))) p q e a))))))))
		# yl_times K S (K * S)
		(define (times-proof term k s seen)
			(define name (name-of "times" k s))
			(define (of s) (side-term term s))
			(cond
				((proof-of seen name) => (λ (p) (values p seen)))
				((null? (cdr s))
					(lets ((p seen (nat-proof k seen)) (q seen (nat-proof (car s) seen)) (e seen (product-proof k (car s) seen)))
						(with-proof seen name (list 'yl_times_n (list (num k) (num (car s)) (num (* k (car s)))) p q e))))
				(else
					(lets ((s1 (cons (car s) (cddr s))) (j (cdadr s)) (p seen (nat-proof j seen)) (e seen (product-proof k j seen)) (h seen (times-proof term k s1 seen)))
						(with-proof seen name (list 'yl_times_m (list (num k) (num j) (num (* k j)) (term (caadr s)) (of s1) (of (scaled k s1))) p e h))))))

		# --Facts by certificates
		(define (common ns) (fold (λ (d n) (let ((e (denominator n))) (quotient (* d e) (gcd d e)))) 1 ns))
		# the sum L, R of FACTORS, ((SUM . NUMBER) ...), and the proof of `Q → yl_le L R`; GIVEN is (SUM SEEN) → (values PROOF SEEN) for a fact
		(define (summed Q term given fs seen)
			(define (of s) (side-term term s))
			(let loop ((fs fs) (l #false) (r #false) (proof #false) (seen seen))
				(if (null? fs) (values l r proof seen)
					(lets
						((k (cdar fs)) (n p (sides (sorted (caar fs)))) (h seen (given (caar fs) seen))
							(n p h seen
								(if (= k 1) (values n p h seen)
									(lets ((x seen (times-proof term k n seen)) (y seen (times-proof term k p seen)))
										(values (scaled k n) (scaled k p) (list 'yl_le_times (list Q (num k) (of n) (of p) (of (scaled k n)) (of (scaled k p))) x y h) seen)))))
						(if (not l) (loop (cdr fs) n p h seen)
							(lets ((x seen (plus-proof term l n seen)) (y seen (plus-proof term r p seen)) (l1 (merged l n)) (r1 (merged r p)))
								(loop (cdr fs) l1 r1 (list 'yl_le_add (list Q (of l) (of r) (of n) (of p) (of l1) (of r1)) x y proof h) seen)))))))
		(define (less s t)
			(cons (- (car s) (car t))
				(foldr (λ (p r) (let ((k (- (cdr p) (let ((q (find (λ (q) (= 0 (compare (car p) (car q)))) (cdr t)))) (if q (cdr q) 0))))) (cond ((= k 0) r) ((< k 0) (error "certificates: too little of " (car p))) (else (cons (cons (car p) k) r))))) '() (cdr s))))
		# `Q → yl_le N P` by FACTORS of `certificate` for P - N, where both may have more of the same
		(define (le-proof Q term given factors n p seen)
			(define (of s) (side-term term s))
			(lets
				((d (common (map cdr factors))) (l r h seen (summed Q term given (map (λ (f) (cons (car f) (* d (cdr f)))) factors) seen)))
				(if (not h)
					(lets ((t (less p n)) (x seen (plus-proof term n t seen))) (values (list 'yl_le_none (list Q (of n) (of p) (of t)) x) seen))
					(lets
						((n1 (scaled d n)) (p1 (scaled d p)) (f1 (merged p1 l)) (g (merged r n1)) (e (max 0 (- (car g) (car f1)))) (f (cons (+ e (car f1)) (cdr f1))) (t (less f g))
							(x seen (plus-proof term p1 l seen)) (y seen (plus-proof term r n1 seen)) (z seen (plus-proof term g t seen)))
						(if (and (= d 1) (= e 0))
							(values (list 'yl_le_to (list Q (of n) (of p) (of l) (of r) (of t) (of g) (of f)) x y z h) seen)
							(lets ((a seen (times-proof term d n seen)) (b seen (times-proof term d p seen)) (c seen (number-proof 'lt (list e d) seen)) (w seen (plus-proof term f1 (list e) seen)))
								(values (list 'yl_le_div (list Q (num d) (num e) (of n) (of p) (of n1) (of p1) (of l) (of r) (of t) (of g) (of f) (of f1)) a b c x w y z h) seen)))))))
		# `Q → A` by FACTORS that show that -1 isn't negative
		(define (absurd-proof Q term given factors a seen)
			(lets ((h seen (le-proof Q term given factors (list 1) (list 0) seen)) (l seen (number-proof 'lt '(0 1) seen)))
				(values (list 'yl_absurd (list Q a (num 1) (num 0)) l h) seen)))
))
