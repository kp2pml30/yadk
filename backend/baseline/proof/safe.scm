# Theorems that a block needs nothing but what `shape.scm` says of its start, and leaves the same of the next ones, from the theorems of walk-*.scm
#
#   (define F (safe-blocks F DECLS WAITING))     yv_BLOCK for each block whose walk is in DECLS, but for those of WAITING, which aren't proved yet
#   (define F (back-theorems F))                 yv_back_P_at and yv_back_P_up for each procedure P: `yv_back_P` with equal words, and with more that is left
#
# yv_BLOCK has the hypotheses of the walk on the program, the names and the parameters, then `s`, the state, `f`, the facts of the block, and `to_*`, that a state at a next
# block with what holds there is in I. The words of memory that the walk has as variables are `yw_get M ADDRESS` here
#
# Proofs are MMU that is made directly. ST is the SEEN of certificates.scm: all proofs so far by name, and what is known of terms by keys. A context is what a proof is under:
# #(ID WFF PARENT CONDITION HOST KNOWN PENDING), HOST that of facts.scm, KNOWN has (SUM CONTEXT . PROOF) for each fact there, PENDING those under a condition. Atoms are always words
# of the memory at the start, so what an end stores is known as sums of these
(define-library (backend baseline proof safe)
	(import (owl toplevel)
		(only (core form) assert-text)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof number-proofs) num number-proof)
		(backend baseline proof certificates)
		(only (backend baseline proof share) shared)
		(backend baseline proof facts)
		(backend baseline proof formulas)
		(only (backend baseline proof shape) run-facts core-facts)
		(only (backend baseline proof shape-facts) shape-facts)
		(only (backend baseline proof start-shape) start? start-base start-target start-splits)
		(backend baseline proof record-forms))
	(export safe-block safe-blocks read-block kept-block kept-blocks path-blocks fact-theorem back-theorems theorem-of replaced raw-number names-of)
	(begin
		(define str string-append)
		(define at vector-ref)

		# --The theorems of the walks: #(NAME CLASSES SETS HYPOTHESES), a hypothesis is (NAME STATEMENT), and CLASSES are all behind Q
		(define (theorem-of text)
			(define ts (cddr (tokens (string->list text))))
			(define (names ts r) (if (equal? (car ts) "class") (values (cdr ts) (reverse r)) (names (cdr ts) (cons (string->symbol (list->string (filter (λ (c) (not (eqv? c #\:))) (string->list (car ts))))) r))))
			(define (from ts s) (if (equal? (car ts) s) (cdr ts) (from (cdr ts) s)))
			(lets
				((rest classes (names (from (from ts "wff") "(") '()))
					# {i n: set}
					(sets
						(let loop ((ts (from rest ")")) (r '()))
							(if (equal? (car ts) "set}") (reverse r) (loop (cdr ts) (cons (string->symbol (list->string (filter (λ (c) (not (memv c '(#\{ #\:)))) (string->list (car ts))))) r)))))
					(atom
						(λ (s) (let ((x (string->symbol s))) (cond ((memq x classes) x) ((eq? x 'Q) 'Q) ((memq x sets) (list 'cv x)) (else (list x))))))
					(applied (λ (head args) (if (null? args) head (append head args)))))
				(let loop ((ts rest) (hs '()))
					(cond
						((null? ts) (vector (string->symbol (cadr (tokens (string->list text)))) classes sets (reverse hs)))
						((and (pair? (cdr ts)) (equal? (cadr ts) "$") (not (equal? (car ts) ":")) (eqv? #\: (last (string->list (car ts)) #false)))
							(lets ((cs (string->list (car ts))) (x rest (formula-by atom applied (cddr ts)))) (loop (cdr rest) (cons (list (string->symbol (list->string (take cs (- (length cs) 1)))) x) hs))))
						(else (loop (cdr ts) hs))))))
		(define (replaced t vars) # variables by their terms
			(cond ((symbol? t) (let ((v (assq t vars))) (if v (cdr v) t))) ((and (pair? t) (eq? (car t) 'cv)) t) ((pair? t) (cons (car t) (map (λ (x) (replaced x vars)) (cdr t)))) (else t)))
		(define (constant-of t) # the number of a name of code.mm0
			(let ((s (symbol->string (car t)))) (and (null? (cdr t)) (> (string-length s) 4) (has? '("blf_" "blc_") (substring s 0 4)) (number-of s))))
		# (T with the numbers of names, and the conversion from T to that, or T)
		(define (unnamed t)
			(cond
				((or (symbol? t) (eq? (car t) 'cv)) (cons t t))
				((null? (cdr t)) (let ((n (constant-of t))) (if n (cons (num n) (list ':unfold (car t) '() '() (num n))) (cons t t))))
				(else (let ((xs (map unnamed (cdr t)))) (cons (cons (car t) (map car xs)) (cons (car t) (map cdr xs)))))))
		(define (raw-number t)
			(and (pair? t)
				(cond
					((eq? (car t) 'mz) 0)
					((eq? (car t) 'Tb0) (let ((n (raw-number (cadr t)))) (and n (* 2 n))))
					((eq? (car t) 'Tb1) (let ((n (raw-number (cadr t)))) (and n (+ 1 (* 2 n)))))
					((null? (cdr t)) (let ((cs (string->list (symbol->string (car t))))) (and (eqv? (car cs) #\u) (string->number (list->string (cdr cs)) 16))))
					(else #false))))

		# --Proofs
		(define (note st p) (if (symbol? p) (values st p) (lets ((h st (with-proof st '%last p))) (values st h))))
		(define (remember st key data) (cons (put (car st) key data) (cdr st)))
		(define (id c) (at c 0))
		(define (wff c) (at c 1))
		(define (parent c) (at c 2))
		(define (host c) (at c 4))
		(define (known c) (at c 5))
		# the proof H of STMT under the context FROM as one under C, which is in it
		(define (lifted st c from stmt h)
			(if (eq? (id c) (id from)) (values st h)
				(let ((key (sym "lift " (symbol->string (id c)) " " (symbol->string h))))
					(if (proof-of st key) (values st (proof-of st key))
						(lets ((st p (lifted st (parent c) from stmt h)) (st g (note st (list 'yz_lift (list (wff (parent c)) (at c 3) stmt) p)))) (values (remember st key g) g))))))
		(define (always st c stmt p) (note st (list 'yz_always (list (wff c) stmt) p)))
		(define (key-of c what t) (name-of (str (symbol->string (id c)) what) t))
		# what is known as WHAT of T in C or a context that it is in: (CONTEXT . DATA)
		(define (recalled st c what t) (and c (or (proof-of st (key-of c what t)) (recalled st (parent c) what t))))
		(define (keep st c what t data) (remember st (key-of c what t) (cons c data)))

		# --Sums of terms
		(define term-parameters '(X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11))
		(define term (atom-term 'M term-parameters))
		(define (S s) (side-term term s))
		(define (is-stmt t s) (lets ((n p (sides s))) (list 'yl_is t (S n) (S p))))
		(define (plus st s t) (lets ((h st (plus-proof term s t st))) (values st h)))
		(define (times st k s) (lets ((h st (times-proof term k s st))) (values st h)))
		(define (nats st . ns) (lets ((h st (nat-proof (car ns) st))) (values st h)))
		(define (number st kind . xs) (lets ((h st (number-proof kind xs st))) (values st h)))
		(define constant (λ (n) (list n)))
		(define last-op (cdr (last ops #false)))
		# theorems of `ops` on a width
		(define (top-of width) (list (if (= width 64) 'yv_top (sym "yv_top_" (dec width))) '()))
		(define (width-zero k) (list (sym "yv_zero_" (dec k)) '()))
		(define (width-below k) (list (sym "yv_below_" (dec k)) '()))
		(define-values (absurd le follows? wide-bits value compared bits argument-bits nat ge lt equal apart both-nat four-nat within? besides area area-of root-proof part-of-end root-memory with-le with-condition-of with-fact-of context-under settled side-nat) (let () # these call each other
		# the sides N and P of a sum without what is on both, by H: `yl_is T N P`
		(define (cancelled st c t n p h)
			(lets ((s (sorted (sum- p n))) (n1 p1 (sides s)))
				(if (equal? n n1) (values st s h)
					(lets ((common (sorted (sum- n n1))) (st x (plus st n1 common)) (st y (plus st p1 common))) (values st s (list 'yl_is_less (list (wff c) t (S n1) (S p1) (S common) (S n) (S p)) x y h))))))
		# `yl_le N P` under C
		(define (le st c n p) (le-by st c n p #false))
		(define (le-by st c n p more) # by the facts MORE on ops, or all that are known of them
			(define s (sorted (sum- p n)))
			(define key (list n p))
			(define old (recalled st c "le" key))
			(if old (lifted st c (car old) (list 'yl_le (S n) (S p)) (cdr old))
				(let ((fs (certificate (host c) s (or more (known-of (host c) s)))))
					(if (not fs)
						# a comparison in it may be decided here, without a fact that says so
						(let ((test (find (λ (x) (and x (boolean? (truth c x)) (not (follows? c (sum- (the-atom x) (constant 1)))) (not (follows? c (sum* (the-atom x) -1))))) (map (λ (a) (comparison-in (the-atom a))) (atoms-of s)))))
							(if (not test) (error "safe: doesn't follow: " (list 'le s 'at (id c)))
								(lets ((yes? (truth c test)) (t (term test)) (st e (comparison st c t yes?)) (st c (with-condition-of st c (list 'wceq t (num (if yes? 1 0))) e))) (le st c n p))))
						(lets ((h st (le-proof (wff c) term (λ (f st) (lets ((st h (given st c f))) (values h st))) fs n p st)) (st h (note st h))) (values (keep st c "le" key h) h))))))
		# X under C, whose facts contradict each other, or #false if they don't
		(define (absurd st c x)
			(let ((fs (certificate (host c) (constant -1) (known-of (host c) (constant -1)))))
				(if (not fs) (values st #false)
					(lets ((p st (absurd-proof (wff c) term (λ (f st) (lets ((st h (given st c f))) (values h st))) fs x st))) (note st p)))))
		# what holds of the ops in S by themselves
		(define (op? a) (and (pair? a) (not (word-atom? a))))
		(define (follows? c s) (and (certificate (host c) s (known-of (host c) s)) #true))
		# the atom that S says of that it is at most a number behind a shift
		(define (shifted-in s) (and (pair? (cdr s)) (null? (cddr s)) (= -1 (cdadr s)) (<= 0 (car s) (- most 1)) (let ((a (caadr s))) (and (op? a) (eq? 'lshr (car a)) a))))
		# the fact S of a certificate
		(define (given st c s)
			(define k (find (λ (k) (sum=? (car k) s)) (known c)))
			(define of (find (λ (a) (and (op? a) (any (λ (f) (sum=? f s)) (own-facts a)))) (atoms-of s)))
			(cond
				(k (lets ((n p (sides (sorted s)))) (lifted st c (cadr k) (list 'yl_le (S n) (S p)) (cddr k))))
				(of (own-proof st c of s))
				((shifted-in s) =>
					(λ (a)
						(lets
							((t (term a)) (U (num (car s))) (k (expt 2 (cadr a))) (C (num k)) (st n (nat st c t)) (st m (nats st (car s)))
								# by what the shift itself gives, not by S
								(st _ (le-by st c (merged (scaled k (the-atom a)) (constant 1)) (constant (* k (+ (car s) 1))) (own-facts a))) (st l (lt st c (list 'pMul t C) (list 'pMul (list 'pAdd U (num 1)) C)))
								(st l (note st (list (sym "yx_shifted_" (dec (cadr a))) (list (wff c) t U) n m l))) (st i (note st (list 'yl_is_atom (list (wff c) t) n))) (st j (note st (list 'yl_is_num (list (wff c) U) m))) (x (the-atom a)) (st e (plus st x (constant 0))) (st f (plus st (constant (car s)) (constant 0))))
							(note st (list 'yl_of_ge (list (wff c) U t (num 0) U (num 0) (S x) (S x) U) e f j i l)))))
				((and (= (car s) most) (pair? (cdr s)) (null? (cddr s)) (= -1 (cdadr s)))
					(lets ((t (term (caadr (sorted s)))) (st b (bits st c t)) (st u (nats st most))) (note st (list 'yl_word_top (list (wff c) (num 64) t (num most)) u '(yv_top ()) b))))
				(else (error "safe: no proof of the fact " (list s (id c))))))

		# `yl_is T N P` for T, the term `difference` of S
		(define (difference-is st c s)
			(lets ((n p (sides (sorted s))))
				(if (equal? n '(0)) (lets ((st h (side-nat st p))) (note st (list 'yl_is_num (list (wff c) (S p)) h)))
					(lets ((st h (le st c n p))) (note st (list 'yx_less_is (list (wff c) (S n) (S p)) h))))))
		(define (side-nat st s)
			(if (null? (cdr s)) (nats st (car s))
				(lets ((rest (cons (car s) (cddr s))) (st h (side-nat st rest)) (st k (nats st (cdadr s)))) (note st (list 'yx_sum_nat (list (num (cdadr s)) (term (caadr s)) (S rest)) k h)))))
		# the fact S of the op A by itself
		(define (own-proof st c a s)
			(define Q (wff c))
			(define t (term a))
			(define k (cadr a))
			(define x (the-atom a))
			(define (below width) # at most the largest number of these bits
				(lets ((U (- (expt 2 width) 1)) (st u (nats st U)) (st b (op-bits st c t))) (note st (list 'yl_word_top (list Q (num width) t (num U)) u (top-of width) b))))
			(define (above st b u i v j h) # by H: `¬ paLT B V`, where I and J have the sums U of B, and V
				(lets ((m r (sides (sorted u))) (n p (sides (sorted (cdr v)))) (x (merged r n)) (y (merged p m)) (st e (plus st r n)) (st f (plus st p m)))
					(lets ((st l (note st (list 'yl_of_ge (list Q b (car v) (S m) (S r) (S n) (S p) (S (merged p m)) (S (merged r n))) f e i j h))) (st l _ (normal st c (merged p m) (merged r n) l))) (values st l))))
			(cond
				((memq (car a) '(eq lt)) (below 1))
				((and (eq? (car a) 'trunc) (sum=? s (sum- (sum (- (expt 2 k) 1)) x))) (below k))
				(else
					(lets ((of (caddr a)) (b (difference term of)) (C (expt 2 k)) (st bb (bits st c b)) (st i (difference-is st c of)) (st kk (nats st k)) (st na (nat st c t)) (st j (note st (list 'yl_is_atom (list Q t) na))))
						(if (eq? (car a) 'trunc)
							(lets ((st h (note st (list 'yx_trunc_low (list Q (num 64) (num k) b) (width-zero k) (width-below k) bb)))) (above st b of i (cons t x) j h))
							(lets
								((pow (list (sym "yv_pow_" (dec k)) '())) (st z (number st 'lt 0 C)) (st c1 (nats st C)) (st e (times st C (list 0))) (st g (times st C x)) (v (list 'pMul t (num C)))
									(st jc (note st (list 'yl_is_times (list Q t (num C) (num 0) (S x) (num 0) (S (scaled C x))) e g j))) (low (scaled C x)))
								(if (sum=? s (sum- of low))
									(lets ((st h (note st (list 'yx_lshr_low (list Q (num 64) (num k) b (num C)) kk pow z bb)))) (above st b of i (cons v low) jc h))
									(lets
										((U (- C 1)) (st u (nats st U)) (w (list 'pAdd v (num U))) (high (merged low (constant U)))
											(st h (note st (list 'yx_lshr_high (list Q (num 64) (num k) b (num C) (num U)) kk pow z u (top-of k) bb)))
											(st iu (note st (list 'yl_is_num (list Q (num U)) u))) (st e0 (plus st (constant 0) (constant 0))) (st e1 (plus st low (constant U)))
											(st jw (note st (list 'yl_is_sum (list Q v (num U) (num 0) (S low) (num 0) (num U) (num 0) (S high)) e0 e1 jc iu))))
										(above st w high jw (cons b of) i h)))))))))
		# the bits of the op T, in its own width
		(define (op-bits st c t)
			(define Q (wff c))
			(define (wide? i) (equal? (list-ref t i) (num 64)))
			(if (and (not (memq (car t) '(yw_eq yw_ltu))) (not (wide? 1))) (error "safe: an op on less than 64 bits: " t)
				(case (car t)
					((yw_add yw_sub) (lets ((a (caddr t)) (b (cadddr t)) (st h (bits st c a)) (st g (bits st c b))) (note st (list (if (eq? (car t) 'yw_add) 'yx_add_bits 'yx_sub_bits) (list Q (num 64) a b) h g))))
					((yw_eq yw_ltu) (note st (list (if (eq? (car t) 'yw_eq) 'yx_eq_bits 'yx_ltu_bits) (cons Q (cdr t)))))
					(else
						(lets ((kt (caddr t)) (k (raw-number kt)) (a (cadddr t)) (st h (bits st c a)) (st kk (nats st k)) (C (expt 2 k)))
							(case (car t)
								((yw_shl) (note st (list 'yx_shl_bits (list Q (num 64) kt a) kk h)))
								((yw_lshr) (lets ((st z (number st 'lt 0 C))) (note st (list 'yx_lshr_bits (list Q (num 64) kt a (num C)) kk (list (sym "yv_pow_" (dec k)) '()) z h))))
								(else (note st (list 'yx_trunc_bits (list Q (num 64) kt a) (width-zero k) (width-below k) h)))))))))
		# 64 bits by those of T, which has WIDTH
		(define (wide-bits st c t width h)
			(lets ((V (- (expt 2 width) 1)) (st v (nats st V)) (st u (nats st most)) (st l (number st 'ge most V))) (note st (list 'yx_bits_in (list (wff c) (num width) (num V) (num most) t) v u (top-of width) '(yv_top ()) l h))))
		# the op T by the sums SS of what it is applied to, as an atom
		(define (op-value st c t name k xs)
			(define Q (wff c))
			(let loop ((as xs) (st st) (ss '()) (es '()))
				(if (pair? as)
					(lets ((x (car as)) (st s h (value st c x)) (y (difference term s)))
						(if (equal? x y) (lets ((st e (always st c (list 'wceq x x) (list 'mEqId (list x))))) (loop (cdr as) st (cons s ss) (cons e es)))
							(lets ((st g (difference-is st c s)) (n p (sides s)) (st e (note st (list 'yl_is_same (list Q x y (S n) (S p)) h g))) (st b (bits st c x)) (st b (note st (list 'yx_bits_at (list Q (num 64) x y) e b))))
								(loop (cdr as) (keep st c "bits" y b) (cons s ss) (cons e es)))))
					(lets
						((ss (reverse ss)) (a (ilist name k ss)) (u (term a)) (two? (memq name '(add sub eq lt))) (args (append xs (cddr (if two? u (cdr u)))))
							(st e (note st (append (list (cdr (assq name '((add . yx_add_at) (sub . yx_sub_at) (shl . yx_shl_at) (lshr . yx_lshr_at) (trunc . yx_trunc_at) (eq . yx_eq_at) (lt . yx_ltu_at)))) (cons Q (append (if two? (list (cadr t)) (list (cadr t) (caddr t))) args))) (reverse es))))
							(st h (nat st c t)))
						(values st (the-atom a) (list 'yx_is_at (list Q t u) e h))))))
		# the sum of T, and `yl_is T N P` for its sides
		(define (value st c t0)
			(define old (let ((r (recalled st c "is" t0))) (and r (or (eq? (id (car r)) (id c)) (not (any op? (atoms-of (cadr r))))) r)))
			(if old (lets ((st h (lifted st c (car old) (is-stmt t0 (cadr old)) (cddr old)))) (values st (cadr old) h))
				(lets ((st s p (new-value st c t0)) (st h (note st p))) (values (keep st c "is" t0 (cons s h)) s h))))
		(define (new-value st c t)
			(define Q (wff c))
			(define n (raw-number t))
			(cond
				((or (symbol? t) (memq (car t) '(yw_word cv)))
					(lets ((st h (nat st c t)) (a (cond ((and (pair? t) (eq? (car t) 'cv)) (cadr t)) ((pair? t) (car (caddr t))) ((assq t '((Opens_end . Opens-end) (Octets . octets) (Changes . changes))) => cdr) (else t))))
						(values st (the-atom a) (list 'yl_is_atom (list Q t) h))))
				(n (lets ((st h (nats st n))) (values st (list n) (list 'yl_is_num (list Q t) h))))
				((constant-of t) =>
					(λ (n)
						(lets ((st h (nats st n)) (stmt (λ (t) (list 'wi Q (list 'yl_is t (num 0) (num n))))))
							(values st (list n) (list ':conv (stmt t) (stmt (list ':unfold (car t) '() '() (num n))) (list 'yl_is_num (list Q (num n)) h))))))
				(else
					(case (car t)
						((pAdd)
							(lets ((a (cadr t)) (b (caddr t)) (st s h (value st c a)) (st u k (value st c b)) (n p (sides s)) (m r (sides u)) (x (merged n m)) (y (merged p r)) (st e (plus st n m)) (st f (plus st p r)))
								(cancelled st c t x y (list 'yl_is_sum (list Q a b (S n) (S p) (S m) (S r) (S x) (S y)) e f h k))))
						((yl_m)
							(lets
								((k (raw-number (cadr t))) (a (caddr t)) (r (cadddr t)) (st s h (value st c a)) (st u g (value st c r)) (n p (sides s)) (m q (sides u))
									(kn (scaled k n)) (kp (scaled k p)) (v (merged kn m)) (w (merged kp q)) (st x (times st k n)) (st y (times st k p)) (st e (plus st kn m)) (st f (plus st kp q)))
								(cancelled st c t v w (list 'yl_is_m (list Q (cadr t) a r (S n) (S p) (S m) (S q) (S kn) (S kp) (S v) (S w)) x y e f h g))))
						((pMul)
							(lets ((a (cadr t)) (k (raw-number (caddr t))) (st s h (value st c a)) (n p (sides s)) (kn (scaled k n)) (kp (scaled k p)) (st x (times st k n)) (st y (times st k p)))
								(values st (sorted (sum* s k)) (list 'yl_is_times (list Q a (caddr t) (S n) (S p) (S kn) (S kp)) x y h))))
						((yw_add)
							(lets ((a (caddr t)) (b (cadddr t)) (st s h (value st c (list 'pAdd a b))) (n p (sides s)) (z (merged n (constant most))))
								(if (not (follows? c (sum- (sum most) s))) (op-value st c t 'add 64 (list a b))
									(lets ((st l (le st c p z)) (st u (nats st most)) (st e (plus st n (constant most))) (st ba (bits st c a)) (st bb (bits st c b)))
										(values st s (list 'yl_word_add (list Q (num 64) a b (num most) (S n) (S p) (S z)) u '(yv_top ()) e ba bb h l))))))
						((yw_shl)
							(lets ((k (raw-number (caddr t))) (a (cadddr t)) (C (expt 2 k)) (st s h (value st c (list 'pMul a (num C)))) (n p (sides s)) (z (merged n (constant most))))
								(if (not (follows? c (sum- (sum most) s))) (op-value st c t 'shl k (list a))
									(lets ((st l (le st c p z)) (st u (nats st most)) (st e (plus st n (constant most))) (st ba (bits st c a)) (st kk (nats st k)))
										(values st s (list 'yv_word_shl (list Q (num 64) (caddr t) (num C) a (num most) (S n) (S p) (S z)) u '(yv_top ()) kk (list (sym "yv_pow_" (dec k)) '()) e ba h l))))))
						((yw_sub)
							(lets ((a (caddr t)) (b (cadddr t)) (st s h (value st c a)) (st u g (value st c b)) (n p (sides s)) (m r (sides u)) (x (merged n r)) (y (merged p m)))
								(if (not (follows? c (sum- s u))) (op-value st c t 'sub 64 (list a b))
									(lets ((st e (plus st n r)) (st f (plus st p m)) (st l (le st c x y)) (st ba (bits st c a)) (st bb (bits st c b)))
										(cancelled st c t x y (list 'yl_word_sub (list Q (num 64) a b (S n) (S p) (S m) (S r) (S x) (S y)) e f ba bb h g l))))))
						((yw_lshr) (op-value st c t 'lshr (raw-number (caddr t)) (list (cadddr t))))
						((yw_trunc)
							(lets ((k (raw-number (caddr t))) (a (cadddr t)) (C (expt 2 k)) (st s h (value st c a)))
								(cond
									((and (proof-of st '%start) (null? (cdr s)) (>= (car s) C)) (lets ((st e (number-trunc st c t (car s)))) (is-equal st c t (num (remainder (car s) C)) e)))
									((not (follows? c (sum- (sum (- C 1)) s)))
										(let ((r (residue s k))) (if (and (= k 8) (not (sum=? r s)) (follows? c (sum- (sum most) r))) (lets ((st e u (low-value st c t s r))) (is-equal st c t u e)) (op-value st c t 'trunc k (list a)))))
									(else
										(lets ((st b (bits st c a)) (st l (lt st c a (num C))) (st e (note st (list 'yx_trunc_none (list Q (cadr t) (caddr t) a (num C)) (width-zero k) (width-below k) (list (sym "yv_pow_" (dec k)) '()) b l))))
											(is-equal st c t a e))))))
						((yw_eq yw_ltu)
							(lets ((a (caddr t)) (b (cadddr t)) (st s _ (value st c a)) (st u _ (value st c b)))
								(if (or (pair? (cdr s)) (pair? (cdr u))) (op-value st c t (if (eq? (car t) 'yw_eq) 'eq 'lt) #false (list a b))
									(lets ((yes? (if (eq? (car t) 'yw_eq) (= (car s) (car u)) (< (car s) (car u)))) (st e (comparison st c t yes?))) (is-equal st c t (num (if yes? 1 0)) e)))))
						((yx_less)
							(lets ((a (cadr t)) (b (caddr t)) (st s h (value st c a)) (st u k (value st c b)) (d (sorted (sum- u s))))
								(if (equal? t (difference term d)) (lets ((st h (difference-is st c d))) (values st d h))
									(lets ((n p (sides s)) (m r (sides u)) (x (merged m p)) (y (merged r n)) (st e (plus st m p)) (st f (plus st r n)) (st l (le st c x y)))
										(cancelled st c t x y (list 'yx_less_of (list Q a b (S n) (S p) (S m) (S r) (S x) (S y)) e f h k l))))))
						((yw_get) (if (equal? (cadr t) 'M) (word-now st c t) (word-then st c t)))
						(else (error "safe: no value for " t))))))
		(define (number-trunc st c t n) # T is the rest of its argument, the number N
			(lets
				((Q (wff c)) (kt (caddr t)) (k (raw-number kt)) (a (cadddr t)) (x (num n)) (C (expt 2 k)) (q (quotient n C)) (r (remainder n C)) (u (list 'yw_trunc (cadr t) kt x)) (st e (equal st c a x)) (st e (note st (list 'yx_trunc_at (list Q (cadr t) kt a x) e)))
					(st b (number st 'bits 64 n)) (st nq (nats st q)) (st nr (nats st r)) (st nc (nats st C)) (st p (number st 'mul q C)) (st s (number st 'add (* q C) r)) (st l (number st 'lt r C))
					(st g (note st (list 'ys_trunc_is (list kt x (num C) (num q) (num r) (num (* q C))) (width-zero k) (width-below k) (list (sym "yv_pow_" (dec k)) '()) b nc nq nr p s l))) (st g (always st c (list 'wceq u (num r)) g)))
				(note st (list 'mEqTrd (list Q t u (num r)) e g))))
		(define (natural st c t) # that T, which may be above 64 bits, is a number
			(lets ((st s h (value st c t)) (n p (sides s)) (Q (wff c)) (a (list 'wa (list 'pNat t) (list 'wa (list 'pNat (S n)) (list 'pNat (S p))))) (b (list 'wceq (list 'pAdd t (S n)) (S p))) (body (list 'wa a b))
					(st h (note st h)) (st h (note st (list ':conv (list 'wi Q body) (list 'wi Q (list ':sym (list ':unfold 'yl_is (list t (S n) (S p)) '() body))) h))) (st h (note st (list 'anld (list Q a b) h))))
				(note st (list 'anld (list Q (cadr a) (caddr a)) h))))
		# the same lowest 8 bits: `yx_low T U`, where U has no op that carries over, by the parts of T
		(define (low-of st c t)
			(define Q (wff c))
			(define (same st) (lets ((st h (note st (list 'yx_low_same (list Q t))))) (values st t h)))
			(define (then st b u h k) (lets ((st na (natural st c t)) (st nb (natural st c b)) (st nu (natural st c u)) (st h (note st (list 'yx_low_then (list Q t b u) na nb nu h k)))) (values st u h)))
			(define (sum-of st a b h) # H says it of T and the sum
				(lets ((st u i (low-of st c a)) (st v j (low-of st c b)) (st na (natural st c a)) (st nu (natural st c u)) (st nb (natural st c b)) (st nv (natural st c v)) (st k (note st (list 'yx_low_sum (list Q a u b v) na nu nb nv i j))))
					(then st (list 'pAdd a b) (list 'pAdd u v) h k)))
			(define (power k) (list (sym "yx_low_pow_" (dec k)) '()))
			(define wide (num (expt 2 56)))
			(define (carried? k) (memv k '(8 16 32)))
			(if (symbol? t) (same st)
				(case (car t)
					((yw_add) (lets ((a (caddr t)) (b (cadddr t)) (st n (nats st (expt 2 56))) (st ba (bits st c a)) (st bb (bits st c b)) (st h (note st (list 'yx_low_add (list Q (num 64) a b wide) n (power 64) ba bb)))) (sum-of st a b h)))
					((yw_trunc)
						(let ((k (raw-number (caddr t))) (a (cadddr t)))
							(if (not (carried? k)) (same st)
								(lets ((D (expt 2 (- k 8))) (st n (nats st D)) (st ba (bits st c a)) (st h (note st (list 'yx_low_trunc (list Q (num 64) (caddr t) a (num D)) (width-zero k) (width-below k) n (power k) ba))) (st u i (low-of st c a)))
									(then st a u h i)))))
					((yw_shl)
						(let ((k (raw-number (caddr t))) (a (cadddr t)))
							(if (not (carried? k)) (same st)
								(lets ((D (expt 2 (- k 8))) (st kk (nats st k)) (st n (nats st (expt 2 56))) (st m (nats st D)) (st ba (bits st c a)) (st h (note st (list 'yx_low_shl (list Q (num 64) (caddr t) a wide (num D)) kk n (power 64) m (power k) ba)))) (values st '(mz) h)))))
					((yl_m)
						(lets ((k (cadr t)) (a (if (equal? k (num 1)) (caddr t) (list 'yl_m k (caddr t) '(mz)))) (b (cadddr t)))
							(if (and (equal? b '(mz)) (not (equal? k (num 1)))) (same st)
								(lets ((z '(pMul (mz) (u100))) (st e (equal st c (list 'pAdd t z) (list 'pAdd (list 'pAdd a b) z))) (st n (nats st 0)) (st n (always st c '(pNat (mz)) n)) (st h (note st (list 'yx_low_by (list Q t (list 'pAdd a b) '(mz) '(mz)) n n e)))) (sum-of st a b h)))))
					(else (same st)))))
		# the lowest 8 bits T of a term with the sum S, by the sum R that is the same modulo 256: the proof and the term that T is
		(define (low-value st c t s r)
			(define Q (wff c))
			(define a (cadddr t))
			(define A (difference term s))
			(define R (S r))
			(define u (list 'yw_trunc (cadr t) (caddr t) R))
			(lets
				((st e (equal st c a A)) (st b (bits st c a)) (st b (note st (list 'yx_bits_at (list Q (num 64) a A) e b))) (st e (note st (list 'yx_trunc_at (list Q (cadr t) (caddr t) a A) e))) (st T h (low-of st c A)) (st v _ (value st c T))
					(d (sum- v r)) (less more (sides (sorted (cons (quotient (car d) 256) (map (λ (p) (cons (car p) (quotient (cdr p) 256))) (cdr d)))))) (st nl (side-nat st less)) (st nl (always st c (list 'pNat (S less)) nl)) (st nm (side-nat st more)) (st nm (always st c (list 'pNat (S more)) nm))
					(st g (equal st c (list 'pAdd T (list 'pMul (S less) '(u100))) (list 'pAdd R (list 'pMul (S more) '(u100))))) (st g (note st (list 'yx_low_by (list Q T R (S less) (S more)) nl nm g)))
					(st na (natural st c A)) (st nt (natural st c T)) (st nr (natural st c R)) (st h (note st (list 'yx_low_then (list Q A T R) na nt nr h g))) (st br (bits st c R))
					(st h (note st (list 'yx_low_end (list Q (cadr t) A R) (width-zero 8) (width-below 8) (list 'yv_pow_8 '()) b br h))) (st h (note st (list 'mEqTrd (list Q t (list 'yw_trunc (cadr t) (caddr t) A) u) e h))))
				(values st h u)))
		# T, a comparison as a word, is 1 or 0
		(define (comparison st c t yes?)
			(define a (caddr t))
			(define b (cadddr t))
			(define args (cons (wff c) (cdr t)))
			(if (eq? (car t) 'yw_ltu)
				(if yes? (lets ((st h (lt st c a b))) (note st (list 'yx_ltu_yes args h))) (lets ((st h (ge st c a b))) (note st (list 'yx_ltu_no args h))))
				(if yes? (lets ((st h (equal st c a b))) (note st (list 'yx_eq_yes args h))) (lets ((st h (other st c a b))) (note st (list 'yx_eq_no args h))))))
		(define (other st c a b) # `¬ A = B`
			(lets ((st s _ (value st c a)) (st u _ (value st c b)))
				(if (follows? c (sum- (sum- u s) (constant 1))) (lets ((st n (nat st c a)) (st l (lt st c a b))) (note st (list 'yl_ne_lt (list (wff c) a b) n l)))
					(lets ((st n (nat st c b)) (st l (lt st c b a))) (note st (list 'yl_ne_gt (list (wff c) a b) n l))))))
		# whether the comparison A of facts.scm holds, or 'open
		(define (truth c a)
			(lets ((x (caddr a)) (y (cadddr a)) (more (λ (s) (follows? c (sum- s (constant 1))))))
				(if (eq? (car a) 'lt) (cond ((more (sum- y x)) #true) ((follows? c (sum- x y)) #false) (else 'open))
					(cond ((and (follows? c (sum- x y)) (follows? c (sum- y x))) #true) ((or (more (sum- x y)) (more (sum- y x))) #false) (else 'open)))))
		(define (same-address st c mem r) # yw_get MEM R = yw_get MEM of its sum
			(lets ((st s h (value st c r)) (n p (sides s)) (Q (wff c)) (D (difference term s)))
				(if (equal? n '(0)) (note st (list 'yv_get_at (list Q mem r D) h))
					(lets ((st g (difference-is st c s)) (st e (note st (list 'yl_is_same (list Q r D (S n) (S p)) h g)))) (note st (list 'yx_get_at (list Q mem r D) e))))))
		(define (is-equal st c t u e) # the value of T by E: T = U
			(lets ((st s h (value st c u)) (n p (sides s))) (values st s (list 'yl_is_eq (list (wff c) t u (S n) (S p)) e h))))
		(define (fixed-at s) (and (= 1 (length (cdr s))) (equal? (cadr s) '(A . 1)) (assv (car s) the-fixed)))
		# (VALUE . KEY) for the word at S if its value is known at the start, a term, where root-proof has the proof at KEY, or #false
		(define (known-at st s)
			(if (proof-of st '%start) (let ((v (proof-of st (name-of "value" s)))) (and v (cons v (name-of "known" s))))
				(let ((f (fixed-at s))) (and f (cons (S (cdr f)) (sym "fixed " (dec (car f))))))))
		# a word at the start: such a value, or an atom
		(define (word-now st c t)
			(lets ((r (caddr t)) (st s h (value st c r)) (f (known-at st s)))
				(if f
					(lets ((st e (same-address st c 'M r)) (a (list 'yw_get 'M (S s))) (v (car f)) (root from g (root-proof st (cdr f))) (st g (lifted st c from (list 'wceq a v) g)) (st e (note st (list 'mEqTrd (list (wff c) t a v) e g))))
						(is-equal st c t v e))
					(lets ((st b (bits st c t)) (n _ (sides s)) (to (list 0 (cons (cons 'W s) 1))))
						(if (equal? n '(0)) (values st to (list 'yv_is_get (list (wff c) 'M r (S s)) h b))
							(lets ((st e (same-address st c 'M r)) (st a (note st (list 'yz_nat (list (wff c) (num 64) t) b)))) (values st to (list 'yx_is_at (list (wff c) t (list 'yw_get 'M (difference term s))) e a))))))))
		(define (root-proof st key) (let ((x (proof-of st key))) (values key (car x) (cdr x))))
		# a word at the end C: one of those that are stored, or as before
		(define (word-then st c t)
			(lets ((mem (cadr t)) (r (caddr t)) (st s h (value st c r)) (end (proof-of st '%end)) (Q (wff c)) (st m (part-of-end st c 'memory)) (words (get end 'words '())))
				(let loop ((ws words) (st st))
					(if (null? ws)
						(lets
							((st a (area st c 'M r 8)) (st m0 (root-memory st c)) (st e (part-of-end st c 'same)) (st o (outside st c (get end 'windows #false) r)) (u (list 'yw_get 'M r))
								(st q (note st (list 'yv_get_same (list Q 'M mem (get end 'windows #false) r) m0 m e a o))))
							(is-equal st c t u q))
						(lets ((w (car ws)) (q (caddr (car w))) (v (list-ref (car w) 4)) (st u _ (value st c q)))
							(if (not (sum=? u s)) (loop (cdr ws) st)
								(lets
									((st a0 (area st c 'M q 8)) (st e (part-of-end st c 'same)) (st a (note st (list 'ya_area_same (list Q 'M mem (get end 'windows #false) q (num 8)) e a0)))
										(st k (lifted st c (get end 'context #false) (car w) (cdr w))) (st g (note st (list 'yv_get_word (list Q mem q v) m a k)))
										(st e1 (same-address st c mem r)) (st e2 (same-address st c mem q)) (x (list 'yw_get mem (difference term s))) (y (list 'yw_get mem q))
										(st e3 (note st (list 'opsSym (list y x Q) e2))) (st e4 (note st (list 'mEqTrd (list Q x y v) e3 g))) (st e5 (note st (list 'mEqTrd (list Q t x v) e1 e4))))
									(is-equal st c t v e5))))))))
		(define (part-of-end st c what)
			(lets ((end (proof-of st '%end)) (p (get end what #false))) (lifted st c (get end 'context #false) (car p) (cdr p))))
		(define (root-memory st c) (lets ((_ from h (root-proof st '%memory))) (lifted st c from '(yi_memory M) h)))
		# `ya_out WINDOWS R u8`
		(define (outside st c windows r)
			(define Q (wff c))
			(if (eq? (car windows) 'empty_class) (note st (list 'ya_out_none (list Q r (num 8))))
				(lets ((w (cadr windows)) (q (cadr w)) (l (caddr w)) (rest (caddr windows)) (st h (outside st c rest r)) (st a (apart st c q (raw-number l) r 8)))
					(note st (list 'ya_out_and (list Q rest r (num 8) q l) a h)))))
		(define (apart st c p k r l)
			(define Q (wff c))
			(lets ((st s _ (value st c p)) (st u _ (value st c r)) (st kk (nats st k)) (st ll (nats st l)) (st np (nat st c p)) (st nr (nat st c r)))
				# one of them is in the input and the other one in what the compiler has for itself
				(define (sides theorem p k kk np r l ll nr)
					(lets
						((st n b (besides st c)) (st lo (ge st c p 'A)) (st up (ge st c 'End (list 'pAdd p (num k)))) (st lo2 (ge st c r 'In)) (st up2 (ge st c 'Stop (list 'pAdd r (num l)))))
						(note st (list theorem (list Q p (num k) r (num l) 'A 'End 'In 'Stop) kk ll n np nr b lo up lo2 up2))))
				(cond
					((follows? c (sum- (sum- u s) (constant k))) (lets ((st h (ge st c r (list 'pAdd p (num k))))) (note st (list 'yv_apart_below (list Q p (num k) r (num l)) kk ll np nr h))))
					((follows? c (sum- (sum- s u) (constant l))) (lets ((st h (ge st c p (list 'pAdd r (num l))))) (note st (list 'yv_apart_above (list Q p (num k) r (num l)) kk ll np nr h))))
					((follows? c (sum- u (list 0 '(In . 1)))) (sides 'yv_apart_beside p k kk np r l ll nr))
					(else (sides 'yv_beside_apart r l ll nr p k kk np)))))
		(define (both-nat st c a b) (lets ((st i (nat st c a)) (st j (nat st c b))) (note st (list 'iand (list (wff c) (list 'pNat a) (list 'pNat b)) i j))))
		(define (four-nat st c x y p j) (lets ((st a (both-nat st c x y)) (st b (both-nat st c p j))) (note st (list 'iand (list (wff c) (list 'wa (list 'pNat x) (list 'pNat y)) (list 'wa (list 'pNat p) (list 'pNat j))) a b))))
		(define (within? c s k lo hi) (and (follows? c (sum- s lo)) (follows? c (sum- (sum- hi s) (constant k)))))
		# that the input is apart from the rest, behind that all 4 ends are numbers
		(define (besides st c) (lets ((st n (four-nat st c 'A 'End 'In 'Stop)) (_ from h (root-proof st '%beside)) (st b (lifted st c from '(yv_beside A End In Stop) h))) (values st n b)))

		# `yb_bits u40 T`
		(define (bits st c t)
			(define old (recalled st c "bits" t))
			(if old (lifted st c (car old) (bits-of t) (cdr old))
				(lets ((st h (new-bits st c t)) (st h (note st h))) (values (keep st c "bits" t h) h))))
		(define (new-bits st c t)
			(define Q (wff c))
			(define n (raw-number t))
			(cond
				((symbol? t) (error "safe: no bits of " t))
				((eq? (car t) 'yw_word) # one that an end stores
					(lets ((end (or (proof-of st '%end) empty)) (w (find (λ (w) (equal? t (list-ref (car w) 4))) (get end 'words '()))))
						(if (not w) (error "safe: no bits of " t) (lets ((st h (lifted st c (get end 'context #false) (car w) (cdr w)))) (values st (list 'yz_word_bits (list Q (cadr (car w)) (caddr (car w)) t) h))))))
				(n (lets ((st h (number st 'bits 64 n))) (always st c (bits-of t) h)))
				((and (eq? (car t) 'yw_get) (eq? (cadr t) 'M))
					(lets ((r (caddr t)) (st a (area st c 'M r 8)) (st m (root-memory st c)) (st w (note st (list 'yz_get (list Q 'M r) m a)))) (values st (list 'yz_word_bits (list Q 'M r t) w))))
				((memq (car t) '(yw_eq yw_ltu)) (lets ((st h (op-bits st c t))) (wide-bits st c t 1 h)))
				((eq? (car t) 'yw_trunc) (lets ((st h (op-bits st c t))) (wide-bits st c t (raw-number (caddr t)) h)))
				((memq (car t) '(yw_add yw_sub yw_shl yw_lshr)) (op-bits st c t))
				(else
					(lets ((st s h (value st c t)) (n p (sides s)) (z (merged n (constant most))) (st l (le st c p z)) (st u (nats st most)) (st e (plus st n (constant most))))
						(values st (list 'yl_word_bits (list Q (num 64) t (S n) (S p) (num most) (S z)) u '(yv_width ()) '(yv_top ()) e h l))))))
		# that T, an argument of WIDTH bits, has them
		(define (argument-bits st c t width)
			(define Q (wff c))
			(define zero '(mz))
			(define own (recalled st c "own" t))
			(define (first st a b h) (note st (list 'anld (list Q a b) h)))
			(cond
				((= width 64) (bits st c t))
				(own (lifted st c (car own) (list 'yb_bits (num width) t) (cdr own)))
				((not (= width 1)) (error "safe: an argument of width " width))
				((equal? t zero) (lets ((st h (number st 'ge 0 0)) (st h (always st c (list 'wn (list 'paLT zero zero)) h)) (st h (note st (list 'yz_ltu_no (list Q (num 64) zero zero) h)))) (first st (list 'yb_bits (num 1) t) (list 'yv_ltu (num 64) zero zero t) h)))
				((equal? t (num 1)) (lets ((st h (always st c (list 'wceq zero zero) (list 'mEqId (list zero)))) (st h (note st (list 'yz_eq_yes (list Q (num 64) zero zero) h)))) (first st (list 'yb_bits (num 1) t) (list 'yv_eq (num 64) zero zero t) h)))
				(else (op-bits st c t))))
		(define (nat st c t)
			(define n (raw-number t))
			(if n (lets ((st h (nats st n))) (always st c (list 'pNat t) h)) (lets ((st b (bits st c t))) (note st (list 'yz_nat (list (wff c) (num 64) t) b)))))

		# --Comparisons, whose sums give the facts
		(define (compared st c a b) (lets ((st s h (value st c a)) (st u g (value st c b)) (n p (sides s)) (m r (sides u))) (values st h g n p m r)))
		# `¬ paLT A B`
		(define (ge st c a b)
			(lets ((st h g n p m r (compared st c a b)) (x (merged r n)) (y (merged p m)) (st e (plus st r n)) (st f (plus st p m)) (st l (le st c x y)))
				(note st (list 'yl_to_ge (list (wff c) a b (S n) (S p) (S m) (S r) (S x) (S y)) e f h g l))))
		(define (lt st c a b)
			(lets ((st h g n p m r (compared st c a b)) (w (merged p m)) (x (merged w (constant 1))) (y (merged r n)) (st d (plus st p m)) (st e (plus st w (constant 1))) (st f (plus st r n)) (st l (le st c x y)))
				(note st (list 'yl_to_lt (list (wff c) a b (S n) (S p) (S m) (S r) (S w) (S x) (S y)) d e f h g l))))
		(define (equal st c a b)
			(lets ((st h g n p m r (compared st c a b)))
				(if (and (equal? n m) (equal? p r)) (note st (list 'yl_is_same (list (wff c) a b (S n) (S p)) h g))
					(lets ((x (merged r n)) (y (merged p m)) (st e (plus st r n)) (st f (plus st p m)) (st k (le st c x y)) (st l (le st c y x)))
						(note st (list 'yl_to_eq (list (wff c) a b (S n) (S p) (S m) (S r) (S x) (S y)) e f h g k l))))))
		# the fact that X is at most Y without what both have, by H, and its sum
		(define (normal st c x y h)
			(lets ((s (sorted (sum- y x))) (n p (sides s)))
				(if (and (equal? n x) (equal? p y)) (values st h s)
					(lets ((f (merged p x)) (st a (plus st p x)) (st b (plus st y n)) (st d (plus st f (constant 0))) (st h (note st (list 'yl_le_to (list (wff c) (S n) (S p) (S x) (S y) (num 0) (S f) (S f)) a b d h)))) (values st h s)))))
		# C with this fact
		(define (with-le st c x y h)
			(lets ((s (sum- y x)))
				(if (and (null? (cdr s)) (>= (car s) 0)) (values st c)
					(lets ((st h (note st h)) (st h s (normal st c x y h))) (values st (vector (id c) (wff c) (parent c) (at c 3) (with-fact (host c) (list 'le s)) (cons (ilist s c h) (known c)) (at c 6)))))))
		# C with what the comparison A, a term, says as a word by H: `A = mz`, or `¬ A = mz` if YES?
		(define (with-comparison st c a yes? h)
			(lets ((x (list (if (eq? (car a) 'yw_ltu) 'paLT 'wceq) (caddr a) (cadddr a))) (name (if (eq? (car a) 'yw_ltu) (if yes? 'yx_ltu_on 'yx_ltu_off) (if yes? 'yx_eq_on 'yx_eq_off))) (st g (note st (list name (cons (wff c) (cdr a)) h))))
				(with-condition-of st c (if yes? x (list 'wn x)) g)))
		# the atom that S is, if it is a comparison
		(define (comparison-in s) (and (bit? s) (caadr s)))
		(define (word-bits st c a b h) # B is the word of a block, and A by H
			(lets ((h (cond ((symbol? h) h) (else (error "safe: no name for " h)))) (st i (bits st c a)) (st i (note st (list 'yx_bits_at (list (wff c) (num 64) a b) h i)))) (keep st c "bits" b i)))
		# C, where T is at most the word TOP: if T is a difference `A - B` with a small constant B, it didn't wrap
		(define (unwrapped st c t0 top)
			(define t (if (and (pair? t0) (eq? (car t0) 'yl_m) (equal? (cadr t0) (num 1)) (equal? (cadddr t0) '(mz))) (caddr t0) t0)) # as a sum has it
			(define B (and (pair? t) (eq? (car t) 'yw_sub) (equal? (cadr t) (num 64)) (raw-number (cadddr t))))
			(if (not (and top B (<= (+ B top) most))) (values st c)
				(lets ((Q (wff c)) (a (caddr t)) (b (cadddr t)) (st s _ (value st c a)))
					(if (follows? c (sum- s (constant B))) (values st c)
						(lets
							((T (num top)) (end (list 'pAdd b T)) (st u (nats st most)) (st n (nats st top)) (st l (ge st c (num most) end)) (st i (bits st c a)) (st j (bits st c b)) (st h (ge st c T t))
								(low (list 'wn (list 'paLT a b))) (high (list 'wn (list 'paLT end a))) (st g (note st (list 'yx_sub_near (list Q (num 64) a b T (num most)) u '(yv_top ()) n l i j h)))
								(st x (note st (list 'anld (list Q low high) g))) (st y (note st (list 'anrd (list Q low high) g))) (st c (with-condition-of st c low x)))
							(with-condition-of st c high y))))))
		(define (with-condition-of st c x h)
			(define Q (wff c))
			(cond
				((eq? (car x) 'paLT)
					(lets ((a (cadr x)) (b (caddr x)) (st i j n p m r (compared st c a b)) (w (merged p m)) (x (merged w (constant 1))) (y (merged r n)) (st d (plus st p m)) (st e (plus st w (constant 1))) (st f (plus st r n))
							(st l (note st (list 'yl_of_lt (list Q a b (S n) (S p) (S m) (S r) (S w) (S x) (S y)) d e f i j h))) (st c (with-le st c x y l)) (st s _ (value st c a)) (st u _ (value st c b))
							(step (λ (o) (and (equal? (take (car o) 2) '(div 160)) (sum=? (caddr (car o)) (sum- u s)) (not (follows? c (sum- (sum- u s) (constant 160)))))))
							(old (find step (at c 6))))
						(if (not old) (unwrapped st c a (let ((n (raw-number b))) (and n (> n 0) (- n 1)))) # a multiple of 160 above 0 is at least 160
							(lets ((N (caddr (cadr old))) (P (cadddr (cadr old))) (st o (lifted st c (caddr old) (cadr old) (cdddr old))) (st np (both-nat st c N P)) (st l (lt st c N P)) (st g (note st (list 'yv_div_next_160 (list Q N P) np l o))))
								(with-condition-of st c (list 'wn (list 'paLT P (list 'pAdd N (num 160)))) g)))))
				((and (eq? (car x) 'wn) (eq? (car (cadr x)) 'paLT))
					(lets ((a (cadr (cadr x))) (b (caddr (cadr x))) (st i j n p m r (compared st c a b)) (x (merged r n)) (y (merged p m)) (st e (plus st r n)) (st f (plus st p m))
							(st l (note st (list 'yl_of_ge (list Q a b (S n) (S p) (S m) (S r) (S x) (S y)) e f i j h))) (st c (with-le st c x y l)))
						(unwrapped st c b (raw-number a))))
				((eq? (car x) 'wceq)
					(lets ((a (cadr x)) (b (caddr x)) (st (if (and (pair? b) (eq? (car b) 'yw_word)) (word-bits st c a b h) st)) (st i j n p m r (compared st c a b)) (x (merged r n)) (y (merged p m)) (st e (plus st r n)) (st f (plus st p m)) (l (list 'yl_le (S x) (S y))) (k (list 'yl_le (S y) (S x)))
							(st b (note st (list 'yl_of_eq (list Q a b (S n) (S p) (S m) (S r) (S x) (S y)) e f i j h))) (st c (with-le st c x y (list 'anld (list Q l k) b))) (st c (with-le st c y x (list 'anrd (list Q l k) b))) (test (comparison-in (sum- p n))))
						(if (not (and test (null? (cdr r)) (null? (cdr m)))) (values st c)
							(lets ((t (term test)) (yes? (> (car r) 0)) (st e (if yes? (other st c t '(mz)) (equal st c t '(mz))))) (with-comparison st c t yes? e)))))
				((and (eq? (car x) 'wn) (eq? (car (cadr x)) 'wceq))
					(lets ((a (cadr (cadr x))) (b (caddr (cadr x))) (st s _ (value st c a)) (st u _ (value st c b)))
						(cond
							((not (follows? c (sum- s u)))
								(if (not (follows? c (sum- u s))) # it isn't known on which side yet
									(lets ((st h (note st h))) (values st (vector (id c) (wff c) (parent c) (at c 3) (host c) (known c) (cons (ilist (list 'ne (sum- s u)) x c h) (at c 6)))))
									(lets ((st g (note st (list 'yv_not_same (list Q a b) h)))) (with-condition-of st c (list 'wn (list 'wceq b a)) g))))
							((follows? c (sum- u s)) (lets ((st e (equal st c a b)) (st g (note st (list 'yx_ne_self (list Q a b) h e)))) (with-le st c (constant 1) (constant 0) g)))
							(else
								(lets ((st na (nat st c a)) (st nb (nat st c b)) (st l (ge st c a b)) (st g (note st (list 'yv_above (list Q a b) na nb h l))) (st c (with-condition-of st c (list 'paLT b a) g)) (test (comparison-in s)))
									(if (not (and test (equal? u '(0)))) (values st c)
										(lets ((t (term test)) (st e (other st c t '(mz)))) (with-comparison st c t #true e))))))))
				((eq? (car x) 'yi_result)
					(lets ((K (cadr x)) (R (caddr x)) (st k (bits st c K)) (st h (note st h)) (st b (note st (list 'yz_result_bits (list Q K R) k h)))) (values (keep st c "bits" R b) c)))
				(else (values st c))))
		# what is under a condition that holds now
		(define (settled st c)
			(let loop ((ps (at c 6)) (left '()) (st st) (c c))
				(define (without c left) (vector (id c) (wff c) (parent c) (at c 3) (host c) (known c) left))
				(cond
					((null? ps) (values st (without c left)))
					((memq (car (caar ps)) '(div names)) (loop (cdr ps) (cons (car ps) left) st c))
					((eq? 'op (car (caar ps)))
						(lets
							((p (car ps)) (s (cadr (car p))) (t (cadr (cadr p)))
								(at-least (λ (n) (follows? c (sum- s (constant n))))) (at-most (λ (n) (follows? c (sum- (constant n) s))))
								(over? (λ (i) (and (at-least (+ (cdr (list-ref ops i)) 1)) (not (at-least (car (list-ref ops (+ i 1))))))))
								(under? (λ (i) (and (at-most (- (car (list-ref ops (+ i 1))) 1)) (not (at-most (cdr (list-ref ops i)))))))
								(gaps (iota 0 1 (- (length ops) 1))) (over (find over? gaps)) (i (or over (find under? gaps))))
							(if (not i) (loop (cdr ps) (cons p left) st c)
								(lets
									((hi (num (cdr (list-ref ops i)))) (lo (num (car (list-ref ops (+ i 1))))) (st o (lifted st c (caddr p) (cadr p) (cdddr p))) (st l (if over (lt st c hi t) (lt st c t lo)))
										(st g (note st (list (sym "yv_op_" (if over "over_" "under_") (dec i)) (list (wff c) t) o l)))
										(st c (with-condition-of st (without c '()) (list 'wn (if over (list 'paLT t lo) (list 'paLT hi t))) g)))
									(loop (append left (append ps (at c 6))) '() st (without c '()))))))
					((eq? 'ne (car (caar ps)))
						(lets ((p (car ps)) (d (cadr (car p))))
							(if (not (or (follows? c d) (follows? c (sum* d -1)))) (loop (cdr ps) (cons p left) st c)
								(lets ((st h (lifted st c (caddr p) (cadr p) (cdddr p))) (st c (with-condition-of st (without c '()) (cadr p) h))) (loop (append left (append (cdr ps) (at c 6))) '() st (without c '()))))))
					# a comparison that is decided now
					((let ((test (comparison-in (cadr (caar ps))))) (and test (not (follows? c (sum- (the-atom test) (constant 1)))) (not (follows? c (sum* (the-atom test) -1))) (boolean? (truth c test)) test)) =>
						(λ (test) (lets ((yes? (truth c test)) (t (term test)) (st e (comparison st c t yes?)) (st c (with-condition-of st c (list 'wceq t (num (if yes? 1 0))) e))) (loop ps left st c))))
					(else (lets
						((p (car ps)) (f (car p)) (s (cadr f)) (x (cadr (cadr p))) (y (caddr (cadr p))) (a (if (eq? (car f) 'when) (cadr (cadr x)) (cadr x))) (Q (wff c)))
						(define (holds st e)
							(lets ((st h (lifted st c (caddr p) (cadr p) (cdddr p))) (st g (note st (list 'Lmpd (list Q x y) e h))) (st c (with-fact-of st (without c '()) (caddr f) y g))) (loop (append left (append (cdr ps) (at c 6))) '() st (without c '()))))
						(cond
							((and (eq? (car f) 'unless) (follows? c (sum* s -1))) (lets ((st e (equal st c a '(mz)))) (holds st e)))
							((and (eq? (car f) 'when) (follows? c (sum- s (constant 1)))) (lets ((st nz (nat st c '(mz))) (st na (nat st c a)) (st l (lt st c '(mz) a)) (st e (note st (list 'yl_ne_gt (list Q a '(mz)) nz l)))) (holds st e)))
							(else (loop (cdr ps) (cons p left) st c))))))))
		# C with the fact F, whose formula is X, by H
		(define (with-fact-of st c f x h)
			(case (car f)
				((le) (lets ((st h (note st h)) (n p (sides (sorted (cadr f))))) (with-le st c n p h)))
				((sides) (with-le st c (cadr f) (caddr f) h))
				((is)
					(lets ((st h (note st h)) (s (sorted (cdr (caadr (cadr f))))) (v (caddr x)) (st (if (eq? 'yw_word (car v)) (word-bits st c (cadr x) v h) st)))
						(values (remember (remember st (name-of "value" s) v) (name-of "known" s) (cons c h)) c)))
				((table rows) (lets ((st h (note st h))) (values (keep st c "table" x h) c)))
				((op) # at most the last one too
					(lets ((st h (note st h)) (st g (note st (list 'yv_op_top (list (wff c) (cadr x)) h))) (st c (with-le st c (sorted (cadr f)) (constant last-op) g)))
						(values st (vector (id c) (wff c) (parent c) (at c 3) (host c) (known c) (cons (ilist f x c h) (at c 6))))))
				((kind) # 2 facts under conditions
					(lets
						((Q (wff c)) (body (kind-body (cadr x) (caddr x))) (a (cadr body)) (b (caddr body)) (st h (note st h)) (st h (note st (list ':conv (list 'wi Q body) (list 'wi Q (list ':sym (list ':unfold 'yv_kind (cdr x) '() body))) h)))
							(st i (note st (list 'anld (list Q a b) h))) (st j (note st (list 'anrd (list Q a b) h))))
						(define (with-one st c w h)
							(lets
								((k (cadr w)) (l (caddr w)) (st s _ (value st c (cadr (cadr k)))) (st e g n p m r (compared st c (cadr l) (caddr l))) (x (merged n r)) (y (merged p m)) (st d (plus st n r)) (st f (plus st p m))
									(st h (note st (list 'yv_when_le (list Q k (cadr l) (caddr l) (S n) (S p) (S m) (S r) (S x) (S y)) d f e g h))))
								(with-fact-of st c (list 'when s (list 'sides y x)) (list 'wi k (list 'yl_le (S y) (S x))) h)))
						(lets ((st c (with-one st c a i))) (with-one st c b j))))
				(else (lets ((st h (note st h))) (values st (vector (id c) (wff c) (parent c) (at c 3) (host c) (known c) (cons (ilist f x c h) (at c 6))))))))
		(define (context-under st c x) # the context C with the condition X too
			(define key (key-of c "under" x))
			(if (proof-of st key) (values st (proof-of st key))
				(lets
					((Q (list 'wa (wff c) x)) (new (vector (sym (symbol->string (id c)) "." (dec (length (cdr st)))) Q c x (host c) (known c) (at c 6))) (st h (note st (list 'anr (list (wff c) x)))) (st new (with-condition-of st new x h)) (st new (settled st new)))
					(values (remember st key new) new))))

		# --Areas
		(define (area st c mem r k)
			(define what (str "area" (dec k)))
			(define old (recalled st c what r))
			(define stmt (list 'ya_area 'M r (num k)))
			(if old (lifted st c (car old) stmt (cdr old))
				(lets ((st s _ (value st c r)))
					(define (in? p) (lets ((st lo _ (value st c (caddr p))) (st hi _ (value st c (cadddr p)))) (and (follows? c (sum- s lo)) (follows? c (sum- (sum- hi s) (constant k))))))
					(define ps (pieces 'M))
					(define i (find (λ (i) (in? (list-ref ps i))) '(0 1 2)))
					(if (not i) (error "safe: in no part of memory: " (list s k (id c)))
						(lets
							((p (list-ref ps i)) (_ from h (root-proof st (sym "piece " (dec i)))) (st h (lifted st c from p h)) (st kk (nats st k)) (st nr (nat st c r)) (st l (ge st c r (caddr p))) (st u (ge st c (cadddr p) (list 'pAdd r (num k))))
								(st a (note st (list 'yv_piece_in (list (wff c) 'M (caddr p) (cadddr p) r (num k)) kk h nr l u))))
							(values (keep st c what r a) a))))))
		(define (area-of st c r K) # `ya_area M R K` where K is no constant
			(lets
				((st s _ (value st c r)) (st k _ (value st c K)) (ps (pieces 'M))
					(i
						(or
							(find (λ (i) (let ((p (list-ref ps i))) (lets ((st lo _ (value st c (caddr p))) (st hi _ (value st c (cadddr p)))) (and (follows? c (sum- s lo)) (follows? c (sum- (sum- hi s) k)))))) '(0 1 2))
							(error "safe: in no part of memory: " (list s k (id c)))))
					(p (list-ref ps i)) (_ from h (root-proof st (sym "piece " (dec i)))) (st h (lifted st c from p h)) (st kk (nat st c K)) (st nr (nat st c r)) (st l (ge st c r (caddr p))) (st u (ge st c (cadddr p) (list 'pAdd r K))))
				(note st (list 'yv_piece_by (list (wff c) 'M (caddr p) (cadddr p) r K) kk h nr l u))))
		(values absurd le follows? wide-bits value compared bits argument-bits nat ge lt equal apart both-nat four-nat within? besides area area-of root-proof part-of-end root-memory with-le with-condition-of with-fact-of context-under settled side-nat)))

		# --Formulas of the state and of blocks
		# the proof of each part of the conjunction X, which H proves: ST and ((PART . PROOF) ...)
		(define (conjuncts st c x h)
			(if (not (eq? (car x) 'wa)) (values st (list (cons x h)))
				(lets ((Q (wff c)) (st a (note st (list 'anld (list Q (cadr x) (caddr x)) h))) (st b (note st (list 'anrd (list Q (cadr x) (caddr x)) h))) (st as (conjuncts st c (cadr x) a)) (st bs (conjuncts st c (caddr x) b)))
					(values st (append as bs)))))
		(define (conjuncts-of x) (if (eq? (car x) 'wa) (cons (cadr x) (conjuncts-of (caddr x))) (list x)))
		# as conjuncts, but only as deep as the list XS
		(define (whole-conjuncts st c xs h)
			(if (null? (cdr xs)) (values st (list (cons (car xs) h)))
				(lets ((Q (wff c)) (a (car xs)) (b (all-of (cdr xs))) (st p (note st (list 'anld (list Q a b) h))) (st q (note st (list 'anrd (list Q a b) h))) (st r (whole-conjuncts st c (cdr xs) q))) (values st (cons (cons a p) r)))))
		(define (joined st c xs) # and the other way
			(if (null? (cdr xs)) (values st (cdar xs))
				(lets ((st b (joined st c (cdr xs)))) (note st (list 'iand (list (wff c) (caar xs) (all-of (map car (cdr xs)))) (cdar xs) b)))))
		(define (opened st c t body h) # BODY is the definition of T, which H proves
			(note st (list ':conv (list 'wi (wff c) body) (list 'wi (wff c) (list ':sym (list ':unfold (car t) (cdr t) '() body))) h)))
		(define (closed st c t body h) (note st (list ':conv (list 'wi (wff c) t) (list 'wi (wff c) (list ':unfold (car t) (cdr t) '() body)) h)))
		# --Multiples and tables
		# how the sum D is a multiple of K: (FACT . REST), where FACT, a pending one or #false, says that of the rest
		(define (dividing c k d)
			(define (zero? n) (= 0 (remainder n k)))
			(define (plain? s) (and (zero? (car s)) (all (λ (p) (zero? (cdr p))) (cdr s))))
			(define olds (filter (λ (o) (and (eq? (car (car o)) 'div) (= (cadr (car o)) k))) (at c 6)))
			(cond
				((find (λ (o) (sum=? (caddr (car o)) d)) olds) => (λ (o) (cons o '(0))))
				((plain? d) (cons #false d))
				((find (λ (o) (plain? (sum- d (caddr (car o))))) olds) => (λ (o) (cons o (sum- d (caddr (car o))))))
				(else #false)))
		(define (multiple st c x) # X is `yl_div K A B`
			(lets ((Q (wff c)) (kt (cadr x)) (k (raw-number kt)) (a (caddr x)) (b (cadddr x)) (st h g n p m r (compared st c a b)) (whole? (and (equal? n '(0)) (equal? m '(0)))) (d (sum- (sum- r m) (sum- p n))) (how (or (dividing c k d) (error "safe: no multiple: " (list k d (id c))))) (old (car how)) (rest (cdr how)))
				(if (and old whole? (equal? (sorted rest) '(0)) (equal? (cddr (cadr old)) (list (S p) (S r)))) (lets ((st o (lifted st c (caddr old) (cadr old) (cdddr old)))) (note st (list 'yv_div_is (list Q kt a b (S p) (S r)) h g o)))
					(lets
						((st o (if old (lifted st c (caddr old) (cadr old) (cdddr old)) (lets ((st i (nats st k))) (note st (list 'yv_div_same (list Q kt) i))))) (N (if old (caddr (cadr old)) (num 0))) (P (if old (cadddr (cadr old)) (num 0)))
							(less more (sides (sorted (cons (quotient (car rest) k) (map (λ (p) (cons (car p) (quotient (cdr p) k))) (cdr rest)))))) (T (S more)) (U (S less))
							(st na (nat st c a)) (st nb (nat st c b)) (st nn (nat st c N)) (st np (nat st c P)) (st nt (side-nat st more)) (st nu (side-nat st less)) (st l (ge st c b a))
							(st e (equal st c (list 'pAdd (list 'pAdd a P) (list 'pMul T kt)) (list 'pAdd (list 'pAdd b N) (list 'pMul U kt)))))
						(note st (list (sym "yv_div_go_" (dec k)) (list Q a b N P T U) na nb nn np nt nu l e o))))))
		(define (inside st c r k p j) (lets ((st n (nat st c r)) (st l (ge st c r p)) (st u (ge st c j (list 'pAdd r (num k))))) (note st (list 'yv_inside_is (list (wff c) r (num k) p j) n l u))))
		(define (table-part st c i) (lets ((_ from h (root-proof st (sym "table " (dec i))))) (lifted st c from (list-ref (table-wffs 'M) i) h)))
		(define source-part (+ 1 (length the-lists)))
		# that Source has the names from A to B
		(define (names-proved st c a b)
			(define Q (wff c))
			(define top (num 4095))
			(define (by-sums st s u) # from S to U, as normal terms
				(define A (S s))
				(define B (S u))
				(define old (find (λ (o) (let ((f (car o))) (and (eq? (car f) 'names) (sum=? (cadr f) s) (follows? c (sum- (sum+ s (sum* (caddr f) 8)) u))))) (at c 6)))
				(cond
					((follows? c (sum- s u)) (lets ((st n (both-nat st c A B)) (st l (ge st c A B))) (note st (list 'yv_table_none (list Q 'Source A B top) n l))))
					(old
						(lets ((x (cadr old)) (st h (lifted st c (caddr old) x (cdddr old))) (J (cadddr x)))
							(if (equal? J B) (values st h)
								(lets ((st n (both-nat st c A J)) (st m (nat st c B)) (st n (note st (list 'iand (list Q (list 'wa (list 'pNat A) (list 'pNat J)) (list 'pNat B)) n m))) (st l (ge st c J B))) (note st (list 'yv_table_part (list Q 'Source A J B top) n l h))))))
					((not (follows? c (sum- (sum- u s) (constant 8)))) (error "safe: no names: " (list s u (id c))))
					(else
						(lets
							((v (sum- u (constant 8))) (X (difference term v)) (st h (by-sums st s (sorted v))) (st n (both-nat st c A B)) (st m (nat st c X)) (st n (note st (list 'iand (list Q (list 'wa (list 'pNat A) (list 'pNat B)) (list 'pNat X)) n m)))
								(st e (equal st c (list 'pAdd X (num 8)) B)) (st d (multiple st c (list 'yl_div (num 8) A X))) (st g (ge st c top (list 'yw_get 'M X))) (st i (inside st c X 8 'In 'Stop)) (st a (table-part st c source-part))
								(st g (note st (list 'yv_top_at (list Q 'Source 'M 'In 'Stop top X) a i g))))
							(note st (list 'yv_table_more (list Q 'Source A B X top) n e d g h))))))
			(lets ((st s _ (value st c a)) (st u _ (value st c b)) (s (sorted s)) (u (sorted u)) (st h (by-sums st s u)))
				(if (and (equal? a (S s)) (equal? b (S u))) (values st h)
					(lets ((st e (equal st c a (S s))) (st f (equal st c b (S u)))) (note st (list 'yv_table_is (list Q 'Source a b (S s) (S u) top) e f h))))))
		# C with what the tables say of the word that is loaded at R
		(define (loaded st c r)
			(define Q (wff c))
			(define (in s n) (sum+ (the-atom 'A) (constant n)))
			(lets ((st s _ (value st c r)))
				(define (top st c g h) (with-condition-of st c (list 'wn (list 'paLT g (list 'yw_get 'M r))) h))
				(define i (find (λ (i) (let ((t (list-ref the-lists i))) (within? c s 8 (in s (car t)) (in s (cadr t))))) (iota 0 1 (length the-lists))))
				(define first (sum- s (in s (car the-places))))
				(cond
					(i
						(if (not (dividing c 8 (sum- s (in s (car (list-ref the-lists i)))))) (values st c)
							(lets ((x (list-ref (table-wffs 'M) i)) (P (caddr x)) (J (cadddr x)) (B (list-ref x 4)) (st h (table-part st c i)) (st k (inside st c r 8 P J)) (st d (multiple st c (list 'yl_div (num 8) P r))) (st g (note st (list 'yv_table_at (list Q 'M P J B r) h k d))))
								(top st c B g))))
					((within? c s 8 (in s (car the-places)) (in s (cadr the-places)))
						(lets ((second? (not (dividing c 16 first))))
							(if (and second? (not (dividing c 16 (sum- first (constant 8))))) (values st c)
								(lets
									((R (if second? (difference term (sum- s (constant 8))) r)) (x (list-ref (table-wffs 'M) (length the-lists))) (P (caddr x)) (J (cadddr x)) (st h (table-part st c (length the-lists))) (st k (inside st c R 16 P J))
										(st d (multiple st c (list 'yl_div (num 16) P R))) (K (list 'yw_get 'M R)) (V (list 'yw_get 'M (list 'pAdd R (num 8)))) (st g (note st (list 'yv_places_at (list Q 'M P J 'Count R) h k d))))
									(with-fact-of st c '(kind) (list 'yv_kind K V 'Count) g)))))
					(else
						(let ((o (find (λ (o) (let ((f (car o))) (and (eq? (car f) 'names) (within? c s 8 (cadr f) (sum+ (cadr f) (sum* (caddr f) 8))) (dividing c 8 (sum- s (cadr f)))))) (at c 6))))
							(if (not o) (values st c)
								(lets
									((x (cadr o)) (P (caddr x)) (J (cadddr x)) (B (list-ref x 4)) (st h (lifted st c (caddr o) x (cdddr o))) (st k (inside st c r 8 P J)) (st d (multiple st c (list 'yl_div (num 8) P r))) (st g (note st (list 'yv_table_at (list Q 'Source P J B r) h k d)))
										(st a (table-part st c source-part)) (st i (inside st c r 8 'In 'Stop)) (st g (note st (list 'yv_top_of (list Q 'Source 'M 'In 'Stop B r) a i g))))
									(top st c B g))))))))
		# `yv_clear WINDOWS P J`, or #false
		(define (clear st c windows p j)
			(if (eq? (car windows) 'empty_class) (note st (list 'yv_clear_none (list (wff c) p j)))
				(lets ((Q (wff c)) (w (cadr windows)) (q (cadr w)) (l (caddr w)) (rest (caddr windows)) (st s _ (value st c q)) (st lo _ (value st c p)) (st hi _ (value st c j)))
					(define below? (follows? c (sum- (sum- lo s) (constant (raw-number l)))))
					(if (not (or (eq? p 'In) below? (follows? c (sum- s hi)))) (values st #false)
						(lets ((st h (clear st c rest p j)))
							(cond
								((not h) (values st #false))
								((eq? p 'In) # all that is written is apart from the input
									(lets ((st k (nats st (raw-number l))) (st n b (besides st c)) (st r (nat st c q)) (st lo (ge st c q 'A)) (st up (ge st c 'End (list 'pAdd q l)))) (note st (list 'yv_clear_beside (list Q rest p j q l 'A 'End) k n r b lo up h))))
								(else (lets ((st k (nats st (raw-number l))) (st n (both-nat st c q (if below? p j))) (st g (if below? (ge st c p (list 'pAdd q l)) (ge st c q j)))) (note st (list (if below? 'yv_clear_below 'yv_clear_above) (list Q rest p j q l) k n g h))))))))))
		(define (alike st c mem p j i) # `yv_alike M MEM P J`, in the part I of the memory, or #false
			(define old (recalled st c "alike" (list mem p j)))
			(if old (values st (cdr old)) # only at 1 end
				(lets ((end (proof-of st '%end)) (windows (get end 'windows #false)) (st h (clear st c windows p j)))
					(if (not h) (values st #false)
						(lets
							((Q (wff c)) (x (list-ref (pieces 'M) i)) (X (caddr x)) (Y (cadddr x)) (_ from g (root-proof st (sym "piece " (dec i)))) (st g (lifted st c from x g)) (st m (root-memory st c)) (st o (part-of-end st c 'memory)) (st s (part-of-end st c 'same))
								(st n (four-nat st c X Y p j)) (st l (ge st c p X)) (st u (ge st c Y j)) (st a (note st (list 'yv_alike_of (list Q 'M mem windows p j X Y) m o s g n l u h))))
							(values (keep st c "alike" (list mem p j) a) a))))))
		# the first address between P and J where a window is
		(define (hit st c windows p j)
			(lets ((st lo _ (value st c p)) (st hi _ (value st c j)))
				(let loop ((ws windows) (st st) (best #false) (at-best #false))
					(if (eq? (car ws) 'empty_class) (values st best)
						(lets ((w (cadr ws)) (st s _ (value st c (cadr w))))
							(if (or (follows? c (sum- (sum- lo s) (constant (raw-number (caddr w))))) (follows? c (sum- s hi)) (and best (follows? c (sum- s at-best)))) (loop (caddr ws) st best at-best)
								(loop (caddr ws) st (cadr w) s)))))))
		(define (tables-then proved st c mem) # the proofs of each of these in the memory MEM of the end C
			(define Q (wff c))
			(define windows (get (proof-of st '%end) 'windows #false))
			(define olds (table-wffs 'M))
			(define P0 (caddr (car olds)))
			(define J0 (cadddr (list-ref olds (- (length the-lists) 1))))
			(define (put st i size) # an entry of the table I is new
				(lets
					((x (list-ref olds i)) (P (caddr x)) (J (cadddr x)) (B (list-ref x 4)) (st X (hit st c windows P J)) (st a (alike st c mem P X 0)) (st b (alike st c mem (list 'pAdd X (num size)) J 0)) (_ (if (and a b) #true (error "safe: more than 1 entry of a table: " (list i windows))))
						(st d (multiple st c (list 'yl_div (num size) P X))) (st h (table-part st c i)))
					(if (= size 8)
						(lets ((st n (nat st c P)) (st v (ge st c B (list 'yw_get mem X)))) (note st (list 'yv_table_put (list Q 'M mem P J B X) a b n d v h)))
						(lets ((st n (both-nat st c P J)) (st nx (nat st c X)) (st v (proved st c (list 'yv_kind (list 'yw_get mem X) (list 'yw_get mem (list 'pAdd X (num 8))) B)))) (note st (list 'yv_places_put (list Q 'M mem P J B X) a b n nx d v h))))))
			(lets ((st all (alike st c mem P0 J0 0)))
				(let loop ((i 0) (st st) (r '()))
					(define x (and (<= i source-part) (list-ref olds i)))
					(cond
						((< i (length the-lists))
							(lets
								((P (caddr x)) (J (cadddr x)) (B (list-ref x 4))
									(st a
										(if (not all) (alike st c mem P J 0)
											(lets ((st n (four-nat st c P0 J0 P J)) (st l (ge st c P P0)) (st u (ge st c J0 J))) (note st (list 'yv_alike_in (list Q 'M mem P J P0 J0) n all l u)))))
									(st h (if a (lets ((st h (table-part st c i))) (note st (list 'yv_table_same (list Q 'M mem P J B) a h))) (put st i 8))))
								(loop (+ i 1) st (cons h r))))
						((< i source-part)
							(lets ((P (caddr x)) (J (cadddr x)) (st a (alike st c mem P J 0)) (st h (if a (lets ((st n (both-nat st c P J)) (st h (table-part st c i))) (note st (list 'yv_places_same (list Q 'M mem P J 'Count) n a h))) (put st i 16)))) (loop (+ i 1) st (cons h r))))
						(else
							(lets ((st h (table-part st c i)) (st a (alike st c mem 'In 'Stop 2)) (st h (note st (list 'yv_alike_then (list Q 'Source 'M mem 'In 'Stop) h a)))) (values st (reverse (cons h r)))))))))
		# the formula X, made by fact->wff
		(define (proved st c x)
			(define Q (wff c))
			# X, a table of the block's own, and `yj_rows` in the memory MEM, both at an end or as at the start
			(define (own-table st c x)
				(lets ((mem (cadr x)) (P (caddr x)) (J (cadddr x)) (B (list-ref x 4)) (old (ilist 'yv_table 'M (cddr x))) (from (recalled st c "table" old)) (st h (lifted st c (car from) old (cdr from))))
					(if (eq? mem 'M) (values st h)
						(lets ((st a (alike st c mem P J 0)))
							(if a (note st (list 'yv_table_same (list Q 'M mem P J B) a h))
								(lets
									((st X (hit st c (get (proof-of st '%end) 'windows #false) P J)) (st a (alike st c mem P X 0)) (st b (alike st c mem (list 'pAdd X (num 8)) J 0)) (_ (if (and a b) #true (error "safe: more than 1 entry of a table: " x)))
										(st d (multiple st c (list 'yl_div (num 8) P X))) (st n (nat st c P)) (st v (ge st c B (list 'yw_get mem X))))
									(note st (list 'yv_table_put (list Q 'M mem P J B X) a b n d v h))))))))
			(define (own-rows st c mem)
				(define old '(yj_rows L M A))
				(define from (recalled st c "table" old))
				(if (not from)
					(lets ((body (replaced rows-body (list (cons 'M mem)))) (st h (let loop ((xs (conjuncts-of body)) (st st) (r '())) (if (null? xs) (joined st c (reverse r)) (lets ((st h (proved st c (car xs)))) (loop (cdr xs) st (cons (cons (car xs) h) r))))))) (closed st c (list 'yj_rows 'L mem 'A) body h))
					(lets ((st h (lifted st c (car from) old (cdr from))))
						(if (eq? mem 'M) (values st h)
							(lets ((st n (nat st c 'A)) (st a (alike st c mem (in-arena rows-at) (in-arena (field "used")) 0))) (note st (list 'ys_rows_then (list Q 'L 'M mem 'A) n h a)))))))
			(case (car x)
				((yl_le)
					(lets ((a (cadr x)) (b (caddr x)) (st h g n p m r (compared st c a b)) (x (merged m p)) (y (merged r n)) (st e (plus st m p)) (st f (plus st r n)) (st l (le st c x y)))
						(note st (list 'yl_to_le (list Q a b (S n) (S p) (S m) (S r) (S x) (S y)) e f h g l))))
				((yl_div) (multiple st c x))
				((yv_kind) (lets ((body (kind-body (cadr x) (caddr x))) (st h (proved st c (cadr body))) (st g (proved st c (caddr body))) (st h (note st (list 'iand (list Q (cadr body) (caddr body)) h g)))) (closed st c x body h)))
				((yv_table) (if (eq? 'Source (cadr x)) (names-proved st c (caddr x) (cadddr x)) (own-table st c x)))
				((yj_rows) (own-rows st c (caddr x)))
				((yv_op)
					(lets ((t (cadr x)) (st s _ (value st c t)) (old (find (λ (o) (let ((f (car o))) (and (eq? (car f) 'op) (follows? c (sum- (cadr f) s)) (follows? c (sum- s (cadr f)))))) (at c 6))) (r (find (λ (r) (and (follows? c (sum- s (sum (car r)))) (follows? c (sum- (sum (cdr r)) s)))) ops)))
						(cond
							(old (lets ((u (cadr (cadr old))) (st e (equal st c u t)) (st o (lifted st c (caddr old) (cadr old) (cdddr old)))) (note st (list 'yv_op_at (list Q u t) e o))))
							((not r) (error "safe: no op: " (list s (id c))))
							(else
								(let loop ((rs ops) (st st) (wrap (λ (st h) (values st h))) (body (op-wff t ops)))
									(if (eq? (car rs) r)
										(lets ((one (if (null? (cdr rs)) body (cadr body))) (st h (proved st c (cadr one))) (st g (proved st c (caddr one))) (st h (note st (list 'iand (cons Q (cdr one)) h g))) (st h (if (null? (cdr rs)) (values st h) (note st (list 'orld (list Q (cadr body) (caddr body)) h)))) (st h (wrap st h)))
											(closed st c x (op-wff t ops) h))
										(loop (cdr rs) st (λ (st h) (lets ((st h (note st (list 'orrd (list Q (cadr body) (caddr body)) h)))) (wrap st h))) (caddr body))))))))
				((wceq) (equal st c (cadr x) (caddr x)))
				((yb_bits) (bits st c (caddr x)))
				((wi) (lets ((st d (context-under st c (cadr x))) (st h (proved st d (caddr x)))) (note st (list 'exp (list Q (cadr x) (caddr x)) h))))
				(else (error "safe: no proof for " x))))
		(define (all-proved st c xs) (let loop ((xs xs) (st st) (r '())) (if (null? xs) (joined st c (reverse r)) (lets ((st h (proved st c (car xs)))) (loop (cdr xs) st (cons (cons (car xs) h) r))))))

		# the formula X of `record-forms.scm` on the memory MEM of the end C
		(define (kept-proved st c mem x)
			(define (whole body) (lets ((st h (kept-proved st c mem body))) (closed st c x body h)))
			(case (car x)
				((yj_same) (if (eq? mem 'M) (note st (list 'yj_same_self (list (wff c) 'M 'A 'Opens 'Out))) (whole (same-body mem))))
				((yj_tables) (whole (tables-body mem)))
				((yj_records) (whole (records-body mem)))
				((wa) (lets ((st a (kept-proved st c mem (cadr x))) (st b (kept-proved st c mem (caddr x)))) (note st (list 'iand (list (wff c) (cadr x) (caddr x)) a b))))
				((yv_alike)
					(lets ((p (cadddr x)) (st h (alike st c mem p (list-ref x 4) (if (and (pair? p) (eq? 'pAdd (car p)) (eq? 'A (cadr p))) 0 1))))
						(values st (or h (error "safe: something is written here: " (list x (get (proof-of st '%end) 'windows #false)))))))
				((wn) (ge st c (cadr (cadr x)) (caddr (cadr x))))
				(else (proved st c x))))
		# C with the formula X of `more-of` by H
		(define (with-more st c x h)
			(define Q (wff c))
			(case (car x)
				((wa) (lets ((st h (note st h)) (st c (with-more st c (cadr x) (list 'anld (list Q (cadr x) (caddr x)) h)))) (with-more st c (caddr x) (list 'anrd (list Q (cadr x) (caddr x)) h))))
				((yl_div)
					(lets ((st h (note st h)) (st a _ (value st c (caddr x))) (st b _ (value st c (cadddr x))))
						(values st (vector (id c) (wff c) (parent c) (at c 3) (host c) (known c) (cons (ilist (list 'div (raw-number (cadr x)) (sum- b a)) x c h) (at c 6))))))
				((yv_kind) (with-fact-of st c '(kind) x h))
				(else (lets ((st h (note st h))) (with-condition-of st c x h)))))
		# the same for all of MORE, which the hypothesis `g` has: what is under a condition is known where the walk has that
		(define (with-all-more st c more)
			(if (null? more) (values st c)
				(lets ((wffs (map (λ (m) (more-wff (list m))) more)) (st xs (whole-conjuncts st c wffs 'g)))
					(let loop ((ms more) (xs xs) (st st) (c c) (later '()))
						(cond
							((and (null? ms) (null? later)) (values st c))
							((null? ms) # C is complete now
								(lets ((st c (settled st c)))
									(values
										(fold
											(λ (st m)
												(lets ((x (all-of (cdr (car m)))) (up (car (car m))) (st d (context-under st c up)) (st h (lifted st d c (list 'wi up x) (cdr m))) (st i (note st (list 'anr (list (wff c) up)))) (st d (with-more st d x (list 'Lmpd (list (wff d) up x) i h))) (st d (settled st d)))
													(remember st (key-of c "under" up) d)))
											st later)
										c)))
							((car (car ms)) (loop (cdr ms) (cdr xs) st c (cons (cons (car ms) (cdr (car xs))) later)))
							(else (lets ((st c (with-more st c (all-of (cdr (car ms))) (cdr (car xs))))) (loop (cdr ms) (cdr xs) st c later))))))))

		# the state of the block NAME in the memory MEM at the end C
		(define (state-proved st c name mem)
			(define (part p) (part-term p mem))
			(define ps (parts-of-state name))
			(define (pieces-then st)
				(let loop ((i 0) (r '()) (st st))
					(if (= i 3) (joined st c (reverse r))
						(lets
							((p (list-ref (pieces 'M) i)) (_ from h (root-proof st (sym "piece " (dec i)))) (st h (lifted st c from p h)) (end (proof-of st '%end)) (st e (part-of-end st c 'same))
								(st g (note st (list 'yv_piece_same (list (wff c) 'M mem (get end 'windows #false) (caddr p) (cadddr p)) e h))))
							(loop (+ i 1) (cons (cons (ilist 'yv_piece mem (cddr p)) g) r) st)))))
			(define (closing st p h) (closed st c (part p) (all-of ((caddr p) mem)) h))
			(define (moved st) # the proofs of the parts between the run and the tables
				(if (start? name) (lets ((_ from h (root-proof st '%split)) (st h (lifted st c from (part (caddr ps)) h))) (values st (list h)))
					(lets ((st h2 (all-proved st c (fixed-wffs mem))) (st h2 (closing st (caddr ps) h2)) (st h3 (all-proved st c (moving-wffs mem))) (st h3 (closing st (cadddr ps) h3))) (values st (list h2 h3)))))
			(if (eq? mem 'M) (lets ((_ from h (root-proof st '%state))) (lifted st c from (state-at name 'M) h))
				(lets
					((st h0 (pieces-then st)) (st h0 (closing st (car ps) h0)) (_ from h1 (root-proof st '%run)) (st h1 (lifted st c from (part (cadr ps)) h1)) (st hs (moved st))
						(st h4 (tables-then proved st c mem)) (st h4 (joined st c (zip cons (table-wffs mem) h4))) (st h4 (closing st (last ps #false) h4)) (st h (joined st c (zip cons (state-body name mem) (ilist h0 h1 (append hs (list h4)))))))
					(closed st c (state-at name mem) (all-of (state-body name mem)) h))))

		# --Procedures. What is known at %back in ST is #(CONTEXT PROCEDURE OCTETS CHANGES PROOF): `yv_back_PROCEDURE` in the memory at the start with these terms
		(define (behind-prefix s) (string->symbol (list->string (drop (string->list (symbol->string s)) 4)))) # of `bln_`
		(define (words-of p mem) (map (atom-term mem '()) (back-words p)))
		(define (back-of p mem o c) (back-term p (ghosted (atom-term mem '()) o c)))
		(define (one x) (list 'yl_m '(u1) x '(mz)))
		# that at the end C in the memory MEM, where at least O and N are left
		(define (back-moved st c mem o n)
			(lets
				((b (proof-of st '%back)) (p (at b 1)) (o0 (at b 2)) (n0 (at b 3)) (Q (wff c)) (st h (lifted st c (at b 0) (back-of p 'M o0 n0) (at b 4)))
					(st h
						(if (and (equal? o o0) (equal? n n0)) (values st h)
							(lets
								((_ from r (root-proof st '%run)) (st r (lifted st c from (part-term (cadr state-parts) 'M) r)) (st bo (bits st c o)) (st bn (bits st c n))
									(st lo (proved st c (list 'yl_le (one o0) (one o)))) (st ln (proved st c (list 'yl_le (one n0) (one n)))))
								(note st (list (sym (symbol->string (back-name p)) "_up") (cons Q (cons 'L (cons 'M (append run-names (list o0 n0 o n))))) h r bo bn lo ln))))))
				(if (eq? mem 'M) (values st h)
					(let loop ((vs (words-of p 'M)) (ws (words-of p mem)) (st st) (es '()))
						(if (null? vs) (note st (append (list (sym (symbol->string (back-name p)) "_at") (cons Q (cons 'L (append (words-of p 'M) (append (words-of p mem) (append run-names (list o n))))))) (append (reverse es) (list h))))
							(lets ((st e (equal st c (car vs) (car ws)))) (loop (cdr vs) (cdr ws) st (cons e es))))))))
		# from H, that one of WS holds, the GOAL, where (BY ST C W H) gives ST and its proof from one of them
		(define (split st c ws h goal by)
			(if (null? (cdr ws)) (by st c (car ws) h)
				(lets
					((n (quotient (length ws) 2)) (as (take ws n)) (bs (drop ws n)) (a (any-of as)) (b (any-of bs)) (Q (wff c)) (st ca (context-under st c a)) (st cb (context-under st c b))
						(st ha (note st (list 'anr (list Q a)))) (st hb (note st (list 'anr (list Q b)))) (st pa (split st ca as ha goal by)) (st pb (split st cb bs hb goal by)))
					(note st (list 'yv_cases (list Q a b goal) h pa pb)))))
		(define (among st c ws w h) # and the other way: one of WS from W
			(if (null? (cdr ws)) (values st h)
				(lets ((n (quotient (length ws) 2)) (as (take ws n)) (bs (drop ws n)) (Q (wff c)))
					(if (memq w as) (lets ((st h (among st c as w h))) (note st (list 'orld (list Q (any-of as) (any-of bs)) h)))
						(lets ((st h (among st c bs w h))) (note st (list 'orrd (list Q (any-of as) (any-of bs)) h)))))))
		(define (index-in x xs) (if (eq? x (car xs)) 0 (+ 1 (index-in x (cdr xs)))))
		# `yv_back_Q` at an end in MEM that calls Q and has it return to R: ST, the octets and changes that are left, and the proof
		(define (called st c mem q r target args)
			(define b (proof-of st '%back))
			(define here (ghosted (atom-term mem '()) (and b (at b 2)) (and b (at b 3))))
			(define (most-of us) (find (λ (u) (all (λ (v) (follows? c (sum- u v))) us)) us))
			# what is left: the largest of what the block R needs, or as little as the procedure at TARGET with ARGS leaves
			(define (left st g)
				(let loop ((ss (budgets-of-return r g)) (st st) (us '((0))))
					(if (pair? ss) (lets ((st u _ (value st c (difference here (car ss))))) (loop (cdr ss) st (cons (sorted u) us)))
						(let ((u (most-of us)))
							(if u (values st (difference term u))
								(let rest ((ss (entry-budgets target g)) (st st) (best #false))
									(if (null? ss) (values st (difference term (or best(error "safe: no largest budget for " (list q r us)))))
										(lets ((st u _ (value st c (difference (atom-term mem args) (car ss)))) (u (sorted u)))
											(rest (cdr ss) st (if (and (all (λ (v) (follows? c (sum- u v))) us) (or (not best) (follows? c (sum- best u)))) u best))))))))))
			(lets
				((st o (left st 'octets)) (st n (left st 'changes)) (term (ghosted (atom-term mem '()) o n)) (cases (back-cases q term)) (it (cdr (assq r cases)))
					(st bs (all-proved st c (back-bits q term)))
					(inner (and (procedure-of r) (last it #false))) (plain (if inner (reverse (cdr (reverse it))) it)))
				(let loop ((ws plain) (st st) (done '()))
					(if (pair? ws) (lets ((st h (proved st c (car ws)))) (loop (cdr ws) st (cons (cons (car ws) h) done)))
						(lets
							((gs (if inner (map cdr (ghosts-of r)) '()))
								(st done (if inner (lets ((st h (back-moved st c mem (difference term (car gs)) (difference term (cadr gs))))) (values st (cons (cons inner h) done))) (values st done)))
								(st h (joined st c (reverse done))) (all (map (λ (x) (all-of (cdr x))) cases)) (st h (among st c all (list-ref all (index-in r (map car cases))) h))
								(st h (note st (list 'iand (list (wff c) (all-of (back-bits q term)) (any-of all)) bs h))) (st h (closed st c (back-term q term) (back-body q term) h)))
							(values st o n h))))))
		# the block that the end returns to if it calls P: it stores the word of that
		(define (return-of end p)
			(let ((w (find (λ (w) (let ((v (list-ref (car w) 4))) (and (pair? v) (eq? (car v) 'yw_word) (memq (behind-prefix (car (caddr v))) (returns-of p))))) (get end 'words '()))))
				(and w (behind-prefix (car (caddr (list-ref (car w) 4)))))))
		# C with the facts of a case, each with its formula, where the first is on the frame, and the last on the caller's caller if INNER
		(define (with-case st c r ws h)
			(define q (procedure-of r))
			(define b (proof-of st '%back))
			(define p (at b 1))
			(define term (ghosted (atom-term 'M '()) (at b 2) (at b 3)))
			(lets
				((st xs (whole-conjuncts st c ws h)) (st e (note st (cdar xs))) (st c1 (with-condition-of st c (caar xs) e)))
				(let loop ((fs (case-facts p r)) (xs (cdr xs)) (st st) (c c1))
					(if (pair? fs) (lets ((st c (with-fact-of st c (car fs) (caar xs) (cdar xs)))) (loop (cdr fs) (cdr xs) st c))
						(lets ((st c (settled st c)) (gs (if q (map cdr (ghosts-of r)) '())))
							(values (remember st '%back (and q (vector c q (difference term (car gs)) (difference term (cadr gs)) (cdar xs)))) c e))))))

		# --Blocks
		(define (list-widths x) (cond ((eq? (car x) 'sxd_from1) (list-widths (cadr x))) ((eq? (car x) 'sxd_cons) (cons (raw-number (cadr (cadr (cadr x)))) (list-widths (caddr x)))) (else '())))
		(define (list-terms x) (cond ((eq? (car x) 'sxd_from1) (list-terms (cadr x))) ((eq? (car x) 'sxd_cons) (cons (caddr (cadr x)) (list-terms (caddr x)))) (else '())))
		(define (prefix? p s) (let loop ((p (string->list p)) (s (string->list s))) (or (null? p) (and (pair? s) (eqv? (car p) (car s)) (loop (cdr p) (cdr s))))))
		# what the walk calls each parameter; PARAMETERS has (NUMBER NAME WIDTH) for each
		(define (names-of parameters) (zip (λ (i x) (let ((p (assv i parameters))) (if p (cadr p) x))) (iota 1 1 12) term-parameters))
		# what the hypothesis `b` of a block in P says: that the words and what is left are of 64 bits, and at %cases that P returns to one of these
		(define (returning st root p)
			(lets
				((term (atom-term 'M '())) (x (back-of p 'M 'Octets 'Changes)) (body (back-body p term)) (bs (back-bits p term)) (st h (opened st root x body 'b)) (st a (note st (list 'anld (list 'Q (cadr body) (caddr body)) h)))
					(st b (note st (list 'anrd (list 'Q (cadr body) (caddr body)) h))) (st xs (whole-conjuncts st root bs a)))
				(remember (remember (fold (λ (st x) (keep st root "bits" (caddr (car x)) (cdr x))) st xs) '%back (vector root p 'Octets 'Changes 'b)) '%cases (cons root b))))
		# IN-BODY? if the hypothesis on a parameter is that of a body, or else that it has these bits
		(define (start-of st name parameters in-body?)
			(define root (vector 'c 'Q #false #false context '() '()))
			(lets
				((st h (opened st root (state-at name 'M) (all-of (state-body name 'M)) 's)) (st parts (conjuncts st root (all-of (state-body name 'M)) h)))
				(define begins? (start? name))
				(define (open st i) (let ((p (list-ref (parts-of-state name) i))) (lets ((st h (opened st root (part-term p 'M) (all-of ((caddr p) 'M)) (cdr (list-ref parts i)))) (st xs (whole-conjuncts st root ((caddr p) 'M) h))) (values st xs))))
				(define (with-all st c fs xs) (if (null? fs) (values st c) (lets ((st c (with-fact-of st c (car fs) (caar xs) (cdar xs)))) (with-all st c (cdr fs) (cdr xs)))))
				(lets
					((st ps (open st 0)) (st rs (open st 1)) (st fs (if begins? (values st '()) (open st 2))) (st ms (open st (if begins? 2 3))) (st ts (open st (if begins? 3 4)))
						(st (if begins? (remember (remember st '%start #true) '%split (cons root (cdr (list-ref parts 2)))) st))
						(st (fold (λ (st i) (remember st (sym "table " (dec i)) (cons root (cdr (list-ref ts i))))) st (iota 0 1 (length ts))))
						(st (fold (λ (st i) (remember st (sym "piece " (dec i)) (cons root (cdr (list-ref ps i))))) st '(0 1 2)))
						(st (fold (λ (st f) (remember st (sym "fixed " (dec (car (car f)))) (cons root (cddr f)))) st (zip cons the-fixed fs)))
						(st (fold (λ (st r) (keep st root "bits" (caddr (car r)) (cdr r))) st (take rs (length run-words))))
						(st
							(fold
								(λ (st p)
									(lets ((x (cadr p)) (w (caddr p)) (given (sym "p" (dec (car p)))) (st b (if in-body? (note st (list 'yz_bits (list 'Q 'E (num (car p)) (num w) x) given)) (values st given))) (st h (if (= w 64) (values st b) (wide-bits st root x w b))))
										(if (eq? x 'A) st (keep (keep st root "own" x b) root "bits" x h))))
								st parameters))
						(st (remember st '%beside (cons root (cdr (last rs #false))))) (st (remember st '%memory (cons root 'm))) (st (remember st '%state (cons root 's))) (st (remember st '%run (cons root (cdr (cadr parts)))))
						(st root
							(let loop ((ps parameters) (st st) (c root)) # that a narrow one is below its top
								(if (null? ps) (values st c)
									(lets ((x (cadr (car ps))) (w (caddr (car ps))) (U (- (expt 2 w) 1)))
										(if (= w 64) (loop (cdr ps) st c)
											(lets
												((st u (nats st U)) (st h (note st (list 'yl_word_top (list 'Q (num w) x (num U)) u (top-of w) (cdr (proof-of st (key-of root "own" x)))))) (st c (with-le st c (the-atom x) (constant U) h)))
												(loop (cdr ps) st c)))))))
						(st (if (procedure-of name) (returning st root (procedure-of name)) st))
						(st c (with-all st root run-facts (drop rs (length run-words)))) (st c (with-all st c (if begins? start-splits core-facts) ms))
						(own (block-facts name))
						(st c
							(if (null? own) (values st c)
								(lets
									((xs (names-of parameters)) (gs (ghost-words name)) (ws (facts-wffs name 'M gs xs)) (st h (opened st root (facts-term name 'M gs xs) (all-of ws) 'f))
										(st xs (whole-conjuncts st root ws h)))
									(with-all st c own xs))))
						# a parameter that is an address is one from here on
						(st
							(fold
								(λ (st p)
									(lets ((x (caadr (car p))) (v (difference term (cdr p))) (st e (equal st c x v)) (st s h (value st c v)) (n p (sides s)) (st h (note st (list 'yl_is_eq (list (wff c) x v (S n) (S p)) e h))))
										(keep st c "is" x (cons s h))))
								st (pointers-of name))))
					(settled st c))))
		(define (start st name parameters more) (lets ((st c (start-of st name parameters #true)) (st c (with-all-more st c more))) (settled st c)))
		# the theorem NAME: at the start of BLOCK, where MORE holds too, as for `more-of`, it is so that GOALS
		(define (fact-theorem name block parameters more goals)
			(define gs (ghost-words block))
			(define goal (all-of goals))
			(define (proof-in st c x)
				(case (car x)
					((wi) (lets ((st d (context-under st c (cadr x))) (st d (settled st d)) (st h (proof-in st d (caddr x)))) (note st (list 'exp (list (wff c) (cadr x) (caddr x)) h))))
					((wa) (lets ((st a (proof-in st c (cadr x))) (st b (proof-in st c (caddr x)))) (note st (list 'iand (list (wff c) (cadr x) (caddr x)) a b))))
					((pNat) (nat st c (cadr x)))
					((wn) (ge st c (cadr (cadr x)) (caddr (cadr x))))
					((paLT) (lt st c (cadr x) (caddr x)))
					(else (proved st c x))))
			(define (hyp name x) (list name (term->text (list 'wi 'Q x))))
			(define binders
				(append (list '(Q wff) (append '(M) (append (map cadr (filter (λ (p) (not (eq? (cadr p) 'A))) parameters)) (append run-names (append gs (if (and (null? gs) (not (start? block))) '(class) '(L class)))))) (hyp 'm '(yi_memory M)))
					(append (map (λ (p) (hyp (sym "p" (dec (car p))) (list 'yb_bits (num (caddr p)) (cadr p)))) parameters)
						(append (list (hyp 's (state-at block 'M)))
							(append (if (null? (block-facts block)) '() (list (hyp 'f (facts-term block 'M gs (names-of parameters)))))
								(append (if (null? gs) '() (list (hyp 'b (back-of (procedure-of block) 'M 'Octets 'Changes))))
									(if (null? more) '() (list (hyp 'g (more-wff more))))))))))
			(lets ((st c (start-of start-proofs block parameters #false)) (st c (with-all-more st c more)) (st c (settled st c)) (st h (proof-in st c goal)))
				(list 'theorem name 'pub (assert-text "theorem" name binders (term->text (list 'wi 'Q goal))) (cons (list ':exact '() (shared (all-lets st h))) binders))))
		# yv_BLOCK, or yj_BLOCK, whose ends say what is still as at the start instead of what holds of the next block, or yc_BLOCK, whose ends say all that the walk does too
		(define (block-theorem decls name prefix says)
			(define base (start-base name)) # what the code calls it
			(define walk
				(let ((n (sym "yw_" (symbol->string base)))) (theorem-of (list-ref (or (find (λ (d) (eq? (cadr d) n)) decls) (error "safe: no walk of " name)) 3))))
			(define hyps (at walk 3))
			(define (body-of x) (if (eq? (car x) 'wi) (caddr x) x))
			# a parameter for which the walk has a number, that all jumps to it have, is a variable here too
			(define (literal? x) (and (eq? (car x) 'yz_is) (not (symbol? (list-ref x 4)))))
			(define (variable-of x) (if (literal? x) (sym "X" (dec (raw-number (caddr x)))) (list-ref x 4)))
			(define parameters (foldr (λ (h r) (let ((x (body-of (cadr h)))) (if (eq? (car x) 'yz_is) (cons (list (raw-number (caddr x)) (variable-of x) (raw-number (cadddr x))) r) r))) '() hyps))
			(define literals (foldr (λ (h r) (let ((x (body-of (cadr h)))) (if (literal? x) (cons (variable-of x) r) r))) '() hyps))
			(define (with-variable x) (let ((y (body-of x))) (if (literal? y) (list 'wi (cadr x) (append (take y 4) (list (variable-of y)))) x)))
			# the variables of words as terms, in their order
			(define vars
				(fold
					(λ (vars h)
						(let ((x (body-of (cadr h))))
							(if (and (eq? (car x) 'ya_word) (symbol? (list-ref x 4)) (eq? (cadr x) 'M) (not (any (λ (p) (eq? (cadr p) (list-ref x 4))) parameters))) (append vars (list (cons (list-ref x 4) (list 'yw_get 'M (car (unnamed (replaced (caddr x) vars))))))) vars)))
					'() hyps))
			(define (context-of st root lhs) (if (symbol? lhs) (values st root) (lets ((st c (context-of st root (cadr lhs)))) (context-under st c (caddr lhs)))))
			(define (named st c x h) (let ((u (unnamed x))) (if (equal? (car u) x) (values st h) (note st (list ':conv (list 'wi (wff c) x) (list 'wi (wff c) (cdr u)) h)))))
			# a hypothesis on the state: its proof
			(define (needed st c x)
				(define u (car (unnamed x)))
				(case (car u)
					((ya_area) (let ((k (raw-number (cadddr u)))) (if k (area st c 'M (caddr u) k) (area-of st c (caddr u) (cadddr u)))))
					((ya_word)
						(lets ((r (caddr u)) (v (list-ref u 4)) (g (list 'yw_get 'M r)) (st a (area st c 'M r 8)) (st m (root-memory st c)) (st w (note st (list 'yz_get (list (wff c) 'M r) m a))))
							(if (equal? g v) (values st w) (lets ((st e (equal st c g v))) (note st (list 'yv_word_is (list (wff c) 'M r g v) e w))))))
					((ya_apart) (apart st c (cadr u) (raw-number (caddr u)) (cadddr u) (raw-number (list-ref u 4))))
					((paLT) (lt st c (cadr u) (caddr u)))
					((yb_bits) (bits st c (caddr u)))
					((ya_off)
						(lets ((a (list-ref u 1)) (b (list-ref u 2)) (l (list-ref u 3)) (k (list-ref u 4)) (st h (ge st c a (list 'pAdd b l))) (st g (ge st c (list 'pAdd b k) a)) (st na (nat st c a)) (st nb (nat st c b)) (st nl (nats st (raw-number l))) (st nk (nats st (raw-number k))))
							(note st (list 'yv_off (list (wff c) a b l k) na nb nl nk h g))))
					(else (error "safe: no proof for the hypothesis " x))))
			# an end, by the hypothesis TO on the next block, for the walk with the wff of C0 for Q: its proof and that hypothesis
			(define (ended st root c0 to lhs x)
				(define change? (and (pair? lhs) (pair? (caddr lhs)) (eq? (car (caddr lhs)) 'wa) (equal? (cadr (caddr lhs)) '(yi_memory (cv n)))))
				(define target (let ((to (behind-prefix (car (cadr (cadr x)))))) (if (start? name) (start-target name to) to)))
				(define mem (if change? '(cv n) 'M))
				(define given (if (eq? 'F (caddr x)) '(mz) (cadr (caddr (cadr x))))) # an exit has no arguments
				(define args (map (λ (t) (car (unnamed t))) (list-terms given)))
				(lets
					((st c (context-of st c0 lhs)) (goal (car (unnamed x))) (st never (if (start? name) (lets ((st d (settled st c))) (absurd st d goal)) (values st #false))))
					(if never (lets ((st g (named st c x never))) (values st g #false)) (lets
					((st
							(if (not change?) (remember st '%end #false)
								(lets ((st h (note st (list 'anr (cdr (wff c))))) (st xs (conjuncts st c (caddr lhs) h)))
									(define (of k) (find (λ (x) (eq? (car (car x)) k)) xs))
									(remember st '%end
										(list->ff (list (cons 'context c) (cons 'memory (of 'yi_memory)) (cons 'same (of 'ya_same_but)) (cons 'windows (cadddr (car (of 'ya_same_but)))) (cons 'words (filter (λ (x) (eq? (car (car x)) 'ya_word)) xs))))))))
						(st m (if change? (part-of-end st c 'memory) (root-memory st c))) (st i (note st '(Lid (Q)))) (st q (lifted st c root 'Q i))
						(st more
							(cond
								((procedure? says) (lets ((xs (says mem target args)) (st hs (each-kept st c mem xs))) (values st (zip cons xs hs))))
								((and (start? name) (eq? 'F (caddr x))) (values st '())) # nothing is behind an exit
								(else (next-block st c mem target given args))))
						(st path (if (eq? says 'path) (note st (list 'Lid (list lhs))) (values st #false)))
						(parts (if path (cons (cons lhs path) more) (ilist (cons 'Q q) (cons (list 'yi_memory mem) m) more)))
						(st all (joined st c parts)) (st g (note st (list 'Lsyl (list (wff c) (all-of (map car parts)) goal) to all))) (st g (named st c x g)))
					(values st g (list to (term->text (list 'wi (all-of (map car parts)) goal))))))))
			(define (each-kept st c mem xs) (if (null? xs) (values st '()) (lets ((st h (kept-proved st c mem (car xs))) (st hs (each-kept st c mem (cdr xs)))) (values st (cons h hs)))))
			# what holds of the block TARGET at the end C, with the proofs
			(define (next-block st c mem target given args)
				(define within (procedure-of target))
				(lets
					((st s (state-proved st c target mem)) (own? (pair? (block-facts target)))
						(caller (and within (proof-of st '%end) (return-of (proof-of st '%end) within)))
						# what is left for the target, and its `yv_back_`
						(st gs b
							(cond
								((not within) (values st '() #false))
								(caller (lets ((st o n h (called st c mem within caller target args))) (values st (list o n) h)))
								((eq? within (at (or (proof-of st '%back) (vector #false #false)) 1)) (lets ((b (proof-of st '%back)) (st h (back-moved st c mem (at b 2) (at b 3)))) (values st (list (at b 2) (at b 3)) h)))
								(else (error "safe: a jump into a procedure " target))))
						(st f (if own? (lets ((ws (facts-wffs target mem gs args)) (st h (all-proved st c ws))) (closed st c (facts-term target mem gs args) (all-of ws) h)) (values st #false)))
						(st bs
							(let loop ((ts args) (ws (list-widths given)) (st st) (bs '()))
								(if (null? ts) (values st (reverse bs)) (lets ((st b (argument-bits st c (car ts) (car ws)))) (loop (cdr ts) (cdr ws) st (cons (cons (list 'yb_bits (num (car ws)) (car ts)) b) bs)))))))
					(values st
						(cons (cons (state-at target mem) s)
							(append (if own? (list (cons (facts-term target mem gs args) f)) '()) (append (if within (list (cons (back-of within mem (car gs) (cadr gs)) b)) '()) bs))))))
			# from G: `LHS → X` under Q the same under what C says for it
			(define (weakened st root c lhs x g)
				(define (of lhs q) (if (symbol? lhs) q (list 'wa (of (cadr lhs) q) (caddr lhs))))
				(define (less st lhs)
					(if (symbol? lhs) (lets ((st i (note st '(Lid (Q))))) (lifted st c root 'Q i))
						(lets
							((a (of (cadr lhs) (wff c))) (b (cadr lhs)) (r (caddr lhs)) (all (list 'wa a r)) (st h (less st b)) (st i (note st (list 'Lsyl (list all a b) h (list 'anl (list a r))))) (st j (note st (list 'anr (list a r)))))
							(note st (list 'iand (list all b r) i j)))))
				(if (eq? (id c) (id root)) (values st g)
					(lets ((st h (less st lhs))) (note st (list 'Lsyl (list (of lhs (wff c)) lhs x) g h)))))
			# from G: `Q → X` under what C says for Q, the same under LHS
			(define (conditioned st c lhs x g)
				(define (of lhs) (if (symbol? lhs) (wff c) (list 'wa (of (cadr lhs)) (caddr lhs))))
				(if (symbol? lhs) (values st g)
					(lets ((st h (conditioned st c (cadr lhs) x g)) (a (of (cadr lhs))) (r (caddr lhs))) (note st (list 'Lsyl (list (list 'wa a r) a x) h (list 'anl (list a r)))))))
			(define (end? h) (prefix? "to_" (symbol->string (car h))))
			(define (given? h) (or (has? '("has" "links" "e" "m") (symbol->string (car h))) (eq? 'yz_is (car (body-of (cadr h))))))
			# the word of a block that this one jumps to: (VARIABLE TYPES WORD)
			(define jump (let ((h (find (λ (h) (eq? 'yw_target (car (body-of (cadr h))))) hyps))) (and h (let ((x (caddr (replaced (cadr h) vars)))) (list (list-ref x 4) (cadddr x) (list-ref x 5))))))
			# the walk under C, where the jump is to the block TO, whose word is that by E: its proof and the hypotheses on ends
			(define (walked st root c to e)
				(define all-vars (if to (cons (cons (car jump) (list (sym "bln_" (symbol->string to)))) vars) vars))
				(let loop ((hs hyps) (st st) (proofs '()) (mine '()))
					(if (null? hs)
						(lets ((args (map (λ (x) (let ((v (assq x all-vars))) (if v (cdr v) x))) (at walk 1))) (st h (note st (append (list (at walk 0) (cons (wff c) (append args (at walk 2)))) (reverse proofs))))) (values st h mine))
						(lets ((h (car hs)) (x (replaced (cadr h) all-vars)))
							(cond
								((eq? 'has (car h)) (loop (cdr hs) st (cons 'has proofs) mine))
								((and (given? h) (literal? (body-of x)))
									(lets
										((y (caddr x)) (v (variable-of y)) (st e (equal st root v (list-ref y 4))) (st g (note st (list 'ys_parameter (list (wff root) (cadr y) (caddr y) (cadddr y) v (list-ref y 4)) e (car h)))) (st g (lifted st c root y g)))
										(loop (cdr hs) st (cons g proofs) mine)))
								((given? h) (lets ((st g (lifted st c root (caddr x) (car h)))) (loop (cdr hs) st (cons g proofs) mine)))
								((eq? 'yw_target (car (body-of x)))
									(lets
										((B (cdr (car all-vars))) (W (list 'yw_word 'L B)) (V (caddr jump)) (st t (note st (list (sym "yv_target_" (symbol->string to)) '(Q P L) 'has 'links 'alone))) (st t (lifted st c root (list 'yw_target 'P 'L (cadr jump) B W) t))
											(st g (note st (list 'yv_target_at (list (wff c) 'P 'L (cadr jump) B V W) e t))) (st g (named st c (caddr x) g)) (st g (conditioned st c (cadr x) (caddr x) g)))
										(loop (cdr hs) st (cons g proofs) mine)))
								((and (end? h) (or (not to) (equal? (caddr x) (caddr (replaced (cadr h) vars))))) # one that isn't the jump is the same for each block that this returns to
									(lets ((key (sym "%to " (symbol->string (car h)))) (old (proof-of st key)) (inner (proof-of st '%back)) (st g t (if old (values st (car old) (cdr old)) (ended (if to (remember st '%back (proof-of st '%outer)) st) root root (car h) (cadr x) (caddr x)))) (st (remember (remember st '%back inner) key (cons g t))) (st g (weakened st root c (cadr x) (caddr x) g)))
										(loop (cdr hs) st (cons g proofs) (if old mine (cons t mine)))))
								((end? h) (lets ((st g t (ended st root c (sym "to_" (symbol->string to)) (cadr x) (caddr x)))) (loop (cdr hs) st (cons g proofs) (cons t mine))))
								((eq? 'Q (cadr x)) (lets ((st g (needed st root (caddr x))) (st g (named st root (caddr x) g)) (st g (lifted st c root (caddr x) g))) (loop (cdr hs) st (cons g proofs) mine)))
								(else
									(lets
										((lhs (cadr x)) (y (caddr x)) (key (sym "%to " (symbol->string (car h)))) (old (proof-of st key))
											# a word that is loaded under a condition: what its table says of it is known there from here on
											(with-loaded
												(λ (st c)
													(if (not (and (eq? 'ya_word (car y)) (eq? 'M (cadr y)))) st
														(lets ((st d (context-of st c lhs)) (st up (context-of st c (cadr lhs))) (st d (loaded st d (car (unnamed (caddr y))))) (st d (settled st d))) (remember st (key-of up "under" (caddr lhs)) d)))))
											# as such an end
											(st g (if old (values st old) (lets ((st d (context-of st root lhs)) (st g (needed st d y)) (st g (named st d y g))) (values (with-loaded st root) g)))) (st (remember st key g))
											(st (if to (with-loaded st c) st)) (st g (weakened st root c lhs y g)))
										(loop (cdr hs) st (cons g proofs) mine))))))))
			(define goal (list 'yi_body 'P 'L 'I 'F 'E (list (sym "blb_" (symbol->string base))) 'M 'H))
			(define (left st root) # the only return in the start, that of `head`, is to a block that the frame has
				(lets ((to 'compile_1331) (st e (equal st root (caddr jump) (list 'yw_word 'L (list (sym "bln_" (symbol->string to))))))) (walked st root root to e)))
			(define (returned st root) # the walk with each block that it can return to
				(define p (at (proof-of st '%back) 1))
				(define back (proof-of st '%back))
				(lets
					((cases (back-cases p (atom-term 'M '()))) (ws (map (λ (x) (all-of (cdr x))) cases))
						(st h
							(split (remember (remember st '%tos '()) '%outer back) root ws (cdr (proof-of st '%cases)) goal
								(λ (st c w h)
									(lets
										((it (list-ref cases (index-in w ws))) (st c e (with-case (remember st '%back back) c (car it) (cdr it) h)) (is (cdr (cadr it))) (V (caddr jump)) (st v (equal st c V (car is)))
											(st e (note st (list 'mEqTrd (list (wff c) V (car is) (cadr is)) v e))) (st h mine (walked st root c (car it) e)))
										(values (remember st '%tos (append mine (proof-of st '%tos))) h))))))
					(values st h (proof-of st '%tos))))
			(define needs (if (equal? prefix "yj_") (kept-more-of name) (more-of name)))
			(define rows (rows-of name))
			(define row-wffs (map (λ (r) (all-of (cdr r))) rows))
			(define (dispatched st root) # the same for each row of the table `rows`, by the hypothesis `rw`
				(lets
					((st h
							(split (remember st '%tos '()) root row-wffs 'rw goal
								(λ (st c w h)
									(lets
										((r (list-ref rows (index-in w row-wffs))) (st xs (whole-conjuncts st c (cdr r) h)) (is (last xs #false)) (V (caddr jump)) (U (cadr (car is)))
											(st c
											(let loop ((xs xs) (st st) (c c))
												(if (null? (cdr xs)) (values st c)
													(lets ((st e (note st (cdar xs))) (st c (with-condition-of st c (caar xs) e)) (st c (settled st c))) (loop (cdr xs) st c)))))
											(st v (equal st c V U)) (st e (note st (list 'mEqTrd (list (wff c) V U (caddr (car is))) v (cdr is)))) (st h mine (walked st root c (car r) e)) (tos (proof-of st '%tos)))
										(values (remember st '%tos (append (filter (λ (t) (not (assq (car t) tos))) mine) tos)) h))))))
					(values st h (proof-of st '%tos))))
			(lets
				((st root (start start-proofs name parameters needs))
					(st root
						(let loop ((hs hyps) (st st) (c root))
							(if (null? hs) (settled st c)
								(let ((x (replaced (cadr (car hs)) vars)))
									(if (not (and (eq? 'wi (car x)) (eq? 'Q (cadr x)) (eq? 'ya_word (car (caddr x))) (eq? 'M (cadr (caddr x))))) (loop (cdr hs) st c)
										(lets ((st c (loaded st c (car (unnamed (caddr (caddr x))))))) (loop (cdr hs) st c)))))))
					(st proof tos (cond ((pair? rows) (dispatched st root)) ((and jump (start? name)) (left st root)) (jump (returned st root)) (else (walked st root root #false #false))))
					(tos (filter self tos)) # those of ends that can't be have none
					(own (append (filter (λ (x) (not (or (assq x vars) (and jump (eq? x (car jump)))))) (at walk 1)) literals)) (more (filter (λ (x) (not (memq x own))) run-names)) (theorem (sym prefix (symbol->string name)))
					(gs (ghost-words name)) (hyp (λ (name x) (list name (term->text (list 'wi 'Q x)))))
					(binders
						(append (list '(Q wff) (append own (append more (append gs '(class)))) (cons 'bound (append (at walk 2) '(set))))
							(append (map (λ (h) (list (car h) (term->text (with-variable (cadr h))))) (filter given? hyps))
								(append (if (and jump (not (assq 'links hyps))) (list (hyp 'links '(yw_links P L))) '())
									(append (if jump (list (hyp 'alone '(yw_alone L))) '())
										(append (list (hyp 's (state-at name 'M)))
											(append (if (null? (block-facts name)) '() (list (hyp 'f (facts-term name 'M gs (names-of parameters)))))
												(append (if (null? gs) '() (list (hyp 'b (back-of (procedure-of name) 'M 'Octets 'Changes))))
													(append (if (null? needs) '() (list (hyp 'g (more-wff needs))))
														(append (if (null? rows) '() (list (hyp 'rw (any-of row-wffs)))) (reverse tos))))))))))))
				(list 'theorem theorem (if (eq? says 'path) 'local 'pub) (assert-text "theorem" theorem binders (term->text (list 'wi 'Q goal))) (cons (list ':exact '() (shared (all-lets st proof))) binders))))
		(define (safe-block decls name) (block-theorem decls name "yv_" #false))
		(define (kept-block decls name) (block-theorem decls name "yj_" (λ (mem to args) (ends-of name mem to args))))
		# yt_BLOCK, on what is only read alone, needs nothing of `kept-more-of`
		(define (read-block decls name) (block-theorem decls name "yt_" (λ (mem to args) (list (car (ends-of name mem to args)) (tables-term mem)))))

		# --The theorems on `yv_back_P`
		(define (pair x y) (list x y))
		(define (with-class xs) (append xs '(class)))
		(define (hypotheses hs) (map (λ (h) (list (car h) (term->text (list 'wi 'Q (cadr h))))) hs))
		(define (back-at p)
			(define vs (word-names p "V"))
			(define ws (word-names p "W"))
			(define (back xs) (cons (back-name p) (cons 'L (append xs (append run-names '(Octets Changes))))))
			(define es (map (λ (i) (sym "e" (dec i))) (iota 1 1 (+ 1 (length vs)))))
			(define equations (zip (λ (v w) (list 'wceq v w)) vs ws))
			(define binders (append (list '(Q wff) (with-class (cons 'L (append vs (append ws (append run-names '(Octets Changes))))))) (hypotheses (append (zip pair es equations) (list (list 'h (back vs)))))))
			(define name (sym (symbol->string (back-name p)) "_at"))
			(list 'theorem name 'pub (assert-text "theorem" name binders (term->text (list 'wi 'Q (back ws))))
				(cons (list ':steps (list 'c (str (term->text (all-of equations)) " → (" (term->text (back vs)) " ↔ " (term->text (back ws)) ")") '(by congr)) (append '(by taut c) (append es '(h)))) binders)))
		(define (back-up p)
			(define root (vector 'c 'Q #false #false context '() '()))
			(define old (ghosted (atom-term 'M '()) 'Octets 'Changes))
			(define new (ghosted (atom-term 'M '()) 'Octets2 'Changes2))
			(define more (list (list 'yl_le (one 'Octets) (one 'Octets2)) (list 'yl_le (one 'Changes) (one 'Changes2))))
			(define run (cadr state-parts))
			(define goal (back-term p new))
			(define hyps (zip pair '(h r bo bn lo ln) (append (list (back-term p old) (part-term run 'M) (bits-of 'Octets2) (bits-of 'Changes2)) more)))
			(define binders (append (list '(Q wff) (with-class (ilist 'L 'M (append run-names '(Octets Changes Octets2 Changes2))))) (hypotheses hyps)))
			(define name (sym (symbol->string (back-name p)) "_up"))
			(lets
				((body (back-body p old)) (cases (map (λ (x) (all-of (cdr x))) (back-cases p old))) (goals (back-cases p new)) (wanted (map (λ (x) (all-of (cdr x))) goals)) (st start-proofs)
					(st h (opened st root (back-term p old) body 'h)) (st a (note st (list 'anld (list 'Q (cadr body) (caddr body)) h))) (st b (note st (list 'anrd (list 'Q (cadr body) (caddr body)) h)))
					(st xs (whole-conjuncts st root (back-bits p old) a)) (st rs (opened st root (part-term run 'M) (all-of ((caddr run) 'M)) 'r)) (st rs (whole-conjuncts st root ((caddr run) 'M) rs))
					(st (fold (λ (st x) (keep st root "bits" (caddr (car x)) (cdr x))) st (append xs (append (take rs (length run-words)) (list (cons (bits-of 'Octets2) 'bo) (cons (bits-of 'Changes2) 'bn))))))
					(st (remember st '%run (cons root 'r))) (st root (with-le st root (list 0 '(octets . 1)) (list 0 '(Octets2 . 1)) 'lo)) (st root (with-le st root (list 0 '(changes . 1)) (list 0 '(Changes2 . 1)) 'ln))
					(st bs (all-proved st root (back-bits p new)))
					(st h
						(split st root cases b (any-of wanted)
							(λ (st c w h)
								(lets
									((i (index-in w cases)) (r (car (list-ref goals i))) (st xs (whole-conjuncts st c (cdr (list-ref (back-cases p old) i)) h)) (q (procedure-of r)) (fs (case-facts p r))
										(st c
											(let loop ((fs fs) (xs (cdr xs)) (st st) (c c)) (if (null? fs) (settled st c) (lets ((st c (with-fact-of st c (car fs) (caar xs) (cdar xs)))) (loop (cdr fs) (cdr xs) st c)))))
										(gs (if q (map cdr (ghosts-of r)) '())) (st (if q (remember st '%back (vector c q (difference old (car gs)) (difference old (cadr gs)) (cdr (last xs #false)))) st)))
									(let loop ((ws (cdr (list-ref goals i))) (xs xs) (st st) (done '()))
										(if (null? ws) (lets ((st h (joined st c (reverse done)))) (among st c wanted (list-ref wanted i) h))
											(lets
												((st h
														(cond
															((equal? (car ws) (caar xs)) (values st (cdar xs)))
															((and q (null? (cdr ws))) (back-moved st c 'M (difference new (car gs)) (difference new (cadr gs))))
															(else (proved st c (car ws))))))
												(loop (cdr ws) (cdr xs) st (cons (cons (car ws) h) done)))))))))
					(st h (note st (list 'iand (list 'Q (all-of (back-bits p new)) (any-of wanted)) bs h))) (st h (closed st root goal (back-body p new) h)))
				(list 'theorem name 'pub (assert-text "theorem" name binders (term->text (list 'wi 'Q goal))) (cons (list ':exact '() (shared (all-lets st h))) binders))))
		(define (back-theorems F) (fold (λ (F p) (add-decls F (list (back-at p) (back-up p)))) F the-procedures))

		(define (all-blocks F decls waiting block)
			(define walked (fold (λ (ff d) (put ff (cadr d) #true)) empty decls))
			(add-decls F
				(foldr (λ (b r) (if (and (get walked (sym "yw_" (symbol->string (car b))) #false) (not (memq (car b) waiting))) (cons (block decls (car b)) r) r)) '() shape-facts)))
		(define (safe-blocks F decls waiting) (all-blocks F decls waiting safe-block))
		(define (kept-blocks F decls waiting) (all-blocks F decls waiting kept-block))
		(define (path-blocks F decls names) (add-decls F (map (λ (n) (block-theorem decls n "yc_" 'path)) (reverse names))))
))
