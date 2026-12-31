# Theorems that a block needs nothing but what `shape.scm` says of its start, and leaves the same of the next ones, from the theorems of walk-*.scm
#
#   (define F (invariant-defs F))                yv_state, and yv_at_BLOCK for each block with facts of its own, but for those with facts that have no formula yet
#   (define F (safe-blocks F DECLS WAITING))     yv_BLOCK for each block whose walk is in DECLS, but for those of WAITING, which aren't proved yet
#
# yv_BLOCK has the hypotheses of the walk on the program, the names and the parameters, then `s`, the state, `f`, the facts of the block, and `to_*`, that a state at a next
# block with what holds there is in I. The words of memory that the walk has as variables are `yw_get M ADDRESS` here
#
# Proofs are MMU that is made directly. ST is the SEEN of certificates.scm: all proofs so far by name, and what is known of terms by keys. A context is what a proof is under:
# #(ID WFF PARENT CONDITION HOST KNOWN PENDING), HOST that of facts.scm, KNOWN has (SUM CONTEXT . PROOF) for each fact there, PENDING those under a condition. Atoms are always words
# of the memory at the start, so what an end stores is known as sums of these
(define-library (backend baseline proof safe)
	(import (owl toplevel)
		(only (core form) assert-text def-text)
		(only (backend baseline proof walk) in-lines term->text)
		(only (backend baseline proof number-proofs) num number-proof)
		(backend baseline proof certificates)
		(backend baseline proof facts)
		(only (backend baseline proof shape) run-facts core-facts fixed-fields)
		(only (backend baseline proof shape-facts) shape-facts))
	(export invariant-defs safe-block safe-blocks decls-text)
	(begin
		(define str string-append)
		(define at vector-ref)
		(define (sym . parts) (string->symbol (foldr str "" parts)))
		(define dec number->string)
		(define run-names '(A In Stop Blocks Count Opens Opens_end Out End))
		(define arena-size (number-of "blc_size_arena"))
		(define most (- (expt 2 64) 1))
		(define facts-of-block (fold (λ (ff b) (put ff (car b) (cdr b))) empty shape-facts))

		# --Terms and formulas
		(define (mm0-of a) (if (eq? a 'Opens-end) 'Opens_end a))
		(define (parameter? a) (and (symbol? a) (eqv? #\X (car (string->list (symbol->string a))))))
		(define (index-of a) (string->number (list->string (cdr (string->list (symbol->string a))))))
		# the term of a sum, which may be a difference
		(define (difference term s) (lets ((n p (sides (sorted s)))) (if (equal? n '(0)) (side-term term p) (list 'yx_less (side-term term n) (side-term term p)))))
		(define op-names '((add . yw_add) (sub . yw_sub) (shl . yw_shl) (lshr . yw_lshr) (trunc . yw_trunc) (eq . yw_eq) (lt . yw_ltu)))
		(define (op-term term a)
			(define name (or (assq (car a) op-names) (error "safe: no term for " a)))
			(cons (cdr name)
				(cond
					((memq (car a) '(add sub)) (cons (num (cadr a)) (map (λ (s) (difference term s)) (cddr a))))
					((memq (car a) '(eq lt)) (cons (num 64) (map (λ (s) (difference term s)) (cddr a))))
					(else (list (num 64) (num (cadr a)) (difference term (caddr a)))))))
		# the term of an atom, where MEM is the memory and XS has the values of the parameters
		(define (atom-term mem xs)
			(define (term a)
				(cond
					((parameter? a) (list-ref xs (- (index-of a) 1)))
					((symbol? a) (mm0-of a))
					((word-atom? a) (list 'yw_get mem (side-term term (cdr a))))
					(else (op-term term a))))
			term)
		# (le S) is a formula by the sides of S
		(define (fact->wff term f)
			(define (of s) (side-term term (sorted s)))
			(define (condition s) (list 'wceq (of s) '(mz)))
			(case (car f)
				((le) (lets ((n p (sides (sorted (cadr f))))) (list 'yl_le (side-term term n) (side-term term p))))
				((op) (list 'yv_op (of (cadr f))))
				((div) (lets ((n p (sides (sorted (caddr f))))) (list 'yl_div (num (cadr f)) (side-term term n) (side-term term p))))
				((unless) (list 'wi (condition (cadr f)) (fact->wff term (caddr f))))
				((when) (list 'wi (list 'wn (condition (cadr f))) (fact->wff term (caddr f))))
				(else (error "safe: no formula for " f))))
		(define (all-of ws) (if (null? (cdr ws)) (car ws) (list 'wa (car ws) (all-of (cdr ws)))))

		# --The definitions: (NAME PARAMETERS BODY), where BODY is by the arguments
		(define (pieces mem)
			(list (list 'yv_piece mem 'A (list 'pAdd 'A (num arena-size))) (list 'yv_piece mem 'Blocks 'End) (list 'yv_piece mem 'In 'Stop)))
		(define the-fixed (sort (λ (a b) (< (car a) (car b))) (ff-fold (λ (r n v) (cons (cons n (sorted v)) r)) '() fixed-fields)))
		(define (bits-of x) (list 'yb_bits (num 64) x))
		(define plain (atom-term 'M '()))
		(define (run-wffs) (append (map bits-of run-names) (map (λ (f) (fact->wff plain f)) run-facts)))
		(define (fixed-wffs mem) (map (λ (p) (list 'wceq (list 'yw_get mem (side-term plain (list (car p) '(A . 1)))) (side-term plain (cdr p)))) the-fixed))
		(define (moving-wffs mem) (map (λ (f) (fact->wff (atom-term mem '()) f)) core-facts))
		(define state-parts
			(list
				(list 'yv_parts #true pieces) (list 'yv_run #false (λ (mem) (run-wffs))) (list 'yv_fixed #true fixed-wffs) (list 'yv_moving #true moving-wffs)))
		(define (part-term p mem) (cons (car p) (if (cadr p) (cons mem run-names) run-names)))
		(define (state-wffs mem) (map (λ (p) (part-term p mem)) state-parts))
		(define (state-term mem) (ilist 'yv_state mem run-names))
		(define (block-facts name) (get facts-of-block name '()))
		(define (def-of name with-memory? count wff) # COUNT is the number of parameters of a block
			(list 'def name 'pub (def-text name (list (append (if with-memory? '(M) '()) (append run-names (append (map (λ (i) (sym "X" (dec i))) (iota 1 1 (+ 1 count))) '(class))))) 'wff (term->text wff)) #false))
		(define (block-count name) # the largest number of a parameter in the facts
			(define (largest x) (cond ((pair? x) (max (largest (car x)) (largest (cdr x)))) ((parameter? x) (index-of x)) (else 0)))
			(largest (block-facts name)))
		(define (facts-name name) (sym "yv_at_" (symbol->string name)))
		(define (facts-term name mem xs) (ilist (facts-name name) mem (append run-names (take xs (block-count name)))))
		(define (facts-wffs name mem xs) (map (λ (f) (fact->wff (atom-term mem xs) f)) (block-facts name)))
		(define (own-parameters name) (map (λ (i) (sym "X" (dec i))) (iota 1 1 (+ 1 (block-count name)))))
		# whether F has a formula: not yet kinds of names, tables of names and what the caller of a procedure needs
		(define (supported? f)
			(define (sum-of? x) (not (any (λ (a) (memq a '(octets changes))) (atoms-of x))))
			(case (car f) ((le op) (sum-of? (cadr f))) ((div) (sum-of? (caddr f))) ((when unless) (and (sum-of? (cadr f)) (supported? (caddr f)))) (else #false)))
		(define (add-decls F ds) (put F 'decls (append (reverse ds) (get F 'decls '()))))
		(define (op-wff x ranges) # whether X is in one of these
			(define (one r) (list 'wa (list 'yl_le (num (car r)) x) (list 'yl_le x (num (cdr r)))))
			(if (null? (cdr ranges)) (one (car ranges)) (list 'or (one (car ranges)) (op-wff x (cdr ranges)))))
		(define (invariant-defs F)
			(add-decls F
				(append (cons (list 'def 'yv_op 'pub (def-text 'yv_op '((X class)) 'wff (term->text (op-wff 'X ops))) #false) (map (λ (p) (def-of (car p) (cadr p) 0 (all-of ((caddr p) 'M)))) state-parts))
					(cons (def-of 'yv_state #true 0 (all-of (state-wffs 'M)))
						(foldr
							(λ (b r)
								(let ((n (car b))) (if (or (null? (cdr b)) (not (all supported? (cdr b)))) r (cons (def-of (facts-name n) #true (block-count n) (all-of (facts-wffs n 'M (own-parameters n)))) r))))
							'() shape-facts)))))

		# --The theorems of the walks: #(NAME CLASSES SETS HYPOTHESES), a hypothesis is (NAME STATEMENT), and CLASSES are all behind Q
		(define (theorem-of text)
			(define ts (cddr (tokens (string->list text))))
			(define (names ts r) (if (equal? (car ts) "class") (values (cdr ts) (reverse r)) (names (cdr ts) (cons (string->symbol (list->string (filter (λ (c) (not (eqv? c #\:))) (string->list (car ts))))) r))))
			(define (from ts s) (if (equal? (car ts) s) (cdr ts) (from (cdr ts) s)))
			(lets
				((rest classes (names (from (from ts "wff") "(") '()))
					(atom
						(λ (s) (let ((x (string->symbol s))) (cond ((memq x classes) x) ((eq? x 'Q) 'Q) ((eq? x 'n) '(cv n)) (else (list x))))))
					(applied (λ (head args) (if (null? args) head (append head args)))))
				(let loop ((ts rest) (hs '()))
					(cond
						((null? ts) (vector (string->symbol (cadr (tokens (string->list text)))) classes '(n) (reverse hs)))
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
		(define term-parameters '(X1 X2 X3 X4 X5 X6 X7 X8 X9))
		(define term (atom-term 'M term-parameters))
		(define (S s) (side-term term s))
		(define (is-stmt t s) (lets ((n p (sides s))) (list 'yl_is t (S n) (S p))))
		(define (plus st s t) (lets ((h st (plus-proof term s t st))) (values st h)))
		(define (times st k s) (lets ((h st (times-proof term k s st))) (values st h)))
		(define (nats st . ns) (lets ((h st (nat-proof (car ns) st))) (values st h)))
		(define (number st kind . xs) (lets ((h st (number-proof kind xs st))) (values st h)))
		(define constant (λ (n) (list n)))
		# theorems of `ops` on a width
		(define (top-of width) (list (if (= width 64) 'yv_top (sym "yv_top_" (dec width))) '()))
		(define (width-zero k) (list (sym "yv_zero_" (dec k)) '()))
		(define (width-below k) (list (sym "yv_below_" (dec k)) '()))
		(define-values (le follows? wide-bits value compared bits nat ge lt equal apart area root-proof part-of-end root-memory with-le with-fact-of context-under settled) (let () # these call each other
		# the sides N and P of a sum without what is on both, by H: `yl_is T N P`
		(define (cancelled st c t n p h)
			(lets ((s (sorted (sum- p n))) (n1 p1 (sides s)))
				(if (equal? n n1) (values st s h)
					(lets ((common (sorted (sum- n n1))) (st x (plus st n1 common)) (st y (plus st p1 common))) (values st s (list 'yl_is_less (list (wff c) t (S n1) (S p1) (S common) (S n) (S p)) x y h))))))
		# `yl_le N P` under C
		(define (le st c n p)
			(define s (sorted (sum- p n)))
			(define key (list n p))
			(define old (recalled st c "le" key))
			(if old (lifted st c (car old) (list 'yl_le (S n) (S p)) (cdr old))
				(let ((fs (certificate (host c) s (own s))))
					(if (not fs) (error "safe: doesn't follow: " (list 'le s 'at (id c)))
						(lets ((h st (le-proof (wff c) term (λ (f st) (lets ((st h (given st c f))) (values h st))) fs n p st)) (st h (note st h))) (values (keep st c "le" key h) h))))))
		# what holds of the ops in S by themselves
		(define (op? a) (and (pair? a) (not (word-atom? a))))
		(define (own s) (foldr (λ (a r) (if (op? a) (append (own-facts a) r) r)) '() (atoms-of s)))
		(define (follows? c s) (and (certificate (host c) s (own s)) #true))
		# the fact S of a certificate
		(define (given st c s)
			(define k (find (λ (k) (sum=? (car k) s)) (known c)))
			(define of (find (λ (a) (and (op? a) (any (λ (f) (sum=? f s)) (own-facts a)))) (atoms-of s)))
			(cond
				(k (lets ((n p (sides (sorted s)))) (lifted st c (cadr k) (list 'yl_le (S n) (S p)) (cddr k))))
				(of (own-proof st c of s))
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
				((symbol? t) (lets ((st h (nat st c t))) (values st (list 0 (cons (cond ((eq? t 'Opens_end) 'Opens-end) (else t)) 1)) (list 'yl_is_atom (list Q t) h))))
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
								(if (not (follows? c (sum- (sum (- C 1)) s))) (op-value st c t 'trunc k (list a))
									(lets ((st b (bits st c a)) (st l (lt st c a (num C))) (st e (note st (list 'yx_trunc_none (list Q (cadr t) (caddr t) a (num C)) (width-zero k) (width-below k) (list (sym "yv_pow_" (dec k)) '()) b l))))
										(is-equal st c t a e)))))
						((yw_eq yw_ltu)
							(lets ((a (caddr t)) (b (cadddr t)) (st s _ (value st c a)) (st u _ (value st c b)))
								(if (or (pair? (cdr s)) (pair? (cdr u))) (op-value st c t (if (eq? (car t) 'yw_eq) 'eq 'lt) #false (list a b))
									(lets ((yes? (if (eq? (car t) 'yw_eq) (= (car s) (car u)) (< (car s) (car u)))) (st e (comparison st c t yes?))) (is-equal st c t (num (if yes? 1 0)) e)))))
						((yx_less) (lets ((st n _ (value st c (cadr t))) (st p _ (value st c (caddr t))) (s (sorted (sum- p n))) (st h (difference-is st c s))) (values st s h)))
						((yw_get) (if (equal? (cadr t) 'M) (word-now st c t) (word-then st c t)))
						(else (error "safe: no value for " t))))))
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
			(lets ((st s h (value st c r))) (note st (list 'yv_get_at (list (wff c) mem r (S s)) h))))
		(define (is-equal st c t u e) # the value of T by E: T = U
			(lets ((st s h (value st c u)) (n p (sides s))) (values st s (list 'yl_is_eq (list (wff c) t u (S n) (S p)) e h))))
		(define (fixed-at s) (and (= 1 (length (cdr s))) (equal? (cadr s) '(A . 1)) (assv (car s) the-fixed)))
		# a word at the start: the value of a fixed field, or an atom
		(define (word-now st c t)
			(lets ((r (caddr t)) (st s h (value st c r)) (f (fixed-at s)))
				(if f
					(lets ((st e (same-address st c 'M r)) (a (list 'yw_get 'M (S s))) (v (S (cdr f))) (root from g (root-proof st (sym "fixed " (dec (car f))))) (st g (lifted st c from (list 'wceq a v) g)) (st e (note st (list 'mEqTrd (list (wff c) t a v) e g))))
						(is-equal st c t v e))
					(lets ((st b (bits st c t))) (values st (list 0 (cons (cons 'W s) 1)) (list 'yv_is_get (list (wff c) 'M r (S s)) h b))))))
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
										(st e1 (same-address st c mem r)) (st e2 (same-address st c mem q)) (x (list 'yw_get mem (S s))) (y (list 'yw_get mem q))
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
				(if (follows? c (sum- (sum- u s) (constant k)))
					(lets ((st h (ge st c r (list 'pAdd p (num k))))) (note st (list 'yv_apart_below (list Q p (num k) r (num l)) kk ll np nr h)))
					(lets ((st h (ge st c p (list 'pAdd r (num l))))) (note st (list 'yv_apart_above (list Q p (num k) r (num l)) kk ll np nr h))))))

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
				(n (lets ((st h (number st 'bits 64 n))) (always st c (bits-of t) h)))
				((and (eq? (car t) 'yw_get) (eq? (cadr t) 'M))
					(lets ((r (caddr t)) (st a (area st c 'M r 8)) (st m (root-memory st c)) (st w (note st (list 'yz_get (list Q 'M r) m a)))) (values st (list 'yz_word_bits (list Q 'M r t) w))))
				((memq (car t) '(yw_eq yw_ltu)) (lets ((st h (op-bits st c t))) (wide-bits st c t 1 h)))
				((eq? (car t) 'yw_trunc) (lets ((st h (op-bits st c t))) (wide-bits st c t (raw-number (caddr t)) h)))
				((memq (car t) '(yw_add yw_sub yw_shl yw_lshr)) (op-bits st c t))
				(else
					(lets ((st s h (value st c t)) (n p (sides s)) (z (merged n (constant most))) (st l (le st c p z)) (st u (nats st most)) (st e (plus st n (constant most))))
						(values st (list 'yl_word_bits (list Q (num 64) t (S n) (S p) (num most) (S z)) u '(yv_width ()) '(yv_top ()) e h l))))))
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
		(define (with-condition-of st c x h)
			(define Q (wff c))
			(cond
				((eq? (car x) 'paLT)
					(lets ((a (cadr x)) (b (caddr x)) (st i j n p m r (compared st c a b)) (w (merged p m)) (x (merged w (constant 1))) (y (merged r n)) (st d (plus st p m)) (st e (plus st w (constant 1))) (st f (plus st r n))
							(st l (note st (list 'yl_of_lt (list Q a b (S n) (S p) (S m) (S r) (S w) (S x) (S y)) d e f i j h))))
						(with-le st c x y l)))
				((and (eq? (car x) 'wn) (eq? (car (cadr x)) 'paLT))
					(lets ((a (cadr (cadr x))) (b (caddr (cadr x))) (st i j n p m r (compared st c a b)) (x (merged r n)) (y (merged p m)) (st e (plus st r n)) (st f (plus st p m))
							(st l (note st (list 'yl_of_ge (list Q a b (S n) (S p) (S m) (S r) (S x) (S y)) e f i j h))))
						(with-le st c x y l)))
				((eq? (car x) 'wceq)
					(lets ((a (cadr x)) (b (caddr x)) (st i j n p m r (compared st c a b)) (x (merged r n)) (y (merged p m)) (st e (plus st r n)) (st f (plus st p m)) (l (list 'yl_le (S x) (S y))) (k (list 'yl_le (S y) (S x)))
							(st b (note st (list 'yl_of_eq (list Q a b (S n) (S p) (S m) (S r) (S x) (S y)) e f i j h))) (st c (with-le st c x y (list 'anld (list Q l k) b))) (st c (with-le st c y x (list 'anrd (list Q l k) b))) (test (comparison-in (sum- p n))))
						(if (not (and test (null? (cdr r)) (null? (cdr m)))) (values st c)
							(lets ((t (term test)) (yes? (> (car r) 0)) (st e (if yes? (other st c t '(mz)) (equal st c t '(mz))))) (with-comparison st c t yes? e)))))
				((and (eq? (car x) 'wn) (eq? (car (cadr x)) 'wceq))
					(lets ((a (cadr (cadr x))) (b (caddr (cadr x))) (st s _ (value st c a)) (st u _ (value st c b)))
						(cond
							((not (follows? c (sum- s u)))
								(if (not (follows? c (sum- u s))) (values st c)
									(lets ((st g (note st (list 'yv_not_same (list Q a b) h)))) (with-condition-of st c (list 'wn (list 'wceq b a)) g))))
							((follows? c (sum- u s)) (lets ((st e (equal st c a b)) (st g (note st (list 'yx_ne_self (list Q a b) h e)))) (with-le st c (constant 1) (constant 0) g)))
							(else
								(lets ((st na (nat st c a)) (st nb (nat st c b)) (st l (ge st c a b)) (st g (note st (list 'yv_above (list Q a b) na nb h l))) (st c (with-condition-of st c (list 'paLT b a) g)) (test (comparison-in s)))
									(if (not (and test (equal? u '(0)))) (values st c)
										(lets ((t (term test)) (st e (other st c t '(mz)))) (with-comparison st c t #true e))))))))
				(else (values st c))))
		# what is under a condition that holds now
		(define (settled st c)
			(let loop ((ps (at c 6)) (left '()) (st st) (c c))
				(define (without c left) (vector (id c) (wff c) (parent c) (at c 3) (host c) (known c) left))
				(cond
					((null? ps) (values st (without c left)))
					((memq (car (caar ps)) '(div op)) (loop (cdr ps) (cons (car ps) left) st c))
					# a comparison that is decided now
					((let ((test (comparison-in (cadr (caar ps))))) (and test (not (follows? c (sum- (the-atom test) (constant 1)))) (not (follows? c (sum* (the-atom test) -1))) (boolean? (truth c test)) test)) =>
						(λ (test) (lets ((yes? (truth c test)) (t (term test)) (st e (comparison st c t yes?)) (st c (with-condition-of st c (list 'wceq t (num (if yes? 1 0))) e))) (loop ps left st c))))
					(else (lets
						((p (car ps)) (f (car p)) (s (cadr f)) (x (cadr (cadr p))) (y (caddr (cadr p))) (a (if (eq? (car f) 'when) (cadr (cadr x)) (cadr x))) (Q (wff c)))
						(define (holds st e)
							(lets ((st h (lifted st c (caddr p) (cadr p) (cdddr p))) (st g (note st (list 'Lmpd (list Q x y) e h))) (st c (with-fact-of st c (caddr f) y g))) (loop (append left (append (cdr ps) (at c 6))) '() st (without c '()))))
						(cond
							((and (eq? (car f) 'unless) (follows? c (sum* s -1))) (lets ((st e (equal st c a '(mz)))) (holds st e)))
							((and (eq? (car f) 'when) (follows? c (sum- s (constant 1)))) (lets ((st nz (nat st c '(mz))) (st na (nat st c a)) (st l (lt st c '(mz) a)) (st e (note st (list 'yl_ne_gt (list Q a '(mz)) nz l)))) (holds st e)))
							(else (loop (cdr ps) (cons p left) st c))))))))
		# C with the fact F, whose formula is X, by H
		(define (with-fact-of st c f x h)
			(case (car f)
				((le) (lets ((st h (note st h)) (n p (sides (sorted (cadr f))))) (with-le st c n p h)))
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
		(values le follows? wide-bits value compared bits nat ge lt equal apart area root-proof part-of-end root-memory with-le with-fact-of context-under settled)))

		# --Formulas of the state and of blocks
		# the proof of each part of the conjunction X, which H proves: ST and ((PART . PROOF) ...)
		(define (conjuncts st c x h)
			(if (not (eq? (car x) 'wa)) (values st (list (cons x h)))
				(lets ((Q (wff c)) (st a (note st (list 'anld (list Q (cadr x) (caddr x)) h))) (st b (note st (list 'anrd (list Q (cadr x) (caddr x)) h))) (st as (conjuncts st c (cadr x) a)) (st bs (conjuncts st c (caddr x) b)))
					(values st (append as bs)))))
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
		# the formula X, made by fact->wff
		(define (proved st c x)
			(define Q (wff c))
			(case (car x)
				((yl_le)
					(lets ((a (cadr x)) (b (caddr x)) (st h g n p m r (compared st c a b)) (x (merged m p)) (y (merged r n)) (st e (plus st m p)) (st f (plus st r n)) (st l (le st c x y)))
						(note st (list 'yl_to_le (list Q a b (S n) (S p) (S m) (S r) (S x) (S y)) e f h g l))))
				((yl_div)
					(lets ((a (caddr x)) (b (cadddr x)) (st h g n p m r (compared st c a b)) (d (sum- r p)) (k (raw-number (cadr x)))
							(old (find (λ (o) (let ((f (car o))) (and (eq? (car f) 'div) (= (cadr f) k) (sum=? (caddr f) d)))) (at c 6))))
						(if (not old) (error "safe: no multiple: " (list k d (id c)))
							(lets ((st o (lifted st c (caddr old) (cadr old) (cdddr old)))) (note st (list 'yv_div_is (list Q (cadr x) a b (S p) (S r)) h g o))))))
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

		# the state in the memory MEM at the end C
		(define (state-proved st c mem)
			(define (part p) (part-term p mem))
			(define ps state-parts)
			(define (pieces-then st)
				(let loop ((i 0) (r '()) (st st))
					(if (= i 3) (joined st c (reverse r))
						(lets
							((p (list-ref (pieces 'M) i)) (_ from h (root-proof st (sym "piece " (dec i)))) (st h (lifted st c from p h)) (end (proof-of st '%end)) (st e (part-of-end st c 'same))
								(st g (note st (list 'yv_piece_same (list (wff c) 'M mem (get end 'windows #false) (caddr p) (cadddr p)) e h))))
							(loop (+ i 1) (cons (cons (ilist 'yv_piece mem (cddr p)) g) r) st)))))
			(define (closing st p h) (closed st c (part p) (all-of ((caddr p) mem)) h))
			(if (eq? mem 'M) (lets ((_ from h (root-proof st '%state))) (lifted st c from (state-term 'M) h))
				(lets
					((st h0 (pieces-then st)) (st h0 (closing st (car ps) h0)) (_ from h1 (root-proof st '%run)) (st h1 (lifted st c from (part (cadr ps)) h1))
						(st h2 (all-proved st c (fixed-wffs mem))) (st h2 (closing st (caddr ps) h2)) (st h3 (all-proved st c (moving-wffs mem))) (st h3 (closing st (cadddr ps) h3))
						(st h (joined st c (zip cons (state-wffs mem) (list h0 h1 h2 h3)))))
					(closed st c (state-term mem) (all-of (state-wffs mem)) h))))

		# --Blocks
		(define (list-terms x) (cond ((eq? (car x) 'sxd_from1) (list-terms (cadr x))) ((eq? (car x) 'sxd_cons) (cons (caddr (cadr x)) (list-terms (caddr x)))) (else '())))
		(define (prefix? p s) (let loop ((p (string->list p)) (s (string->list s))) (or (null? p) (and (pair? s) (eqv? (car p) (car s)) (loop (cdr p) (cdr s))))))
		(define (behind-prefix s) (string->symbol (list->string (drop (string->list (symbol->string s)) 4))))
		# what the walk calls each parameter; PARAMETERS has (NUMBER NAME WIDTH) for each
		(define (names-of parameters) (zip (λ (i x) (let ((p (assv i parameters))) (if p (cadr p) x))) (iota 1 1 10) term-parameters))
		(define (start st name parameters)
			(define root (vector 'c 'Q #false #false context '() '()))
			(lets
				((st h (opened st root (state-term 'M) (all-of (state-wffs 'M)) 's)) (st parts (conjuncts st root (all-of (state-wffs 'M)) h)))
				(define (open st i) (let ((p (list-ref state-parts i))) (lets ((st h (opened st root (part-term p 'M) (all-of ((caddr p) 'M)) (cdr (list-ref parts i)))) (st xs (whole-conjuncts st root ((caddr p) 'M) h))) (values st xs))))
				(define (with-all st c fs xs) (if (null? fs) (values st c) (lets ((st c (with-fact-of st c (car fs) (caar xs) (cdar xs)))) (with-all st c (cdr fs) (cdr xs)))))
				(lets
					((st ps (open st 0)) (st rs (open st 1)) (st fs (open st 2)) (st ms (open st 3))
						(st (fold (λ (st i) (remember st (sym "piece " (dec i)) (cons root (cdr (list-ref ps i))))) st '(0 1 2)))
						(st (fold (λ (st f) (remember st (sym "fixed " (dec (car (car f)))) (cons root (cddr f)))) st (zip cons the-fixed fs)))
						(st (fold (λ (st r) (keep st root "bits" (caddr (car r)) (cdr r))) st (take rs (length run-names))))
						(st
							(fold
								(λ (st p)
									(lets ((x (cadr p)) (w (caddr p)) (st b (note st (list 'yz_bits (list 'Q 'E (num (car p)) (num w) x) (sym "p" (dec (car p)))))) (st h (if (= w 64) (values st b) (wide-bits st root x w b))))
										(if (eq? x 'A) st (keep (keep st root "own" x b) root "bits" x h))))
								st parameters))
						(st (remember st '%memory (cons root 'm))) (st (remember st '%state (cons root 's))) (st (remember st '%run (cons root (cdr (cadr parts)))))
						(st root
							(let loop ((ps parameters) (st st) (c root)) # that a narrow one is below its top
								(if (null? ps) (values st c)
									(lets ((x (cadr (car ps))) (w (caddr (car ps))) (U (- (expt 2 w) 1)))
										(if (= w 64) (loop (cdr ps) st c)
											(lets
												((st u (nats st U)) (st h (note st (list 'yl_word_top (list 'Q (num w) x (num U)) u (top-of w) (cdr (proof-of st (key-of root "own" x)))))) (st c (with-le st c (the-atom x) (constant U) h)))
												(loop (cdr ps) st c)))))))
						(st c (with-all st root run-facts (drop rs (length run-names)))) (st c (with-all st c core-facts ms))
						(own (block-facts name))
						(st c
							(if (null? own) (values st c)
								(lets ((xs (names-of parameters)) (ws (facts-wffs name 'M xs)) (st h (opened st root (facts-term name 'M xs) (all-of ws) 'f)) (st xs (whole-conjuncts st root ws h))) (with-all st c own xs)))))
					(settled st c))))
		(define (safe-block decls name)
			(define walk (let ((n (sym "yw_" (symbol->string name)))) (theorem-of (list-ref (or (find (λ (d) (eq? (cadr d) n)) decls) (error "safe: no walk of " name)) 3))))
			(define hyps (at walk 3))
			(define (body-of x) (if (eq? (car x) 'wi) (caddr x) x))
			(define parameters (foldr (λ (h r) (let ((x (body-of (cadr h)))) (if (eq? (car x) 'yz_is) (cons (list (raw-number (caddr x)) (list-ref x 4) (raw-number (cadddr x))) r) r))) '() hyps))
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
					((ya_area) (area st c 'M (caddr u) (raw-number (cadddr u))))
					((ya_word)
						(lets ((r (caddr u)) (v (list-ref u 4)) (g (list 'yw_get 'M r)) (st a (area st c 'M r 8)) (st m (root-memory st c)) (st w (note st (list 'yz_get (list (wff c) 'M r) m a))))
							(if (equal? g v) (values st w) (lets ((st e (equal st c g v))) (note st (list 'yv_word_is (list (wff c) 'M r g v) e w))))))
					((ya_apart) (apart st c (cadr u) (raw-number (caddr u)) (cadddr u) (raw-number (list-ref u 4))))
					((paLT) (lt st c (cadr u) (caddr u)))
					((ya_off)
						(lets ((a (list-ref u 1)) (b (list-ref u 2)) (l (list-ref u 3)) (k (list-ref u 4)) (st h (ge st c a (list 'pAdd b l))) (st g (ge st c (list 'pAdd b k) a)) (st na (nat st c a)) (st nb (nat st c b)) (st nl (nats st (raw-number l))) (st nk (nats st (raw-number k))))
							(note st (list 'yv_off (list (wff c) a b l k) na nb nl nk h g))))
					(else (error "safe: no proof for the hypothesis " x))))
			# an end: its proof, and the hypothesis on the next block
			(define (ended st root h lhs x)
				(define change? (and (pair? lhs) (pair? (caddr lhs)) (eq? (car (caddr lhs)) 'wa) (equal? (cadr (caddr lhs)) '(yi_memory (cv n)))))
				(define target (behind-prefix (car (cadr (cadr x)))))
				(define mem (if change? '(cv n) 'M))
				(define args (map (λ (t) (car (unnamed t))) (list-terms (cadr (caddr (cadr x))))))
				(lets
					((st c (context-of st root lhs))
						(st
							(if (not change?) st
								(lets ((st h (note st (list 'anr (list (cadr lhs) (caddr lhs))))) (st xs (conjuncts st c (caddr lhs) h)))
									(define (of k) (find (λ (x) (eq? (car (car x)) k)) xs))
									(remember st '%end
										(list->ff (list (cons 'context c) (cons 'memory (of 'yi_memory)) (cons 'same (of 'ya_same_but)) (cons 'windows (cadddr (car (of 'ya_same_but)))) (cons 'words (filter (λ (x) (eq? (car (car x)) 'ya_word)) xs))))))))
						(st m (if change? (part-of-end st c 'memory) (root-memory st c))) (st s (state-proved st c mem)) (own? (pair? (block-facts target)))
						(st f (if own? (lets ((ws (facts-wffs target mem args)) (st h (all-proved st c ws))) (closed st c (facts-term target mem args) (all-of ws) h)) (values st #false)))
						(st q (if (eq? (id c) (id root)) (note st '(Lid (Q))) (lets ((st i (note st '(Lid (Q))))) (lifted st c root 'Q i))))
						(parts (ilist (cons 'Q q) (cons (list 'yi_memory mem) m) (cons (state-term mem) s) (if own? (list (cons (facts-term target mem args) f)) '())))
						(st all (joined st c parts)) (goal (car (unnamed x))) (st g (note st (list 'Lsyl (list (wff c) (all-of (map car parts)) goal) (car h) all))) (st g (named st c x g)))
					(values st g (list (car h) (term->text (list 'wi (all-of (map car parts)) goal))))))
			(lets ((st root (start start-proofs name parameters)))
				(let loop ((hs hyps) (st st) (proofs '()) (mine '()))
					(if (null? hs)
						(lets
							((classes (at walk 1)) (own (filter (λ (x) (not (assq x vars))) classes)) (more (filter (λ (x) (not (memq x own))) run-names))
								(goal (λ (x) (list 'wi 'Q (list 'yi_body 'P 'L 'I 'F 'E x 'M 'H)))) (theorem (sym "yv_" (symbol->string name)))
								(proof (append (list (at walk 0) (cons 'Q (append (map (λ (x) (let ((v (assq x vars))) (if v (cdr v) x))) classes) '(n)))) (reverse proofs)))
								(facts (if (null? (block-facts name)) '() (list (list 'f (term->text (list 'wi 'Q (facts-term name 'M (names-of parameters))))))))
								(before (filter (λ (h) (not (prefix? "to_" (symbol->string (car h))))) mine)) (tos (filter (λ (h) (prefix? "to_" (symbol->string (car h)))) mine))
								(binders (append (list '(Q wff) (append own (append more '(class))) '(bound n set)) (append (reverse before) (append (cons (list 's (term->text (list 'wi 'Q (state-term 'M)))) facts) (reverse tos))))))
							(list 'theorem theorem 'pub (assert-text "theorem" theorem binders (term->text (goal (list (sym "blb_" (symbol->string name)))))) (cons (list ':exact '() (all-lets st proof)) binders)))
						(lets ((h (car hs)) (k (symbol->string (car h))) (x (replaced (cadr h) vars)) (same (λ () (loop (cdr hs) st (cons (car h) proofs) (cons (list (car h) (term->text (cadr h))) mine)))))
							(cond
								((or (has? '("has" "links" "e" "m") k) (eq? 'yz_is (car (body-of (cadr h))))) (same))
								((prefix? "to_" k) (lets ((st g t (ended st root h (cadr x) (caddr x)))) (loop (cdr hs) st (cons g proofs) (cons t mine))))
								(else (lets ((st c (context-of st root (cadr x))) (st g (needed st c (caddr x))) (st g (named st c (caddr x) g))) (loop (cdr hs) st (cons g proofs) mine)))))))))
		(define (safe-blocks F decls waiting)
			(define walked (fold (λ (ff d) (put ff (cadr d) #true)) empty decls))
			(add-decls F
				(foldr (λ (b r) (if (and (get walked (sym "yw_" (symbol->string (car b))) #false) (not (memq (car b) waiting))) (cons (safe-block decls (car b)) r) r)) '() shape-facts)))
		# the text of the declarations of F as an .mm0
		(define (decls-text F imports comment)
			(foldr str ""
				(append (map (λ (i) (str "import \"" i "\";\n")) imports)
					(cons (str "\n--| " comment "\n") (foldr (λ (d r) (if (memq (car d) '(def theorem)) (ilist (if (eq? (car d) 'theorem) (in-lines (list-ref d 3)) (list-ref d 3)) "\n" r) r)) '() (reverse (get F 'decls '())))))))
))
