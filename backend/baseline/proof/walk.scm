# Theorems of what a block of the compiler does, made from its entry in `compiler-blocks`
#
#   (define F (walks F PREFIX '((THEOREM BLOCK (VARIABLE . AREA) ... (VARIABLE BASE OFFSET) ...) ...)))
#   (define mm0 (walks-text F '(IMPORT ...) '((COMMENT THEOREM ...) ...)))
#
# gives F a public theorem for each BLOCK, and the text of the unit's .mm0. A (VARIABLE . AREA) says of 1 parameter how its value is called, and how many octets are its
# area: a number, the name of one of `compiler-numbers` or #false if nothing is known. A (VARIABLE BASE OFFSET) names the word of 8 octets of M that is OFFSET, a number or the
# name of a field, behind another VARIABLE. The variables are none of Q P L I F E M H n. The theorem says for a program with `blb_has`: under what `Q` says of the names E, the
# memory M, these areas and words, `Q → yi_body P L I F E blb_BLOCK M H`, with these hypotheses, each under the conditions of its path:
#   r* an area that isn't known          o* 2 windows of different areas are apart          b* the sum of an address and a constant has no carry
#   links                                L has a word for each block, if the block takes the address of one
#   to_BLOCK*, to_exit*                  the state at an end is in I or in F, for each memory `n` with the words of the path which is as M elsewhere
# The unit has to import `lists` and `code`. It gets theorems PREFIX_* on the numbers that occur
#
# A walk goes twice over a block. The 1st one collects the accesses, as the hypotheses on areas are to say all that a part without a branch needs. A state is an ff: what
# is known are facts `Q → STATEMENT`, which are made valid for a later point, i.e. more conditions, names or stores, only when they are used there
(define-library (backend baseline proof walk)
	(import (owl toplevel)
		(core file)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt)
		(only (model yair raw area) pow2-num)
		(only (backend baseline proof number-proofs) num number-proof number-fact?)
		(only (backend baseline proof terms) mm0-name types-text body-text labels)
		(only (backend baseline proof code) compiler-numbers compiler-blocks))
	(export walks walks-text)
	(begin
		(define str string-append)
		(define (sym . parts) (string->symbol (foldr str "" parts)))
		(define dec number->string)
		(define at vector-ref)

		# --Terms
		# the number that T is, or less than 0
		(define (term-number t)
			(define (name-number s) (if (eqv? (car s) #\u) (or (string->number (list->string (cdr s)) 16) -1) -1))
			(case (car t)
				((mz) 0)
				((Tb0) (let ((n (term-number (cadr t)))) (if (< n 0) n (* 2 n))))
				((Tb1) (let ((n (term-number (cadr t)))) (if (< n 0) n (+ 1 (* 2 n)))))
				(else (if (null? (cdr t)) (name-number (string->list (symbol->string (car t)))) -1))))
		# the term of a text of terms.scm, where a constant has no parentheses
		(define (text->term s)
			(define (word cs w) (if (memv (car cs) '(#\space #\))) (values cs (string->symbol (list->string (reverse w)))) (word (cdr cs) (cons (car cs) w))))
			(define (term cs)
				(if (eqv? (car cs) #\()
					(lets ((cs head (word (cdr cs) '())))
						(let loop ((cs cs) (r (list head)))
							(cond
								((eqv? (car cs) #\)) (values (cdr cs) (reverse r)))
								((eqv? (car cs) #\space) (loop (cdr cs) r))
								(else (lets ((cs t (term cs))) (loop cs (cons t r)))))))
					(lets ((cs w (word cs '()))) (values cs (list w)))))
			(lets ((_ t (term (append (string->list s) '(#\space))))) t))
		(define infix '((wi " → " 1) (wa " ∧ " 2) (wceq " = " 4) (wcel " ∈ " 4)))
		(define (term->text t)
			# the strings of T in front of R, where only what binds more than LEVEL needs no parentheses
			(define (text t level r)
				(define (closed l f) (if (< level l) (f r) (cons "(" (f (cons ")" r)))))
				(cond
					((symbol? t) (cons (symbol->string t) r))
					((null? (cdr t)) (cons (symbol->string (car t)) r))
					((eq? (car t) 'cv) (cons (symbol->string (cadr t)) r))
					((eq? (car t) 'wn) (closed 3 (λ (r) (cons "¬ " (text (cadr t) 3 r)))))
					((assq (car t) infix) =>
						(λ (i) (closed (caddr i) (λ (r) (text (cadr t) (caddr i) (cons (cadr i) (text (caddr t) (if (eq? (car t) 'wi) 0 (caddr i)) r)))))))
					(else (closed 5 (λ (r) (cons (symbol->string (car t)) (foldr (λ (a r) (cons " " (text a 5 r))) r (cdr t))))))))
			(list->string (foldr (λ (s r) (append (string->list s) r)) '() (text t 0 '()))))
		(define (all-of ts) (if (null? (cdr ts)) (car ts) (list 'wa (car ts) (all-of (cdr ts)))))

		# --Proofs: a symbol, #(app THEOREM TERMS PROOFS), #(conv STATEMENT CONVERSION PROOF) or #(num KIND ARGUMENTS), a fact of number-proofs.scm or else a theorem of
		# the unit
		(define (app name terms . proofs) (vector 'app name terms proofs))
		(define (nums kind . xs) (vector 'num kind xs))
		(define (num-name prefix p)
			# of a block its name says it all
			(define xs (if (number? (car (at p 2))) (at p 2) (list (car (at p 2)))))
			(sym prefix "_" (symbol->string (at p 1)) (foldr (λ (x r) (str "_" (if (number? x) (dec x 16) x) r)) "" xs)))
		(define (num-theorem kind xs)
			(define a (car xs))
			(define b (if (null? (cdr xs)) #false (cadr xs)))
			(define (n x) (term->text (list 'x (num x))))
			(define (t x) (let ((s (n x))) (list->string (drop (string->list s) 2))))
			(define (nat x) (bkM-nat x))
			(case kind
				((block) (values (str "is_set bln_" a) `(ax_mp ,(nat b) yn_number)))
				((body) (values (str "is_set blb_" a) 'ym_pair_set))
				((target) (values (str "is_set (pr " b " blb_" a ")") 'ym_pair_set))
				((types) (values (str "is_set " b)
						(let ((conses (foldr (λ (_ r) `(yz_set_cons ym_pair_set ,r)) `(ax_mp pZeroNat yn_number) (caddr xs)))) (if (null? (caddr xs)) conses `(yz_set_from1 ,conses)))))
				((pow) (values (str "pow2 " (t a) " = " (t (expt 2 a))) (pow2-num a)))
				((top) (values (str "pow2 " (t a) " = ms " (t (- (expt 2 a) 1))) `(Teqtr ,(pow2-num a) (Teqcom ,(bkM-suc (- (expt 2 a) 1))))))
				((some) (values (str "paLT mz (pow2 " (t a) ")") `(mpbir (ordLtCongR ,(pow2-num a)) ,(bkM-lt 0 (expt 2 a)))))
				((bits) (values (str "yb_bits " (t a) " " (t b))
						`(iani (iani (iani ,(nat a) ,(bkM-lt 0 a)) (mt (ax_mp ,(bkM-lt a 64) (ax_mp ,(nat a) ordTrans)) (ordIrrefl ,(nat a))))
							(iani ,(nat b) (mpbir (ordLtCongR ,(pow2-num a)) ,(bkM-lt b (expt 2 a)))))))
				(else (error "walk: no theorem on numbers " kind))))
		# the MMU of P, and USED with the numbers in it: #(NAMES THEOREMS SEEN), an ff of names, the list of the theorems that are needed, and SEEN of number-proofs.scm
		(define (resolved prefix p used)
			(cond
				((symbol? p) (values p used))
				((and (eq? (at p 0) 'num) (number-fact? (at p 1) (at p 2)))
					(lets ((name seen (number-proof (at p 1) (at p 2) (at used 2)))) (values name (vector (at used 0) (at used 1) seen))))
				((eq? (at p 0) 'num)
					(let ((name (num-name prefix p)))
						(values (list name '()) (if (get (at used 0) name #false) used (vector (put (at used 0) name #true) (cons p (at used 1)) (at used 2))))))
				((eq? (at p 0) 'conv) (lets ((q used (resolved prefix (at p 3) used))) (values (list ':conv (at p 1) (at p 2) q) used)))
				(else
					(let loop ((ps (at p 3)) (r '()) (used used))
						(if (null? ps) (values (ilist (at p 1) (at p 2) (reverse r)) used)
							(lets ((q used (resolved prefix (car ps) used))) (loop (cdr ps) (cons q r) used)))))))

		# --States. What both arms of a branch add to
		(define shared '(lets count hyps accesses pairs))
		(define (go-on from to) (fold (λ (st k) (if (get from k #false) (put st k (get from k #false)) st)) to shared))
		(define (Q st) (get st 'Q #false))
		(define (G st) (get st 'G #false))
		(define (M st) (get st 'M #false))
		(define (scan? st) (not (get st 'plan #false)))
		(define (put-in st table k v) (put st table (put (get st table empty) k v)))
		(define (get-in st table k) (get (get st table empty) k #false))
		(define (push st k v) (put st k (cons v (get st k '()))))
		# a name for the proof P
		(define (let! st p)
			(if (symbol? p) (values st p)
				(lets ((n (get st 'count 0)) (h (sym "l" (dec n)))) (values (push (put st 'count (+ n 1)) 'lets (cons h p)) h))))
		# facts: KEY has #(DEPTH STATEMENT PROOF), where DEPTH is how many conditions there were
		(define (key id kind) (sym (symbol->string id) kind))
		(define (know st k stmt p) (lets ((st h (let! st p))) (put-in st 'facts k (vector (length (get st 'path '())) stmt h))))
		(define (statement st k) (at (get-in st 'facts k) 1))
		(define (fact st k)
			(lets ((f (or (get-in st 'facts k) (error "walk: no fact " k))) (depth (length (get st 'path '()))) (stmt (at f 1)))
				(if (= (at f 0) depth) (values st (at f 2))
					(let loop ((d (at f 0)) (p (at f 2)))
						(if (= d depth) (let ((st (know st k stmt p))) (values st (at (get-in st 'facts k) 2)))
							(let ((c (get-in st 'conditions (+ d 1)))) (loop (+ d 1) (app 'yz_lift (list (car c) (cdr c) stmt) p))))))))
		(define (always st stmt p) (app 'yz_always (list (Q st) stmt) p))

		# the largest N where the 2^N ones from I on are a group, i.e. I is a multiple of it, and are before NOW
		(define (largest-group i now)
			(let loop ((n 0)) (let ((next (expt 2 (+ n 1)))) (if (and (= 0 (remainder i next)) (<= (+ i next) now)) (loop (+ n 1)) n))))

		# --Hypotheses. The offsets of the arena get their names there
		(define arena-fields
			(let loop ((ns (cdr (member '("blc_size_arena" . 234752) compiler-numbers))) (r empty))
				(if (or (null? ns) (equal? (take (string->list (caar ns)) 4) (string->list "blc_"))) r (loop (cdr ns) (put r (cdar ns) (list (string->symbol (mm0-name (caar ns)))))))))
		# (T . the conversion from T with these names to T)
		(define (with-names st t)
			(define arena (get st 'arena #false))
			(let loop ((t t))
				(cond
					((symbol? t) (cons t t))
					((and (eq? (car t) 'pAdd) (equal? (cadr t) arena) (get arena-fields (term-number (caddr t)) #false)) =>
						(λ (f) (cons (list 'pAdd arena f) (list 'pAdd arena (list ':sym (list ':unfold (car f) '() '() (caddr t)))))))
					(else (let ((xs (map loop (cdr t)))) (cons (cons (car t) (map car xs)) (cons (car t) (map cdr xs))))))))
		(define (hyp st name stmt)
			(lets ((full (list 'wi (Q st) stmt)) (named (with-names st full)) (h (sym name (dec (+ 1 (length (get st 'hyps '())))))))
				(let! (push st 'hyps (list h (term->text (car named)))) (if (equal? (car named) full) h (vector 'conv full (cdr named) h)))))

		# --Values: #(const N TERM), #(plus ATOM N TERM) or #(bool OP W R S TERM), the comparison of the values R and S
		# An atom is #(ID TERM ROOT L U): it is from L to U behind the atom ROOT, or its own root if that is #false. The facts of ID: `n` it is a word, `r` its range,
		# `o` its distance from the root, `A` its area at first, `a` its area now
		(define (const n) (vector 'const n (num n)))
		(define (plus-term t n) (if (= n 0) t (list 'pAdd t (num n))))
		(define (plus a n) (vector 'plus a n (plus-term (at a 1) n)))
		(define (value-term v) (at v (- (vector-length v) 1)))
		(define (kind? v k) (eq? (at v 0) k))
		(define (atom-id x) (if (symbol? x) x (sym "a" (dec x))))
		(define (root a) (or (at a 2) a))
		# the atom X, a word T of W bits by P
		(define (new-atom st x t w p r L U)
			(lets ((id (atom-id x)) (a (vector id t r L U)))
				(values (know (put-in st 'widths id w) (key id "n") (list 'yb_bits (num w) t) p) a)))
		(define (atom-nat st a)
			(lets ((st b (fact st (key (at a 0) "n")))) (values st (app 'yz_nat (list (Q st) (num (get-in st 'widths (at a 0))) (at a 1)) b))))
		# (L . U) if the atom is known to be from L to U. A sum that isn't an atom yet has no width
		(define (atom-bounds st a)
			(or (get-in st 'ranges (at a 0)) (let ((w (get-in st 'widths (at a 0)))) (and w (< w 64) (cons 0 (- (expt 2 w) 1))))))
		(define (know-range st a L U p) (know (put-in st 'ranges (at a 0) (cons L U)) (key (at a 0) "r") (list 'ya_range (at a 1) (num L) (num U)) p))
		(define (atom-range st a)
			(define b (get-in st 'ranges (at a 0)))
			(if b (lets ((st p (fact st (key (at a 0) "r")))) (values st (car b) (cdr b) p))
				(lets ((w (get-in st 'widths (at a 0))) (U (- (expt 2 w) 1)) (st n (fact st (key (at a 0) "n")))
						(st (know-range st a 0 U (app 'ya_range_bits (list (Q st) (num w) (at a 1) (num U)) (nums 'nat U) (nums 'top w) n)))
						(st p (fact st (key (at a 0) "r"))))
					(values st 0 U p))))
		(define (range-const st n) (app 'ya_range_num (list (Q st) (num n)) (nums 'nat n)))
		(define (value-bounds st v)
			(cond
				((kind? v 'const) (cons (at v 1) (at v 1)))
				((kind? v 'plus) (let ((b (atom-bounds st (at v 1)))) (and b (cons (+ (car b) (at v 2)) (+ (cdr b) (at v 2))))))
				(else #false)))
		(define (range-sum st s t p L U q A B) (app 'ya_range_add (list (Q st) s t (num L) (num U) (num A) (num B) (num (+ L A)) (num (+ U B))) (nums 'add L A) (nums 'add U B) p q))
		(define (value-range st v)
			(if (kind? v 'const) (values st (at v 1) (at v 1) (range-const st (at v 1)))
				(lets ((n (at v 2)) (a (at v 1)) (st L U p (atom-range st a)))
					(if (= n 0) (values st L U p) (values st (+ L n) (+ U n) (range-sum st (at a 1) (num n) p L U (range-const st n) n n))))))
		# how far V is behind its atom or, if FAR, behind the root of this: st PROOF L U
		(define (off st v far)
			(lets
				((a (at v 1)) (n (at v 2)) (r (and far (at a 2))) (base (at (or r a) 1)) (L (if r (at a 3) 0)) (U (if r (at a 4) 0))
					(k (sym (symbol->string (at a 0)) "+" (dec n 16) (if r "far" ""))))
				(if (get-in st 'facts k) (lets ((st p (fact st k))) (values st p (+ L n) (+ U n)))
					(lets
						((st p (if r (fact st (key (at a 0) "o")) (lets ((st p (atom-nat st a))) (values st (app 'ya_off_here (list (Q st) base) p)))))
							(p (if (= n 0) p
									(app 'ya_off_add (list (Q st) (at a 1) base (num n) (num L) (num U) (num n) (num n) (num (+ L n)) (num (+ U n)))
										(nums 'add L n) (nums 'add U n) p (range-const st n))))
							(st (know st k (list 'ya_off (value-term v) base (num (+ L n)) (num (+ U n))) p))
							(st p (fact st k)))
						(values st p (+ L n) (+ U n))))))
		# the distance of T from BASE, from L to U by P, as one from BASE + LO
		(define (off-from st t base L U p lo)
			(if (= lo 0) p
				(app 'ya_off_base (list (Q st) t base (num lo) (num L) (num U) (num (- L lo)) (num (- U lo))) (nums 'nat3 lo (- L lo) (- U lo)) (nums 'add lo (- L lo)) (nums 'add lo (- U lo)) p)))

		# --Areas
		(define (extent st a) (or (get-in st 'extents (at a 0)) 0))
		(define (most st id here?)
			(fold (λ (m x) (if (and (eq? (cadr x) id) (or (not here?) (equal? (car x) (get st 'path '())))) (max m (caddr x)) m)) 0 (or (get st 'plan #false) '())))
		(define (know-area st a size p)
			(lets ((id (at a 0)) (stmt (λ (m) (list 'ya_area m (at a 1) (num size)))) (st (know (put-in st 'extents id size) (key id "A") (stmt 'M) p)) (st p (fact st (key id "A"))))
				(know (put-in st 'area-at id 0) (key id "a") (stmt 'M) p)))
		# the area of the root A has SIZE octets
		(define (need-area st a size)
			(lets ((st (if (scan? st) (push st 'accesses (list (get st 'path '()) (at a 0) size)) st)))
				(if (<= size (extent st a)) st
					(lets ((size (if (scan? st) size (max size (most st (at a 0) #true)))) (st h (hyp st "r" (list 'ya_area 'M (at a 1) (num size))))) (know-area st a size h)))))
		# the store I: #(MEMORY ADDRESS TERM WORD), with the facts sIr and sIw
		(define (store-at st i) (get-in st 'stores i))
		(define (store-args st i) (let ((s (store-at st i))) (list (at s 0) (at s 2) (at s 3))))
		(define (store-facts st i) (lets ((s (str "s" (dec i))) (st r (fact st (sym s "r"))) (st w (fact st (sym s "w")))) (values st r w)))
		(define (area-now st a)
			(lets ((id (at a 0)) (k (key id "a")) (now (get st 'stored 0)))
				(let loop ((st st) (i (get-in st 'area-at id)))
					(if (= i now) (fact st k)
						(lets ((st p (fact st k)) (st r w (store-facts st i)) (size (num (extent st a)))
								(m (if (= (+ i 1) now) (M st) (at (store-at st (+ i 1)) 0))))
							(loop (know (put-in st 'area-at id (+ i 1)) k (list 'ya_area m (at a 1) size)
									(app 'yz_put_area (cons (Q st) (append (store-args st i) (list (at a 1) size))) r w p)) (+ i 1)))))))
		# the area of the 8 octets at V, now or in M
		(define (area-of st v now?)
			(lets ((a (root (at v 1))) (st h (if now? (area-now st a) (fact st (key (at a 0) "A")))) (st p L U (off st v #true)) (size (extent st a)))
				(let! st
					(app 'ya_area_in (list (Q st) (if now? (M st) 'M) (at a 1) (num size) (value-term v) (num L) (num U) (num 8) (num (+ U 8)))
						(nums 'nat 8) (nums 'add U 8) (nums 'ge size (+ U 8)) h p))))
		(define (checked-address v) (if (kind? v 'plus) v (error "walk: no address " (value-term v))))
		(define (need-access st v) (lets ((a (at (checked-address v) 1)) (U (if (at a 2) (at a 4) 0))) (need-area st (root a) (+ U (at v 2) 8))))
		# `yb_bits u40` of V, whose sum has no carry: by its range, by its area or by a hypothesis if its area is accessed somewhere. Else #false: the sum isn't known
		(define (value-bits st v)
			(lets ((a (at v 1)) (b (value-bounds st v)) (r (root a)) (u (+ (at v 2) (if (at a 2) (at a 4) 0))))
				(define (by-area st)
					(lets ((st h (fact st (key (at r 0) "A"))) (st p L U (off st v #true)))
						(values st (app 'ya_area_address (list (Q st) 'M (at r 1) (num (extent st r)) (value-term v) (num L) (num U)) (nums 'ge (extent st r) U) h p))))
				(cond
					((and b (< (cdr b) (expt 2 64)))
						(lets ((st L U p (value-range st v))) (values st (app 'ya_range_word (list (Q st) (num 64) (value-term v) (num L) (num U)) (nums 'bits 64 U) p))))
					((<= u (extent st r)) (by-area st))
					((scan? st) (values st 'scanned))
					((<= u (most st (at r 0) #true)) (by-area (need-area st r u)))
					((<= u (most st (at r 0) #false)) (hyp st "b" (list 'yb_bits (num 64) (value-term v))))
					(else (values st #false)))))

		# --Windows that are apart
		# the hull of those of the windows WS, each (LO . HI), that W is among, where less than 64 octets are between them
		(define (hull ws w)
			(let ((h (fold (λ (h x) (if (and (< (car x) (+ (cdr h) 64)) (< (car h) (+ (cdr x) 64))) (cons (min (car h) (car x)) (max (cdr h) (cdr x))) h)) w ws)))
				(if (equal? h w) w (hull ws h))))
		(define (inside? w h) (and (<= (car h) (car w)) (<= (cdr w) (cdr h))))
		# the I octets at R, which is from A to B behind the atom X, and the J octets at S, from C to D behind Y, are apart by a hypothesis
		(define (by-hypothesis st x R I A B p y S J C D q)
			(lets ((i (at x 0)) (j (at y 0)) (v (cons A (+ B I))) (w (cons C (+ D J))) (path (get st 'path '())))
				(define (use st o)
					(lets ((st h (fact st (caddr o))) (V (car o)) (W (cadr o)) (K (- (cdr V) (car V))) (L (- (cdr W) (car W))) (B1 (- B (car V))) (D1 (- D (car W))))
						(values st
							(app 'ya_apart_in
								(list (Q st) (plus-term (at x 1) (car V)) (num K) (plus-term (at y 1) (car W)) (num L) R (num I) S (num J)
									(num (- A (car V))) (num B1) (num (- C (car W))) (num D1) (num (+ B1 I)) (num (+ D1 J)))
								(nums 'nat2 I J) (nums 'add B1 I) (nums 'add D1 J) (nums 'ge K (+ B1 I)) (nums 'ge L (+ D1 J)) h
								(off-from st R (at x 1) A B p (car V)) (off-from st S (at y 1) C D q (car W))))))
				(define (known o) (and (eq? (cadddr o) i) (eq? (list-ref o 4) j) (inside? v (car o)) (inside? w (cadr o))))
				(define old (find known (get st 'apart '())))
				(if old (use st old)
					(lets
						((st (if (scan? st) (push st 'pairs (list path i j v w)) st))
							(mine (filter (λ (x) (and (equal? (car x) path) (eq? (cadr x) i) (eq? (caddr x) j))) (or (get st 'plan-pairs #false) '())))
							(V (hull (map (λ (x) (list-ref x 3)) mine) v)) (W (hull (map (λ (x) (list-ref x 4)) mine) w))
							(stmt (list 'ya_apart (plus-term (at x 1) (car V)) (num (- (cdr V) (car V))) (plus-term (at y 1) (car W)) (num (- (cdr W) (car W)))))
							(st h (hyp st "o" stmt)) (k (key h "f")) (o (list V W k i j)))
						(use (push (know st k stmt h) 'apart o) o)))))
		# the K octets at S, which stores changed, and the 8 octets at V are apart. It is #false if they aren't, and if that needs a hypothesis and not ASK?
		(define (apart st s K v ask?)
			(lets
				((a (at s 1)) (b (at v 1)) (same (eq? (at a 0) (at b 0))) (far (not same)) (st p A B (off st s far)) (st q C D (off st v far))
					(x (if far (root a) a)) (y (if far (root b) b)) (R (value-term s)) (S (value-term v)))
				(define (below R K A B p S L C D q)
					(app 'ya_apart_off (list (Q st) R (num K) S (num L) (at x 1) (num A) (num B) (num C) (num D) (num (+ B K))) (nums 'nat2 K L) (nums 'add B K) (nums 'ge C (+ B K)) p q))
				(cond
					((and (eq? (at x 0) (at y 0)) (<= (+ B K) C)) (values st (below R K A B p S 8 C D q)))
					((and (eq? (at x 0) (at y 0)) (<= (+ D 8) A)) (values st (app 'ya_apart_swap (list (Q st) S (num 8) R (num K)) (below S 8 C D q R K A B p))))
					((or same (not ask?)) (values st #false))
					((eq? (at x 0) (at y 0)) (lets ((st p A B (off st s #false)) (st q C D (off st v #false))) (by-hypothesis st a R K A B p b S 8 C D q)))
					(else (by-hypothesis st x R K A B p y S 8 C D q)))))

		# --Groups of stores: the 2^K ones from A on, where A is a multiple of 2^K, change a few windows. So a word is carried over N stores in about log N steps
		# A window is #(ATOM LOW SIZE DENSE?), where DENSE? is whether no 64 octets of it are without a store
		(define (memory-at st i) (if (= i (get st 'stored 0)) (M st) (at (store-at st i) 0)))
		(define (window v) (list 'ym_window (plus-term (at (at v 0) 1) (at v 1)) (num (at v 2))))
		(define (union-of ws) (foldr (λ (w r) (list 'union_class (window w) r)) '(empty_class) ws))
		(define (hulls ws)
			(define (id w) (at (at w 0) 0))
			(define (joined a b)
				(lets ((lo (min (at a 1) (at b 1))) (ea (+ (at a 1) (at a 2))) (eb (+ (at b 1) (at b 2))))
					(vector (at a 0) lo (- (max ea eb) lo) (and (at a 3) (at b 3) (< (at a 1) (+ eb 64)) (< (at b 1) (+ ea 64))))))
			(foldr (λ (w r) (let ((same (find (λ (x) (eq? (id x) (id w))) r))) (if same (map (λ (x) (if (eq? x same) (joined w x) x)) r) (cons w r)))) '() ws))
		# WS is part of the hulls US
		(define (into st ws us)
			(define U (union-of us))
			(define (place st w)
				(let loop ((us us))
					(lets ((u (car us)) (rest (union-of (cdr us))))
						(if (eq? (at (at u 0) 0) (at (at w 0) 0))
							(lets ((a (at u 0)) (n (at w 1)) (m (at u 1)) (d (- n m)) (R (plus-term (at a 1) n)) (st o _l _u (off st (plus a n) #false)))
								(values st
									(app 'yz_into_here (list (Q st) (plus-term (at a 1) m) (num (at u 2)) R (num (at w 2)) (num d) (num d) (num (+ d (at w 2))) rest)
										(nums 'nat2 (at u 2) (at w 2)) (nums 'add d (at w 2)) (nums 'ge (at u 2) (+ d (at w 2))) (off-from st R (at a 1) n n o m))))
							(lets ((st p (loop (cdr us)))) (values st (app 'yz_into_next (list (Q st) (window w) (window u) rest) p)))))))
			(let loop ((st st) (ws ws))
				(if (null? ws) (values st (app 'yz_into_none (list (Q st) U)))
					(lets ((st p (place st (car ws))) (st q (loop st (cdr ws)))) (values st (app 'yz_into_and (list (Q st) (window (car ws)) (union-of (cdr ws)) U) p q))))))
		# the windows of the group K from A on: st WINDOWS PROOF
		(define (group st a k)
			(define name (sym "g" (dec a) "_" (dec k)))
			(define half (expt 2 (- k 1)))
			(define (done st ws p) (lets ((st (know (put-in st 'groups name ws) name (list 'ya_same_but (memory-at st a) (memory-at st (+ a (expt 2 k))) (union-of ws)) p)) (st p (fact st name))) (values st ws p)))
			(cond
				((get-in st 'groups name) => (λ (ws) (lets ((st p (fact st name))) (values st ws p))))
				((= k 0)
					(lets ((st r w (store-facts st a)) (s (store-at st a)) (m (at s 0)) (v (at s 1)))
						(done st (list (vector (at v 1) (at v 2) 8 #true)) (app 'yz_put_same (list (Q st) m m '(empty_class) (at s 2) (at s 3)) r w (app 'ya_same_here (list (Q st) m))))))
				(else
					(lets ((st ws p (group st a (- k 1))) (st vs q (group st (+ a half) (- k 1))) (us (hulls (append ws vs))) (st i (into st ws us)) (st j (into st vs us)))
						(done st us (app 'yz_same_into (list (Q st) (memory-at st a) (memory-at st (+ a half)) (memory-at st (+ a half half)) (union-of ws) (union-of vs) (union-of us)) p q i j))))))
		# the 8 octets at V are apart from each of the windows WS: `ya_out`, or #false
		(define (outside st ws v ask?)
			(define (hopeless? w)
				(let ((a (at w 0)) (b (at v 1)))
					(cond
						((eq? (at a 0) (at b 0)) (and (< (at w 1) (+ (at v 2) 8)) (< (at v 2) (+ (at w 1) (at w 2)))))
						((eq? (at (root a) 0) (at (root b) 0)) #false)
						(else (not (or ask? (at w 3)))))))
			(cond
				((any hopeless? ws) (values st #false))
				((null? ws) (values st (app 'ya_out_none (list (Q st) (value-term v) (num 8)))))
				(else
				(lets ((w (car ws)) (s (plus (at w 0) (at w 1))) (st p (apart st s (at w 2) v (or ask? (at w 3)))))
					(if (not p) (values st #false)
						(lets ((st q (outside st (cdr ws) v ask?)))
							(values st (and q (app 'ya_out_and (list (Q st) (union-of (cdr ws)) (value-term v) (num 8) (value-term s) (num (at w 2))) p q)))))))))

		# --Names
		(define (name-key x) (sym "x" (dec x)))
		(define (width st x) (at (get-in st 'names x) 1))
		(define (value st x) (at (get-in st 'names x) 0))
		(define (code? st x) (pair? (width st x)))
		# after I `let`s, and the name of the let I
		(define (names-at st i) (if (= i 0) 'E (at (get-in st 'envs i) 0)))
		(define (let-name st i) (at (get-in st 'envs i) 3))
		# what the 2^K lets behind the first A leave: `yz_old` of their lowest name, which is the first one, as names rise on each path
		(define (old-names st a k)
			(define key (sym "h" (dec a) "_" (dec k)))
			(define half (expt 2 (- k 1)))
			(define b (+ a (expt 2 k)))
			(define (done st p) (lets ((st (know st key (list 'yz_old (num (let-name st (+ a 1))) (names-at st a) (names-at st b)) p))) (fact st key)))
			(cond
				((get-in st 'facts key) (fact st key))
				((= k 0) (let ((e (get-in st 'envs b))) (done st (app 'yz_old_set (list (Q st) (at e 1) (num (at e 3)) (at e 2)) (nums 'nat (at e 3))))))
				(else
					(lets ((m (+ a half)) (st p (old-names st a (- k 1))) (st q (old-names st m (- k 1))) (x (let-name st (+ a 1))) (y (let-name st (+ m 1))))
						(if (< y x) (error "walk: names that do not rise: " y))
						(done st (app 'yz_old_then (list (Q st) (num x) (num y) (names-at st a) (names-at st m) (names-at st b)) (nums 'nat x) (nums 'nat y) (nums 'ge y x) p q))))))
		# the name X is a word, which is what the fact of X says of the names that there were
		(define (name-is st x)
			(lets ((k (name-key x)) (now (get st 'depth 0)) (n (get-in st 'names x)) (T (value-term (at n 0))) (code (pair? (at n 1))) (W (if code (at n 1) (num (at n 1)))))
				(if (= (at n 2) now) (fact st k)
					(lets
						((st p (fact st k))
							(st p (let loop ((st st) (i (at n 2)) (p p))
									(if (= i now) (values st p)
										(lets ((s (largest-group i now)) (j (+ i (expt 2 s))) (st o (old-names st i s)) (y (let-name st (+ i 1))))
											(loop st j (app (if code 'yz_old_code 'yz_old_is) (list (Q st) (num y) (names-at st i) (names-at st j) (num x) W T) (nums 'nat x) (nums 'lt x y) o p))))))
							(st (put-in st 'names x (vector (at n 0) (at n 1) now)))
							(st (know st k (list (if code 'yz_code 'yz_is) (G st) (num x) W T) p)))
						(fact st k)))))
		(define (name-bits st x p)
			(define n (get-in st 'names x))
			(if (code? st x) (app 'yz_bits_code (list (Q st) (G st) (num x) (at n 1) (value-term (at n 0))) p)
				(app 'yz_bits (list (Q st) (G st) (num x) (num (at n 1)) (value-term (at n 0))) p)))
		# X gets the value V of W bits by P, or of a block with the types W
		(define (bind st x w v p)
			(lets ((i (+ 1 (get st 'depth 0))) (T (value-term v)) (code (pair? w)) (W (if code w (num w))) (V (list 'pr (list (if code 'yb_code 'yb_bv) W) T))
					(old (G st)) (new (list 'yb_set old (num x) V))
					(st (put (put-in (put-in st 'envs i (vector new old V x)) 'names x (vector v w i)) 'depth i)))
				(know (put st 'G new) (name-key x) (list (if code 'yz_code 'yz_is) new (num x) W T)
					(app (if code 'yz_new_code 'yz_new) (list (Q st) old (num x) W T) (nums 'set x) p))))
		(define (env-now st)
			(let loop ((st st) (i (get st 'env-at 0)))
				(if (= i (get st 'depth 0)) (fact st 'env)
					(lets ((st p (fact st 'env)) (e (get-in st 'envs (+ i 1))))
						(loop (know (put st 'env-at (+ i 1)) 'env (list 'yi_env (at e 0)) (app 'yz_env (list (Q st) (at e 1) (num (at e 3)) (at e 2)) p)) (+ i 1))))))

		# --Sums and the like. Each gives st VALUE PROOF, where the proof is that of `Q → yb_bits V Z ∧ yv_OP W R S Z`
		# the value T is a new atom X, which is all of `Z`
		(define (opaque st x w t stmt p)
			(lets ((st p (let! st p)) (st a (new-atom st x t w (app 'yz_left (list (Q st) (list 'yb_bits (num w) t) stmt) p) #false 0 0))) (values st (plus a 0) p)))
		# the sum of V and M: st VALUE EQUATION BITS, or st #false
		(define (sum-const st v m)
			(lets ((a (at v 1)) (n (at v 2)) (z (plus a (+ n m))))
				(if (or (= m 0) (>= (+ n m) (expt 2 62))) (values st #false #false #false)
					(lets ((st b (value-bits st z)))
						(cond
							((not b) (values st #false #false #false))
							((= n 0) (values st z (app 'yz_same (list (Q st) (value-term z))) b))
							(else
								(lets ((st nat (atom-nat st a)))
									(values st z (app 'yz_assoc (list (Q st) (at a 1) (num n) (num m) (num (+ n m))) (nums 'nat n) (nums 'nat m) (nums 'add n m) nat) b))))))))
		# the sum of V, which may be an address, and I, whose range is known
		(define (sum-index st x v i)
			(lets ((t (list 'pAdd (value-term v) (value-term i))) (b (value-bounds st v)) (c (value-bounds st i)) (same (app 'yz_same (list (Q st) t))))
				(define (done st L U p r L1 U1 o)
					(lets ((st a (new-atom st x t 64 p r L1 U1)) (st (if r (know st (key (at a 0) "o") (list 'ya_off t (at r 1) (num L1) (num U1)) o) st)) (st (if U (know-range st a L U o) st)))
						(values st (plus a 0) same p)))
				(cond
					((and b (< (+ (cdr b) (cdr c)) (expt 2 64)))
						(lets ((st L U p (value-range st v)) (st A B q (value-range st i)) (st o (let! st (range-sum st (value-term v) (value-term i) p L U q A B))) (L (+ L A)) (U (+ U B))
								(st p (let! st (app 'ya_range_word (list (Q st) (num 64) t (num L) (num U)) (nums 'bits 64 U) o))))
							(done st L U p #false 0 0 o)))
					((< (cdr c) (expt 2 40))
						(lets ((st p L U (off st v #true)) (st A B q (value-range st i)) (r (root (at v 1))) (L1 (+ L A)) (U1 (+ U B))
								(st o (let! st
										(app 'ya_off_add (list (Q st) (value-term v) (at r 1) (value-term i) (num L) (num U) (num A) (num B) (num L1) (num U1)) (nums 'add L A) (nums 'add U B) p q)))
								# as an atom that isn't one yet
								(a (vector (atom-id x) t r L1 U1)) (st (know st (key (at a 0) "o") (list 'ya_off t (at r 1) (num L1) (num U1)) o))
								(st p (value-bits st (plus a 0))))
							(if p (lets ((st p (let! st p))) (done st 0 #false p r L1 U1 o)) (values st #false #false #false))))
					(else (values st #false #false #false)))))
		(define (sum st x w a b)
			(define (plus? v) (kind? v 'plus))
			(define (swapped st z e p)
				(if (not z) (values st z e p)
					(lets ((R (value-term (value st a))) (S (value-term (value st b))) (st pa (name-is st a)) (st pb (name-is st b)) (nat (λ (t p) (app 'yz_nat (list (Q st) (num w) t) p))))
						(values st z (app 'yz_swap (list (Q st) R S (value-term z)) (nat R (name-bits st a pa)) (nat S (name-bits st b pb)) e) p))))
			(lets ((v (value st a)) (u (value st b)))
				(cond
					((and (kind? v 'const) (kind? u 'const) (< (+ (at v 1) (at u 1)) (expt 2 w)))
						(let ((m (at v 1)) (n (at u 1)))
							(values st (const (+ m n)) (always st (list 'wceq (list 'pAdd (num m) (num n)) (num (+ m n))) (nums 'add m n)) (always st (list 'yb_bits (num w) (num (+ m n))) (nums 'bits w (+ m n))))))
					((not (= w 64)) (values st #false #false #false))
					((and (plus? v) (kind? u 'const)) (sum-const st v (at u 1)))
					((and (plus? u) (kind? v 'const)) (lets ((st z e p (sum-const st u (at v 1)))) (swapped st z e p)))
					((not (and (plus? v) (plus? u))) (values st #false #false #false))
					((value-bounds st u) (sum-index st x v u))
					((value-bounds st v) (lets ((st z e p (sum-index st x u v))) (swapped st z e p)))
					(else (values st #false #false #false)))))
		(define (small-words? v u) (and (kind? v 'const) (kind? u 'const)))
		# X is A OP B: st WIDTH VALUE PROOF STATEMENT, the proof being `Q → yb_bits .. ∧ STATEMENT`
		(define (binary st x op a b)
			(lets ((w (width st a)) (v (value st a)) (u (value st b)) (R (value-term v)) (S (value-term u)) (W (num w)) (st pa (name-is st a)) (st pb (name-is st b))
					(ba (name-bits st a pa)) (bb (name-bits st b pb)) (args (list (Q st) W R S)))
				(case op
					((bAdd)
						(lets ((st z e p (sum st x w a b)))
							(if z (values st w z (app 'yz_add_is (append args (list (value-term z))) e p) (list 'yv_add W R S (value-term z)))
								(lets ((t (list 'yw_add W R S)) (stmt (list 'yv_add W R S t)) (st z p (opaque st x w t stmt (app 'yz_add_any args ba bb)))) (values st w z p stmt)))))
					((bSub)
						(lets
							((st z e p
								(cond
									((and (kind? v 'const) (kind? u 'const) (>= (at v 1) (at u 1)))
										(let ((m (- (at v 1) (at u 1))))
											(values st (const m) (always st (list 'wceq (list 'pAdd (num m) S) R) (nums 'add m (at u 1))) (always st (list 'yb_bits W (num m)) (nums 'bits w m)))))
									((and (kind? v 'plus) (kind? u 'const) (= w 64) (> (at u 1) 0) (>= (at v 2) (at u 1)))
										(lets ((k (at u 1)) (z (plus (at v 1) (- (at v 2) k))) (st b (value-bits st z)))
											(if b (lets ((st _ e _b (sum-const st z k))) (values st z e b)) (values st #false #false #false))))
									(else (values st #false #false #false)))))
							(if z (values st w z (app 'yz_sub_is (append args (list (value-term z))) e ba p) (list 'yv_sub W R S (value-term z)))
								(lets ((t (list 'yw_sub W R S)) (stmt (list 'yv_sub W R S t)) (st z p (opaque st x w t stmt (app 'yz_sub_any args ba bb)))) (values st w z p stmt)))))
					((bLshrBy)
						(lets
							((_ (if (= w 64) #true (error "walk: a shift by a value, of other bits than 64: " w))) (t (list 'yw_lshr W (list 'yw_mod S W) R)) (stmt (list 'yv_lshrBy W R S t))
								(st z p (opaque st x w t stmt (app 'yz_lshrBy_any args ba bb))))
							(values st w z p stmt)))
					(else
						(lets
							((eq (eq? op 'bEq)) (m (at v 1)) (n (at u 1)) (consts (small-words? v u)) (holds (and consts (if eq (= m n) (< m n))))
								(name (λ (tail) (if eq (sym "yz_eq_" tail) (sym "yz_ltu_" tail)))) (yv (if eq 'yv_eq 'yv_ltu)))
							(if consts
								(values st 1 (const (if holds 1 0))
									(app (name (if holds "yes" "no")) args
										(cond
											((and eq holds) (app 'yz_same (list (Q st) R)))
											(eq (always st (list 'wn (list 'wceq R S)) (nums 'ne m n)))
											(holds (always st (list 'paLT R S) (nums 'lt m n)))
											(else (always st (list 'wn (list 'paLT R S)) (nums 'ge m n)))))
									(list yv W R S (num (if holds 1 0))))
								(let ((t (list (if eq 'yw_eq 'yw_ltu) W R S)))
									(values st 1 (vector 'bool op w v u t) (app (name "any") args) (list yv W R S t)))))))))
		# X is A with OP and the number K, in the same way
		(define (unary st x op k a)
			(lets ((w (width st a)) (v (value st a)) (R (value-term v)) (W (num w)) (K (num k)) (st p (name-is st a)) (b (name-bits st a p)) (args (list (Q st) W K R)))
				(define (any st v w t p) (lets ((stmt (list v W K R t)) (st z p (opaque st x w t stmt p))) (values st w z p stmt)))
				(case op
					((bZext)
						(let ((U (- (expt 2 w) 1)))
							(values st k v
								(app 'yz_zext_is args (nums 'ge k w)
									(app 'ya_range_word (list (Q st) K R (num 0) (num U)) (nums 'bits k U) (app 'ya_range_bits (list (Q st) W R (num U)) (nums 'nat U) (nums 'top w) b)))
								(list 'yv_zext W K R R))))
					((bTrunc) (any st 'yv_trunc k (list 'yw_trunc W K R) (app 'yz_trunc_any args (nums 'bits k 0) (nums 'ge w k) b)))
					((bLshr) (any st 'yv_lshr w (list 'yw_lshr W K R) (app 'yz_lshr_any args (nums 'nat k) (nums 'some k) b)))
					((bShl)
						(lets ((c (expt 2 k)) (r (value-bounds st v)) (fits (and r (< (* (cdr r) c) (expt 2 w)))))
							(define (is t e b) (app 'yz_shl_is (list (Q st) W K R (num c) t) (nums 'pow k) e b))
							(cond
								((and fits (kind? v 'const))
									(let ((m (* (at v 1) c)))
										(values st w (const m) (is (num m) (always st (list 'wceq (list 'pMul R (num c)) (num m)) (nums 'mul (at v 1) c)) (always st (list 'yb_bits W (num m)) (nums 'bits w m)))
											(list 'yv_shl W K R (num m)))))
								(fits
									(lets ((t (list 'pMul R (num c))) (st L U p (value-range st v)) (L1 (* L c)) (U1 (* U c))
											(st q (let! st (app 'ya_range_mul (list (Q st) R (num L) (num U) (num c) (num L1) (num U1)) (nums 'nat c) (nums 'mul L c) (nums 'mul U c) p)))
											(st b (let! st (app 'ya_range_word (list (Q st) W t (num L1) (num U1)) (nums 'bits w U1) q)))
											(st a (new-atom st x t w b #false 0 0)) (st (know-range st a L1 U1 q)))
										(values st w (plus a 0) (is t (app 'yz_same (list (Q st) t)) b) (list 'yv_shl W K R t))))
								(else (any st 'yv_shl w (list 'yw_shl W K R) (app 'yz_shl_any args (nums 'nat k) b))))))
					(else (error "walk: no step for " op)))))

		# --Loads and stores. `words` are the words that are known, the last one first: (ATOM-ID N VALUE KEY), and `word-at` has for KEY the store before which it is one
		(define (word-now st v k)
			(define now (get st 'stored 0))
			(define T (list-ref (statement st k) 4))
			# over the group N from I on, or over its halves
			(define (over st i n)
				(lets ((st ws g (group st i n)) (st o (outside st ws v (= n 0))) (j (+ i (expt 2 n))))
					(cond
						(o
							(lets ((st p (fact st k)) (m (memory-at st j)))
								(know (put-in st 'word-at k j) k (list 'ya_word m (value-term v) (num 8) T)
									(app 'ya_word_same (list (Q st) (memory-at st i) m (union-of ws) (value-term v) (num 8) T) g o p))))
						((= n 0) (error "walk: a store has a part of the word at " (value-term v)))
						(else (over (over st i (- n 1)) (+ i (expt 2 (- n 1))) (- n 1))))))
			(let loop ((st st) (i (get-in st 'word-at k)))
				(if (= i now) (fact st k)
					(let ((n (largest-group i now))) (loop (over st i n) (+ i (expt 2 n)))))))
		# what is known of the 8 octets at V: their word, 'other if a store has some of them, or #false
		(define (word-known st v)
			(let loop ((ws (get st 'words '())))
				(cond
					((null? ws) #false)
					((or (not (eq? (car (car ws)) (at (at v 1) 0))) (<= (+ (cadr (car ws)) 8) (at v 2)) (<= (+ (at v 2) 8) (cadr (car ws)))) (loop (cdr ws)))
					((= (cadr (car ws)) (at v 2)) (car ws))
					(else 'other))))
		# st VALUE PROOF of `ya_word` for the load X from V
		(define (loaded st x v)
			(define k (key (name-key x) "w"))
			(define (fresh st m at-store area memory)
				(lets ((t (list 'yw_get m (value-term v))) (stmt (list 'ya_word m (value-term v) (num 8) t)) (st p (let! st (app 'yz_get (list (Q st) m (value-term v)) memory area)))
						(st a (new-atom st x t 64 (app 'yz_word_bits (list (Q st) m (value-term v) t) p) #false 0 0)) (z (plus a 0))
						(st (put-in (know st k stmt p) 'word-at k at-store)) (st p (word-now st v k)))
					(values (push st 'words (list (at (at v 1) 0) (at v 2) z k)) z p)))
			(let ((w (word-known st v)))
				(cond
					((pair? w) (lets ((st p (word-now st v (cadddr w)))) (values st (caddr w) p)))
					(w (lets ((st r (area-of st v #true)) (st m (fact st 'memory))) (fresh st (M st) (get st 'stored 0) r m)))
					(else (lets ((st r (area-of st v #false)) (st m (fact st 'memory0))) (fresh st 'M 0 r m))))))
		# `windows` are those that the stores changed, each (ATOM N SIZE), the last one first
		(define (window-term w) (list 'ym_window (plus-term (at (car w) 1) (cadr w)) (num (caddr w))))
		(define (windows-term ws) (foldr (λ (w r) (list 'union_class (window-term w) r)) '(empty_class) ws))
		# the change `frame` with the windows W and WS, where W is made 1 with the first one of WS that it is at
		(define (join-window st w ws)
			(define (id w) (at (car w) 0))
			(define n (cadr w))
			(define (near? u) (and (eq? (id u) (id w)) (<= (cadr u) (+ n 8)) (<= n (+ (cadr u) (caddr u)))))
			(define-values (before rest) (take-while (λ (u) (not (near? u))) ws))
			(if (null? rest) (put st 'windows (cons w ws))
				(lets
					((u (car rest)) (S (windows-term (cdr rest))) (m (cadr u)) (size (caddr u)) (a (car w)) (R (plus-term (at a 1) n)) (P (plus-term (at a 1) m)) (up (>= n m))
						(d (if up (- n m) (- m n))) (N (if up (max size (+ d 8)) (max 8 (+ d size)))) (new (list a (if up m n) N))
						(st o _ _u (off st (plus a (if up n m)) #false))
						(o (if up (off-from st R (at a 1) n n o m) (off-from st P (at a 1) m m o n)))
						(i (if up
								(app 'ya_join_up (list (Q st) P (num size) R (num 8) (num d) (num d) (num N) (num (+ d 8)) S)
									(nums 'nat3 N size 8) (nums 'add d 8) (nums 'ge N (+ d 8)) (nums 'ge N size) o)
								(app 'ya_join_down (list (Q st) P (num size) R (num 8) (num d) (num d) (num N) (num (+ d size)) S)
									(nums 'nat3 N size 8) (nums 'add d size) (nums 'ge N (+ d size)) (nums 'ge N 8) o)))
						(old (windows-term rest)) (first (window-term w)))
					(let loop ((xs (reverse before)) (old old) (T (list 'union_class (window-term new) S)) (i i))
						(if (pair? xs)
							(let ((X (window-term (car xs)))) (loop (cdr xs) (list 'union_class X old) (list 'union_class X T) (app 'ya_join_next (list (Q st) X first old T) i)))
							(lets ((st f (fact st 'frame)))
								(know (put st 'windows (append before (cons new (cdr rest)))) 'frame (list 'ya_same_but 'M (M st) T)
									(app 'ya_same_wider (list (Q st) 'M (M st) (list 'union_class first old) T) i f))))))))
		(define (stored st v u r w)
			(lets
				((i (get st 'stored 0)) (s (str "s" (dec i))) (m (M st)) (R (value-term v)) (W (value-term u)) (new (list 'ya_put m R (num 8) W)) (k (sym s "k"))
					(st (know (know st (sym s "r") (list 'yb_bits (num 64) R) r) (sym s "w") (list 'yb_bits (num 64) W) w))
					(st r (fact st (sym s "r"))) (st w (fact st (sym s "w"))) (st p (fact st 'memory)) (st f (fact st 'frame)) (ws (get st 'windows '()))
					(st (put (put (put-in st 'stores i (vector m v R W)) 'stored (+ i 1)) 'M new))
					(st (know st 'memory (list 'yi_memory new) (app 'yz_put_memory (list (Q st) m R W) r w p)))
					(st (know st 'frame (list 'ya_same_but 'M new (list 'union_class (list 'ym_window R (num 8)) (windows-term ws))) (app 'yz_put_same (list (Q st) 'M m (windows-term ws) R W) r w f)))
					(st (join-window st (list (at v 1) (at v 2) 8) ws))
					(st (put-in (know st k (list 'ya_word new R (num 8) W) (app 'yz_put_here (list (Q st) m R W) r w)) 'word-at k (+ i 1)))
					(word (list (at (at v 1) 0) (at v 2) u k v))
					(others (filter (λ (x) (or (not (eq? (car x) (car word))) (<= (+ (cadr x) 8) (cadr word)) (<= (+ (cadr word) 8) (cadr x)))) (get st 'changed '()))))
				(push (put st 'changed (cons word others)) 'words word)))

		# --Bodies
		(define (body-set t)
			(case (car t)
				((yb_let) (app 'yz_set_let (cdr t)))
				((yb_do) (app 'yz_set_do (cdr t)))
				((yb_branch) (app 'yz_set_branch (cdr t)))
				((yb_jump) (app 'yz_set_jump (cdr t)))
				((linux_amd64_exit) (app 'yz_set_exit (cdr t)))
				(else (error "walk: no body " (car t)))))
		(define (list-set t) (if (eq? (car t) 'mz) (nums 'set 0) (if (eq? (car t) 'sxd_from1) (app 'yz_set_from1 (cdr t) (list-set (cadr t))) (app 'yz_set_cons (cdr t) (nums 'set (term-number (cadr t))) (list-set (caddr t))))))
		# the block number B: its name, its types and their term
		(define (block st n) (or (get (get st 'blocks empty) n #false) (error "walk: no block " n)))
		(define (block-is st b)
			(app 'ax_mp (list (list 'blb_has 'P) (list 'wcel (list 'pr (at b 1) (list 'pr (at b 3) (at b 2))) 'P)) 'has (app (sym "blb_at_" (at b 0)) (list 'P))))
		# the state (WORD, memory, H) is in SET by a hypothesis NAME, where the memory gets the name n if there was a store. K is the body, and (RULE st M) proves it there
		(define (end st name state set K rule)
			(define goal (λ (m) (list 'wcel (state (list 'pair m 'H)) set)))
			(if (= (get st 'stored 0) 0) (lets ((st h (hyp st name (goal 'M)))) (let! st (rule 'M (Q st) (λ (_ p) p) h)))
				(lets
					((q (Q st)) (m (M st)) (is (list 'wceq '(cv n) m)) (q1 (list 'wa q is)) (st pm (fact st 'memory)) (st pf (fact st 'frame)) (S (list-ref (statement st 'frame) 3))
						(st words
							(let loop ((st st) (ws (reverse (get st 'changed '()))) (r '()))
								(if (null? ws) (values st (reverse r))
									(lets ((v (list-ref (car ws) 4)) (R (value-term v)) (W (value-term (caddr (car ws)))) (st p (word-now st v (cadddr (car ws)))))
										(loop st (cdr ws) (cons (cons (list 'ya_word '(cv n) R (num 8) W) (app 'yz_name_word (list q m R W 'n) p)) r))))))
						(parts (ilist (cons '(yi_memory (cv n)) (app 'yz_name_memory (list q m 'n) pm)) (cons (list 'ya_same_but 'M '(cv n) S) (app 'yz_name_same (list q 'M m S 'n) pf)) words))
						(known (all-of (map car parts)))
						(st h (hyp (put st 'Q (list 'wa q known)) name (goal '(cv n))))
						(both (let loop ((ps parts)) (if (null? (cdr ps)) (cdr (car ps)) (app 'yz_both (list q1 (car (car ps)) (all-of (map car (cdr ps)))) (cdr (car ps)) (loop (cdr ps))))))
						(p (app 'yz_apply (list q1 (list 'wa q known) (goal '(cv n))) h (app 'yz_both (list q1 q known) (app 'anl (list q is)) both))))
					(let! (put st 'Q q)
						(app 'yz_name (list q 'P 'L 'I 'F (G st) K m 'H 'n) (rule '(cv n) q1 (λ (stmt p) (app 'yz_lift (list q is stmt) p)) p))))))
		(define (jump st b names t)
			(lets ((A (list-ref t 2)) (q (Q st)) (g (G st)) (b (block st b)) (st e (env-now st)))
				# the names from A on: st VALUES TYPES PROOF
				(define (values-of st ns A)
					(if (null? ns) (values st '(mz) '(mz) (app 'yz_vals_none (list q g)))
						(lets ((x (car ns)) (st V T v (values-of st (cdr ns) (caddr A))) (_ (if (code? st x) (error "walk: a block as an argument of " (at b 0)) #true))
								(st p (name-is st x)) (W (num (width st x))) (R (value-term (value st x))))
							(values st (list 'sxd_cons (list 'pr (list 'yb_bv W) R) V) (list 'sxd_cons (list 'yb_bv W) T)
								(app 'yz_vals_cons (list q g (num x) (caddr A) W R V T) (nums 'set x) e p v)))))
				(lets ((st V T v (values-of st names (if (null? names) A (cadr A)))) (some (pair? names))
						(v (if some (app 'yz_vals_from1 (list q g (cadr A) V T) v) v)) (V (if some (list 'sxd_from1 V) V)) (T (if some (list 'sxd_from1 T) T)) (vals (list 'yz_vals g A V T)))
					(end st (str "to_" (at b 0)) (λ (m) (list 'pair (at b 1) (list 'pair V m))) 'I t
						(λ (m q1 lift h)
							(app 'yz_jump (list q1 'P 'L 'I 'F (at b 1) A (at b 2) g V T m 'H) (nums 'block (at b 0) (at b 4)) (list-set A) (nums 'body (at b 0)) (lift vals v) (block-is st b) h))))))
		(define (with-condition st c arm)
			(lets ((q (Q st)) (st (put (put st 'Q (list 'wa q c)) 'path (cons arm (get st 'path '())))))
				(put-in st 'conditions (length (get st 'path '())) (cons q c))))
		# what a comparison with a constant says of the range of an atom
		(define (refined st op v u yes)
			(if (not (and (eq? op 'bLtu) (kind? v 'plus) (= (at v 2) 0) (kind? u 'const) (> (at u 1) 0))) st
				(lets ((a (at v 1)) (c (at u 1)) (st L U p (atom-range st a)) (last (get-in st 'conditions (length (get st 'path '())))) (k (app 'yz_last (list (car last) (cdr last)))) (T (at a 1)))
					(cond
						((and yes (< (- c 1) U)) (know-range st a L (- c 1) (app 'ya_range_lt (list (Q st) T (num L) (num U) (num c) (num (- c 1))) (nums 'nat (- c 1)) (nums 'suc (- c 1)) p k)))
						((and (not yes) (> c L)) (know-range st a c U (app 'ya_range_ge (list (Q st) T (num L) (num U) (num c)) (nums 'nat c) p k)))
						(else st)))))
		(define (branch walk st x yes no t)
			(lets ((v (value st x)) (st p (name-is st x)) (J (list-ref t 2)) (K (list-ref t 3)) (args (list (Q st) 'P 'L 'I 'F J K (num x) (G st) (M st) 'H))
					(hj (body-set J)) (hk (body-set K)) (hx (nums 'set x)))
				(define (arms rule more c d op v u)
					(lets ((st1 h (walk (refined (with-condition st c 1) op v u #true) yes J)) (st2 k (walk (refined (with-condition (go-on st1 st) d 0) op v u #false) no K)))
						(let! (go-on st2 st) (app rule (append args more) hj hk hx p h k))))
				(cond
					((kind? v 'const)
						(if (= (at v 1) 0) (lets ((st h (walk st no K))) (let! st (app 'yz_branch_no args hj hk hx p h))) (lets ((st h (walk st yes J))) (let! st (app 'yz_branch_yes args hj hk hx p h)))))
					((and (kind? v 'bool) (= (width st x) 1))
						(lets ((op (at v 1)) (R (value-term (at v 3))) (S (value-term (at v 4))) (c (list (if (eq? op 'bEq) 'wceq 'paLT) R S)))
							(arms (if (eq? op 'bEq) 'yz_branch_eq 'yz_branch_ltu) (list (num (at v 2)) R S) c (list 'wn c) op (at v 3) (at v 4))))
					(else (let ((T (value-term v))) (arms 'yz_branch (list T) (list 'wceq T (num 1)) (list 'wceq T (num 0)) 'bEq v v))))))
		(define (walk-let walk st x o k t)
			(lets ((X (list-ref t 1)) (J (list-ref t 3)) (hx (nums 'set x)) (hj (body-set J)) (q (Q st)) (g (G st)) (m (M st)) (args (λ xs (ilist q 'P 'L 'I 'F X J xs))) (n (λ (i) (list-ref o i))))
				# behind an op that gives Z: `Q → yb_bits V Z ∧ STATEMENT` by P
				(define (then st w z p stmt node)
					(lets ((st p (let! st p)) (st h (walk (bind st x w z (app 'yz_left (list q (list 'yb_bits (num w) (value-term z)) stmt) p)) k J))) (let! st (node p h))))
				# MORE is what the rule wants besides
				(define (two op rule a b . more)
					(lets ((W (num (width st a))) (R (value-term (value st a))) (S (value-term (value st b))) (st pa (name-is st a)) (st pb (name-is st b)) (st w z p stmt (binary st x op a b)))
						(then st w z p stmt (λ (p h) (apply app (append (list rule (args (num a) (num b) g m 'H W R S (value-term z)) hx hj (nums 'set a) (nums 'set b)) (append more (list pa pb p h))))))))
				(define (one op rule i a)
					(lets ((W (num (width st a))) (R (value-term (value st a))) (st pa (name-is st a)) (st w z p stmt (unary st x op i a)))
						(then st w z p stmt (λ (p h) (app rule (args (num i) (num a) g m 'H W R (value-term z)) hx hj (nums 'set i) (nums 'set a) pa p h)))))
				(case (car o)
					((bConst)
						(lets ((w (n 1)) (c (n 2)) (st h (walk (bind st x w (const c) (always st (list 'yb_bits (num w) (num c)) (nums 'bits w c))) k J)))
							(let! st (app 'yz_const (args g m 'H (num w) (num c)) hx hj (nums 'bits w c) h))))
					((bAdd) (two 'bAdd 'yz_add (n 2) (n 3)))
					((bSub) (two 'bSub 'yz_sub (n 2) (n 3)))
					((bLshrBy) (two 'bLshrBy 'yz_lshrBy (n 2) (n 3) (app 'yz_wide64 '())))
					((bEq) (two 'bEq 'yz_eq (n 1) (n 2)))
					((bLtu) (two 'bLtu 'yz_ltu (n 1) (n 2)))
					((bZext) (one 'bZext 'yz_zext (n 1) (n 2)))
					((bTrunc) (one 'bTrunc 'yz_trunc (n 1) (n 2)))
					((bShl) (one 'bShl 'yz_shl (n 2) (n 3)))
					((bLshr) (one 'bLshr 'yz_lshr (n 1) (n 2)))
					((bLoad)
						(lets ((a (n 1)) (_ (if (= (n 2) 8) #true (error "walk: a load of octets " (n 2)))) (v (value st a)) (st (need-access st v)) (st pa (name-is st a)) (st pr (area-of st v #true))
								(st z pw (loaded st x v)) (st pm (fact st 'memory)) (R (value-term v)) (W (value-term z))
								(st h (walk (bind st x 64 z (app 'yz_word_bits (list q m R W) pw)) k J)))
							(let! st (app 'yz_load (args (num a) g m 'H R W) hx hj (nums 'set a) pa pm pr pw h))))
					((bAddr)
						(lets ((b (block st (n 1))) (S (at b 3)) (hb (nums 'block (at b 0) (at b 4))) (T (list 'yw_word 'L (at b 1))) (is (block-is st b))
								(st links (fact (push st 'hyps '(links "Q → yw_links P L")) 'links))
								(st a (new-atom st x T 64 (app 'yz_word_is (list q 'P 'L (at b 1) S (at b 2)) hb (nums 'target (at b 0) (at b 5)) links is) #false 0 0))
								(st w (fact st (key (at a 0) "n")))
								(st h (walk (bind st x S (plus a 0) w) k J)))
							(let! st
								(app 'yz_addr (args (at b 1) g m 'H S (at b 2)) hx hj hb (nums 'types (at b 0) (at b 5) (at b 6)) (nums 'body (at b 0)) links is h))))
					((bWord)
						(lets ((a (n 1)) (S (width st a)) (z (value st a)) (st pa (name-is st a)) (b (or (find (λ (b) (equal? (at b 3) S)) (get st 'block-list '())) (error "walk: no types " S)))
								(st h (walk (bind st x 64 z (name-bits st a pa)) k J)))
							(let! st (app 'yz_ptr_word (args (num a) g m 'H S (value-term z)) hx hj (nums 'set a) (nums 'types (at b 0) (at b 5) (at b 6)) pa h))))
					(else (error "walk: no step for " (car o))))))
		(define (walk st k t)
			(case (car k)
				((bLet) (walk-let walk st (cadr k) (caddr k) (cadddr k) t))
				((bDo)
					(let ((o (cadr k)))
						(if (not (and (eq? (car o) 'bStore) (= (caddr o) 8))) (error "walk: no step for " (car o)))
						(lets ((a (cadr o)) (b (cadddr o)) (J (list-ref t 2)) (v (value st a)) (u (value st b)) (q (Q st)) (g (G st)) (m (M st)) (st (need-access st v)) (st pa (name-is st a)) (st pb (name-is st b))
								(st pr (area-of st v #true)) (st pm (fact st 'memory)) (st h (walk (stored st v u (name-bits st a pa) (name-bits st b pb)) (caddr k) J)))
							(let! st (app 'yz_store (list q 'P 'L 'I 'F J (num a) (num b) g m 'H (value-term v) (value-term u)) (body-set J) (nums 'set a) (nums 'set b) pa pb pm pr h)))))
				((bBranch) (branch walk st (cadr k) (caddr k) (cadddr k) t))
				((bJump) (jump st (cadr k) (caddr k) t))
				((bExit)
					(lets ((x (cadr k)) (st p (name-is st x)) (W (value-term (value st x))) (g (G st)))
						(end st "to_exit" (λ (m) (list 'pair W m)) 'F t
							(λ (m q1 lift h) (app 'yz_exit (list q1 'P 'L 'I 'F (num x) g m 'H W) (nums 'set x) (lift (list 'yz_is g (num x) (num 64) W) p) h)))))
				(else (error "walk: no step for " (car k)))))

		# --Theorems
		(define (compiler-number kind name) (cdr (or (assoc (str kind name) compiler-numbers) (error "walk: no number " name))))
		# ST where each (VARIABLE BASE OFFSET) of WORDS is known, and `vars` has the atoms of variables
		(define (with-words st words)
			(fold
				(λ (st w)
					(lets ((T (car w)) (a (cdr (or (assq (cadr w) (get st 'vars '())) (error "walk: no variable " (cadr w))))) (o (caddr w)) (v (plus a (if (string? o) (compiler-number "blf_" o) o)))
							(R (value-term v)) (stmt (list 'ya_word 'M R (num 8) T)) (k (sym "v" (symbol->string T))) (st h (hyp st "w" stmt))
							(st b (new-atom st k T 64 (app 'yz_word_bits (list 'Q 'M R T) h) #false 0 0)))
						(push (push (put-in (know st k stmt h) 'word-at k 0) 'words (list (at a 0) (at v 2) (plus b 0) k)) 'vars (cons T b))))
				st words))
		(define (start blocks block-list plan pairs block params words)
			(lets
				((st (list->ff (list (cons 'Q 'Q) (cons 'G 'E) (cons 'M 'M) (cons 'blocks blocks) (cons 'block-list block-list) (cons 'plan plan) (cons 'plan-pairs pairs))))
					(st (put st 'hyps '((m "Q → yi_memory M") (e "Q → yi_env E") (has "blb_has P"))))
					(st (know (know (know (know st 'env '(yi_env E) 'e) 'memory '(yi_memory M) 'm) 'memory0 '(yi_memory M) 'm) 'links '(yw_links P L) 'links))
					(st (know st 'frame '(ya_same_but M M (empty_class)) (app 'ya_same_here '(Q M)))))
				(let loop ((st st) (x 1) (ts (caddr block)) (ps params))
					(cond
						((and (null? ts) (null? ps)) (with-words st words))
						((or (null? ts) (null? ps) (not (eq? (caar ts) 'bBv))) (error "walk: other parameters than those of " (car block)))
						(else
							(lets ((A (caar ps)) (size (cdar ps)) (w (cadr (car ts))) (stmt (list 'yz_is 'E (num x) (num w) A)) (h (sym "p" (dec x))) (st (push st 'hyps (list h (term->text (list 'wi 'Q stmt)))))
									(st a (new-atom st x A w (app 'yz_bits (list 'Q 'E (num x) (num w) A) h) #false 0 0))
									(st (know (push (put-in st 'names x (vector (plus a 0) w 0)) 'vars (cons A a)) (name-key x) stmt h)))
								(loop
									(if (not size) st
										(lets ((named (string? size)) (n (if named (compiler-number "blc_" size) size)) (N (if named (list (sym "blc_" (mm0-name size))) (num n))) (h (sym "r" (dec x)))
												(full (λ (N) (list 'wi 'Q (list 'ya_area 'M A N))))
												(st (push (if (equal? size "size_arena") (put st 'arena A) st) 'hyps (list h (term->text (full N))))))
											(know-area st a n (if named (vector 'conv (full (num n)) (full (list ':sym (list ':unfold (car N) '() '() (num n)))) h) h))))
									(+ x 1) (cdr ts) (cdr ps))))))))
		(define (append-all xs) (foldr append '() xs))
		(define (without-doubles xs) (reverse (fold (λ (r x) (if (assq (car x) r) r (cons x r))) '() xs)))
		# F with the theorem of SPEC, and USED
		(define (with-walk F prefix blocks block-list used spec)
			(lets
				((name (car spec)) (block (or (assoc (cadr spec) compiler-blocks) (error "walk: no block " (cadr spec)))) (word? (λ (x) (pair? (cdr x))))
					(params (filter (λ (x) (not (word? x))) (cddr spec))) (words (filter word? (cddr spec)))
					(own (get blocks (cadr block) #false)) (t (text->term (body-text (get blocks 'label #false) (cadddr block))))
					(st0 _ (walk (start blocks block-list #false #false block params words) (cadddr block) t))
					(st h (walk (start blocks block-list (get st0 'accesses '()) (get st0 'pairs '()) block params words) (cadddr block) t))
					(goal (λ (K) (list 'wi 'Q (list 'yi_body 'P 'L 'I 'F 'E K 'M 'H))))
					(whole (list ':conv (goal (at own 2)) (goal (list ':unfold (car (at own 2)) '() '() t)) h))
					(proof used
						(let loop ((ls (get st 'lets '())) (body whole) (used (vector (at used 0) (at used 1) (cons empty '()))))
							(if (null? ls) (values (fold (λ (body l) (list ':let (car l) (cdr l) body)) body (cdr (at used 2))) used)
								(lets ((p used (resolved prefix (cdar ls) used))) (loop (cdr ls) (list ':let (caar ls) p body) used)))))
					(binders (append (list '(Q wff) (append '(P L I F E M H) (append (map car (append params words)) '(class))) '(bound n set)) (without-doubles (reverse (get st 'hyps '())))))
					(conclusion (term->text (goal (at own 2)))))
				(values used (list 'theorem name 'pub (assert-text "theorem" name binders conclusion) (cons (list ':exact '() proof) binders)))))
		(define (walks F prefix specs)
			(lets
				((block-list
						(map (λ (b) (let ((name (mm0-name (car b))) (types (types-text (caddr b))))
									(vector name (list (sym "bln_" name)) (list (sym "blb_" name)) (text->term types) (cadr b) types (caddr b)))) compiler-blocks))
					(blocks (fold (λ (ff b) (put ff (at b 4) b)) (put empty 'label (labels compiler-blocks)) block-list))
					(used ds (let loop ((specs specs) (used (vector empty '() #false)) (ds '())) (if (null? specs) (values used ds) (lets ((used d (with-walk F prefix blocks block-list used (car specs)))) (loop (cdr specs) used (cons d ds))))))
					(on-numbers
						(map (λ (p) (lets ((stmt proof (num-theorem (at p 1) (at p 2))) (name (num-name prefix p))) (list 'theorem name 'local (assert-text "theorem" name '() stmt) (cons proof '()))))
							(at used 1))))
				(put F 'decls (append ds (append on-numbers (get F 'decls '()))))))
		# a statement with 1 line for each hypothesis
		(define (in-lines s)
			(list->string
				(let loop ((cs (string->list s)))
					(cond
						((null? cs) '())
						# `$)` is the end of a hypothesis; behind it is ` (` or ` : `
						((and (eqv? (car cs) #\$) (eqv? (cadr cs) #\)))
							(ilist #\$ #\) (if (eqv? (cadddr cs) #\:) (ilist #\: #\newline #\space (loop (cddddr cs))) (ilist #\newline #\space (loop (cddr cs))))))
						(else (cons (car cs) (loop (cdr cs))))))))
		(define (walks-text F imports groups)
			(define (text name) (in-lines (list-ref (find (λ (d) (eq? (cadr d) name)) (get F 'decls '())) 3)))
			(foldr str ""
				(append (map (λ (i) (str "import \"" i "\";\n")) imports)
					(append-all (map (λ (g) (cons (str "\n--| " (car g) "\n") (append-all (map (λ (n) (list (text n) "\n")) (cdr g))))) groups)))))))
