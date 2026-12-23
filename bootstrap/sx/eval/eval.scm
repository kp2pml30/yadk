# The proof-producing evaluator of exported SX functions (SX-pilot.md, ELABORATOR.md E6.1/E6.2): it
# computes a closed term call by value and proves TERM = VALUE with refine terms over (bootstrap sx eval lemmas),
# the encoding of (bootstrap sx enc) and the exported defs; nothing is printed or parsed.
#   (sx-eval-goals ENV PREFIX GOALS [OPTIONS])   declarations for (generate F ...); a goal is
#       (NAME EXPR) or (NAME EXPR EXPECTED), and gives pub NAME: EXPR = VALUE, or EXPR = EXPECTED when
#       EXPECTED unfolds to VALUE, VALUE written out; or (NAME (fact W)), pub NAME: W, a wff proved as a
#       premise is, its arguments evaluated; the helpers before it are local: defs PREFIX_vN,
#       theorems PREFIX_cN, PREFIX_sN, PREFIX_kN, PREFIX_nN, PREFIX_fN, PREFIX_oN, PREFIX_bN; names taken are skipped
#   OPTIONS an alist: (intros NAME ...) rules PREMISES -> FACT for the premises, tried in order with
#       backtracking; (rules NAME ...) theorems PREMISES -> L = R that rewrite a term matching L, as it
#       is and again after its arguments are evaluated, and defs D, D's body folded back to D X..;
#       (by-value F ...) functions whose calls the rules see only once the arguments are evaluated;
#       (equations NAME ...) the equations of functions, instead of H_eq; (congs NAME ...) congruences,
#       instead of HEq, H_eq, H_cong; (ctors NAME ...) constructors besides those of the encoding;
#       (nes NAME ...) rules PREMISES -> ~ L = R for values of those; (mutation . M), M "result"
#       claims a wrong value of the first goal with the honest proof (negative control)
#   (sx-eval-start ENV PREFIX [OPTIONS]) a state; (sx-eval ST EXPR) (values VALUE PROOF ST), PROOF a
#       refine term of EXPR = VALUE or #false when they unfold to the same; (sx-eval-decls ST) the helpers so
#       far; (sx-eval-stats ST) an alist of counts; (sx-eval-view ST VALUE) VALUE 1 level as a constructor
#       applied to values, its value def or the nullary def it adopted unfolded; (sx-eval-tree ST VALUE)
#       VALUE so at every level
#   (sx-eval-stream ENV PREFIX OPTIONS F) the helpers of (F ST), which gives (values DECLS ST), then DECLS, as
#       a generator of (generate F ...) may give them, a piece at a time: a piece's end is a procedure that
#       goes on with the evaluation
# A value is (PREFIX_vN), the def of a constructor applied to values, made once per value; a nullary
# constructor; or a symbol def sym_S, which only sx_head gives. Values deeper than 256 in a statement
# are tied to theirs by PREFIX_bN, as mm0-c's stack holds each level of a conversion shared. A nullary
# term, or def that cannot be opened (a graph), stands for itself. Else a head is, in this order: a rule; ws_if,
# decided by proving its condition or its negation; sx_head, sx_argK;
# a constructor def (body sx_node sym_S (ws_pr X1 .. mz)); a function: H_eq (premises -> H X.. = R) if
# the environment has it, else a def without dummies, unfolded; such a def's arguments it uses only in
# branches of its ws_if are not evaluated before, so only the branch taken is. Each call of a function on values is
# proved once, as PREFIX_cN: H VALUES = VALUE, and referred to after, so proofs are DAGs. Arguments
# that are no values are evaluated first and rewritten by congruence: HEq or H_eq of that shape
# (A = B -> .. -> H A.. = H B..), or H_cong (hypotheses), if the environment has it, else PREFIX_kN,
# generated from the body of def H. A call on a compound value goes through the case lemma of H at
# its shape, made once: PREFIX_sN (premises) (zi: CALL = Zi): H SHAPE = R, the body evaluated over
# variables as far as the shape decides, the calls left in it by hypotheses, and facts on the
# variables no rule proves by hypotheses (ai). The shape is 1 constructor deep, or per function as deep
# as its tests go, up to 3: a lemma left open on the shape's variables is dropped and made 1 deeper
(define-library (bootstrap sx eval eval)
	(import (owl toplevel) (mm0 env) (only (bootstrap sx enc gen) sx-num-ne))
	(export sx-eval-start sx-eval sx-eval-decls sx-eval-stream sx-eval-stats sx-eval-goals sx-eval-view sx-eval-tree)
	(begin
		(define (sym . parts)
			(string->symbol
				(string-concatenate
					(map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		(define (key e)
			(string->symbol
				(string-concatenate
					(reverse
						(let walk ((e e) (out '()))
							(if (pair? e)
								(cons ")" (fold (λ (o x) (walk x (cons " " o))) (cons "(" out) e))
								(cons (symbol->string e) out)))))))

		(define (gather st f xs)
			(if (null? xs)
				(values '() st)
				(lets ((y st (f st (car xs))) (ys st (gather st f (cdr xs)))) (values (cons y ys) st))))

		(define (subst e s)
			(cond
				((symbol? e) (let ((b (assq e s))) (if b (cdr b) e)))
				((pair? e) (cons (car e) (map (λ (x) (subst x s)) (cdr e))))
				(else e)))

		(define (proofs-of name hs ps) (fold (λ (acc p) (list 'ax_mp p acc)) (if (null? hs) name (cons name hs)) ps))

		# --The environment

		(define (def-of env h) (let ((d (env-term env h))) (and d (eq? (car d) 'def) d)))
		(define (def-args d) (map binder-name (caddr d)))
		(define (def-value d) (list-ref d 5))
		(define (open-body? d) (and d (def-value d) (null? (list-ref d 4))))
		(define (arg-sorts env h) (map binder-sort (caddr (env-term env h))))
		(define (ret-sort env h) (car (term-ret (env-term env h))))

		(define (numeral? e)
			(or (equal? e '(mz)) (and (pair? e) (memq (car e) '(Tb0 Tb1)) (= (length e) 2) (numeral? (cadr e)))))

		# symbols are numerals other than 0
		(define (sym-def? env h)
			(let* ((d (def-of env h)) (v (and d (null? (caddr d)) (def-value d))))
				(and v (not (equal? v '(mz))) (numeral? v))))

		(define (cons-list? l xs)
			(if (null? xs)
				(equal? l '(mz))
				(and (pair? l) (eq? (car l) 'ws_pr) (= (length l) 3) (eq? (cadr l) (car xs)) (cons-list? (caddr l) (cdr xs)))))

		# the symbol def of constructor h, or #false
		(define (ctor-sym env h)
			(let ((d (def-of env h)))
				(and d (def-value d)
					(let ((v (def-value d)))
						(and (pair? v) (eq? (car v) 'sx_node) (= (length v) 3) (pair? (cadr v)) (null? (cdr (cadr v)))
							(sym-def? env (car (cadr v))) (cons-list? (caddr v) (def-args d))
							(car (cadr v)))))))

		# K for sx_argK
		(define (arg-index h)
			(let ((s (symbol->string h)))
				(and (> (string-length s) 6) (string=? (substring s 0 6) "sx_arg")
					(let ((k (string->number (substring s 6 (string-length s)) 10))) (and (integer? k) (> k 0) k)))))

		# (PREMISES . CONCLUSION) of a statement A -> .. -> C
		(define (premises e)
			(if (and (pair? e) (eq? (car e) 'wi))
				(let ((r (premises (caddr e)))) (cons (cons (cadr e) (car r)) (cdr r)))
				(cons '() e)))

		(define (rel-rule? stmt h n)
			(lets ((r (premises stmt)) (ps (car r)) (c (cdr r)))
				(and (= (length ps) n) (memq (car c) '(wceq wb))
					(pair? (cadr c)) (eq? (car (cadr c)) h) (pair? (caddr c)) (eq? (car (caddr c)) h)
					(let loop ((ps ps) (as (cdr (cadr c))) (bs (cdr (caddr c))))
						(or (null? ps)
							(and (memq (car (car ps)) '(wceq wb)) (symbol? (car as)) (symbol? (car bs))
								(eq? (cadr (car ps)) (car as)) (eq? (caddr (car ps)) (car bs))
								(loop (cdr ps) (cdr as) (cdr bs))))))))

		# imp when NAME is A1 = B1 -> .. -> H A.. = H B.., in the order of H's arguments; inf when it has
		# these as hypotheses; else #false
		(define (cong-form env h name)
			(let ((t (env-thm env name)) (n (length (caddr (env-term env h)))))
				(and t
					(let ((imp (null? (cadddr t))))
						(and (rel-rule? (if imp (list-ref t 4) (fold (λ (c hp) (list 'wi (cadr hp) c)) (list-ref t 4) (reverse (cadddr t)))) h n)
							(or imp (null? (car (premises (list-ref t 4)))))
							(if imp 'imp 'inf))))))

		(define (imp-rule? env h name) (eq? (cong-form env h name) 'imp))

		# the positions (from 0) of the arguments congruence NAME varies, when it is Ai = Bi -> .. -> H A.. = H B..
		# with the other arguments the same on both sides, in order; else #false
		(define (part-form env h name)
			(let ((t (env-thm env name)))
				(and t (null? (cadddr t))
					(lets ((r (premises (list-ref t 4))) (c (cdr r)))
						(and (memq (car c) '(wceq wb)) (pair? (cadr c)) (eq? (car (cadr c)) h) (pair? (caddr c)) (eq? (car (caddr c)) h)
							(let* ((as (cdr (cadr c))) (bs (cdr (caddr c)))
									(is (filter (λ (i) (not (equal? (list-ref as i) (list-ref bs i)))) (iota 0 1 (length as)))))
								(and (= (length is) (length (car r)))
									(all (λ (ip) (let ((i (car ip)) (p (cdr ip)))
											(and (memq (car p) '(wceq wb)) (equal? (cadr p) (list-ref as i)) (equal? (caddr p) (list-ref bs i)))))
										(zip cons is (car r)))
									is)))))))

		# --The state

		# the head of the left side of the conclusion of theorem name
		(define (lhs-head env name)
			(let* ((c (cdr (premises (list-ref (env-thm env name) 4)))) (l (cadr c))) (and (pair? l) (car l))))

		# (NAME VARS HYPS PREMISES L R) of theorem NAME, HYPS -> PREMISES -> L = R (or ~ L = R for an
		# inequality rule); of a def NAME, its body folded back to NAME applied, NAME #false
		(define (rule-of env name)
			(let ((t (env-thm env name)) (d (def-of env name)))
				(cond
					(t (lets ((r (premises (list-ref t 4))) (c (cdr r)) (c (if (eq? (car c) 'wn) (cadr c) c)))
							(if (not (eq? (car c) 'wceq)) (error "sx-eval: no rule:" name))
							(list name (map binder-name (caddr t)) (map cadr (cadddr t)) (car r) (cadr c) (caddr c))))
					((open-body? d) (list #f (def-args d) '() '() (def-value d) (cons name (def-args d))))
					(else (error "sx-eval: no theorem or def without dummies" name)))))

		# rules by the head of their left side, in their order
		(define (by-lhs rs)
			(fold (λ (m r) (let ((h (car (list-ref r 4)))) (put m h (append (get m h '()) (list r))))) empty
				(filter (λ (r) (pair? (list-ref r 4))) rs)))

		# an intro is indexed by PRED/I/HEAD, its conclusion's first argument I that is no variable and its
		# head; by PRED/* when all are variables, tried after the others as such a rule fits any fact
		(define (intro-key pred args vars)
			(let loop ((as args) (i 0))
				(cond
					((null? as) (sym pred "/*"))
					((pair? (car as)) (sym pred "/" i "/" (car (car as))))
					((not (memq (car as) vars)) (sym pred "/" i "/" (car as)))
					(else (loop (cdr as) (+ i 1))))))

		# intros by intro-key of their conclusion: ((POSITION . NAME) ...), in their order; of the first LEAD
		# names, those that fit any fact are PRED/^, tried with the keyed ones
		(define (intro-index env names lead)
			(fold
				(λ (m in)
					(lets ((t (env-thm env (cdr in))) (c (cdr (premises (list-ref t 4))))
							(k (intro-key (car c) (cdr c) (map binder-name (caddr t))))
							(k (if (and (eq? k (sym (car c) "/*")) (< (car in) lead)) (sym (car c) "/^") k)))
						(put m k (append (get m k '()) (list in)))))
				empty (zip cons (iota 0 1 (length names)) names)))

		# intros added to the option's, those in the environment: sx_sized of values ((bootstrap sx eval lemmas))
		# by structure, before any option's, as sx_isTSized would search every type T; then by Nats. A
		# node's sethood and size are 1 fact, sxe_ok, by the lemma of its constructor (ok-lemma)
		(define sized-first '(sxe_okSet sxe_okSized sxe_sized sxe_lsized sx_lsizedZ))
		(define sized-intros '(sx_natSized ws_natSet pZeroNat sxe_tb0Nat sxe_tb1Nat))

		(define (sx-eval-start env prefix . options)
			(let* ((o (if (pair? options) (car options) '()))
					(opt (λ (f) (let ((x (assq f o))) (if x (cdr x) '()))))
					(by-head (λ (names f) (fold (λ (m n) (put m (lhs-head env n) (f n))) empty names))))
				(for-each (λ (n) (if (not (env-thm env n)) (error "sx-eval: no theorem" n))) (append (opt 'intros) (opt 'equations) (opt 'congs)))
				(list->ff
					(list (cons 'env env) (cons 'prefix prefix) (cons 'n 0) (cons 'out '())
						(cons 'csyms (fold (λ (m n) (let ((s (ctor-sym env n))) (if s (put m n s) m))) empty (cadr (env-names env))))
						(cons 'sdefs (fold (λ (m n) (if (sym-def? env n) (put m n #t) m)) empty (cadr (env-names env))))
						(cons 'intros
							(let ((have (λ (ns) (filter (λ (n) (and (env-thm env n) (not (memq n (opt 'intros))))) ns))))
								(intro-index env (append (have sized-first) (opt 'intros) (have sized-intros)) (length (have sized-first)))))
						(cons 'ctors (opt 'ctors))
						(cons 'by-value (opt 'by-value))
						(cons 'rules (by-lhs (map (λ (n) (rule-of env n)) (opt 'rules))))
						(cons 'nerules (by-lhs (map (λ (n) (rule-of env n)) (opt 'nes))))
						(cons 'eqs (by-head (opt 'equations) (λ (n) n)))
						(cons 'congs
							(by-head (opt 'congs)
								(λ (n)
									(let ((h (lhs-head env n)))
										(cond
											((cong-form env h n) => (λ (f) (list f n)))
											((part-form env h n) => (λ (is) (list 'part n is)))
											(else (error "sx-eval: no congruence:" n)))))))
						(cons 'calls empty) (cons 'nes empty) (cons 'facts empty) (cons 'vals empty) (cons 'vnames empty)
						(cons 'ifs 0) (cons 'evals 0)
						(cons 'progress (let ((x (assq 'progress o))) (and x (cdr x))))))))

		# option (progress . N): every N evaluations the counts and the most applied heads to stderr; reports only
		(define (report st)
			(let ((n (get st 'progress #f)) (k (get st 'evals 0)))
				(if (and n (= 0 (remainder k n)))
					(debug-print "sx-eval: " k " evals, " (get st 'n 0) " helpers, " (get st 'ifs 0) " ifs; "
						(let ((top (λ (f) (let ((xs (sort (λ (a b) (> (cdr a) (cdr b))) (ff->list (get st f empty))))) (if (> (length xs) 24) (take xs 24) xs)))))
							(list 'applied (top 'applies) 'computed (top 'computed)))))
				st))

		(define (env-of st) (get st 'env #f))

		# a name of none of the environment's declarations, such as an import's helper of the same prefix
		(define (fresh st tag)
			(let loop ((n (get st 'n 0)))
				(let ((name (sym (get st 'prefix #f) "_" tag n)) (env (env-of st)))
					(if (or (env-term env name) (env-thm env name) (memq name (get st 'reserved '())))
						(loop (+ n 1))
						(values name (put st 'n (+ n 1)))))))

		# helpers of a piece of sx-eval-stream
		(define piece 16384)

		# st once the consumer of a stream wants more than the helpers so far, when they make a piece. Not in a
		# case lemma being made (held), as the state before it may be taken up again
		(define (hand-over st)
			(if (and (get st 'to #f) (not (get st 'held #f)) (>= (get st 'nout 0) piece))
				(call/cc
					(λ (go-on)
						((get st 'to #f)
							(append (reverse (get st 'out '()))
								(λ () (call/cc (λ (to) (go-on (put (put (put st 'out '()) 'nout 0) 'to to)))))))))
				st))

		(define (declare st x)
			(hand-over (put (put st 'out (cons x (get st 'out '()))) 'nout (+ 1 (get st 'nout 0)))))

		(define (emit st vis name args hyps concl proof)
			(declare st (list vis (list 'theorem name args hyps concl) proof)))

		(define (memo st table k) (get (get st table empty) k #f))
		(define (remember st table k v) (put st table (put (get st table empty) k v)))
		(define (bump st field) (put st field (+ 1 (get st field 0))))

		(define (sx-eval-decls st) (reverse (get st 'out '())))

		# f takes a state as of sx-eval-start and gives (values DECLS ST)
		(define (sx-eval-stream env prefix options f)
			(call/cc
				(λ (to)
					(lets ((decls st (f (put (sx-eval-start env prefix options) 'to to))))
						((get st 'to #f) (append (sx-eval-decls st) decls))))))

		(define (sx-eval-stats st)
			(append (map (λ (f) (cons f (get st f 0))) '(n ifs evals))
				(list (cons 'applies (sort (λ (a b) (> (cdr a) (cdr b))) (ff->list (get st 'applies empty)))))))

		# --Values: a compound value is (PREFIX_vN), a local def made once per value, so that statements
		# and the values in them stay small; a nullary constructor and a symbol stand as they are

		(define (view st v) (or (and (pair? v) (memo st 'vals (car v))) v))
		(define sx-eval-view view)

		# ctor-sym and sym-def?, of the tables made at the start
		(define (csym st h) (get (get st 'csyms empty) h #f))
		(define (sdef? st h) (get (get st 'sdefs empty) h #f))

		# a constructor: of the encoding, or named in the option ctors
		(define (ctor? st h) (or (and (csym st h) #t) (and (memq h (get st 'ctors '())) #t)))

		(define (value? st e)
			(and (pair? e) (null? (cdr e)) (symbol? (car e))
				(or (memo st 'vals (car e)) (sdef? st (car e)) (ctor? st (car e)))))

		# the variables of a case lemma being made (svars) stand for values; a term with one is not ground
		(define (svar? st e) (and (symbol? e) (memq e (get st 'svars '())) #t))

		# st marked when a case lemma being made leaves t open on a variable of its shape (Yi, not a
		# call's Zi): the shape is too shallow
		(define (y-in? st t)
			(if (pair? t)
				(any (λ (x) (y-in? st x)) (cdr t))
				(and (svar? st t) (eq? (string-ref (symbol->string t) 0) #\Y))))

		(define (open-on st t) (if (y-in? st t) (put st 'shallow #t) st))
		(define (ground? st e) (if (pair? e) (all (λ (x) (ground? st x)) (cdr e)) (not (svar? st e))))

		# the node of v, a ground value of a constructor applied to some: its def's body or v kept a term
		(define (compound st v)
			(and (pair? v) (or (memo st 'vals (car v)) (and (pair? (cdr v)) (ctor? st (car v)) (ground? st v) v))))

		# a constructor over values that are not all ground is a tree, without a def
		# keyed by symbol and arity: constructors of the same body make the same value
		(define (vkey st h vs) (let ((s (csym st h))) (key (cons (if s (sym s "/" (length vs)) h) vs))))

		# whether term p has fewer than n nodes
		(define (small? p n)
			(let loop ((ps (list p)) (n n))
				(cond
					((null? ps) #t)
					((<= n 0) #f)
					((pair? (car ps)) (loop (append (car ps) (cdr ps)) (- n 1)))
					(else (loop (cdr ps) n)))))

		# a value of fewer nodes stays a term, a batch of steps over it proved without a def
		(define value-inline 24)

		# a nullary constructor, or the head of a value kept a term, is the first one met of its symbol
		# and arity, so that values of 2 such are 1
		(define (intern st h vs)
			(cond
				((null? vs)
					(let* ((s (csym st h)) (m (and s (memo st 'nulls s))))
						(cond (m (values m st)) (s (values (list h) (remember st 'nulls s (list h)))) (else (values (list h) st)))))
				((not (all (λ (x) (ground? st x)) vs)) (values (cons h vs) st))
				(else
					(lets ((s (csym st h)) (hk (and s (sym s "/" (length vs))))
							(h st (cond ((and hk (memo st 'heads hk)) => (λ (h) (values h st))) (hk (values h (remember st 'heads hk h))) (else (values h st))))
							(n (cons h vs)))
						(if (small? n value-inline)
							(values n st)
							(lets ((k (vkey st h vs)) (m (memo st 'vnames k)))
								(if m
									(values m st)
									(lets ((name st (fresh st "v")) (v (list name))
											(st (declare st (list 'local (list 'def name '() '(class ()) '() n) #f))))
										(values v (remember (remember st 'vals name n) 'vnames k v))))))))))

		# e is constructors over values
		(define (tree? st e)
			(or (svar? st e)
				(and (pair? e) (or (value? st e) (and (ctor? st (car e)) (all (λ (x) (tree? st x)) (cdr e)))))))

		(define (null-ctor? st e) (and (pair? e) (null? (cdr e)) (ctor? st (car e))))

		(define (intern-tree st e)
			(cond
				((null-ctor? st e) (intern st (car e) '()))
				((or (svar? st e) (value? st e)) (values e st))
				(else (lets ((vs st (gather st intern-tree (cdr e)))) (intern st (car e) vs)))))

		# a nullary def whose body is a constructor
		(define (lit-def? st e)
			(and (pair? e) (null? (cdr e)) (not (ctor? st (car e))) (not (sdef? st (car e)))
				(let ((d (def-of (env-of st) (car e))))
					(and (open-body? d) (null? (def-args d)) (pair? (def-value d)) (ctor? st (car (def-value d)))))))

		# (values VALUE ST): lit-def e, its body constructors over values and such defs, adopted as the
		# value of its body, VALUE e, so that a literal named in parts costs no theorem; VALUE #false if not
		(define adopt
			(let ()
				(define (adopt st e)
					(lets ((b (def-value (def-of (env-of st) (car e)))) (vs st (gather st lit (cdr b))))
						(cond
							((null? vs) (intern st (car b) '()))
							((not (all (λ (x) x) vs)) (values #f st))
							# small, the term intern makes, not e, so that 1 value has 1 form
							((small? (cons (car b) vs) value-inline) (intern st (car b) vs))
							((memo st 'vnames (vkey st (car b) vs)) => (λ (m) (values m st)))
							(else (values e (remember (remember st 'vals (car e) (cons (car b) vs)) 'vnames (vkey st (car b) vs) e))))))

				(define (lit st x)
					(cond
						((value? st x) (values x st))
						((lit-def? st x) (adopt st x))
						((and (pair? x) (ctor? st (car x)))
							(lets ((vs st (gather st lit (cdr x)))) (if (all (λ (v) v) vs) (intern st (car x) vs) (values #f st))))
						(else (values #f st))))

				adopt))

		# the depth of e above the values in it
		(define (lit-depth st e)
			(if (or (not (pair? e)) (value? st e)) 0 (+ 1 (fold (λ (m x) (max m (lit-depth st x))) 0 (cdr e)))))

		# v as a term of constructors, every value name the evaluator made or adopted expanded
		(define (tree st v) (let ((n (view st v))) (cons (car n) (map (λ (x) (tree st x)) (cdr n)))))
		(define sx-eval-tree tree)

		# s extended so that p is e, a value in e seen through its def
		(define (match-pat st p e s vars)
			(cond
				((not s) #f)
				((and (symbol? p) (memq p vars))
					(let ((b (assq p s))) (if b (and (equal? (cdr b) e) s) (cons (cons p e) s))))
				((symbol? p) (and (eq? p e) s))
				((not (pair? e)) #f)
				(else
					(let* ((e (if (value? st e) (view st e) e)) (d (def-of (env-of st) (car e))))
						(cond
							((and (eq? (car p) (car e)) (= (length p) (length e)))
								(fold (λ (s pq) (match-pat st (car pq) (cdr pq) s vars)) s (zip cons (cdr p) (cdr e))))
							# a constructor or symbol matches as its body, sx_node S L or a numeral
							((and (not (eq? (car p) (car e))) (or (ctor? st (car e)) (sdef? st (car e))) (open-body? d))
								(match-pat st p (subst (def-value d) (zip cons (def-args d) (cdr e))) s vars))
							(else #f))))))

		# --Proofs: #false when both sides are the same up to unfolding defs, which unification sees

		(define (tr p q) (cond ((not p) q) ((not q) p) (else (list 'mEqTr p q))))

		# a call's proof of fewer nodes is inlined at its first 2 uses: the calls it makes, inlined too, are a
		# batch proved in the theorem that first holds more, far below mm0-c's 65536 heap per declaration
		(define call-inline 1024)
		# and one of fewer nodes at every use, as a theorem costs more than its copies
		(define call-copy 32)

		(define (refl sort) (if (eq? sort 'wff) 'Lbiid 'mEqId))

		# --Congruence

		(define base-rules '((wceq inf sxe_eqCong) (wn inf noteqi) (wa imp aneq) (or inf oreqi)))

		# (values PROOF ST), PROOF of H A.. = H B.. from ps, of A1 = B1 .. or #false each
		(define cong
			(let ()
				# (FORM NAME), FORM imp or inf
				(define (cong-rule st h ps)
					(let ((env (env-of st)) (eqn (sym h "Eq")) (ceq (sym h "_eq")) (cn (sym h "_cong")))
						(cond
							((assq h base-rules) => (λ (r) (values (cdr r) st)))
							((memo st 'congs h) => (λ (r) (values r st)))
							((cong-form env h eqn) => (λ (f) (values (list f eqn) st)))
							((cong-form env h ceq) => (λ (f) (values (list f ceq) st)))
							((cong-form env h cn) => (λ (f) (values (list f cn) st)))
							((def-of env h) (make-cong st h (filter (λ (i) (list-ref ps i)) (iota 0 1 (length ps)))))
							(else (error "sx-eval: no congruence for" h)))))

				(define (cong st h ps)
					(if (all not ps)
						(values #f st)
						(lets ((r st (cong-rule st h ps)) (args (zip (λ (p s) (or p (refl s))) ps (arg-sorts (env-of st) h))))
							(case (car r)
								((inf) (values (cons (cadr r) args) st))
								((pinf) (values (cons (cadr r) (map (λ (i) (list-ref args i)) (caddr r))) st))
								# only the arguments it varies; the others must be unchanged
								((part)
									(if (any (λ (i) (and (list-ref ps i) (not (memv i (caddr r))))) (iota 0 1 (length ps)))
										(error "sx-eval: congruence" (cadr r) "keeps an argument that changes" h)
										(values (proofs-of (cadr r) '() (map (λ (i) (list-ref args i)) (caddr r))) st)))
								(else (values (proofs-of (cadr r) '() args) st))))))

				# the congruence of t, its variables those of vp: ((X . PROOF) ...)
				(define (body-cong st t vp)
					(if (symbol? t)
						(values (let ((b (assq t vp))) (if b (cdr b) (error "sx-eval: a dummy in a body:" t))) st)
						(lets ((ps st (gather st (λ (st x) (body-cong st x vp)) (cdr t)))) (cong st (car t) ps))))

				# PREFIX_kN: (hi: Ai = Bi) for i in vary : H A.. = H A'.., A' A with Bi at i, by H's body; once
				# per H and vary
				(define (make-cong st h vary)
					(lets ((env (env-of st)) (d (def-of env h)) (k (fold (λ (s i) (sym s "/" i)) h vary)))
						(cond
							((memo st 'pcongs k) => (λ (r) (values r st)))
							((not (open-body? d)) (error "sx-eval: no body without dummies for the congruence of" h))
							(else
								(lets ((n (length (def-args d))) (sorts (arg-sorts env h))
										(names (λ (x) (map (λ (i) (sym x i)) (iota 1 1 (+ n 1)))))
										(as (names "A")) (bs (names "B")) (hs (names "h"))
										(at (λ (i) (memv i vary)))
										(bs2 (map (λ (i) (if (at i) (list-ref bs i) (list-ref as i))) (iota 0 1 n)))
										(rel (λ (s) (if (eq? s 'wff) 'wb 'wceq)))
										(p st (body-cong st (def-value d) (zip (λ (a i) (cons a (and (at i) (list-ref hs i)))) (def-args d) (iota 0 1 n))))
										(name st (fresh st "k"))
										(rule (list 'pinf name vary)))
									(values rule
										(remember
											(emit st 'local name
												(append (zip (λ (a s) (list 'reg a s '())) as sorts)
													(map (λ (i) (list 'reg (list-ref bs i) (list-ref sorts i) '())) vary))
												(map (λ (i) (list (list-ref hs i) (list (rel (list-ref sorts i)) (list-ref as i) (list-ref bs i)))) vary)
												(list (rel (ret-sort env h)) (cons h as) (cons h bs2))
												(or p (refl (ret-sort env h))))
											'pcongs k rule)))))))

				cong))

		# deeper literals than bridge-depth are tied to their values by theorems: a literal met twice in a
		# declaration has its conversion shared, and mm0-c's stack holds each level of shared ones. Each of
		# those theorems takes apart bridge-chunk levels of it, as mm0-c's heap holds each of them
		# (at most 45833 of its 65536 entries for the 19027 octets of the SX compiler's own Core)
		(define bridge-depth 256)
		(define bridge-chunk 8192)

		# (values PROOF ST): PROOF of e = v for closed e that unfolds to v, #false when e is shallow
		(define bridge
			(let ()
				(define (bridge st e v)
					(if (or (not (ground? st e)) (<= (lit-depth st e) bridge-depth)) (values #f st) (link st e v 0)))

				# PREFIX_bN: e = v when d is 0, else congruence, d levels left
				(define (link st e v d)
					(cond
						((or (equal? e v) (value? st e)) (values #f st))
						((> d 0)
							(lets ((ps st (gather st (λ (st ev) (link st (car ev) (cdr ev) (- d 1))) (zip cons (cdr e) (cdr (view st v))))))
								(cong st (car e) ps)))
						((memo st 'bridges (key e)) => (λ (n) (values n st)))
						(else
							(lets ((p st (link st e v bridge-chunk)) (name st (fresh st "b")))
								(values name (remember (emit st 'local name '() '() (list 'wceq e v) (or p 'mEqId)) 'bridges (key e) name))))))

				bridge))

		# --Evaluation

		(define (sym-tail s) (let ((x (symbol->string s))) (substring x 4 (string-length x))))

		# (values PROOF ST), PROOF of ~ sym_S = sym_T: sym_S_ne_T of the encoding, else PREFIX_nN
		(define (ne-sym st s t)
			(let* ((env (env-of st)) (fwd (sym s "_ne_" (sym-tail t))) (bwd (sym t "_ne_" (sym-tail s))) (k (sym s " " t)))
				(cond
					((env-thm env fwd) (values fwd st))
					((env-thm env bwd) (values (list 'sxn_necom bwd) st))
					((memo st 'nes k) => (λ (n) (values n st)))
					(else
						(lets ((name st (fresh st "n")))
							(values name
								(remember
									(emit st 'local name '() '() (list 'wn (list 'wceq (list s) (list t)))
										(sx-num-ne (def-value (def-of env s)) (def-value (def-of env t))))
									'nes k name)))))))

		# a and b the same value: equal, or nullary constructors of one symbol
		(define (same? st a b)
			(or (equal? a b)
				(and (pair? a) (pair? b) (null? (cdr a)) (null? (cdr b))
					(let ((s (csym st (car a)))) (and s (eq? s (csym st (car b))))))
				# a value as its def and as a term
				(let ((m (compound st a)) (n (compound st b)))
					(and m n (= (length m) (length n))
						(or (eq? (car m) (car n)) (let ((s (csym st (car m)))) (and s (eq? s (csym st (car n))))))
						(all (λ (xy) (same? st (car xy) (cdr xy))) (zip cons (cdr m) (cdr n)))))))

		# (values ARGS SUBST): the shape of values vs d constructors deep, the values below as fresh
		# variables Y1 .., and the values those stand for
		(define (shape-at st v d i s)
			(let ((n (compound st v)))
				(cond
					((= d 0) (let ((y (sym "Y" i))) (values y (+ i 1) (cons (cons y v) s))))
					((not n) (values v i s))
					(else
						(let loop ((xs (cdr n)) (i i) (s s) (ts '()))
							(if (null? xs)
								(values (cons (car n) (reverse ts)) i s)
								(lets ((t i s (shape-at st (car xs) (- d 1) i s))) (loop (cdr xs) i s (cons t ts)))))))))

		(define (shape-of st vs d)
			(let loop ((vs vs) (i 1) (shape '()) (s '()))
				(if (null? vs)
					(values (reverse shape) (reverse s))
					(lets ((t i s (shape-at st (car vs) d i s))) (loop (cdr vs) i (cons t shape) s)))))

		# the equation of H: given in the option equations, else H_eq unless it is a congruence
		(define (equation st h)
			(or (memo st 'eqs h)
				(let ((eqn (sym h "_eq"))) (and (env-thm (env-of st) eqn) (not (imp-rule? (env-of st) h eqn)) eqn))))

		# a nullary term, or def that cannot be unfolded or whose body's head is no constructor, def without
		# dummies or function with an equation, such as a graph: passed on as it is
		(define (opaque? st e)
			(and (null? (cdr e)) (not (ctor? st (car e)))
				(let ((d (env-term (env-of st) (car e)))
						(callable? (λ (h) (or (memq h '(ws_if sx_head)) (arg-index h) (ctor? st h) (open-body? (def-of (env-of st) h)) (equation st h)))))
					(and d (null? (caddr d))
						(or (eq? (car d) 'term) (not (open-body? d))
							# a def of a nullary term is opened to it
							(let ((b (def-value d))) (and (pair? b) (pair? (cdr b)) (not (callable? (car b))))))))))

		# (values NAME HYPS PREMISES BODY): H vs = BODY by equation NAME under its hypotheses and
		# premises, or by unfolding def H, NAME #false
		(define (unfold-at st h vs)
			(let* ((env (env-of st)) (eqn (equation st h)) (t (and eqn (env-thm env eqn))))
				(if t
					(lets ((r (premises (list-ref t 4))) (c (cdr r)) (lhs (cadr c)))
						(if (not (and (eq? (car c) 'wceq) (pair? lhs) (eq? (car lhs) h) (all symbol? (cdr lhs)) (= (length (cdr lhs)) (length vs))))
							(error "sx-eval: not H X.. = R:" eqn))
						(let ((s (zip cons (cdr lhs) vs)))
							(values eqn (map (λ (h) (subst (cadr h) s)) (cadddr t)) (map (λ (p) (subst p s)) (car r)) (subst (caddr c) s))))
					(let ((d (def-of env h)))
						(if (not (open-body? d)) (error "sx-eval: no equation and no body without dummies for" h))
						(values #f '() '() (subst (def-value d) (zip cons (def-args d) vs)))))))

		# (values IS ST): the positions of the parameters of def h, a body without dummies and no equation, that
		# occur only in the branches of a ws_if of it; '() for any other head
		(define (lazy-of st h)
			(let ((m (memo st 'lazy h)))
				(if m
					(values m st)
					(let* ((d (and (not (ctor? st h)) (not (equation st h)) (def-of (env-of st) h)))
							(is (if (and d (open-body? d))
									(let* ((xs (def-args d))
											(strict (let walk ((t (def-value d)) (in #f) (acc '()))
														(cond
															((symbol? t) (if (and (not in) (memq t xs)) (cons t acc) acc))
															((not (pair? t)) acc)
															((and (eq? (car t) 'ws_if) (= (length t) 4))
																(walk (cadddr t) #t (walk (caddr t) #t (walk (cadr t) in acc))))
															(else (fold (λ (acc x) (walk x in acc)) acc (cdr t)))))))
										(filter (λ (i) (not (memq (list-ref xs i) strict))) (iota 0 1 (length xs))))
									'())))
						(values is (remember st 'lazy h is))))))

		# (values PROOF ST), PROOF of ~ a = b, or #false when a and b are not values known to differ;
		# PREFIX_nN once per pair of ground values. facts is all-facts of sx-eval, kept out of its group
		# as the compile time of a group grows faster than its size
		(define ne
			(let ()
				(define (ne st a b facts)
					(let* ((env (env-of st)) (a (view st a)) (b (view st b))
							(sa (and (pair? a) (csym st (car a)))) (sb (and (pair? b) (csym st (car b)))))
						(cond
							((and (pair? a) (pair? b) (sdef? st (car a)) (sdef? st (car b)))
								(if (eq? (car a) (car b)) (values #f st) (ne-sym st (car a) (car b))))
							((and sa sb (not (eq? sa sb))) (lets ((n st (ne-sym st sa sb))) (values (list 'sx_nodeNeHead n) st)))
							((and (or sa sb) (not (and sa sb))) (values #f st))
							((not (and (ground? st a) (ground? st b))) (ne-of st a b sa facts))
							((memo st 'nes (key (list a b))) => (λ (n) (values n st)))
							(else
								(lets ((p st (ne-of st a b sa facts)))
									(if (not p)
										(values #f st)
										(lets ((name st (fresh st "n")))
											(values name (remember (emit st 'local name '() '() (list 'wn (list 'wceq a b)) p) 'nes (key (list a b)) name)))))))))

				(define (ne-of st a b sa facts) (if sa (ne-args st a b facts) (by-nes st a b facts)))

				# ~ a = b by the first inequality rule of the option nes whose sides match a and b, else b and a
				(define (by-nes st a b facts)
					(lets ((p st (first-ne st a b facts)))
						(if p
							(values p st)
							(lets ((q st (first-ne st b a facts))) (values (and q (list 'sxn_necom q)) st)))))

				(define (first-ne st a b facts)
					(let loop ((rs (if (pair? a) (get (get st 'nerules empty) (car a) '()) '())))
						(if (null? rs)
							(values #f st)
							(lets ((p st (ne-rule st (car rs) a b facts))) (if p (values p st) (loop (cdr rs)))))))

				(define (ne-rule st r a b facts)
					(lets ((l (list-ref r 4)) (r2 (list-ref r 5))
							(s (and (pair? a) (pair? b) (pair? l) (pair? r2) (eq? (car l) (car a)) (eq? (car r2) (car b))
								(match-pat st l a '() (cadr r))))
							(s (and s (match-pat st r2 b s (cadr r)))))
						(if (not s)
							(values #f st)
							(lets ((n (length (list-ref r 2)))
									(ps st (facts st (map (λ (p) (subst p s)) (append (list-ref r 2) (list-ref r 3))))))
								(values (and ps (proofs-of (car r) (take ps n) (drop ps n))) st)))))

				# ~ a = b for nodes of the same symbol, by the first argument where they differ or by their arities
				(define (ne-args st a b facts)
					(let loop ((xs (cdr a)) (ys (cdr b)) (wrap (λ (p) (list 'sxe_neNode p))))
						(cond
							((and (null? xs) (null? ys)) (values #f st))
							((null? xs) (values (wrap '(sxn_necom ws_prNe)) st))
							((null? ys) (values (wrap 'ws_prNe) st))
							((same? st (car xs) (car ys)) (loop (cdr xs) (cdr ys) (λ (p) (wrap (list 'sxe_neCdr p)))))
							(else (lets ((n st (ne st (car xs) (car ys) facts))) (values (and n (wrap (list 'sxe_neCar n))) st))))))

				ne))

		# (values R PROOF ST) by the first of the rules that matches e as it is, else (values #f #f ST)
		(define rewrite
			(let ()
				(define (rewrite st e facts)
					(let loop ((rs (get (get st 'rules empty) (car e) '())))
						(if (null? rs)
							(values #f #f st)
							(lets ((p r st (by-rule st (car rs) e facts)))
								(if r (values r p st) (loop (cdr rs)))))))

				# (values PROOF R ST) when rule r (rule-of) proves e = R, its premises proved; R #false if not
				(define (by-rule st r e facts)
					(lets ((l (list-ref r 4))
							(s (and (pair? l) (eq? (car l) (car e)) (match-pat st l e '() (cadr r)))))
						(if (not s)
							(values #f #f st)
							(lets ((n (length (list-ref r 2)))
									(ps st (facts st (map (λ (p) (subst p s)) (append (list-ref r 2) (list-ref r 3))))))
								(if ps
									(values (and (car r) (proofs-of (car r) (take ps n) (drop ps n))) (subst (list-ref r 5) s) st)
									(values #f #f st))))))

				rewrite))

		# the names of the intros that may conclude w: in their order those of PRED/^ and those keyed by an
		# argument of w, its head or that head's body when it is a constructor or symbol; then those of PRED/*
		(define (intros-for st w)
			(lets ((idx (get st 'intros empty)) (env (env-of st))
					(heads
						(λ (x)
							(lets ((a (if (pair? x) (view st x) x))
									(d (and (pair? a) (or (ctor? st (car a)) (sdef? st (car a))) (def-of env (car a))))
									(b (and (open-body? d) (pair? (def-value d)) (car (def-value d)))))
								(cond ((not (pair? a)) '()) ((and b (not (eq? b (car a)))) (list (car a) b)) (else (list (car a)))))))
					(keyed
						(let loop ((as (cdr w)) (i 0) (acc '()))
							(if (null? as)
								acc
								(loop (cdr as) (+ i 1) (append acc (apply append (map (λ (h) (get idx (sym (car w) "/" i "/" h) '())) (heads (car as)))))))))
					(order (λ (ins) (map cdr (sort (λ (x y) (< (car x) (car y))) ins)))))
				(append (order (append (get idx (sym (car w) "/^") '()) keyed)) (order (get idx (sym (car w) "/*") '())))))

		# (values PROOF ST) of fact w by the first intro rule whose premises have proofs, PROOF #false if none
		(define (by-intros st w facts)
			(let loop ((rs (intros-for st w)) (st st))
				(if (null? rs)
					(values #f st)
					(lets ((t (env-thm (env-of st) (car rs))) (r (premises (list-ref t 4)))
							(s (match-pat st (cdr r) w '() (map binder-name (caddr t)))))
						(if (not s)
							(loop (cdr rs) st)
							(lets ((hs (map (λ (h) (subst (cadr h) s)) (cadddr t)))
									(ps st (facts st (append hs (map (λ (p) (subst p s)) (car r))))))
								(if ps
									(values (proofs-of (car rs) (take ps (length hs)) (drop ps (length hs))) st)
									(loop (cdr rs) st))))))))

		# PREFIX_oN (ai: sxe_ok Ai) ..: sxe_ok (C A1 ..), made once per symbol and arity, for value n = C X1 ..
		(define (ok-lemma st n facts)
			(lets ((s (csym st (car n))) (as (cdr n)) (k (sym s "/" (length as))))
				(cond
					((memo st 'oks k) => (λ (o) (values o st)))
					(else
						(lets ((names (λ (x) (map (λ (i) (sym x i)) (iota 1 1 (+ 1 (length as)))))) (xs (names "A")) (hs (names "a"))
								(ps st (facts st (list (list 'ws_isSet (list s))))) (name st (fresh st "o")))
							(values name
								(remember
									(emit st 'local name (map (λ (x) (list 'reg x 'class '())) xs)
										(zip (λ (h x) (list h (list 'sxe_ok x))) hs xs) (list 'sxe_ok (cons (car n) xs))
										(ilist (sym "sxe_ok" (length as)) (car ps) hs))
									'oks k name)))))))

		# (values PROOF ST) of fact w: sxe_ok of a constructor by its lemma, any other by the intros
		(define (by-structure st w facts)
			(let ((n (and (eq? (car w) 'sxe_ok) (view st (cadr w)))))
				(if (and (pair? n) (csym st (car n)) (env-thm (env-of st) (sym "sxe_ok" (length (cdr n)))))
					(lets ((ps st (facts st (map (λ (x) (list 'sxe_ok x)) (cdr n)))))
						(if ps
							(lets ((o st (ok-lemma st n facts))) (values (if (null? ps) o (cons o ps)) st))
							(values #f st)))
					(by-intros st w facts))))

		# a fact's proof of fewer nodes is inlined at each use, copied rather than declared; so is any on
		# values without defs, which are small
		(define fact-inline 8)
		(define (inline-fact? st w p) (or (small? p fact-inline) (all (λ (x) (not (and (pair? x) (memo st 'vals (car x))))) (cdr w))))

		(define (emit-fact st k w p)
			(lets ((name st (fresh st "f"))) (values name (remember (emit st 'local name '() '() w p) 'facts k name))))

		# in a case lemma being made, its hypothesis ai: w
		(define (hyp st w)
			(let* ((zs (get st 'zfacts '())) (b (assoc w zs)) (a (sym "a" (+ 1 (length zs)))))
				(if b (values (cadr b) st) (values a (put st 'zfacts (append zs (list (list w a))))))))

		# the constructor terms among the arguments TS of a case lemma being made, packs looked through; a
		# fact on 1 of them is 1 hypothesis, whatever its parts
		(define (roots-of st ts)
			(fold
				(λ (acc t)
					(cond
						((or (not (pair? t)) (null? (cdr t))) acc)
						((csym st (car t)) (append acc (list t)))
						((eq? (car t) 'ws_pr) (append acc (roots-of st (cdr t))))
						(else acc)))
				'() ts))

		# (X T K): X is argument K of T, for each X below T
		(define (parts-of t)
			(if (and (pair? t) (pair? (cdr t)))
				(fold append (zip (λ (x k) (list x t k)) (cdr t) (iota 1 1 (length t))) (map parts-of (cdr t)))
				'()))

		(define (part-proof k p) (list 'sxe_lokHead (fold (λ (p i) (list 'sxe_lokTail p)) (list 'sxe_okArgs p) (iota 1 1 k))))

		# ~ x = y on variables of a case lemma and values, some variable
		(define (var-ne? st w)
			(and (eq? (car w) 'wn) (eq? (car (cadr w)) 'wceq)
				(let ((xs (cdr (cadr w))))
					(and (all (λ (x) (or (svar? st x) (ground? st x))) xs) (any (λ (x) (svar? st x)) xs)))))

		# (values PROOF ST) of fact w on values: by an intro rule, inlined as a call's proof is, else
		# PREFIX_fN once when closed; in a case lemma being made, on its variables, its hypothesis ai when no
		# rule proves it
		(define (fact-on st w facts)
			(lets ((args st (gather st (λ (st x) (if (tree? st x) (intern-tree st x) (values x st))) (cdr w)))
					(w (cons (car w) args)) (k (key w)) (closed (ground? st w)) (m (and closed (memo st 'facts k))))
				(cond
					((equal? m '(none)) (values #f st))
					((and m (pair? m)) (values (cadr m) st))
					(m (values m st))
					((assoc w (get st 'zfacts '())) => (λ (b) (values (cadr b) st)))
					((and (eq? (car w) 'sxe_ok) (assoc (car args) (get st 'parts '()))) =>
						(λ (b) (lets ((p st (fact-on st (list 'sxe_ok (cadr b)) facts))) (values (and p (part-proof (caddr b) p)) st))))
					# on bare variables and whole arguments the fact itself: an intro would assume its premises,
					# which may be false. Sethood and size are left to sxe_ok
					((and (pair? args) (all (λ (x) (or (svar? st x) (member x (get st 'roots '())))) args)
							(not (and (memq (car w) '(ws_isSet sx_sized)) (or (pair? (car args)) (assoc (car args) (get st 'parts '()))))))
						(hyp st w))
					# a fact its own search needs (intros that conclude each other) is cut there, and a failure
					# below a cut not remembered
					((get (get st 'pending empty) k #f) (values #f (put st 'cut #t)))
					(else
						(lets ((pend (get st 'pending empty)) (cut0 (get st 'cut #f))
								(p st (by-structure (put (put st 'pending (put pend k #t)) 'cut #f) w facts))
								(cut (get st 'cut #f))
								(st (put (put st 'pending pend) 'cut (or cut0 cut))))
							(cond
								((and p closed (inline-fact? st w p)) (values p (remember st 'facts k (list 'inline p))))
								((and p closed) (emit-fact st k w p))
								(p (values p st))
								((and (not closed) (all (λ (x) (or (svar? st x) (ground? st x))) args)) (hyp st w))
								# a closed fact no intro proves is not searched again
								((and closed (not cut)) (values #f (remember st 'facts k '(none))))
								(else (values #f st))))))))

		(define sx-eval+condition
			(let ()
				(define (sx-eval st e)
					(let ((env (env-of st)) (st (report (bump st 'evals))))
						(cond
							((svar? st e) (values e #f st))
							((not (pair? e)) (error "sx-eval: a variable in a closed term:" e))
							((null-ctor? st e) (lets ((v st (intern st (car e) '()))) (values v #f st)))
							((or (value? st e) (opaque? st e)) (values e #f st))
							((lit-def? st e) (lets ((v st (adopt st e))) (if v (values v #f st) (apply-head st e))))
							((tree? st e) (lets ((v st (intern-tree st e)) (p st (bridge st e v))) (values v p st)))
							((eq? (car e) 'ws_if)
								(lets ((b pc st (decide st (cadr e))))
									(if (eq? b 'unknown)
										(values e #f st)
										(lets ((v q st (sx-eval (bump st 'ifs) (if b (caddr e) (cadddr e)))))
											(values v (tr (list (if b 'sxe_ifT 'sxe_ifF) pc) q) st)))))
							((or (eq? (car e) 'sx_head) (arg-index (car e))) (project st e))
							(else (by-rules st e)))))

				# e by a rule for it as it is, else by its head. A large proof is PREFIX_cN: e = VALUE; of rules with
				# premises, on values, any is kept as a call's is. The arguments of a function of the option
				# by-value come first, so that each step of its recursion is on values
				(define (by-rules st e)
					(if (and (memq (car e) (get st 'by-value '())) (ground? st e) (not (all (λ (x) (tree? st x)) (cdr e))))
						(lets ((vps st (gather st (λ (st x) (lets ((v p st (sx-eval st x))) (values (cons v p) st))) (cdr e)))
								(c st (cong st (car e) (map cdr vps)))
								(v p st (rules-first st (cons (car e) (map car vps)))))
							(values v (tr c p) st))
						(rules-first st e)))

				(define (rules-first st e)
					(lets ((k (and (any (λ (r) (or (pair? (list-ref r 2)) (pair? (list-ref r 3)))) (get (get st 'rules empty) (car e) '()))
								(all (λ (x) (and (tree? st x) (ground? st x))) (cdr e)) (key e)))
							(m (and k (memo st 'calls k))))
						(if m
							(recall st k e m)
							(lets ((r pr st (rewrite st e all-facts)))
								(if (not r)
									(apply-head st e)
									(lets ((v q st (sx-eval st r)) (p (tr pr q)))
										(cond
											((not p) (values v p st))
											((and (not (small? p call-inline)) (ground? st e)) (emit-call st (or k (key e)) e v p))
											(k (values v p (remember st 'calls k (list 'inline p v))))
											(else (values v p st)))))))))

				# (values VALUE PROOF ST) of e, of key k, proved before as m: a theorem at the third use, never of a
				# proof under call-copy nodes
				(define (recall st k e m)
					(if (memq (car m) '(inline again))
						(lets ((p (cadr m)) (v (caddr m)))
							(cond
								((small? p call-copy) (values v p st))
								((eq? (car m) 'inline) (values v p (remember st 'calls k (cons 'again (cdr m)))))
								(else (emit-call st k e v p))))
						(values (cdr m) (car m) st)))

				(define (apply-head st e)
					(lets ((h (car e)) (st (remember st 'applies h (+ 1 (or (memo st 'applies h) 0)))) (lz st (lazy-of st h)))
						(if (and (any (λ (i) (let ((x (list-ref (cdr e) i))) (and (pair? x) (pair? (cdr x)) (not (value? st x)) (not (opaque? st x))))) lz)
								(all (λ (i) (ground? st (list-ref (cdr e) i))) lz))
							(apply-lazy st e lz)
							(apply-strict st e '()))))

				# a def whose parameters at lz occur only in branches of its ws_if, called on ground values: those
				# arguments are not evaluated, the body is, so only the branch taken is; call by value would
				# evaluate both. On other values the call is strict, as case lemmas need it
				(define (apply-lazy st e lz)
					(lets ((h (car e)) (d (def-of (env-of st) h)) (ixs (zip cons (iota 0 1 (length (cdr e))) (cdr e)))
							(sps st (gather st (λ (st ix) (if (memv (car ix) lz) (values #f st) (lets ((v p st (sx-eval st (cdr ix)))) (values (cons v p) st)))) ixs))
							(vps (map (λ (q) (or (cdr q) (cons (cdar q) #f))) (zip cons ixs sps))))
						(if (not (all (λ (vp) (ground? st (car vp))) vps))
							(apply-strict st e sps)
							(lets ((c st (cong st h (map cdr vps))) (k (key (cons h (map car vps)))) (m (memo st 'lcalls k)))
								(if m
									(values (car m) (tr c (cdr m)) st)
									(lets ((w q st (sx-eval st (subst (def-value d) (zip cons (def-args d) (map car vps))))))
										(values w (tr c q) (remember st 'lcalls k (cons w q)))))))))

				# pre: per argument its (VALUE . PROOF) when already evaluated, else #false; '() for none
				(define (apply-strict st e pre)
					(lets ((h (car e))
							(vps st (gather st (λ (st xp) (if (cdr xp) (values (cdr xp) st) (lets ((v p st (sx-eval st (car xp)))) (values (cons v p) st))))
										(zip cons (cdr e) (if (null? pre) (map (λ (x) #f) (cdr e)) pre))))
							(vs (map car vps))
							(c st (cong st h (map cdr vps)))
							(r pr st (rewrite-again st h vps)))
						(cond
							((ctor? st h) (lets ((v st (intern st h vs))) (values v c st)))
							(r (lets ((w q st (sx-eval st r))) (values w (tr c (tr pr q)) st)))
							((all (λ (v) (ground? st v)) vs) (lets ((w name st (call st h vs))) (values w (tr c name) st)))
							# a case lemma being made: a def at a constructor shape is unfolded, any other call kept
							((let ((d (def-of (env-of st) h)))
									(and (open-body? d) (not (equation st h))
										(any (λ (v) (and (pair? v) (ctor? st (car v)) (pair? (cdr v)))) vs)))
								(lets ((name hs ps body (unfold-at st h vs)) (w q st (sx-eval st body))) (values w (tr c q) st)))
							# any other call there: its value a fresh variable Zi, hypothesis zi: call = Zi
							(else
								(lets ((t (cons h vs)) (zs (get st 'zcalls '())) (b (assoc t zs)))
									(if b
										(values (cadr b) (tr c (caddr b)) st)
										(lets ((i (+ 1 (length zs))) (z (sym "Z" i)) (hz (sym "z" i)))
											(values z (tr c hz)
												(put (put st 'svars (append (get st 'svars '()) (list z))) 'zcalls (append zs (list (list t z hz))))))))))))

				# the rules again on H applied to values, when evaluating its arguments changed them
				(define (rewrite-again st h vps)
					(if (or (ctor? st h) (all not (map cdr vps))) (values #f #f st) (rewrite st (cons h (map car vps)) all-facts)))

				(define (project st e)
					(lets ((env (env-of st)) (x p st (sx-eval st (cadr e))) (n (view st x)) (s (and (pair? n) (csym st (car n))))
							(k (arg-index (car e))) (c st (cong st (car e) (list p))))
						(cond
							((and (not s) (ground? st x)) (error "sx-eval: a projection of no node:" n))
							((not s) (values (list (car e) x) c (open-on st x)))
							((and k (> k (length (cdr n)))) (error "sx-eval: no argument" k "of" n))
							(else (values (if k (list-ref n k) (list s)) (tr c (if k (sym "sx_arg" k "Node") 'sx_headNode)) st)))))

				# (values VALUE PROOF ST) of call h vs: a proof under call-inline nodes is inlined, kept as
				# (inline PROOF VALUE); the call met often (recall), or a larger proof, is PREFIX_cN: h vs = VALUE
				(define (call st h vs)
					(lets ((e (cons h vs)) (k (key e)) (m (memo st 'calls k)))
						(cond
							(m (recall st k e m))
							(else
								(lets ((st (remember st 'computed h (+ 1 (or (memo st 'computed h) 0))))
										(start body st (if (any (λ (v) (compound st v)) vs) (by-lemma st h vs) (values #f #f st)))
										(start body st (if body (values start body st) (open st h vs)))
										(w q st (sx-eval st body))
										(p (or (tr start q) 'mEqId)))
									(if (small? p call-inline)
										(values w p (remember st 'calls k (list 'inline p w)))
										(emit-call st k e w p)))))))

				(define (emit-call st k e w p)
					(lets ((name st (fresh st "c")) (st (emit st 'local name '() '() (list 'wceq e w) p)))
						(values w name (remember st 'calls k (cons name w)))))

				# (values PROOF BODY ST), PROOF of H vs = BODY
				(define (open st h vs)
					(lets ((name hs ps body (unfold-at st h vs))
							(hps st (gather st fact hs))
							(pps st (gather st fact ps)))
						(values (and name (proofs-of name hps pps)) body st)))

				# (values PROOF BODY ST) by the case lemma of H at the shape of vs, made at its first call:
				# PREFIX_sN (Y.. Z..) (h1: PREMISE) .. (z1: CALL = Z1) .. (a1: FACT) ..: H SHAPE = R, R
				# evaluated as far as the shape decides, the calls left in it by their values Zi, the facts it
				# assumed on Y.. Z.. by ai; BODY #false when a premise or fact fails at vs
				(define (by-lemma st h vs)
					(lets ((d (or (memo st 'ldepth h) 1)) (shape s (shape-of st vs d)) (k (key (cons h shape)))
							(lm st (let ((m (memo st 'lemmas k))) (if m (values m st) (make-lemma st h shape (map car s) k d)))))
						(if (eq? lm 'shallow)
							(by-lemma (remember st 'ldepth h (+ d 1)) h vs)
							(by-lemma-at st lm s))))

				(define (by-lemma-at st lm s)
					(lets ((fs st (all-facts st (map (λ (p) (subst p s)) (list-ref lm 1)))))
						# a call's argument may hold the values of the calls before it
						(let loop ((zcs (list-ref lm 3)) (s s) (zps '()) (st st))
							(if (null? zcs)
								(lets ((as st (all-facts st (map (λ (f) (subst f s)) (list-ref lm 4)))))
									(if (and fs as)
										(let ((ps (append fs (reverse zps) as)))
											(values (if (null? ps) (car lm) (cons (car lm) ps)) (subst (list-ref lm 2) s) st))
										(values #f #f st)))
								(lets ((w p st (sx-eval st (subst (car (car zcs)) s))))
									(loop (cdr zcs) (cons (cons (cadr (car zcs)) w) s) (cons (or p 'mEqId) zps) st))))))

				# 'shallow, and the state before, when the body is open on the shape's variables and d < 3
				(define (make-lemma st0 h shape vars k d)
					(lets ((outer (ilist (cons 'shallow (get st0 'shallow #f)) (cons 'held (get st0 'held #f)) (map (λ (f) (cons f (get st0 f '()))) '(svars zcalls zfacts roots parts))))
							(name hs ps body (unfold-at st0 h shape))
							(roots (if (env-thm (env-of st0) 'sxe_okArgs) (roots-of st0 shape) '()))
							(st (put (put (put (put (put st0 'svars vars) 'zcalls '()) 'zfacts '()) 'shallow #f) 'held #t))
							(st (put (put st 'roots roots) 'parts (fold append '() (map parts-of roots))))
							# a premise the facts on the variables prove is proved here, else a hypothesis
							(pps st (gather st try-fact (append hs ps)))
							(prems (filter (λ (x) x) (zip (λ (p pp) (and (not pp) p)) (append hs ps) pps)))
							(hn (map (λ (i) (sym "h" i)) (iota 1 1 (+ 1 (length prems)))))
							(pps (let loop ((pps pps) (hn hn)) (cond ((null? pps) '()) ((car pps) (cons (car pps) (loop (cdr pps) hn))) (else (cons (car hn) (loop (cdr pps) (cdr hn)))))))
							(start (and name (proofs-of name (take pps (length hs)) (drop pps (length hs)))))
							(w q st (sx-eval st body))
							(binders (get st 'svars '())) (zcalls (get st 'zcalls '())) (zfacts (get st 'zfacts '()))
							(shallow (get st 'shallow #f))
							(st (fold (λ (st b) (put st (car b) (cdr b))) st outer))
							(lname st (fresh st "s"))
							(lm (list lname prems w zcalls (map car zfacts))))
						(if (and shallow (< d 3))
							(values 'shallow st0)
							(values lm
								(remember
									(emit st 'local lname (map (λ (y) (list 'reg y 'class '())) binders)
										(append (zip (λ (h p) (list h p)) hn prems)
											(map (λ (zc) (list (caddr zc) (list 'wceq (car zc) (cadr zc)))) zcalls)
											(map (λ (f) (list (cadr f) (car f))) zfacts))
										(list 'wceq (cons h shape) w) (or (tr start q) 'mEqId))
									'lemmas k lm)))))

				# (values TRUE? PROOF ST), TRUE? unknown when a case lemma's variables leave it open, else
				# PROOF of the condition or of its negation
				(define (decide st c)
					(case (car c)
						((wceq)
							(lets ((a pa st (sx-eval st (cadr c))) (b pb st (sx-eval st (caddr c))))
								(if (same? st a b)
									(values #t (cond ((not pb) (or pa 'mEqId)) ((not pa) (list 'sxe_sym pb)) (else (list 'sxe_eqJoin pa pb))) st)
									(lets ((n st (ne st a b all-facts)))
										(cond
											((and (not n) (ground? st a) (ground? st b)) (error "sx-eval: no proof that these differ:" (list a b)))
											((not n) (values 'unknown #f (open-on st (list 'wceq a b))))
											((or pa pb) (values #f (list 'sxe_neJoin (or pa 'mEqId) (or pb 'mEqId) n) st))
											(else (values #f n st)))))))
						((wn)
							(lets ((b p st (decide st (cadr c))))
								(cond ((eq? b 'unknown) (values b #f st)) (b (values #f (list 'ax_mp p 'notnot1) st)) (else (values #t p st)))))
						((wa)
							(lets ((a pa st (decide st (cadr c))))
								(cond
									((eq? a 'unknown) (values a #f st))
									((not a) (values #f (list 'sxe_nanL pa) st))
									(else
										(lets ((b pb st (decide st (caddr c))))
											(cond ((eq? b 'unknown) (values b #f st)) (b (values #t (list 'iani pa pb) st)) (else (values #f (list 'sxe_nanR pb) st))))))))
						((or)
							(lets ((a pa st (decide st (cadr c))))
								(cond
									((eq? a 'unknown) (values a #f st))
									(a (values #t (list 'sxe_orL pa) st))
									(else
										(lets ((b pb st (decide st (caddr c))))
											(cond ((eq? b 'unknown) (values b #f st)) (b (values #t (list 'sxe_orR pb) st)) (else (values #f (list 'sxe_nor pa pb) st))))))))
						# another wff: true by a fact; false is not decided
						(else (lets ((p st (condition st c))) (if p (values #t p st) (error "sx-eval: no proof of the condition" c))))))

				(define (fact st w)
					(lets ((p st (try-fact st w))) (if p (values p st) (error "sx-eval: no proof of the premise" w))))

				# (values PROOF ST) of a premise, PROOF #false if there is none: a condition decided true, or
				# a fact (fact-on)
				(define (try-fact st w)
					(if (memq (car w) '(wceq wn wa or))
						(lets ((b p st (decide st w)))
							(cond
								((eq? b #t) (values p st))
								((and (eq? b 'unknown) (var-ne? st w)) (hyp st w))
								(else (values #f st))))
						(fact-on st w all-facts)))

				# (values PROOF ST) of condition c, a predicate with a congruence in the option congs or a def
				# without dummies, on its arguments evaluated; else as a premise
				(define (condition st c)
					(if (and (or (memo st 'congs (car c)) (open-body? (def-of (env-of st) (car c))))
							(not (all (λ (x) (tree? st x)) (cdr c))))
						(lets ((vps st (gather st (λ (st x) (lets ((v p st (sx-eval st x))) (values (cons v p) st))) (cdr c)))
								(q st (try-fact st (cons (car c) (map car vps)))))
							(if (or (not q) (all not (map cdr vps)))
								(values q st)
								(lets ((k st (cong st (car c) (map cdr vps)))) (values (list 'mpbir k q) st))))
						(try-fact st c)))

				# (values PROOFS ST) of all of ws, PROOFS #false if one has none
				(define (all-facts st ws)
					(if (null? ws)
						(values '() st)
						(lets ((p st (try-fact st (car ws))))
							(if (not p)
								(values #f st)
								(lets ((ps st (all-facts st (cdr ws)))) (values (and ps (cons p ps)) st))))))

				(cons sx-eval condition)))

		(define sx-eval (car sx-eval+condition))
		(define sx-eval-condition (cdr sx-eval+condition))

		# --Goals

		# e with its defs unfolded, but for constructors and symbols
		(define (expand st e)
			(let ((d (and (pair? e) (def-of (env-of st) (car e)))))
				(cond
					((not (pair? e)) e)
					((and (open-body? d) (not (ctor? st (car e))) (not (sdef? st (car e))))
						(expand st (subst (def-value d) (zip cons (def-args d) (cdr e)))))
					(else (cons (car e) (map (λ (x) (expand st x)) (cdr e)))))))

		# t with each constructor as its symbol and arity
		(define (canon env t)
			(let ((s (ctor-sym env (car t))))
				(cons (if s (sym s "/" (length (cdr t))) (car t)) (map (λ (x) (canon env x)) (cdr t)))))

		(define (wrong v) (if (pair? (cdr v)) (cadr v) (list 'ws_pr v v)))

		(define (sx-eval-goals env prefix goals . options)
			(let* ((o (if (pair? options) (car options) '())) (m (let ((x (assq 'mutation o))) (and x (cdr x)))))
				(let loop ((gs goals) (st (put (sx-eval-start env prefix o) 'reserved (map car goals))) (first #t))
					(cond
						((null? gs) (sx-eval-decls st))
						((and (pair? (cadr (car gs))) (eq? (car (cadr (car gs))) 'fact))
							(lets ((g (car gs)) (w (cadr (cadr g))) (p st (sx-eval-condition st w)))
								(if (not p) (error "sx-eval: no proof of the fact" (car g) w))
								(loop (cdr gs) (emit st 'pub (car g) '() '() w p) #f)))
						(else
							(lets ((g (car gs)) (v p st (sx-eval st (cadr g))) (t (tree st v))
									(want (if (pair? (cddr g)) (caddr g) t))
									(_ (if (not (equal? (canon env (expand st want)) (canon env t))) (error "sx-eval:" (car g) "is" t "not" want)))
									(rhs (if (and first (equal? m "result")) (wrong want) want))
									# the expected side evaluated too: a deep literal or a def naming part of one
									(w q st (sx-eval st want))
									(p (tr p (and q (list 'sxe_sym q)))))
								(loop (cdr gs) (emit st 'pub (car g) '() '() (list 'wceq (cadr g) rhs) (or p 'mEqId)) #f)))))))))
