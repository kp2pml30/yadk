# The proof-producing evaluator of exported SX functions (SX-pilot.md, ELABORATOR.md E6.1/E6.2): it
# computes a closed term call by value and proves TERM = VALUE with refine terms over (bootstrap sx eval lemmas),
# the encoding of (bootstrap sx enc) and the exported defs; nothing is printed or parsed.
#   (sx-eval-goals ENV PREFIX GOALS [OPTIONS])   declarations for (generate F ...); a goal is
#       (NAME EXPR) or (NAME EXPR EXPECTED), and gives pub NAME: EXPR = VALUE, or EXPR = EXPECTED when
#       EXPECTED unfolds to VALUE, VALUE written out; or (NAME (fact W)), pub NAME: W, a wff proved as a
#       premise is, its arguments evaluated; the helpers before it are local: defs PREFIX_vN,
#       theorems PREFIX_cN, PREFIX_sN, PREFIX_kN, PREFIX_nN, PREFIX_fN, PREFIX_oN, PREFIX_bN, N a hash
#       of the body or statement
#   OPTIONS an alist: (intros NAME ...) rules PREMISES -> FACT for the premises, tried in order with
#       backtracking; (rules NAME ...) theorems PREMISES -> L = R that rewrite a term matching L, as it
#       is and again after its arguments are evaluated, and defs D, D's body folded back to D X..;
#       (by-value F ...) functions whose calls the rules see only once the arguments are evaluated;
#       (equations NAME ...) the equations of functions, instead of H_eq; (congs NAME ...) congruences,
#       instead of HEq, H_eq, H_cong; (ctors NAME ...) constructors besides those of the encoding;
#       (nes NAME ...) rules PREMISES -> ~ L = R for values of those; (name-length . N) the digits of
#       a hash in a name; (mutation . M), M "result"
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
# branches of its ws_if, once on a path, are not evaluated before, so only the branch taken is. Each call of a function on values is
# evaluated once; its proof is PREFIX_cN: H VALUES = VALUE from the 3rd use on, copied before or when short. Arguments
# that are no values are evaluated first and rewritten by congruence: HEq or H_eq of that shape
# (A = B -> .. -> H A.. = H B..) or H_cong (hypotheses), if the environment has it, else by the body of def H;
# all but the last as PREFIX_kN, with hypotheses. A call on a compound value goes through the case lemma of H for
# the path its body takes there, made once: PREFIX_sN (premises) (zi: CALL = Vi) (ai: FACT): H SHAPE = R,
# the body evaluated over variables; the calls it makes on the path and the facts on the variables that
# no rule proves are hypotheses. The arguments start as variables: a test on one, or on a call's value, opens
# it 1 constructor deep, and one between variables is assumed as it came out (on-path)
(define-library (bootstrap sx eval eval)
	(import (owl toplevel) (mm0 env) (only (bootstrap sx enc gen) sx-num-ne) (only (ya hash) blake3 hash32))
	(export sx-eval-start sx-eval sx-eval-decls sx-eval-stream sx-eval-stats sx-eval-goals sx-eval-view sx-eval-tree)
	(begin
		(define (sym . parts)
			(string->symbol
				(string-concatenate
					(map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		(define (text e)
			(string-concatenate
				(reverse
					(let walk ((e e) (out '()))
						(if (pair? e)
							(cons ")" (fold (λ (o x) (walk x (cons " " o))) (cons "(" out) e))
							(cons (symbol->string e) out))))))

		(define (key e) (string->symbol (text e)))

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

		# base32 digits of a hash in a name: of 10^6 helpers 2 share theirs in 1 run of 2000
		(define name-length 10)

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
						(cons 'ifs 0) (cons 'evals 0) (cons 'names empty)
						(cons 'name-length (let ((x (assq 'name-length o))) (if x (cdr x) name-length)))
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

		(define (memo st table k) (get (get st table empty) k #f))
		(define (remember st table k v) (put st table (put (get st table empty) k v)))
		(define (bump st field) (put st field (+ 1 (get st field 0))))

		# PREFIX_TAGHASH, HASH of the text content, so that other input leaves the names of equal helpers as they
		# are; one taken, by other content or an import's helper of the same prefix, gets the suffix _1 or the next free
		(define (fresh st tag content)
			(lets ((env (env-of st))
					(base (sym (get st 'prefix #f) "_" tag (substring (hash32 (blake3 (string->utf8 content))) 0 (get st 'name-length 0))))
					(taken? (λ (name) (or (memo st 'names name) (env-term env name) (env-thm env name) (memq name (get st 'reserved '()))))))
				(let loop ((name base) (i 1))
					(if (taken? name)
						(loop (sym base "_" i) (+ i 1))
						(values name (remember (bump st 'n) 'names name #t))))))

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

		# (values NAME ST), NAME the local theorem of that statement
		(define (emit-local st tag args hyps concl proof)
			(lets ((name st (fresh st tag (text (append (map (λ (a) (list (cadr a) (caddr a))) args) hyps (list concl))))))
				(values name (emit st 'local name args hyps concl proof))))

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

		# the variables of terms ts, in their order, after those of acc
		(define (vars-in ts acc)
			(fold (λ (acc t) (cond ((pair? t) (vars-in (cdr t) acc)) ((memq t acc) acc) (else (append acc (list t))))) acc ts))

		# a case lemma being made is left (make-lemma) when a test needs WHAT it does not know: the constructor of a
		# variable, or whether the wff WHAT holds. In a premise, which may stay a hypothesis, it goes on
		(define (blocked st what)
			(let ((stop (get st 'stop #f)))
				(if stop (stop (cons (list 'ask what (get st 'zcalls '()) (get st 'next 1)) st)) st)))
		(define (blocked-on st t) (blocked st (car (vars-in (list t) '()))))
		(define (ground? st e) (if (pair? e) (all (λ (x) (ground? st x)) (cdr e)) (not (svar? st e))))

		# the node of v, a ground value of a constructor applied to some: its def's body or v kept a term
		(define (compound st v)
			(and (pair? v) (or (memo st 'vals (car v)) (and (pair? (cdr v)) (ctor? st (car v)) (ground? st v) v))))

		# a constructor over values that are not all ground is a tree, without a def
		# keyed by symbol and arity: constructors of the same body make the same value
		(define (vkey st h vs) (let ((s (csym st h))) (key (cons (if s (sym s "/" (length vs)) h) vs))))

		# whether term p has fewer than n nodes
		(define (small? p n)
			# n less the nodes of p, at least 0
			(define (less n p) (if (and (pair? p) (> n 0)) (fold less (- n 1) p) n))
			(> (less n p) 0))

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
									(lets ((name st (fresh st "v" (text n))) (v (list name))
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
				# (FORM NAME), FORM imp or inf, or (part NAME POSITIONS), or #false
				(define (given st h)
					(let* ((base (assq h base-rules))
							(form (λ (name) (let ((f (cong-form (env-of st) h name))) (and f (list f name))))))
						(or (and base (cdr base)) (memo st 'congs h) (form (sym h "Eq")) (form (sym h "_eq")) (form (sym h "_cong")))))

				# with every argument's proof, mEqId's for one that does not change
				(define (all-args st h ps) (zip (λ (p s) (or p (refl s))) ps (arg-sorts (env-of st) h)))

				(define (cong st h ps)
					(let ((r (given st h)))
						(cond
							((all not ps) (values #f st))
							((and r (eq? (car r) 'inf)) (values (cons (cadr r) (all-args st h ps)) st))
							(else
								(lets ((name st (helper st h r (filter (λ (i) (list-ref ps i)) (iota 0 1 (length ps))))))
									(values (cons name (filter (λ (p) p) ps)) st))))))

				# (values PROOF ST) of H A.. = H B.. from ps by r, of the form imp or part
				(define (by-imp st h r ps)
					(let ((is (if (eq? (car r) 'part) (caddr r) (iota 0 1 (length ps)))) (args (all-args st h ps)))
						(if (any (λ (i) (and (list-ref ps i) (not (memv i is)))) (iota 0 1 (length ps)))
							(error "sx-eval: congruence" (cadr r) "keeps an argument that changes" h)
							(values (proofs-of (cadr r) '() (map (λ (i) (list-ref args i)) is)) st))))

				# the congruence of t, its variables those of vp: ((X . PROOF) ...)
				(define (body-cong st t vp)
					(if (symbol? t)
						(values (let ((b (assq t vp))) (if b (cdr b) (error "sx-eval: a dummy in a body:" t))) st)
						(lets ((ps st (gather st (λ (st x) (body-cong st x vp)) (cdr t)))) (cong st (car t) ps))))

				# PREFIX_kN: (hi: Ai = Bi) for i in vary : H A.. = H A'.., A' A with Bi at i, by r, or by H's body
				# without; once per H and vary. Its hypotheses are proved when H A.. is known, unlike those of an
				# ax_mp, so an argument that H ignores is known too
				(define (helper st h r vary)
					(lets ((env (env-of st)) (d (def-of env h)) (k (fold (λ (s i) (sym s "/" i)) h vary)))
						(cond
							((memo st 'pcongs k) => (λ (name) (values name st)))
							((not (or r (open-body? d))) (error "sx-eval: no congruence, and no body without dummies for one, of" h))
							(else
								(lets ((sorts (arg-sorts env h)) (n (length sorts))
										(names (λ (x) (map (λ (i) (sym x i)) (iota 1 1 (+ n 1)))))
										(as (names "A")) (bs (names "B")) (hs (names "h"))
										(at (λ (i) (memv i vary)))
										(bs2 (map (λ (i) (if (at i) (list-ref bs i) (list-ref as i))) (iota 0 1 n)))
										(rel (λ (s) (if (eq? s 'wff) 'wb 'wceq)))
										(ps (map (λ (i) (and (at i) (list-ref hs i))) (iota 0 1 n)))
										(p st (if r (by-imp st h r ps) (body-cong st (def-value d) (zip cons (def-args d) ps))))
										(name st
											(emit-local st "k"
												(append (zip (λ (a s) (list 'reg a s '())) as sorts)
													(map (λ (i) (list 'reg (list-ref bs i) (list-ref sorts i) '())) vary))
												(map (λ (i) (list (list-ref hs i) (list (rel (list-ref sorts i)) (list-ref as i) (list-ref bs i)))) vary)
												(list (rel (ret-sort env h)) (cons h as) (cons h bs2))
												# the 2 sides are 1 body, that of an H that ignores what changes
												(or p (list '! (refl (ret-sort env h)) (subst (def-value d) (zip cons (def-args d) as)))))))
									(values name (remember st 'pcongs k name)))))))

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
							(lets ((p st (link st e v bridge-chunk)) (name st (emit-local st "b" '() '() (list 'wceq e v) (or p 'mEqId))))
								(values name (remember st 'bridges (key e) name))))))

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
						(lets ((name st
									(emit-local st "n" '() '() (list 'wn (list 'wceq (list s) (list t)))
										(sx-num-ne (def-value (def-of env s)) (def-value (def-of env t))))))
							(values name (remember st 'nes k name)))))))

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

		# packs deeper stay closed, as a list of the option's constructors is one too
		(define pack-depth 8)

		# (values TERMS I S): the shape of values vs, those of SX as fresh variables Yi, I the next i, S extended by
		# the values they stand for; packs, d deep, and other heads that no test asks for are written out
		(define (shape-of st vs d i s)
			(let loop ((vs vs) (i i) (s s) (ts '()))
				(if (null? vs)
					(values (reverse ts) i s)
					(lets ((v (car vs)) (n (compound st v)))
						(cond
							((and n (not (csym st (car n))) (< d (if (eq? (car n) 'ws_pr) pack-depth 1)))
								(lets ((us i s (shape-of st (cdr n) (+ d 1) i s))) (loop (cdr vs) i s (cons (cons (car n) us) ts))))
							((or n (csym st (car v)))
								(let ((y (sym "Y" i))) (loop (cdr vs) (+ i 1) (cons (cons y v) s) (cons y ts))))
							(else (loop (cdr vs) i s (cons v ts))))))))

		# (values TERM I S): the shape of 1 value, its constructor written out
		(define (open-value st v i s)
			(let ((n (compound st v)))
				(if n
					(lets ((ts i s (shape-of st (cdr n) 1 i s))) (values (cons (car n) ts) i s))
					(values v i s))))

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

		# how often a path of body t uses x at most
		(define (uses x t)
			(cond
				((symbol? t) (if (eq? t x) 1 0))
				((not (pair? t)) 0)
				((and (eq? (car t) 'ws_if) (= (length t) 4))
					(+ (uses x (cadr t)) (max (uses x (caddr t)) (uses x (cadddr t)))))
				(else (fold (λ (n y) (+ n (uses x y))) 0 (cdr t)))))

		# (values IS ST): the positions of the parameters of def h, a body without dummies and no equation, that
		# occur only in the branches of a ws_if of it, and at most once on a path, as each use evaluates the
		# argument again; '() for any other head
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
										(filter (λ (i) (let ((x (list-ref xs i))) (and (not (memq x strict)) (<= (uses x (def-value d)) 1)))) (iota 0 1 (length xs))))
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
										(lets ((name st (emit-local st "n" '() '() (list 'wn (list 'wceq a b)) p)))
											(values name (remember st 'nes (key (list a b)) name)))))))))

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
								(ps st (facts st (list (list 'ws_isSet (list s)))))
								(name st
									(emit-local st "o" (map (λ (x) (list 'reg x 'class '())) xs)
										(zip (λ (h x) (list h (list 'sxe_ok x))) hs xs) (list 'sxe_ok (cons (car n) xs))
										(ilist (sym "sxe_ok" (length as)) (car ps) hs))))
							(values name (remember st 'oks k name)))))))

		# (values PROOF ST) of fact w: sxe_ok of a constructor by its lemma, any other by the intros
		(define (by-structure st w facts)
			(let ((n (and (eq? (car w) 'sxe_ok) (view st (cadr w)))))
				(if (and (pair? n) (csym st (car n)) (env-thm (env-of st) (sym "sxe_ok" (length (cdr n)))))
					(lets ((ps st (facts st (map (λ (x) (list 'sxe_ok x)) (cdr n)))))
						(if ps
							(lets ((o st (ok-lemma st n facts))) (values (if (null? ps) o (cons o ps)) st))
							(values #f st)))
					(by-intros st w facts))))

		# a fact's proof of fewer nodes is inlined at each use, copied rather than declared; one on values
		# without defs, which are small, at its first 2, as a call's
		(define fact-inline 8)
		(define (inline-fact? st w p) (or (small? p fact-inline) (all (λ (x) (not (and (pair? x) (memo st 'vals (car x))))) (cdr w))))

		(define (emit-fact st k w p)
			(lets ((name st (emit-local st "f" '() '() w p))) (values name (remember st 'facts k name))))

		# (values PROOF ST) of fact w, of key k, proved before as m, a term
		(define (reuse-fact st k w m)
			(let ((p (cadr m)))
				(cond
					((small? p fact-inline) (values p st))
					((eq? (car m) 'inline) (values p (remember st 'facts k (list 'again p))))
					(else (emit-fact st k w p)))))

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
					((and m (pair? m)) (reuse-fact st k w m))
					(m (values m st))
					((assoc w (get st 'zfacts '())) => (λ (b) (values (cadr b) st)))
					# a closed fact takes no hypothesis: its proof is remembered for other lemmas
					((and (eq? (car w) 'sxe_ok) (not closed) (assoc (car args) (get st 'parts '()))) =>
						(λ (b) (lets ((p st (fact-on st (list 'sxe_ok (cadr b)) facts))) (values (and p (part-proof (caddr b) p)) st))))
					# on bare variables and whole arguments the fact itself: an intro would assume its premises,
					# which may be false. Sethood and size are left to sxe_ok
					((and (pair? args) (not closed) (all (λ (x) (or (svar? st x) (member x (get st 'roots '())))) args)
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
						(if (and (or (get st 'stop #f) (ground? st e))
								(any (λ (i) (let ((x (list-ref (cdr e) i))) (and (pair? x) (pair? (cdr x)) (not (value? st x)) (not (opaque? st x))))) lz))
							(apply-lazy st e lz)
							(apply-strict st e))))

				# a def whose parameters at lz occur only in branches of its ws_if: those arguments are not
				# evaluated, the body is, so only the branch taken is; call by value would evaluate both. Variables
				# that no lemma takes apart ((backend amd64-bootstrap proof sx sym)) leave it open: there it is strict
				(define (apply-lazy st e lz)
					(lets ((h (car e)) (d (def-of (env-of st) h)) (ixs (zip cons (iota 0 1 (length (cdr e))) (cdr e)))
							(sps st (gather st (λ (st ix) (if (memv (car ix) lz) (values #f st) (lets ((v p st (sx-eval st (cdr ix)))) (values (cons v p) st)))) ixs))
							(vps (map (λ (q) (or (cdr q) (cons (cdar q) #f))) (zip cons ixs sps))))
						(lets ((c st (cong st h (map cdr vps))) (k (and (all (λ (vp) (ground? st (car vp))) vps) (key (cons h (map car vps)))))
								(m (and k (memo st 'lcalls k))))
							(if m
								(values (car m) (tr c (cdr m)) st)
								(lets ((w q st (sx-eval st (subst (def-value d) (zip cons (def-args d) (map car vps))))))
									(values w (tr c q) (if k (remember st 'lcalls k (cons w q)) st)))))))

				(define (apply-strict st e)
					(lets ((h (car e))
							(vps st (gather st (λ (st x) (lets ((v p st (sx-eval st x))) (values (cons v p) st))) (cdr e)))
							(vs (map car vps))
							(c st (cong st h (map cdr vps)))
							(r pr st (rewrite-again st h vps)))
						(cond
							((ctor? st h) (lets ((v st (intern st h vs))) (values v c st)))
							(r (lets ((w q st (sx-eval st r))) (values w (tr c (tr pr q)) st)))
							((all (λ (v) (ground? st v)) vs) (lets ((w name st (call st h vs))) (values w (tr c name) st)))
							# a case lemma being made: a def at a constructor shape is unfolded, any other call kept
							((and (unfolds? st h) (any (λ (v) (and (pair? v) (ctor? st (car v)) (pair? (cdr v)))) vs))
								(lets ((name hs ps body (unfold-at st h vs)) (w q st (sx-eval st body))) (values w (tr c q) st)))
							(else (lets ((v hz st (kept-call st (cons h vs)))) (values v (tr c hz) st))))))

				(define (unfolds? st h) (and (open-body? (def-of (env-of st) h)) (not (equation st h))))

				# (values VALUE HZ ST) of call t in a case lemma being made, HZ its hypothesis t = VALUE: VALUE as far as
				# the tests before took it apart (known), else a fresh variable Zi
				(define (kept-call st t)
					(lets ((zs (get st 'zcalls '())) (b (or (assoc t zs) (assoc t (get st 'known '())))))
						(cond
							((not b)
								(lets ((next (get st 'next #f)) (i (or next (+ 1 (length zs)))) (z (sym "Z" i)) (hz (sym "z" i))
										(st (if next (put st 'next (+ i 1)) st)))
									(values z hz (put (put st 'svars (append (get st 'svars '()) (list z))) 'zcalls (append zs (list (list t z hz)))))))
							((assoc t zs) (values (cadr b) (caddr b) st))
							(else (values (cadr b) (caddr b) (put st 'zcalls (append zs (list b))))))))

				# the rules again on H applied to values, when evaluating its arguments changed them
				(define (rewrite-again st h vps)
					(if (or (ctor? st h) (all not (map cdr vps))) (values #f #f st) (rewrite st (cons h (map car vps)) all-facts)))

				(define (project st e)
					(lets ((env (env-of st)) (x p st (sx-eval st (cadr e))) (n (view st x)) (s (and (pair? n) (csym st (car n))))
							(k (arg-index (car e))) (c st (cong st (car e) (list p))))
						(cond
							((and (not s) (ground? st x)) (error "sx-eval: a projection of no node:" n))
							((not s) (values (list (car e) x) c (blocked-on st x)))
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
					(lets ((name st (emit-local st "c" '() '() (list 'wceq e w) p)))
						(values w name (remember st 'calls k (cons name w)))))

				# (values PROOF BODY ST), PROOF of H vs = BODY
				(define (open st h vs)
					(lets ((name hs ps body (unfold-at st h vs))
							(hps st (gather st fact hs))
							(pps st (gather st fact ps)))
						(values (and name (proofs-of name hps pps)) body st)))

				# (values PROOF BODY ST) by the case lemma of H for the path that its body takes at vs, made at the first
				# call that takes it: PREFIX_sN (Y.. Z..) (h1: PREMISE) .. (z1: CALL = V1) .. (a1: FACT) ..: H SHAPE = R,
				# with no test or projection left in R. The shapes of the arguments and of the calls' values Vi are as
				# deep as the tests on the path look; ai are the facts it assumes, and what wffs between variables it
				# takes to hold. BODY #false when a premise or fact fails at vs
				(define (by-lemma st h vs)
					(lets ((shape i s (shape-of st vs 0 1 '()))) (on-path st h shape '() '() i s '() (key (cons h shape)))))

				# the lemma of key k and those on the paths after it, which 'lemmas holds as a tree: a node is the lemma
				# or (ask WHAT CALLS I ID), the test it needs. known: the calls so far as (CALL VALUE HZ); tests: (WFF . HOLDS?) ..;
				# s: the values of the variables; zps: (HZ . PROOF) ..
				(define (on-path st h shape known tests i s zps k)
					(lets ((lm st (let ((m (memo st 'lemmas k))) (if m (values m st) (make-lemma st h shape known tests i k))))
							(s zps st (run-calls st (list-ref lm 2) s zps)))
						(if (not (eq? (car lm) 'ask))
							(by-lemma-at st lm s zps)
							(lets ((what (cadr lm)) (known (caddr lm)) (i (list-ref lm 3)) (id (list-ref lm 4)))
								(if (symbol? what)
									(lets ((t i s (open-value st (cdr (assq what s)) i s)) (at (λ (e) (subst e (list (cons what t))))))
										(on-path st h (map at shape) (map (λ (zc) (list (at (car zc)) (at (cadr zc)) (caddr zc))) known)
											(map (λ (b) (cons (at (car b)) (cdr b))) tests) i s zps (sym id "=" (key t))))
									(lets ((b p st (decide st (subst what s))))
										(on-path st h shape known (cons (cons what b) tests) i s zps (sym id (if b "+" "-")))))))))

				# the calls not made yet; a call's argument may hold the values of the calls before it
				(define (run-calls st zcs s zps)
					(cond
						((null? zcs) (values s zps st))
						((assq (caddr (car zcs)) zps) (run-calls st (cdr zcs) s zps))
						(else
							(lets ((w p st (sx-eval st (subst (car (car zcs)) s))))
								(run-calls st (cdr zcs) (cons (cons (cadr (car zcs)) w) s) (cons (cons (caddr (car zcs)) (or p (list '! 'mEqId w))) zps))))))

				(define (by-lemma-at st lm s zps)
					(lets ((name (list-ref lm 1))
							(fs st (all-facts st (map (λ (p) (subst p s)) (list-ref lm 3))))
							(as st (all-facts st (map (λ (f) (subst f s)) (list-ref lm 5)))))
						(if (and fs as)
							(let ((ps (append fs (map (λ (zc) (cdr (assq (caddr zc) zps))) (list-ref lm 2)) as)))
								(values (if (null? ps) name (cons name ps)) (subst (list-ref lm 4) s) st))
							(values #f #f st))))

				(define lemma-fields '(svars zcalls zfacts roots parts known tests next held stop))

				# (values NODE ST) of on-path; the closed helpers made before a test stopped it are kept
				(define (make-lemma st0 h shape known tests i k)
					(lets ((ts (append shape (map cadr known))) (roots (if (env-thm (env-of st0) 'sxe_okArgs) (roots-of st0 ts) '()))
							(new (list (vars-in ts '()) '() '() roots (fold append '() (map parts-of roots)) known tests i #t #f))
							(st (fold (λ (st b) (put st (car b) (cdr b))) st0 (zip cons lemma-fields new)))
							(r (call/cc (λ (stop) (lemma-of st h shape stop)))) (node (car r))
							(st (fold (λ (st f) (put st f (get st0 f (if (memq f '(next held stop)) #f '())))) (cdr r) lemma-fields))
							(st (bump st 'nodes))
							(node (if (eq? (car node) 'ask) (append node (list (sym "@" (get st 'nodes 0)))) node)))
						(values node (remember st 'lemmas k node))))

				# (NODE . ST): the lemma, emitted. A premise the facts on the variables prove is proved in it, else a hypothesis
				(define (lemma-of st h shape stop)
					(lets ((name hs ps body (unfold-at st h shape)) (pps st (gather st try-fact (append hs ps)))
							(prems (filter (λ (x) x) (zip (λ (p pp) (and (not pp) p)) (append hs ps) pps)))
							(hn (map (λ (i) (sym "h" i)) (iota 1 1 (+ 1 (length prems)))))
							(pps (let loop ((pps pps) (hn hn)) (cond ((null? pps) '()) ((car pps) (cons (car pps) (loop (cdr pps) hn))) (else (cons (car hn) (loop (cdr pps) (cdr hn)))))))
							(start (and name (proofs-of name (take pps (length hs)) (drop pps (length hs)))))
							(w q st (sx-eval (put st 'stop stop) (unfold-head st body)))
							(zcalls (get st 'zcalls '())) (zfacts (get st 'zfacts '()))
							(lname st
								(emit-local st "s" (map (λ (y) (list 'reg y 'class '())) (vars-in (append shape (map cadr zcalls)) '()))
									(append (zip (λ (h p) (list h p)) hn prems)
										(map (λ (zc) (list (caddr zc) (list 'wceq (car zc) (cadr zc)))) zcalls)
										(map (λ (f) (list (cadr f) (car f))) zfacts))
									(list 'wceq (cons h shape) w) (or (tr start q) 'mEqId))))
						(cons (list 'lemma lname zcalls prems w (map car zfacts)) st)))

				# body e of a def with the defs at its head unfolded, such as the step function of a recursion
				(define (unfold-head st e)
					(if (and (pair? e) (not (ctor? st (car e))) (not (memq (car e) '(ws_if sx_head))) (not (arg-index (car e))) (unfolds? st (car e))
							(null? (get (get st 'rules empty) (car e) '())) (all (λ (x) (tree? st x)) (cdr e)))
						(lets ((name hs ps body (unfold-at st (car e) (cdr e)))) (unfold-head st body))
						e))

				# decide of A = B, given pa: A = a and pb: B = b, for w: a = b on variables of a case lemma: a
				# hypothesis once the lemma's path says so. A variable against a nullary constructor is taken apart
				(define (split st w pa pb)
					(let ((b (assoc w (get st 'tests '()))) (xs (cdr w)))
						(cond
							((and b (cdr b))
								(lets ((h st (hyp st w)) (p (tr pa h))) (values #t (if pb (list 'sxe_eqJoin p pb) p) st)))
							(b
								(lets ((h st (hyp st (list 'wn w)))) (values #f (if (or pa pb) (list 'sxe_neJoin (or pa 'mEqId) (or pb 'mEqId) h) h) st)))
							((and (any symbol? xs) (any (λ (x) (null-ctor? st x)) xs)) (values 'unknown #f (blocked st (if (symbol? (car xs)) (car xs) (cadr xs)))))
							(else (values 'unknown #f (blocked st w))))))

				# (values TRUE? PROOF ST), TRUE? unknown when a case lemma's variables leave it open, else
				# PROOF of the condition or of its negation
				(define (decide st c)
					(case (car c)
						((wceq)
							(lets ((a pa st (sx-eval st (cadr c))) (b pb st (sx-eval st (caddr c))))
								(if (same? st a b)
									(values #t (cond ((not pb) (or pa (list '! 'mEqId a))) ((not pa) (list 'sxe_sym pb)) (else (list 'sxe_eqJoin pa pb))) st)
									(lets ((n st (ne st a b all-facts)))
										(cond
											((and (not n) (ground? st a) (ground? st b)) (error "sx-eval: no proof that these differ:" (list a b)))
											((not n) (split st (list 'wceq a b) pa pb))
											((or pa pb) (values #f (list 'sxe_neJoin (or pa 'mEqId) (or pb 'mEqId) n) st))
											(else (values #f n st)))))))
						((wn)
							(lets ((b p st (decide st (cadr c))))
								(cond ((eq? b 'unknown) (values b #f st)) (b (values #f (list 'sxe_notnot p) st)) (else (values #t p st)))))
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
						(lets ((stop (get st 'stop #f)) (b p st (decide (put st 'stop #f) w)) (st (put st 'stop stop)))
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
