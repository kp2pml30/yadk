# The proof-producing evaluator of exported SX functions (SX-pilot.md, ELABORATOR.md E6.1/E6.2): it
# computes a closed term call by value and proves TERM = VALUE with refine terms over (SX eval lemmas),
# the encoding of (SX enc) and the exported defs; nothing is printed or parsed.
#   (sx-eval-goals ENV PREFIX GOALS [OPTIONS])   declarations for (generate F ...); a goal is
#       (NAME EXPR) or (NAME EXPR EXPECTED), and gives pub NAME: EXPR = VALUE, or EXPR = EXPECTED when
#       EXPECTED unfolds to VALUE, VALUE written out; the helpers before it are local: defs PREFIX_vN,
#       theorems PREFIX_cN, PREFIX_sN, PREFIX_kN, PREFIX_nN, PREFIX_fN; PREFIX must be unique among the units imported
#   OPTIONS an alist: (intros NAME ...) typing rules for the premises of equations; (rules NAME ...)
#       theorems PREMISES -> L = R that rewrite a term matching L as it is, before any other head,
#       such as a recursive call through a graph folded back to the function; (mutation . M),
#       M "result" claims a wrong value of the first goal with the honest proof (negative control)
#   (sx-eval-start ENV PREFIX [OPTIONS]) a state; (sx-eval ST EXPR) (values VALUE PROOF ST), PROOF a
#       refine term of EXPR = VALUE or #false when they unfold to the same; (sx-eval-decls ST) the helpers so
#       far; (sx-eval-stats ST) an alist of counts
# A value is (PREFIX_vN), the def of a constructor applied to values, made once per value; a nullary
# constructor; or a symbol def sym_S, which only sx_head gives. A nullary term, or def without a body
# free of dummies (a graph), stands for itself. Else a head is, in this order: a rule; ws_if,
# decided by proving its condition or its negation; sx_head, sx_argK;
# a constructor def (body sx_node sym_S (ws_pr X1 .. mz)); a function: H_eq (premises -> H X.. = R) if
# the environment has it, else a def without dummies, unfolded. Each call of a function on values is
# proved once, as PREFIX_cN: H VALUES = VALUE, and referred to after, so proofs are DAGs. Arguments
# that are no values are evaluated first and rewritten by congruence: HEq or H_eq of that shape
# (A = B -> .. -> H A.. = H B..), or H_cong (hypotheses), if the environment has it, else PREFIX_kN,
# generated from the body of def H. A call on a compound value goes through the case lemma of H at
# its shape, one constructor deep, made once: PREFIX_sN (premises) (zi: CALL = Zi): H SHAPE = R, the
# body evaluated over variables as far as the shape decides, the calls left in it by hypotheses
(define-library (SX eval eval)
	(import (owl toplevel) (mm0 env) (only (SX enc gen) sx-num-ne))
	(export sx-eval-start sx-eval sx-eval-decls sx-eval-stats sx-eval-goals)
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

		(define (sym-def? env h)
			(let ((d (def-of env h))) (and d (null? (caddr d)) (def-value d) (numeral? (def-value d)))))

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

		# a nullary term or def that cannot be unfolded, such as a graph: passed on as it is
		(define (opaque? env e)
			(and (null? (cdr e))
				(let ((d (env-term env (car e))))
					(and d (null? (caddr d)) (or (eq? (car d) 'term) (not (open-body? d)))))))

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

		# --The state

		# the head of the left side of the conclusion of theorem name
		(define (lhs-head env name)
			(let* ((c (cdr (premises (list-ref (env-thm env name) 4)))) (l (cadr c))) (and (pair? l) (car l))))

		(define (sx-eval-start env prefix . options)
			(let* ((o (if (pair? options) (car options) '()))
					(opt (λ (f) (let ((x (assq f o))) (if x (cdr x) '()))))
					(by-head (λ (names f) (fold (λ (m n) (put m (lhs-head env n) (f n))) empty names))))
				(for-each (λ (n) (if (not (env-thm env n)) (error "sx-eval: no theorem" n))) (append (opt 'equations) (opt 'congs)))
				(list->ff
					(list (cons 'env env) (cons 'prefix prefix) (cons 'n 0) (cons 'out '())
						(cons 'intros (opt 'intros)) (cons 'rules (opt 'rules))
						(cons 'eqs (by-head (opt 'equations) (λ (n) n)))
						(cons 'congs
							(by-head (opt 'congs)
								(λ (n) (list (or (cong-form env (lhs-head env n) n) (error "sx-eval: no congruence:" n)) n))))
						(cons 'calls empty) (cons 'nes empty) (cons 'facts empty) (cons 'vals empty) (cons 'vnames empty)
						(cons 'ifs 0) (cons 'evals 0)))))

		(define (env-of st) (get st 'env #f))

		# a name of none of the environment's declarations, such as an import's helper of the same prefix
		(define (fresh st tag)
			(let loop ((n (get st 'n 0)))
				(let ((name (sym (get st 'prefix #f) "_" tag n)) (env (env-of st)))
					(if (or (env-term env name) (env-thm env name))
						(loop (+ n 1))
						(values name (put st 'n (+ n 1)))))))

		(define (emit st vis name args hyps concl proof)
			(put st 'out (cons (list vis (list 'theorem name args hyps concl) proof) (get st 'out '()))))

		(define (memo st table k) (get (get st table empty) k #f))
		(define (remember st table k v) (put st table (put (get st table empty) k v)))
		(define (bump st field) (put st field (+ 1 (get st field 0))))

		(define (sx-eval-decls st) (reverse (get st 'out '())))

		(define (sx-eval-stats st) (map (λ (f) (cons f (get st f 0))) '(n ifs evals)))

		# --Values: a compound value is (PREFIX_vN), a local def made once per value, so that statements
		# and the values in them stay small; a nullary constructor and a symbol stand as they are

		(define (view st v) (or (and (pair? v) (memo st 'vals (car v))) v))

		(define (value? st e)
			(and (pair? e) (null? (cdr e)) (symbol? (car e))
				(or (memo st 'vals (car e)) (sym-def? (env-of st) (car e)) (and (ctor-sym (env-of st) (car e)) #t))))

		# the variables of a case lemma being made (svars) stand for values; a term with one is not ground
		(define (svar? st e) (and (symbol? e) (memq e (get st 'svars '())) #t))
		(define (ground? st e) (if (pair? e) (all (λ (x) (ground? st x)) (cdr e)) (not (svar? st e))))

		# a constructor over values that are not all ground is a tree, without a def
		(define (intern st h vs)
			(cond
				((null? vs) (values (list h) st))
				((not (all (λ (x) (ground? st x)) vs)) (values (cons h vs) st))
				# keyed by symbol and arity: constructors of the same body make the same value
				(else
					(let* ((n (cons h vs)) (s (ctor-sym (env-of st) h)) (k (key (cons (if s (sym s "/" (length vs)) h) vs))) (m (memo st 'vnames k)))
						(if m
							(values m st)
							(lets ((name st (fresh st "v")) (v (list name))
									(st (put st 'out (cons (list 'local (list 'def name '() '(class ()) '() n) #f) (get st 'out '())))))
								(values v (remember (remember st 'vals name n) 'vnames k v))))))))

		# e is constructors over values
		(define (tree? st e)
			(or (svar? st e)
				(and (pair? e) (or (value? st e) (and (ctor-sym (env-of st) (car e)) (all (λ (x) (tree? st x)) (cdr e)))))))

		(define (intern-tree st e)
			(if (or (svar? st e) (value? st e)) (values e st) (lets ((vs st (gather st intern-tree (cdr e)))) (intern st (car e) vs))))

		# the depth of e above the values in it
		(define (lit-depth st e)
			(if (or (not (pair? e)) (value? st e)) 0 (+ 1 (fold (λ (m x) (max m (lit-depth st x))) 0 (cdr e)))))

		# deeper literals than this are tied to their values by a theorem: the conversion of a literal
		# met twice in a declaration is shared, and mm0-c's stack holds each level of shared ones
		(define bridge-depth 256)

		# (values PROOF ST): PROOF of e = v for closed e that unfolds to v, PREFIX_bN once when e is deep
		(define (bridge st e v)
			(cond
				((or (not (ground? st e)) (<= (lit-depth st e) bridge-depth)) (values #f st))
				((memo st 'bridges (key e)) => (λ (n) (values n st)))
				(else
					(lets ((name st (fresh st "b")))
						(values name (remember (emit st 'local name '() '() (list 'wceq e v) 'mEqId) 'bridges (key e) name))))))

		(define (tree st v) (let ((n (view st v))) (cons (car n) (map (λ (x) (tree st x)) (cdr n)))))

		# s extended so that p is e, a value in e seen through its def
		(define (match-pat st p e s vars)
			(cond
				((not s) #f)
				((and (symbol? p) (memq p vars))
					(let ((b (assq p s))) (if b (and (equal? (cdr b) e) s) (cons (cons p e) s))))
				((symbol? p) (and (eq? p e) s))
				((not (pair? e)) #f)
				(else
					(let ((e (if (value? st e) (view st e) e)))
						(and (eq? (car p) (car e)) (= (length p) (length e))
							(fold (λ (s pq) (match-pat st (car pq) (cdr pq) s vars)) s (zip cons (cdr p) (cdr e))))))))

		# --Proofs: #false when both sides are the same up to unfolding defs, which unification sees

		(define (tr p q) (cond ((not p) q) ((not q) p) (else (list 'mEqTr p q))))
		(define (refl sort) (if (eq? sort 'wff) 'Lbiid 'mEqId))

		# --Congruence

		(define base-rules '((wceq inf sxe_eqCong) (wn inf noteqi) (wa imp aneq) (or inf oreqi)))

		# (values PROOF ST), PROOF of H A.. = H B.. from ps, of A1 = B1 .. or #false each
		(define cong
			(let ()
				# (FORM NAME), FORM imp or inf
				(define (cong-rule st h)
					(let ((env (env-of st)) (eqn (sym h "Eq")) (ceq (sym h "_eq")) (cn (sym h "_cong")))
						(cond
							((assq h base-rules) => (λ (r) (values (cdr r) st)))
							((memo st 'congs h) => (λ (r) (values r st)))
							((cong-form env h eqn) => (λ (f) (values (list f eqn) st)))
							((cong-form env h ceq) => (λ (f) (values (list f ceq) st)))
							((cong-form env h cn) => (λ (f) (values (list f cn) st)))
							((def-of env h) (make-cong st h))
							(else (error "sx-eval: no congruence for" h)))))

				(define (cong st h ps)
					(if (all not ps)
						(values #f st)
						(lets ((r st (cong-rule st h)) (args (zip (λ (p s) (or p (refl s))) ps (arg-sorts (env-of st) h))))
							(values (if (eq? (car r) 'inf) (cons (cadr r) args) (proofs-of (cadr r) '() args)) st))))

				# the congruence of t, its variables those of vp: ((X . PROOF) ...)
				(define (body-cong st t vp)
					(if (symbol? t)
						(values (let ((b (assq t vp))) (if b (cdr b) (error "sx-eval: a dummy in a body:" t))) st)
						(lets ((ps st (gather st (λ (st x) (body-cong st x vp)) (cdr t)))) (cong st (car t) ps))))

				# PREFIX_kN: (h1: A1 = B1) .. : H A.. = H B.., by H's body
				(define (make-cong st h)
					(lets ((env (env-of st)) (d (def-of env h)))
						(if (not (open-body? d)) (error "sx-eval: no body without dummies for the congruence of" h))
						(lets ((n (length (def-args d))) (sorts (arg-sorts env h))
								(names (λ (x) (map (λ (i) (sym x i)) (iota 1 1 (+ n 1)))))
								(as (names "A")) (bs (names "B")) (hs (names "h"))
								(rel (λ (s) (if (eq? s 'wff) 'wb 'wceq)))
								(p st (body-cong st (def-value d) (zip cons (def-args d) hs)))
								(name st (fresh st "k"))
								(rule (list 'inf name)))
							(values rule
								(remember
									(emit st 'local name
										(append (zip (λ (a s) (list 'reg a s '())) as sorts) (zip (λ (b s) (list 'reg b s '())) bs sorts))
										(map (λ (i) (list (list-ref hs i) (list (rel (list-ref sorts i)) (list-ref as i) (list-ref bs i)))) (iota 0 1 n))
										(list (rel (ret-sort env h)) (cons h as) (cons h bs))
										(or p (refl (ret-sort env h))))
									'congs h rule)))))

				cong))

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
					(let ((s (ctor-sym (env-of st) (car a)))) (and s (eq? s (ctor-sym (env-of st) (car b))))))))

		# (values PROOF ST), PROOF of ~ a = b, or #false when a and b are not values known to differ; for
		# ground nodes of one symbol, PREFIX_nN once per pair
		(define ne
			(let ()
				(define (ne st a b)
					(let* ((env (env-of st)) (a (view st a)) (b (view st b))
							(sa (and (pair? a) (ctor-sym env (car a)))) (sb (and (pair? b) (ctor-sym env (car b)))))
						(cond
							((and (pair? a) (pair? b) (sym-def? env (car a)) (sym-def? env (car b)))
								(if (eq? (car a) (car b)) (values #f st) (ne-sym st (car a) (car b))))
							((not (and sa sb)) (values #f st))
							((not (eq? sa sb)) (lets ((n st (ne-sym st sa sb))) (values (list 'sx_nodeNeHead n) st)))
							((not (and (ground? st a) (ground? st b))) (ne-args st a b))
							((memo st 'nes (key (list a b))) => (λ (n) (values n st)))
							(else
								(lets ((p st (ne-args st a b)))
									(if (not p)
										(values #f st)
										(lets ((name st (fresh st "n")))
											(values name (remember (emit st 'local name '() '() (list 'wn (list 'wceq a b)) p) 'nes (key (list a b)) name)))))))))

				# ~ a = b for nodes of the same symbol, by the first argument where they differ or by their arities
				(define (ne-args st a b)
					(let loop ((xs (cdr a)) (ys (cdr b)) (wrap (λ (p) (list 'sxe_neNode p))))
						(cond
							((and (null? xs) (null? ys)) (values #f st))
							((null? xs) (values (wrap '(sxn_necom ws_prNe)) st))
							((null? ys) (values (wrap 'ws_prNe) st))
							((same? st (car xs) (car ys)) (loop (cdr xs) (cdr ys) (λ (p) (wrap (list 'sxe_neCdr p)))))
							(else (lets ((n st (ne st (car xs) (car ys)))) (values (and n (wrap (list 'sxe_neCar n))) st))))))

				ne))

		# (values ARGS SUBST): the shape of values vs, each compound one as its constructor over fresh
		# variables Y1 .., and the children those stand for
		(define (shape-of st vs)
			(let loop ((vs vs) (i 1) (shape '()) (s '()))
				(if (null? vs)
					(values (reverse shape) s)
					(let ((n (memo st 'vals (car (car vs)))))
						(if n
							(let ((ys (map (λ (j) (sym "Y" (+ i j))) (iota 0 1 (length (cdr n))))))
								(loop (cdr vs) (+ i (length ys)) (cons (cons (car n) ys) shape) (append (zip cons ys (cdr n)) s)))
							(loop (cdr vs) i (cons (car vs) shape) s))))))

		# the equation of H: given in the option equations, else H_eq unless it is a congruence
		(define (equation st h)
			(or (memo st 'eqs h)
				(let ((eqn (sym h "_eq"))) (and (env-thm (env-of st) eqn) (not (imp-rule? (env-of st) h eqn)) eqn))))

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

		(define sx-eval
			(let ()
				(define (sx-eval st e)
					(let ((env (env-of st)) (st (bump st 'evals)))
						(cond
							((svar? st e) (values e #f st))
							((not (pair? e)) (error "sx-eval: a variable in a closed term:" e))
							((or (value? st e) (opaque? env e)) (values e #f st))
							((tree? st e) (lets ((v st (intern-tree st e)) (p st (bridge st e v))) (values v p st)))
							((eq? (car e) 'ws_if)
								(lets ((b pc st (decide st (cadr e))))
									(if (eq? b 'unknown)
										(values e #f st)
										(lets ((v q st (sx-eval (bump st 'ifs) (if b (caddr e) (cadddr e)))))
											(values v (tr (list (if b 'sxe_ifT 'sxe_ifF) pc) q) st)))))
							((or (eq? (car e) 'sx_head) (arg-index (car e))) (project st e))
							(else (lets ((r pr st (rewrite st e))) (if r (lets ((v q st (sx-eval st r))) (values v (tr pr q) st)) (apply-head st e)))))))

				(define (apply-head st e)
					(lets ((h (car e))
							(vps st (gather st (λ (st x) (lets ((v p st (sx-eval st x))) (values (cons v p) st))) (cdr e)))
							(vs (map car vps))
							(c st (cong st h (map cdr vps))))
						(cond
							((ctor-sym (env-of st) h) (lets ((v st (intern st h vs))) (values v c st)))
							((all (λ (v) (ground? st v)) vs) (lets ((w name st (call st h vs))) (values w (tr c name) st)))
							# a case lemma being made: a def at a constructor shape is unfolded, any other call kept
							((let ((d (def-of (env-of st) h)))
									(and (open-body? d) (not (equation st h))
										(any (λ (v) (and (pair? v) (ctor-sym (env-of st) (car v)) (pair? (cdr v)))) vs)))
								(lets ((name hs ps body (unfold-at st h vs)) (w q st (sx-eval st body))) (values w (tr c q) st)))
							# any other call there: its value a fresh variable Zi, hypothesis zi: call = Zi
							(else
								(lets ((t (cons h vs)) (zs (get st 'zcalls '())) (b (assoc t zs)))
									(if b
										(values (cadr b) (tr c (caddr b)) st)
										(lets ((i (+ 1 (length zs))) (z (sym "Z" i)) (hz (sym "z" i)))
											(values z (tr c hz)
												(put (put st 'svars (append (get st 'svars '()) (list z))) 'zcalls (append zs (list (list t z hz))))))))))))

				# (values R PROOF ST) by the first of the rules that matches e as it is, else (values #f #f ST)
				(define (rewrite st e)
					(let loop ((rs (get st 'rules '())))
						(if (null? rs)
							(values #f #f st)
							(lets ((t (env-thm (env-of st) (car rs))) (r (premises (list-ref t 4))) (c (cdr r))
									(s (and (eq? (car c) 'wceq) (pair? (cadr c)) (eq? (car (cadr c)) (car e))
										(match-pat st (cadr c) e '() (map binder-name (caddr t))))))
								(if (not s)
									(loop (cdr rs))
									(lets ((n (length (cadddr t)))
											(ps st (all-facts st (map (λ (p) (subst p s)) (append (map cadr (cadddr t)) (car r))))))
										(if ps
											(values (subst (caddr c) s) (proofs-of (car rs) (take ps n) (drop ps n)) st)
											(loop (cdr rs)))))))))

				(define (project st e)
					(lets ((env (env-of st)) (x p st (sx-eval st (cadr e))) (n (view st x)) (s (and (pair? n) (ctor-sym env (car n))))
							(k (arg-index (car e))) (c st (cong st (car e) (list p))))
						(cond
							((and (not s) (ground? st x)) (error "sx-eval: a projection of no node:" n))
							((not s) (values (list (car e) x) c st))
							((and k (> k (length (cdr n)))) (error "sx-eval: no argument" k "of" n))
							(else (values (if k (list-ref n k) (list s)) (tr c (if k (sym "sx_arg" k "Node") 'sx_headNode)) st)))))

				# (values VALUE NAME ST): H applied to values vs, proved once
				(define (call st h vs)
					(lets ((e (cons h vs)) (k (key e)) (m (memo st 'calls k)))
						(if m
							(values (cdr m) (car m) st)
							(lets ((start body st (if (any (λ (v) (memo st 'vals (car v))) vs) (by-lemma st h vs) (values #f #f st)))
									(start body st (if body (values start body st) (open st h vs)))
									(w q st (sx-eval st body))
									(name st (fresh st "c"))
									(st (emit st 'local name '() '() (list 'wceq e w) (or (tr start q) 'mEqId))))
								(values w name (remember st 'calls k (cons name w)))))))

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
					(lets ((shape s (shape-of st vs)) (k (key (cons h shape)))
							(lm st (let ((m (memo st 'lemmas k))) (if m (values m st) (make-lemma st h shape (map car s) k))))
							(fs st (all-facts st (map (λ (p) (subst p s)) (list-ref lm 1)))))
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

				(define (make-lemma st h shape vars k)
					(lets ((outer (map (λ (f) (cons f (get st f '()))) '(svars zcalls zfacts)))
							(name hs ps body (unfold-at st h shape))
							(prems (append hs ps))
							(hn (map (λ (i) (sym "h" i)) (iota 1 1 (+ 1 (length prems)))))
							(start (and name (proofs-of name (take hn (length hs)) (drop hn (length hs)))))
							(w q st (sx-eval (put (put (put st 'svars vars) 'zcalls '()) 'zfacts '()) body))
							(binders (get st 'svars '())) (zcalls (get st 'zcalls '())) (zfacts (get st 'zfacts '()))
							(st (fold (λ (st b) (put st (car b) (cdr b))) st outer))
							(lname st (fresh st "s"))
							(lm (list lname prems w zcalls (map car zfacts))))
						(values lm
							(remember
								(emit st 'local lname (map (λ (y) (list 'reg y 'class '())) binders)
									(append (zip (λ (h p) (list h p)) hn prems)
										(map (λ (zc) (list (caddr zc) (list 'wceq (car zc) (cadr zc)))) zcalls)
										(map (λ (f) (list (cadr f) (car f))) zfacts))
									(list 'wceq (cons h shape) w) (or (tr start q) 'mEqId))
								'lemmas k lm))))

				# (values TRUE? PROOF ST), TRUE? unknown when a case lemma's variables leave it open, else
				# PROOF of the condition or of its negation
				(define (decide st c)
					(case (car c)
						((wceq)
							(lets ((a pa st (sx-eval st (cadr c))) (b pb st (sx-eval st (caddr c))))
								(if (same? st a b)
									(values #t (cond ((not pb) (or pa 'mEqId)) ((not pa) (list 'sxe_sym pb)) (else (list 'sxe_eqJoin pa pb))) st)
									(lets ((n st (ne st a b)))
										(cond
											((and (not n) (ground? st a) (ground? st b)) (error "sx-eval: no proof that these differ:" (list a b)))
											((not n) (values 'unknown #f st))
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
						(else (lets ((p st (try-fact st c))) (if p (values #t p st) (error "sx-eval: no proof of the condition" c))))))

				(define (fact st w)
					(lets ((p st (try-fact st w))) (if p (values p st) (error "sx-eval: no proof of the premise" w))))

				# (values PROOF ST) of a premise, PROOF #false if there is none: a condition decided true, or
				# a fact the first intro rule whose premises have proofs proves, PREFIX_fN once when closed. In a
				# case lemma being made, a fact on its variables no rule proves is its hypothesis ai
				(define (try-fact st w)
					(if (memq (car w) '(wceq wn wa or))
						(lets ((b p st (decide st w))) (values (and (eq? b #t) p) st))
						(lets ((args st (gather st (λ (st x) (if (tree? st x) (intern-tree st x) (values x st))) (cdr w)))
								(w (cons (car w) args)) (k (key w)) (closed (ground? st w)))
							(cond
								((and closed (memo st 'facts k)) => (λ (n) (values n st)))
								((assoc w (get st 'zfacts '())) => (λ (b) (values (cadr b) st)))
								(else
									(lets ((p st (by-intros st w)))
										(cond
											((and p closed)
												(lets ((name st (fresh st "f")))
													(values name (remember (emit st 'local name '() '() w p) 'facts k name))))
											(p (values p st))
											((and (not closed) (all (λ (x) (or (svar? st x) (ground? st x))) args))
												(let* ((zs (get st 'zfacts '())) (a (sym "a" (+ 1 (length zs)))))
													(values a (put st 'zfacts (append zs (list (list w a)))))))
											(else (values #f st)))))))))

				(define (by-intros st w)
					(let loop ((rs (get st 'intros '())) (st st))
						(if (null? rs)
							(values #f st)
							(lets ((t (env-thm (env-of st) (car rs))) (r (premises (list-ref t 4)))
									(s (match-pat st (cdr r) w '() (map binder-name (caddr t)))))
								(if (not s)
									(loop (cdr rs) st)
									(lets ((hs (map (λ (h) (subst (cadr h) s)) (cadddr t)))
											(ps st (all-facts st (append hs (map (λ (p) (subst p s)) (car r))))))
										(if ps
											(values (proofs-of (car rs) (take ps (length hs)) (drop ps (length hs))) st)
											(loop (cdr rs) st))))))))

				# (values PROOFS ST) of all of ws, PROOFS #false if one has none
				(define (all-facts st ws)
					(if (null? ws)
						(values '() st)
						(lets ((p st (try-fact st (car ws))))
							(if (not p)
								(values #f st)
								(lets ((ps st (all-facts st (cdr ws)))) (values (and ps (cons p ps)) st))))))

				sx-eval))

		# --Goals

		# e with its nullary defs unfolded down to values
		(define (expand env e)
			(cond
				((not (pair? e)) e)
				((or (pair? (cdr e)) (ctor-sym env (car e)) (sym-def? env (car e))) (cons (car e) (map (λ (x) (expand env x)) (cdr e))))
				((def-of env (car e)) => (λ (d) (if (def-value d) (expand env (def-value d)) e)))
				(else e)))

		# t with each constructor as its symbol and arity
		(define (canon env t)
			(let ((s (ctor-sym env (car t))))
				(cons (if s (sym s "/" (length (cdr t))) (car t)) (map (λ (x) (canon env x)) (cdr t)))))

		(define (wrong v) (if (pair? (cdr v)) (cadr v) (list 'ws_pr v v)))

		(define (sx-eval-goals env prefix goals . options)
			(let* ((o (if (pair? options) (car options) '())) (m (let ((x (assq 'mutation o))) (and x (cdr x)))))
				(let loop ((gs goals) (st (sx-eval-start env prefix o)) (first #t))
					(if (null? gs)
						(sx-eval-decls st)
						(lets ((g (car gs)) (v p st (sx-eval st (cadr g))) (t (tree st v))
								(want (if (pair? (cddr g)) (caddr g) t))
								(_ (if (not (equal? (canon env (expand env want)) (canon env t))) (error "sx-eval:" (car g) "is" t "not" want)))
								(rhs (if (and first (equal? m "result")) (wrong want) want))
								(b st (bridge st want v))
								(p (tr p (and b (list 'sxe_sym b)))))
							(loop (cdr gs) (emit st 'pub (car g) '() '() (list 'wceq (cadr g) rhs) (or p 'mEqId)) #f))))))))
