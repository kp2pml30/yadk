# Case equations of an exported recursive (or plain) SX function F, derived from its body, nothing written by hand:
#   (rec-cases ENV F PREFIX OPTION...)   the items of `theorem PREFIX_<tags>: H1 -> .. -> F ARGS = RHS`, 1 per case
# Evaluation starts at F's step at F's graph (or F's def) over F's binders, each assumed a set; a premise `A = B`
# rewrites A, `~ A = B` and `A = B` decide that test. A test it cannot decide splits the case: a head test
# `sx_head V = sym_S` (or a disjunction of them) of a variable V of a family in the option (ctors (FAMILY CTOR...)...)
# puts each constructor for V (tag: its symbol), any other test is assumed (tag S) and denied (tag nS, S its first
# symbol, else t<k>/f<k>). A size or type fact the evaluation needs (`sx_sized E`, `sx_isNat E`, ..) and `~ N = sx_Z`
# under `sx_B0 N` become premises. RHS is the value reached, each call of a graph `g__rc_G` folded back to `g`.
# Default families: lists (sx_Nil, sx_Cons H T) and naturals (sx_Z, sx_B0 N, sx_B1 N). OPTION (unfold NAME...)
# unfolds those defs, (only TAG...) keeps the cases whose tags start so; (rec-cases-try ..) returns
# (rec-refused MESSAGE DATA...) instead of ending the load. (rec-case ENV NAME F ARGS HYPS [UNFOLD]) is 1 case at
# given arguments and premises, RHS the value reached
(define-library (bootstrap sx rec cases)
	(import (owl toplevel) (mm0 env) (only (bootstrap sx rec gen) rec-arg-k) (prefix (only (bootstrap sx lib context) mp* cong) tac-))
	(export rec-cases rec-cases-try rec-case rec-case-try rec-default-ctors)
	(begin
		(define (sym . parts)
			(string->symbol (apply string-append (map (λ (p) (cond ((symbol? p) (symbol->string p)) ((number? p) (number->string p 10)) (else p))) parts))))
		(define (str s) (symbol->string s))
		# a refusal names the generator, the function and the reason: "rec-case f: MESSAGE" DATA
		(define (refuse who f m) (error (string-append who " " (str f) ": " (car m)) (cdr m)))
		# (fail ARM MESSAGE DATA...) as (MESSAGE ARM DATA...)
		(define (fail-msg r) (cons (caddr r) (cons (cadr r) (cdddr r))))
		(define (prefix? p s) (and (>= (string-length s) (string-length p)) (equal? (substring s 0 (string-length p)) p)))
		(define (suffix? s x) (let ((n (string-length s)) (m (string-length x))) (and (>= n m) (equal? (substring s (- n m) n) x))))
		(define (strip s x) (substring s 0 (- (string-length s) (string-length x))))
		(define (drop-str s k) (substring s k (string-length s)))
		(define (subst e m) (cond ((and (symbol? e) (assq e m)) => cdr) ((pair? e) (cons (car e) (map (λ (a) (subst a m)) (cdr e)))) (else e)))
		(define (zip2 a b) (if (null? a) '() (cons (cons (car a) (car b)) (zip2 (cdr a) (cdr b)))))
		(define (vars e acc)
			(cond ((symbol? e) (if (memq e acc) acc (append acc (list e)))) ((pair? e) (fold (λ (acc a) (vars a acc)) acc (cdr e))) (else acc)))
		# BASE, else BASE<k> for the least k, not in USED
		(define (fresh-name base used) (if (not (memq base used)) base (let loop ((k 1)) (let ((v (sym base k))) (if (memq v used) (loop (+ k 1)) v)))))
		(define (sym-term? t) (and (pair? t) (null? (cdr t)) (symbol? (car t)) (prefix? "sym_" (str (car t)))))
		(define (app lemma ps) (if (null? ps) (list 'La1i lemma) (apply tac-mp* (cons lemma ps))))
		(define (closed p) (list 'La1i p))
		(define (tr p q) (cond ((not p) q) ((not q) p) (else (list 'mEqTrd p q))))
		# heads whose congruence is not NAMEEq, as (bootstrap sx lib context) has them
		(define cong-renamed '(sx_arg1 ms))
		(define type-preds '(sx_isNat sx_isBool sx_isOrdering))
		(define rec-default-ctors
			'(((sym_Nil sym_Cons) (sx_Nil) (sx_Cons H T))
				((sym_Z sym_B0 sym_B1) (sx_Z) (sx_B0 N) (sx_B1 N))))
		(define (opt opts k d) (let ((o (assq k opts))) (if o (cdr o) d)))

		# 1 evaluation of F at ARGS under HYPS; ABORT takes (fail MSG ..) or (need C POLARITY), POLARITY #t (a
		# premise), #f (its negation a premise) or split; else the item, RHS the value reached; with a test PROBE (else
		# #f), whether that test decides
		(define (case-in abort env name f args hyps unfold-names probe)
			(define (fail . xs) (abort (cons 'fail (cons name xs))))
			(define (need c pol) (abort (list 'need c pol)))
			(define n (length hyps))
			(define (hyp k) (let loop ((m n)) (cond ((= m 1) 'Lid) ((= k m) 'anr) (else (list 'Lsyl (loop (- m 1)) 'anl)))))
			(define hyp-of (let loop ((hs hyps) (k 1) (out '())) (if (null? hs) (reverse out) (loop (cdr hs) (+ k 1) (cons (cons (car hs) (hyp k)) out)))))
			(define (def-of h) (let ((d (and (symbol? h) (env-term env h)))) (and d (eq? (decl-kind d) 'def) (= (length d) 6) (list-ref d 5) d)))
			# D's body at AS, its dummies renamed away from the variables of AS
			(define (body-at d as)
				(let* ((ds (map car (list-ref d 4)))
						(ren (let loop ((ds ds) (u (fold (λ (acc a) (vars a acc)) ds as)) (out '()))
							(if (null? ds)
								out
								(let ((y (if (any (λ (a) (memq (car ds) (vars a '()))) as) (fresh-name (car ds) u) (car ds))))
									(loop (cdr ds) (cons y u) (cons (cons (car ds) y) out)))))))
					(subst (list-ref d 5) (append (zip2 (map binder-name (caddr d)) as) ren))))
			(define (thm h) (let ((t (and (symbol? h) (env-thm env h)))) (and t (eq? (decl-kind t) 'theorem) t)))
			(define (node-of t)
				(cond
					((not (pair? t)) #f)
					((eq? (car t) 'sx_node) t)
					((def-of (car t)) => (λ (d) (let ((b (body-at d (cdr t)))) (and (pair? b) (eq? (car b) 'sx_node) (sym-term? (cadr b)) b))))
					(else #f)))
			(define (fact e) (let loop ((hs hyps)) (cond ((null? hs) #f) ((and (eq? (car (car hs)) 'wceq) (equal? (cadr (car hs)) e)) (car hs)) (else (loop (cdr hs))))))
			(define (has-var? a m) (cond ((symbol? a) (and (assq a m) #t)) ((pair? a) (any (λ (x) (has-var? x m)) (cdr a))) (else #f)))
			# G -> H AS = H AS' from PS, G -> A = A' or #f per argument; a head with no congruence lemma by its def's body
			(define (cong h as ps)
				(if (or (memq h cong-renamed) (thm (sym h "Eq")))
					(cdr (tac-cong (cons h as) (map (λ (ap) (cons (car ap) (cons (car ap) (cdr ap)))) (filter cdr (zip2 as ps)))))
					(let ((d (def-of h)))
						(if (not d) (fail "no congruence for" h))
						(let ((m (zip2 (map binder-name (caddr d)) (map (λ (p) (or p (closed 'mEqId))) ps))))
							(let walk ((b (list-ref d 5)))
								(cond
									((and (symbol? b) (assq b m)) => cdr)
									((and (pair? b) (pair? (cdr b)) (has-var? b m)) (cong (car b) (cdr b) (map (λ (a) (and (has-var? a m) (walk a))) (cdr b))))
									(else (closed 'mEqId))))))))
			(define (unpack p k)
				(cond ((= k 1) (list p)) ((and (pair? p) (eq? (car p) 'ws_pr)) (cons (cadr p) (unpack (caddr p) (- k 1)))) (else (fail "not a pack" p))))
			(define (pack as) (if (null? (cdr as)) (car as) (list 'ws_pr (car as) (pack (cdr as)))))
			# argument K of an argument list, or #f
			(define (nth-arg l k) (and (pair? l) (eq? (car l) 'ws_pr) (if (= k 1) (cadr l) (nth-arg (caddr l) (- k 1)))))
			# (values E' PROOF), PROOF: G -> E = E', #f when E' is E
			(define (norm e)
				(cond
					((fact e) => (λ (h) (lets ((e2 p2 (norm (caddr h)))) (values e2 (tr (cdr (assoc h hyp-of)) p2)))))
					((not (pair? e)) (values e #f))
					((eq? (car e) 'ws_if)
						(lets ((b pc (decide (cadr e) 'split)) (e2 p2 (norm (if b (caddr e) (cadddr e)))))
							(values e2 (tr (list 'Lsyl (if b 'ws_ifT 'ws_ifF) pc) p2))))
					((and (eq? (car e) 'rec_app) (pair? (cadr e)) (suffix? (str (car (cadr e))) "__rc_G"))
						(let* ((g (string->symbol (strip (str (car (cadr e))) "__rc_G"))) (d (def-of g)))
							(if (not d) (fail "no def" g))
							(lets ((e2 p2 (norm (cons g (unpack (caddr e) (length (caddr d))))))) (values e2 (tr (closed 'mEqId) p2)))))
					(else
						(lets ((rs (map (λ (a) (lets ((x p (norm a))) (cons x p))) (cdr e)))
								(e1 (cons (car e) (map car rs)))
								(p1 (if (any cdr rs) (cong (car e) (cdr e) (map cdr rs)) #f))
								(e2 p2 (reduce e1)))
							(cond
								(p2 (lets ((e3 p3 (norm e2))) (values e3 (tr p1 (tr p2 p3)))))
								# a premise E = V about the normalized term
								((and p1 (fact e1)) => (λ (h) (lets ((e3 p3 (norm (caddr h)))) (values e3 (tr p1 (tr (cdr (assoc h hyp-of)) p3))))))
								(else (values e1 p1)))))))
			(define (reduce e)
				(let ((h (car e)) (a (and (pair? (cdr e)) (cadr e))))
					(cond
						((and (eq? h 'ws_fst) (pair? a) (eq? (car a) 'ws_pr)) (values (cadr a) (closed 'ws_fstPr)))
						((and (eq? h 'ws_snd) (pair? a) (eq? (car a) 'ws_pr)) (values (caddr a) (closed 'ws_sndPr)))
						((and (assq h rec-arg-k) (node-of a))
							=> (λ (b) (let ((v (nth-arg (caddr b) (cdr (assq h rec-arg-k))))) (if v (values v (closed (sym h "Node"))) (values e #f)))))
						((and (eq? h 'sx_head) (node-of a)) => (λ (b) (values (cadr b) (closed 'sx_headNode))))
						((fact e) (values e #f))
						((memq h unfold-names) (values (body-at (def-of h) (cdr e)) (closed 'mEqId)))
						(else (values e #f)))))
			(define (head-sym t) (cond ((sym-term? t) t) ((node-of t) => cadr) (else #f)))
			(define (sym-ne s t)
				(let ((a (sym (car s) "_ne_" (drop-str (str (car t)) 4))) (b (sym (car t) "_ne_" (drop-str (str (car s)) 4))))
					(cond ((thm a) (closed a)) ((thm b) (closed (list 'sxn_necom b))) (else (fail "no inequality" s t)))))
			(define (head-proof t) (lets ((s p (norm (list 'sx_head t)))) p))
			# G -> ~ L = R for normal L R, or #f
			(define (ne l r)
				(cond
					((and (sym-term? l) (sym-term? r)) (sym-ne l r))
					((and (head-sym l) (head-sym r)) (list 'sxx_neHead (head-proof l) (head-proof r) (sym-ne (head-sym l) (head-sym r))))
					((and (equal? r '(sx_Z)) (pair? l) (concludes? (sym (car l) "Nz") (cdr l) (list 'wn (list 'wceq l r))))
						(use (sym (car l) "Nz") (cdr l)))
					(else #f)))
			# LEMMA, a theorem of the environment over as many binders as AS, concludes C at AS
			(define (concludes? lemma as c)
				(let ((t (thm lemma)))
					(and t (= (length (list-ref t 2)) (length as))
						(equal? c (subst (let loop ((s (list-ref t 4))) (if (eq? (car s) 'wi) (loop (caddr s)) s)) (zip2 (map binder-name (list-ref t 2)) as))))))
			# a theorem `P1 -> .. -> C` of the environment at ARGS, each premise proved by PF (default: decided)
			(define (use-by lemma as pf)
				(let* ((t (thm lemma)) (m (zip2 (map binder-name (list-ref t 2)) as)))
					(let loop ((s (list-ref t 4)) (ps '()))
						(if (eq? (car s) 'wi)
							(loop (caddr s) (cons (pf (subst (cadr s) m)) ps))
							(app lemma (reverse ps))))))
			(define (prove c) (lets ((b p (decide c #t))) (if b p (fail "false" c))))
			(define (use lemma as) (use-by lemma as prove))
			# a probe in a copy of this evaluation, whose failures and requests answer #f
			(define (decidable? d) (call/cc (λ (k) (case-in (λ (_) (k #f)) env name f args hyps unfold-names d))))
			(define (decidable-in d)
				(cond
					((or (assoc d hyp-of) (assoc (list 'wn d) hyp-of)) #t)
					((eq? (car d) 'wn) (decidable? (cadr d)))
					((memq (car d) '(or wa)) (and (decidable? (cadr d)) (decidable? (caddr d))))
					((eq? (car d) 'wceq) (lets ((l pl (norm (cadr d))) (r pr (norm (caddr d)))) (or (equal? l r) (and (ne l r) #t))))
					(else #f)))
			# (values #t G -> C) or (values #f G -> ~ C); POL the polarity asked of a premise C would be
			(define (decide c pol)
				(cond
					((assoc c hyp-of) => (λ (h) (values #t (cdr h))))
					((assoc (list 'wn c) hyp-of) => (λ (h) (values #f (cdr h))))
					((eq? (car c) 'wn) (lets ((b p (decide (cadr c) (if (boolean? pol) (not pol) pol)))) (if b (fail "a negation that fails" c) (values #t p))))
					# a connective with an undecidable side is asked for whole
					((eq? (car c) 'or)
						(let ((d1 (decidable? (cadr c))) (d2 (decidable? (caddr c))))
							(lets ((b1 p1 (if d1 (decide (cadr c) 'split) (values #f #f))) (b2 p2 (if (and d2 (not b1)) (decide (caddr c) 'split) (values #f #f))))
								(cond
									(b1 (values #t (list 'Lsyl 'orl p1)))
									(b2 (values #t (list 'Lsyl 'orr p2)))
									((and d1 d2) (values #f (list 'mtd p1 (list 'eord '(exp anr) (list 'exp (list 'Lmpd 'anr (list 'Lsyl 'absurd (list 'Lsyl p2 'anl))))))))
									(else (need c pol))))))
					((eq? (car c) 'wa)
						(let ((d1 (decidable? (cadr c))) (d2 (decidable? (caddr c))))
							(lets ((b1 p1 (if d1 (decide (cadr c) 'split) (values #t #f))) (b2 p2 (if (and d2 b1) (decide (caddr c) 'split) (values #t #f))))
								(cond
									((and d1 (not b1)) (values #f (list 'mtd p1 '(exp (Lsyl anl anr)))))
									((and d2 (not b2)) (values #f (list 'mtd p2 '(exp (Lsyl anr anr)))))
									((and d1 d2) (values #t (list 'iand p1 p2)))
									(else (need c pol))))))
					((eq? (car c) 'sx_sized)
						(lets ((e2 p (norm (cadr c))) (h (assoc (list 'sx_sized e2) hyp-of)))
							(if (not h) (need (list 'sx_sized e2) #t))
							(values #t (if p (list 'mpbird (list 'Lsyl 'sx_sizedEq p) (cdr h)) (cdr h)))))
					((memq (car c) type-preds) (let ((p (type-proof (car c) (cadr c) #t))) (values #t p)))
					((eq? (car c) 'wceq)
						(lets ((l pl (norm (cadr c))) (r pr (norm (caddr c))))
							(if (equal? l r)
								(values #t (tr pl (if pr (list 'Lsyl 'Teqcom pr) (closed 'mEqId))))
								(let ((q (or (ne l r) (let ((h (assoc (list 'wn (list 'wceq l r)) hyp-of))) (and h (cdr h))))))
									(cond
										((and (not q) (assoc (list 'wceq l r) hyp-of))
											=> (λ (h) (values #t (tr pl (tr (cdr h) (if pr (list 'Lsyl 'Teqcom pr) #f))))))
										((not q) (need (list 'wceq l r) pol))
										(else (values #f
											(let ((q (if pr (list 'mtbird (list 'Lsyl 'Teqeq2 pr) q) q)))
												(if pl (list 'mtbird (list 'Lsyl 'Teqeq1 pl) q) q)))))))))
					(else (need c pol))))
			# G -> P E; NEED? asks for a premise where no proof is found, else #f
			(define (type-proof P e need?)
				(cond
					((assoc (list P e) hyp-of) => cdr)
					(else
						(lets ((e2 p (norm e)))
							(if p
								(let ((q (type-proof P e2 need?))) (and q (list 'mpbird (list 'Lsyl 'sx_indCong p) q)))
								(or
									(cond
										((not (pair? e)) #f)
										((and (eq? P 'sx_isNat) (equal? e '(sx_Z))) (closed 'sx_isNat_Z))
										((and (eq? P 'sx_isNat) (eq? (car e) 'sx_B1)) (let ((q (type-proof P (cadr e) need?))) (and q (list 'Lsyl 'sx_isNat_B1 q))))
										((and (eq? P 'sx_isNat) (eq? (car e) 'sx_B0))
											(let ((q (type-proof P (cadr e) need?)))
												(and q (if need?
														(list 'sylc 'sx_isNat_B0 q (prove (list 'wn (list 'wceq (cadr e) '(sx_Z)))))
														(lets ((b z (decide-quiet (list 'wceq (cadr e) '(sx_Z))))) (and (eq? b #f) (list 'sylc 'sx_isNat_B0 q z)))))))
										((and (null? (cdr e)) (thm (sym P "_" (drop-str (str (car e)) 3)))) (closed (sym P "_" (drop-str (str (car e)) 3))))
										((concludes? (sym (car e) "Ty") (cdr e) (list P e)) (use (sym (car e) "Ty") (cdr e)))
										(else #f))
									(and need? (need (list P e) #t))))))))
			# decide with no premise asked: (values #t/#f PROOF) or (values 'unknown #f)
			(define (decide-quiet c)
				(cond
					((assoc c hyp-of) => (λ (h) (values #t (cdr h))))
					((assoc (list 'wn c) hyp-of) => (λ (h) (values #f (cdr h))))
					(else (values 'unknown #f))))
			(define (set-proof e)
				(cond
					((and (pair? e) (eq? (car e) 'ws_pr)) (list 'sylc 'ws_prSet (set-proof (cadr e)) (set-proof (caddr e))))
					((assoc (list 'ws_isSet e) hyp-of) => cdr)
					((and (pair? e) (eq? (car e) 'ws_if)) (list 'sylc 'sxx_ifSet (set-proof (caddr e)) (set-proof (cadddr e))))
					# a recursive function's value is a set at any argument
					((and (pair? e) (symbol? (car e)) (thm (sym (car e) "__rc_set"))) (closed (sym (car e) "__rc_set")))
					((and (pair? e) (find (λ (l) (concludes? l (cdr e) (list 'ws_isSet e))) (list (sym (car e) "_set") (sym (car e) "Set"))))
						=> (λ (l) (use-by l (cdr e) (λ (c) (if (eq? (car c) 'ws_isSet) (set-proof (cadr c)) (prove c))))))
					((any (λ (P) (type-proof P e #f)) type-preds) => (λ (p) (list 'Lsyl 'sx_indSet p)))
					((and (pair? e) (def-of (car e))) => (λ (d) (set-proof (body-at d (cdr e)))))
					(else (fail "no sethood" e))))
			(if probe (decidable-in probe) (lets ((rc (sym f "__rc"))
					(step (def-of (sym rc "_step")))
					(fd (or (def-of f) (fail "no def" f)))
					(start (if step (body-at step (list (list (sym rc "_G")) (pack args))) (body-at fd args)))
					(leaf pl (norm start))
					(core (if step
							(tr (list 'Lsyl (sym rc "_eqst") (set-proof (pack args)))
								(tr (list 'Lsyl 'rec_stEq (or pl (closed 'mEqId))) (list 'Lsyl 'rec_stId (set-proof leaf))))
							(or pl (closed 'mEqId))))
					(concl (fold (λ (c h) (list 'wi h c)) (list 'wceq (cons f args) leaf) (reverse hyps)))
					(proof (if (= n 0) (list 'ax_mp 'tru core) (let loop ((p core) (k n)) (if (<= k 1) p (loop (list 'exp p) (- k 1))))))
					(bs (map (λ (v) (list 'reg v 'class '())) (fold (λ (acc t) (vars t acc)) '() (append args hyps (list leaf))))))
				(list 'pub (list 'theorem name bs '() concl) proof))))

		(define (case-try env name f args hyps unfold-names)
			(call/cc (λ (k) (case-in k env name f args hyps unfold-names #f))))
		(define (rec-case-try env name f args hyps . opt)
			(let ((r (case-try env name f args hyps (if (pair? opt) (car opt) '()))))
				(cond ((eq? (car r) 'need) (list 'rec-refused "undecided" (cadr r))) ((eq? (car r) 'fail) (cons 'rec-refused (fail-msg r))) (else r))))
		(define (rec-case . args)
			(let ((r (apply rec-case-try args))) (if (eq? (car r) 'rec-refused) (refuse "rec-case" (list-ref args 1) (cdr r)) r)))

		# the variable a head test is about: (V . SYMS) for sx_head V = sym_S (\/ ..) with V a symbol, else #f
		(define (head-test c)
			(cond
				((and (eq? (car c) 'wceq) (pair? (cadr c)) (eq? (car (cadr c)) 'sx_head) (symbol? (cadr (cadr c))) (sym-term? (caddr c)))
					(cons (cadr (cadr c)) (list (car (caddr c)))))
				((eq? (car c) 'or)
					(let ((a (head-test (cadr c))) (b (head-test (caddr c))))
						(and a b (eq? (car a) (car b)) (cons (car a) (append (cdr a) (cdr b))))))
				(else #f)))

		# a constructor's tag: its node's symbol, from its def, else its name without a leading sx_
		(define (ctor-tag env c)
			(let* ((d (env-term env c)) (b (and d (eq? (decl-kind d) 'def) (= (length d) 6) (list-ref d 5))))
				(if (and (pair? b) (eq? (car b) 'sx_node) (sym-term? (cadr b))) (drop-str (str (car (cadr b))) 4) (if (prefix? "sx_" (str c)) (drop-str (str c) 3) (str c)))))
		(define (rec-cases-in no env f prefix opts)
			(lets ((fams (opt opts 'ctors rec-default-ctors)) (unfold-names (opt opts 'unfold '())) (only (opt opts 'only #f))
					(fd (or (let ((d (env-term env f))) (and d (eq? (decl-kind d) 'def) d)) (no (list "no def" f))))
					(xs (map binder-name (caddr fd)))
					(name-of (λ (tags) (apply sym (cons prefix (apply append (map (λ (t) (list "_" t)) (reverse tags))))))))
				# a case is kept while its tags and ONLY agree on their common start
				(define (keep? tags) (or (not only) (let loop ((o only) (t (reverse tags))) (or (null? o) (null? t) (and (equal? (car o) (car t)) (loop (cdr o) (cdr t)))))))
				# cases: (TAGS ARGS HYPS K) with K the counter of tests tagged by number
				(let loop ((work (list (list '() xs (map (λ (x) (list 'ws_isSet x)) xs) 0))) (out '()))
					(if (null? work)
						(reverse out)
						(lets ((c (car work)) (tags (car c)) (args (cadr c)) (hyps (caddr c)) (k (cadddr c)))
							(if (not (keep? tags))
								(loop (cdr work) out)
								(let ((r (case-try env (name-of tags) f args hyps unfold-names)))
									(case (car r)
										((fail) (no (fail-msg r)))
										((need)
											(lets ((t (cadr r)) (pol (caddr r)) (ht (head-test t))
													(fam (and ht (find (λ (fm) (memq (cadr ht) (car fm))) fams))))
												(cond
													((member t hyps) (no (list "undecided under its premise" t)))
													((eq? pol #t) (loop (cons (list tags args (append hyps (list t)) k) (cdr work)) out))
													((eq? pol #f) (loop (cons (list tags args (append hyps (list (list 'wn t))) k) (cdr work)) out))
													(fam
														(lets ((v (car ht))
																(used (fold (λ (acc e) (vars e acc)) '() (append args hyps)))
																(splits (map (λ (ct)
																		(lets ((as (map (λ (a) (fresh-name a used)) (cdr ct))) (ct2 (cons (car ct) as)) (m (list (cons v ct2))))
																			(list (cons (ctor-tag env (car ct)) tags)
																				(map (λ (a) (subst a m)) args)
																				(append (map (λ (h) (subst h m)) (filter (λ (h) (not (equal? h (list 'ws_isSet v)))) hyps))
																					(map (λ (a) (list 'ws_isSet a)) as))
																				k)))
																	(cdr fam))))
															(loop (append splits (cdr work)) out)))
													(else
														(lets ((tag (if ht (drop-str (str (cadr ht)) 4) (sym "t" k)))
																(ntag (if ht (string-append "n" tag) (sym "f" k))))
															(loop (append (list (list (cons tag tags) args (append hyps (list t)) (+ k 1))
																		(list (cons ntag tags) args (append hyps (list (list 'wn t))) (+ k 1)))
																	(cdr work))
																out))))))
										(else (loop (cdr work) (cons r out)))))))))))
		(define (rec-cases-try env f prefix . opts)
			(call/cc (λ (k) (rec-cases-in (λ (m) (k (cons 'rec-refused m))) env f prefix opts))))
		(define (rec-cases . args)
			(let ((r (apply rec-cases-try args))) (if (and (pair? r) (eq? (car r) 'rec-refused)) (refuse "rec-cases" (list-ref args 1) (cdr r)) r)))))
