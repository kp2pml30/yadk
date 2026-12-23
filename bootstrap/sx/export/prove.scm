# The prover of the export: refine terms for G -> φ, G a left-nested conjunction of facts, by
# deciding head tests and splitting typed paths through their types' inversion lemmas.
# A context is (FACTS BASE): FACTS ((WFF . PROOF of G -> WFF) ...), BASE the wffs given (not derived
# by a split), whose undecided paths a failing goal splits. A goal maps a context to (ok PROOF),
# (need PATH) or (fail MESSAGE). A world W is an alist of procedures:
#   inv (FACT) → (LEMMA DISJUNCT ...) for a type fact (sx_isT .. P), LEMMA: FACT -> D1 \/ D2 \/ ..
#   ne (S T) → a proof of ~ S = T for symbols sym_S sym_T; con (HEAD) → its symbol for a constructor
#   derive (FACT) → ((WFF . LEMMA) ...), WFF from FACT by LEMMA
#   class (K) → (PRED EL ELE) for a type's class K: PRED of a term, EL: PRED -> . e. K, ELE back
#   class-of-pred (PRED-WFF) → the class K of a type fact
#   intro (K E) → (LEMMA HYP ...) for a constructor term E of class K, LEMMA: HYP -> .. -> PRED E
#   call (W CTX E K) → a goal's result for a function call, helper or recursive call, else #f
#   typeof (W CTX E) → the class of a helper or call E, proven when a split needs it, else #f
#   sized (W CTX E) → a proof of G -> sx_sized E from E's type fact, else #f
#   all-sized (W CTX K) → a proof of G -> sxx_allSized K, else #f
#   twin (K) → (PRED . LEMMA): for a class of 2 names, a nested member's and its instance's, the other's
#              predicate of a term and LEMMA from it to K's, else #f
(define-library (bootstrap sx export prove)
	(import (owl toplevel) (bootstrap sx export util))
	(export ctx-of ctx-extend ctx-fact solve eval-wff tymem head-of nonzero prove-hyp seq need-path type-fact contradiction)
	(begin
		(define (w-get w key) (cdr (assq key w)))
		(define (ok pf) (list 'ok pf))
		(define (ok? r) (eq? (car r) 'ok))

		(define arg-sels '(sx_arg1 sx_arg2 sx_arg3 sx_arg4 sx_arg5 sx_arg6 sx_arg7 sx_arg8))
		(define (sym-term? t)
			(and (pair? t) (null? (cdr t)) (symbol? (car t)) (prefix? "sym_" (symbol->string (car t)))))
		(define (con-head w t) (and (pair? t) (symbol? (car t)) ((w-get w 'con) (car t))))

		(define (decompose w F pf)
			(let ((here (list (cons F pf))))
				(cond
					((not (pair? F)) here)
					((eq? (car F) 'wa)
						(append here (append (decompose w (cadr F) (list 'Lsyl 'anl pf)) (decompose w (caddr F) (list 'Lsyl 'anr pf)))))
					((and (eq? (car F) 'wceq) (con-head w (caddr F)))
						(append here
							(list (cons (list 'wceq (list 'sx_head (cadr F)) (list (con-head w (caddr F))))
								(list 'mEqTrd (list 'Lsyl 'sx_headEq pf) '(La1i sx_headNode))))))
					(else
						(append here (append-map (λ (d) (decompose w (car d) (list 'Lsyl (cdr d) pf))) ((w-get w 'derive) F)))))))

		# the context of hypotheses H1 .. Hn, G = H1 /\ .. /\ Hn
		(define (atoms F) (if (and (pair? F) (eq? (car F) 'wa)) (append (atoms (cadr F)) (atoms (caddr F))) (list F)))
		(define (ctx-of w hyps)
			(list (append-map (λ (i) (decompose w (list-ref hyps (- i 1)) (acc (length hyps) i))) (iota1 (length hyps))) (append-map atoms hyps)))
		# G /\ F, F in the base unless derived
		(define (ctx-extend w ctx F base?)
			(list (append (map (λ (f) (cons (car f) (list 'Lsyl (cdr f) 'anl))) (car ctx)) (decompose w F 'anr))
				(if base? (append (cadr ctx) (atoms F)) (cadr ctx))))
		(define (ctx-fact ctx F) (cond ((assoc F (car ctx)) => cdr) (else #f)))

		(define (head-fact? F P) (and (pair? F) (eq? (car F) 'wceq) (equal? (cadr F) (list 'sx_head P)) (sym-term? (caddr F))))
		# (SYM . PROOF of G -> sx_head P = SYM) or #f
		(define (head-of w ctx P)
			(cond
				((find (λ (f) (head-fact? (car f) P)) (car ctx)) => (λ (f) (cons (car (caddr (car f))) (cdr f))))
				((con-head w P) => (λ (s) (cons s '(La1i sx_headNode))))
				(else #f)))
		(define (type-fact w ctx P)
			(find (λ (f) (and (pair? (car f)) (equal? (last (car f) #f) P) ((w-get w 'inv) (car f)))) (car ctx)))
		# the typed path to split to learn P's head
		(define (need-path w ctx P)
			(cond
				((and (type-fact w ctx P) (not (head-of w ctx P))) P)
				((and (not (type-fact w ctx P)) (not (head-of w ctx P)) ((w-get w 'typeof) w ctx P))
					=> (λ (K) (and (not (ctx-fact ctx (list 'wcel P K))) P)))
				((and (pair? P) (memq (car P) arg-sels) (pair? (cdr P))) (need-path w ctx (cadr P)))
				(else #f)))

		(define (ne w s t) ((w-get w 'ne) s t))

		# (t PROOF) | (f PROOF of ~) | (u PATH-or-#f); LOOK? looks phi and ~ phi up in the facts, pos phi only
		(define (ev w ctx phi look?)
			(define (eq A B)
				(cond
					((and (pair? A) (eq? (car A) 'sx_head) (sym-term? B))
						(let ((h (head-of w ctx (cadr A))))
							(cond
								((not h) (list 'u (need-path w ctx (cadr A))))
								((eq? (car h) (car B)) (list 't (cdr h)))
								((ne w (car h) (car B)) => (λ (n) (list 'f (list 'mtbird (list 'Lsyl 'Teqeq1 (cdr h)) (list 'La1i n)))))
								(else '(u #f)))))
					((or (con-head w A) (con-head w B))
						(let ((ha (head-of w ctx A)) (hb (head-of w ctx B)))
							(cond
								((and ha hb (not (eq? (car ha) (car hb))))
									(let ((n (ne w (car ha) (car hb)))) (if n (list 'f (list 'sxx_neHead (cdr ha) (cdr hb) (list 'La1i n))) '(u #f))))
								((not ha) (list 'u (need-path w ctx A)))
								((not hb) (list 'u (need-path w ctx B)))
								(else '(u #f)))))
					(else '(u #f))))
			(cond
				((and look? (ctx-fact ctx phi)) => (λ (pf) (list 't pf)))
				((and (eq? look? #t) (ctx-fact ctx (list 'wn phi))) => (λ (pf) (list 'f pf)))
				((not (pair? phi)) '(u #f))
				(else
					(case (car phi)
						((wtru) '(t (La1i tru)))
						((wn)
							(let ((a (ev w ctx (cadr phi) #t)))
								(case (car a) ((t) (list 'f (list 'Lsyl 'notnot1 (cadr a)))) ((f) (list 't (cadr a))) (else a))))
						((wa)
							(let* ((a (ev w ctx (cadr phi) #t)) (b (if (eq? (car a) 'f) a (ev w ctx (caddr phi) #t))))
								(cond
									((eq? (car a) 'f) (list 'f (list 'mtd (cadr a) '(La1i anl))))
									((eq? (car b) 'f) (list 'f (list 'mtd (cadr b) '(La1i anr))))
									((and (eq? (car a) 't) (eq? (car b) 't)) (list 't (list 'iand (cadr a) (cadr b))))
									((eq? (car a) 'u) a)
									(else b))))
						((or)
							(let* ((a (ev w ctx (cadr phi) #t)) (b (if (eq? (car a) 't) a (ev w ctx (caddr phi) #t))))
								(cond
									((eq? (car a) 't) (list 't (list 'Lsyl 'orl (cadr a))))
									((eq? (car b) 't) (list 't (list 'Lsyl 'orr (cadr b))))
									((and (eq? (car a) 'f) (eq? (car b) 'f)) (list 'f (list 'Lsyl '(bi2i notor) (list 'iand (cadr a) (cadr b)))))
									((eq? (car a) 'u) a)
									(else b))))
						((wceq) (eq (cadr phi) (caddr phi)))
						((sx_sized)
							(let ((pf ((w-get w 'sized) w ctx (cadr phi)))) (if pf (list 't pf) (list 'u (need-path w ctx (cadr phi))))))
						(else '(u #f))))))
		(define (eval-wff w ctx phi) (ev w ctx phi #t))

		# G -> anything, from 2 facts that contradict
		(define (contradiction w ctx)
			(let ((heads (filter (λ (f) (and (pair? (car f)) (eq? (car (car f)) 'wceq) (pair? (cadr (car f)))
							(eq? (car (cadr (car f))) 'sx_head) (sym-term? (caddr (car f)))))
						(car ctx))))
				(or
					(any (λ (f) (any (λ (g)
								(and (equal? (cadr (car f)) (cadr (car g))) (not (equal? (caddr (car f)) (caddr (car g))))
									(let ((n (ne w (car (caddr (car f))) (car (caddr (car g))))))
										(and n (list 'sylc 'absurd (list 'mtbird (list 'Lsyl 'Teqeq1 (cdr f)) (list 'La1i n)) (cdr g))))))
							heads))
						heads)
					(any (λ (f)
							(and (pair? (car f)) (memq (car (car f)) '(wn or))
								# not by the fact itself
								(let ((e (if (eq? (car (car f)) 'wn) (ev w ctx (cadr (car f)) 'pos) (ev w ctx (car f) #f))))
									(case (car e)
										((t) (and (eq? (car (car f)) 'wn) (list 'sylc 'absurd (cdr f) (cadr e))))
										((f) (and (eq? (car (car f)) 'or) (list 'sylc 'absurd (cadr e) (cdr f))))
										(else #f)))))
						(car ctx)))))

		(define (splittable? w ctx P) (and P (type-fact w ctx P) (not (head-of w ctx P))))

		(define (seq rs k)
			(let loop ((rs rs) (pfs '()))
				(cond ((null? rs) (k (reverse pfs))) ((ok? (car rs)) (loop (cdr rs) (cons (cadr (car rs)) pfs))) (else (car rs)))))

		# the goal in context, splitting where it needs a head or a base fact is undecided; an untyped
		# path with a known type gets its type first
		(define (solve-in w ctx goal tymem)
			(define (split P)
				(lets ((tf (type-fact w ctx P)) (inv ((w-get w 'inv) (car tf))))
					(let loop ((ds (cdr inv)) (cases '()))
						(if (null? ds)
							(let ((cs (reverse cases)))
								(ok (list 'Lmpd (list 'Lsyl (car inv) (cdr tf)) (fold (λ (acc c) (list 'eord acc c)) (car cs) (cdr cs)))))
							(let ((r (solve-in w (ctx-extend w ctx (car ds) #f) goal tymem)))
								(if (ok? r) (loop (cdr ds) (cons (list 'exp (cadr r)) cases)) r))))))
			(define (cut P K)
				(let ((r (solve-in w ctx (λ (cx) (tymem w cx P K)) tymem)))
					(if (ok? r)
						(let ((r2 (solve-in w (ctx-extend w ctx (list 'wcel P K) #f) goal tymem)))
							(if (ok? r2) (ok (list 'Lmpd (cadr r) (list 'exp (cadr r2)))) r2))
						r)))
			(define (step P)
				(cond
					((splittable? w ctx P) (split P))
					((and P (not (type-fact w ctx P)) ((w-get w 'typeof) w ctx P))
						=> (λ (K) (and (not (ctx-fact ctx (list 'wcel P K))) (cut P K))))
					(else #f)))
			(cond
				((contradiction w ctx) => ok)
				(else
					(let ((r (goal ctx)))
						(cond
							((ok? r) r)
							((and (eq? (car r) 'need) (step (cadr r))) => (λ (r) r))
							(else
								(let ((p (any (λ (F) (let ((e (if (and (pair? F) (eq? (car F) 'wn)) (ev w ctx (cadr F) 'pos) (ev w ctx F #f)))) (and (eq? (car e) 'u) (splittable? w ctx (cadr e)) (cadr e))))
											(cadr ctx))))
									(cond
										(p (split p))
										((eq? (car r) 'need) (list 'fail (str "cannot split " (cadr r))))
										(else r)))))))))

		# G -> HYP for a hypothesis of an intro or typing lemma
		(define (hyp-in w ctx h tymem)
			(cond
				((eq? (car h) 'wcel) (tymem w ctx (cadr h) (caddr h)))
				((eq? (car h) 'sxx_allSized)
					(let ((pf ((w-get w 'all-sized) w ctx (cadr h)))) (if pf (ok pf) (list 'fail (str "not known sized: " (cadr h))))))
				((and (eq? (car h) 'wn) (eq? (car (cadr h)) 'wceq) (equal? (caddr (cadr h)) '(sx_Z))) (tymem w ctx (cadr (cadr h)) 'nz))
				(else
					(let ((c ((w-get w 'class-of-pred) h)))
						(if c
							(let ((r (tymem w ctx (last h #f) c))) (if (ok? r) (ok (list 'Lsyl (caddr ((w-get w 'class) c)) (cadr r))) r))
							(list 'fail (str "no class for " h)))))))

		# G -> E e. K, or G -> ~ E = sx_Z for K nz
		(define (tymem w ctx E K)
			(define (solve w ctx goal) (solve-in w ctx goal tymem))
			(define (hyp-proof h) (hyp-in w ctx h tymem))
			# by E's facts, else from E e. sxx_natP when VIA-NATP
			(define (nonzero via-natp)
				(let ((e (eval-wff w ctx (list 'wn (list 'wceq E '(sx_Z))))))
					(case (car e)
						((t) (ok (cadr e)))
						((f) (list 'fail (str "zero, where a non-zero Nat is due: " E)))
						(else
							(cond
								((cadr e) (list 'need (cadr e)))
								(via-natp (let ((r (tymem w ctx E '(sxx_natP)))) (if (ok? r) (ok (list 'Lsyl 'sxx_natPE2 (cadr r))) r)))
								(else (list 'fail (str "not known to be non-zero: " E))))))))
			(lets ((cl (and (pair? K) ((w-get w 'class) K)))
					(tw (and cl ((w-get w 'twin) K)))
					(tw-pf (and tw (ctx-fact ctx ((car tw) E)))))
				(cond
					((eq? K 'nz) (nonzero #t))
					((ctx-fact ctx (list 'wcel E K)) => ok)
					((and cl (ctx-fact ctx ((car cl) E))) => (λ (pf) (ok (list 'Lsyl (cadr cl) pf))))
					(tw-pf (ok (list 'Lsyl (cadr cl) (list 'Lsyl (cdr tw) tw-pf))))
					((and (pair? E) (eq? (car E) 'ws_if))
						(let ((c (eval-wff w ctx (cadr E))))
							(case (car c)
								((t) (let ((r (tymem w ctx (caddr E) K))) (if (ok? r) (ok (list 'sxx_ifT (cadr c) (cadr r))) r)))
								((f) (let ((r (tymem w ctx (cadddr E) K))) (if (ok? r) (ok (list 'sxx_ifF (cadr c) (cadr r))) r)))
								(else
									(if (cadr c)
										(list 'need (cadr c))
										(let* ((ra (solve w (ctx-extend w ctx (cadr E) #t) (λ (cx) (tymem w cx (caddr E) K))))
												(rb (if (ok? ra) (solve w (ctx-extend w ctx (list 'wn (cadr E)) #t) (λ (cx) (tymem w cx (cadddr E) K))) ra)))
											(if (ok? rb) (ok (list 'sxx_ifEl (cadr ra) (cadr rb))) rb)))))))
					(((w-get w 'call) w ctx E K) => (λ (r) r))
					((equal? K '(sxx_natP))
						(let ((r (tymem w ctx E '(sxt_Nat))))
							(if (ok? r)
								(let ((z (nonzero #f))) (if (ok? z) (ok (list 'sylc 'sxx_natPI (list 'Lsyl 'sx_isNat_elE (cadr r)) (cadr z))) z))
								r)))
					((and cl (con-head w E))
						(let ((in ((w-get w 'intro) K E)))
							(if in
								(seq (map hyp-proof (cdr in)) (λ (pfs) (ok (list 'Lsyl (cadr cl) (apply-hyps (car in) pfs)))))
								(list 'fail (str "constructor " (car E) " not of " K)))))
					(else
						(let ((p (need-path w ctx E)))
							(if p (list 'need p) (list 'fail (str "no type for " E " in " K))))))))
		(define (nonzero w ctx E) (tymem w ctx E 'nz))
		(define (prove-hyp w ctx h) (hyp-in w ctx h tymem))
		(define (solve w ctx goal) (solve-in w ctx goal tymem))))
