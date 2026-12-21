# The generator of a recursive function on unit (bootstrap sx rec fn): from its body, its natural measure and 1 decrease per
# call site, the declarations (generate F ...) takes, nothing printed or parsed:
#   def f_step (R X: class) = BODY, a call `f t` written (rec_app R t); def f_L, the calls (relationClass over a
#   rec_cs chain with the path guard of each call site); def f_T = rec_T r x (f_step r x); def f_G = rec_G f_T f_L;
#   def U (X) = rec_app f_G X, U the option unary, else f
#   pub f_cong, f_eqst, f_eq, f_set, fEq, f_stepSet when the body's sethood is found; local f_Lat, f_Tat, f_loc,
#   f_sets, f_small, f_dec<i>, f_hM, f_hyp, f_eqx
# Helpers: a def applied to arguments with R in them (from the option helpers or the environment, without dummies)
# is unfolded for the call sites and the congruence walk; f_step keeps it. A condition with a call in it is left
# out of the guards below it. A head without a rule in TABLE takes the theorem <h>_eq or <h>Eq of the environment,
# else is unfolded. A decrease DEC_i proves f_dec<i>: g_i /\ z = t_i -> pNat M[z] /\ paLT M[z] M[x] (x z sets);
# `auto` (or DECS `auto`) picks the first lemma of the option dec-lemmas whose premises are conjuncts of g_i; a
# lemma P.. -> Z = T -> C with Z a class is used at the projection of z that M takes (packed arguments); with none,
# a call on any chain of sx_argK of P under M = sx_size P and a guard with sx_sized P decreases by (bootstrap sx rec size)
# (rec-fn env table NAME BODY MEASURE DECS OPTION...), OPTION (unary U) (helpers DECL...) (dec-lemmas L...)
# (set-rules (HEAD LEMMA K...)...) (mutation "calls"), "calls" leaving the last call site out of f_L; rec-fn-try
# returns (rec-refused MESSAGE DATA...) where rec-fn ends the load
(define-library (bootstrap sx rec gen)
	(import (owl toplevel) (mm0 env) (bootstrap sx rec names))
	(export rec-arg-k rec-fn rec-fn-try rec-group rec-group-try rec-cong-table rec-cong-add rec-fn-suffixes rec-fn-suffix? rec-dec-lemmas rec-set-rules)
	(begin
		(define (sym . parts)
			(string->symbol (string-concatenate (map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))
		# a refusal names the generator, the function and the reason: "rec-fn f: MESSAGE" DATA
		(define (refuse who f m) (error (string-append who " " (symbol->string f) ": " (car m)) (cdr m)))

		# congruence rules (HEAD LEMMA KIND ...), KIND c (class), w (wff) or - (fixed); LEMMA closed, its premises
		# in the order of the c and w arguments
		(define (rec-cong-add table rules) (fold (λ (t r) (put t (car r) (cdr r))) table rules))
		(define rec-cong-table
			(rec-cong-add empty
				'((ws_pr ws_prEq c c) (ws_fst ws_fstEq c) (ws_snd ws_sndEq c) (ms Tsuceq c) (rec_pd rec_pdEq c)
					(rec_st rec_stEq c) (rec_cs rec_csEq w c c) (rec_app rec_appEqA - c) (pNat bNatCong c) (sx_ind sx_indCong - c))))
		# wff heads: proof constructors from the arguments' proofs
		(define wff-heads
			'((wceq Teqeqd c c) (wn noteqd w) (wa aneqd w w) (or oreqd w w) (wi imeqd w w) (wb bieqd w w)))
		# sethood rules (HEAD LEMMA K ...), K s (a set premise) or - (none); also <h>_set of the environment
		(define rec-set-rules
			'((ws_pr ws_prSet s s) (ms (!! rec_msSet a b) s) (mz rec_mzSet) (rec_fail rec_failSet) (rec_done rec_doneSet s)
				(rec_st (!! rec_stSet y) -)))
		(define rec-dec-lemmas
			'(rec_pdDec rec_fuelDec rec_natvDec0 rec_natvDec1
				rec_sizeDec1 rec_sizeDec2 rec_sizeDec3 rec_sizeDec4 rec_sizeDec5 rec_sizeDec6 rec_sizeDec7 rec_sizeDec8 rec_lsizeTail
				sx_sizeArg1 sx_sizeArg2 sx_sizeArg3 sx_sizeArg4 sx_sizeArg5 sx_sizeArg6 sx_sizeArg7 sx_sizeArg8
				rec_natPredDec rec_natPredDecH))

		(define (zip a b) (if (or (null? a) (null? b)) (quote ()) (cons (cons (car a) (car b)) (zip (cdr a) (cdr b)))))
		(define (subst e m)
			(cond
				((assoc e m) => cdr)
				((pair? e) (cons (car e) (map (λ (a) (subst a m)) (cdr e))))
				(else e)))
		(define (has? e ks) (or (and (assoc e ks) #t) (and (pair? e) (any (λ (a) (has? a ks)) (cdr e)))))
		(define (has-R? e) (has? e '((R . #t))))

		# h → (PARAMS . VALUE) of a def without dummies or bound parameters, from HELPERS or the environment, or #f
		(define (unfolder env helpers)
			(let ((hs (fold (λ (t d) (let ((d (if (memq (car d) '(pub local)) (cadr d) d))) (if (eq? (car d) 'def) (put t (cadr d) d) t)))
						empty helpers)))
				(λ (h)
					(let ((d (or (get hs h #f) (let ((t (and (symbol? h) (env-term env h)))) (and t (eq? (decl-kind t) 'def) t)))))
						(and d (= (length d) 6) (list-ref d 5) (null? (list-ref d 4)) (all (λ (b) (eq? (binder-kind b) 'reg)) (caddr d))
							(cons (map binder-name (caddr d)) (list-ref d 5)))))))
		(define (unfold u e) (let ((d (u (car e)))) (subst (cdr d) (zip (car d) (cdr e)))))
		# helpers unfolded: defs applied to an argument with R
		(define (inline u e)
			(if (pair? e)
				(let ((e (cons (car e) (map (λ (a) (inline u a)) (cdr e)))))
					(if (and (any has-R? (cdr e)) (u (car e))) (inline u (unfold u e)) e))
				e))

		# a theorem NAME of ENV: (BINDERS HYPS CONCL), or #f
		(define (thm-of env name) (let ((t (env-thm env name))) (and t (eq? (decl-kind t) 'theorem) (cddr t))))
		(define (kind-of env b) (case (binder-sort b) ((class) 'c) ((wff) 'w) (else #f)))
		# a congruence rule from the environment: <h>_eq or <h>Eq with 2 binders per argument and no hypotheses
		(define (env-cong env h)
			(let ((t (and (symbol? h) (env-term env h))))
				(and t (all (λ (b) (and (eq? (binder-kind b) 'reg) (kind-of env b))) (term-args t))
					(let loop ((ns (list (sym h "_eq") (sym h "Eq"))))
						(cond
							((null? ns) #f)
							((thm-of env (car ns))
								=> (λ (s)
									(if (and (null? (cadr s)) (= (length (car s)) (* 2 (length (term-args t)))))
										(cons (car ns) (map (λ (b) (kind-of env b)) (term-args t)))
										(loop (cdr ns)))))
							(else (loop (cdr ns))))))))
		(define (cong-of env table h) (or (and (symbol? h) (get table h #f)) (env-cong env h)))

		# G_d -> G_0 for a context of d guards; ctx: newest first, #t for a guard kept in g
		(define (down d) (if (= d 0) 'Lid (let loop ((k 1) (p 'anl)) (if (= k d) p (loop (+ k 1) (list 'Lsyl p 'anl))))))
		(define (at ctx p) (if (null? ctx) p (list 'Lsyl p (down (length ctx)))))
		(define (chain lem ps) (if (null? ps) (list 'La1i lem) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl lem (car ps)) (cdr ps))))
		(define (guard-proof ctx)
			(cond
				((null? ctx) '(La1i tru))
				((car ctx) (list 'anim1 (guard-proof (cdr ctx))))
				(else (list 'Lsyl (guard-proof (cdr ctx)) 'anl))))

		# the walk: G_ctx -> e = e' (KIND c) or G_ctx -> (e <-> e') (w); leaves: ((TERM . BASE) ...), BASE: G_0 -> leaf
		# equation; call: (ctx i t) → (values proof i'), for (rec_app R t); i counts the call sites in walk order
		(define (walk no env u table leaves rec call e kind ctx i)
			(define (same) (if (eq? kind 'w) 'biidd '(La1i mEqId)))
			(define (varies? e) (or (has? e leaves) (and rec (has? e (list (cons rec #t))))))
			(define (walk-args as kinds i)
				(cond
					((null? as) (values '() i))
					((eq? (car kinds) '-)
						(if (varies? (car as)) (no (list "a fixed argument varies:" (car as))) (walk-args (cdr as) (cdr kinds) i)))
					(else
						(lets ((p i (walk no env u table leaves rec call (car as) (car kinds) ctx i))
								(ps i (walk-args (cdr as) (cdr kinds) i)))
							(values (cons p ps) i)))))
			(cond
				((assoc e leaves) => (λ (l) (values (at ctx (cdr l)) i)))
				((and rec (pair? e) (eq? (car e) 'rec_app) (eq? (cadr e) rec)) (call ctx i (caddr e)))
				((not (varies? e)) (values (same) i))
				((and (pair? e) (eq? (car e) 'ws_if))
					(lets ((keep (not (has-R? (cadr e))))
							(pp i (walk no env u table leaves rec call (cadr e) 'w ctx i))
							(pa i (walk no env u table leaves rec call (caddr e) 'c (cons keep ctx) i))
							(pb i (walk no env u table leaves rec call (cadddr e) 'c (cons keep ctx) i)))
						(values (list 'rec_ifCd pp pa pb) i)))
				((and (pair? e) (assq (car e) wff-heads))
					=> (λ (h) (lets ((ps i (walk-args (cdr e) (cddr h) i))) (values (cons (cadr h) ps) i))))
				((and (pair? e) (cong-of env table (car e)))
					=> (λ (r) (lets ((ps i (walk-args (cdr e) (cdr r) i))) (values (chain (car r) ps) i))))
				((and (pair? e) (u (car e))) (walk no env u table leaves rec call (unfold u e) kind ctx i))
				(else (no (list "no congruence for" e)))))

		# the call sites of body e under guard g, in walk order: ((g . t) ...), e over R and X, results over x
		(define (sites no e g m)
			(cond
				((and (pair? e) (eq? (car e) 'rec_app) (eq? (cadr e) 'R))
					(if (has-R? (caddr e)) (no (list "a call inside a call's argument:" e))
						(list (cons g (subst (caddr e) m)))))
				((and (pair? e) (eq? (car e) 'ws_if))
					(let ((p (subst (cadr e) m)))
						(append (sites no (cadr e) g m)
							(if (has-R? (cadr e))
								(append (sites no (caddr e) g m) (sites no (cadddr e) g m))
								(append (sites no (caddr e) (list 'wa g p) m) (sites no (cadddr e) (list 'wa g (list 'wn p)) m))))))
				((pair? e) (apply append (map (λ (a) (sites no a g m)) (cdr e))))
				(else '())))

		# the conjuncts of a guard with their proofs from it: ((C . PROOF) ...)
		(define (conjs g)
			(define (via p cs) (map (λ (c) (cons (car c) (if (eq? (cdr c) 'Lid) p (list 'Lsyl (cdr c) p)))) cs))
			(cons (cons g 'Lid)
				(if (and (pair? g) (eq? (car g) 'wa)) (append (via 'anr (conjs (caddr g))) (via 'anl (conjs (cadr g)))) '())))
		# syntactic match of pattern p over VARS: extended alist b, or #f
		(define (match p e vars b)
			(cond
				((not b) #f)
				((and (symbol? p) (memq p vars)) (let ((o (assq p b))) (cond ((not o) (cons (cons p e) b)) ((equal? (cdr o) e) b) (else #f))))
				((and (pair? p) (pair? e) (= (length p) (length e))) (fold (λ (b pe) (match (car pe) (cdr pe) vars b)) b (zip p e)))
				((equal? p e) b)
				(else #f)))
		# Q, ws_fst/ws_snd over (cv z), at z = t: (R . PROOF of g /\ z = t -> Q = R), R with the projections of ws_pr done
		(define (proj-red Q t)
			(cond
				((equal? Q '(cv z)) (cons t 'anr))
				((and (pair? Q) (memq (car Q) '(ws_fst ws_snd)) (= (length Q) 2))
					(let ((r (proj-red (cadr Q) t)) (fst (eq? (car Q) 'ws_fst)))
						(and r
							(let ((p (list 'Lsyl (if fst 'ws_fstEq 'ws_sndEq) (cdr r))))
								(if (and (pair? (car r)) (eq? (car (car r)) 'ws_pr))
									(cons (if fst (cadr (car r)) (caddr (car r))) (list 'mEqTrd p (list 'La1i (if fst 'ws_fstPr 'ws_sndPr))))
									(cons (list (car Q) (car r)) p))))))
				(else #f)))
		# the decrease of site (g . t), measure M, by lemma LEM (P.. -> z = T -> C), or (P.. -> Z = T -> C) with Z a class
		# variable that C at M's z and x makes a projection of z: a proof of g /\ z = t -> C, or #f
		(define (dec-by env lem g t M)
			(let ((s (thm-of env lem)))
				(and s (null? (cadr s))
					(let ((c (caddr s)) (vars (map binder-name (car s))) (cs (conjs g)))
						(and (pair? c) (eq? (car c) 'wi) (pair? (caddr c)) (eq? (car (caddr c)) 'wi) (pair? (cadr (caddr c)))
							(eq? (car (cadr (caddr c))) 'wceq)
							(lets ((ant (cadr c)) (tgt (caddr (cadr (caddr c)))) (lhs (cadr (cadr (caddr c))))
									(b0 (and (symbol? lhs) (memq lhs vars)
										(match (caddr (caddr c)) (list 'wa (list 'pNat (M 'z)) (list 'paLT (M 'z) (M 'x))) vars '())))
									(red (and b0 (assq lhs b0) (proj-red (cdr (assq lhs b0)) t)))
									(b (if b0
										(and red (match tgt (car red) vars b0))
										(match lhs '(cv z) vars (match tgt t vars '())))))
								# premises: a conjunct of g, or a conjunction of such
								(define (prem a b)
									(or (let loop ((cs cs)) (and (pair? cs) (let ((b2 (match a (caar cs) vars b))) (if b2 (cons (list 'Lsyl (cdar cs) 'anl) b2) (loop (cdr cs))))))
										(and (pair? a) (eq? (car a) 'wa)
											(let ((l (prem (cadr a) b)))
												(and l (let ((r (prem (caddr a) (cdr l)))) (and r (cons (list 'iand (car l) (car r)) (cdr r)))))))))
								(let ((p (and b (prem ant b))))
									(and p
										(list 'Lmpd (if red (cdr red) 'anr)
											(list 'Lsyl (cons '! (cons lem (map (λ (v) (let ((o (assq v (cdr p)))) (if o (cdr o) '_))) vars))) (car p)))))))))))

		# the decrease of a call on a chain of arguments of a sized P under the measure sx_size P, any depth, by
		# sx_sizeBaseK, sx_sizeStepK of unit (bootstrap sx rec size): a proof of g /\ z = t -> C, or #f
		(define rec-arg-k '((sx_arg1 . 1) (sx_arg2 . 2) (sx_arg3 . 3) (sx_arg4 . 4) (sx_arg5 . 5) (sx_arg6 . 6) (sx_arg7 . 7) (sx_arg8 . 8)))
		(define (arg-k h) (let ((o (assq h rec-arg-k))) (and o (cdr o))))
		(define (dec-chain env g t M)
			(lets ((mz (M 'z)) (mx (M 'x)) (k- (λ (s k) (sym s k))))
				(and (pair? mz) (eq? (car mz) 'sx_size) (pair? mx) (eq? (car mx) 'sx_size) (thm-of env 'sx_sizeStep1)
					(lets ((P (cadr mx)) (red (proj-red (cadr mz) t))
							(hs (let loop ((cs (conjs g))) (and (pair? cs) (if (equal? (caar cs) (list 'sx_sized P)) (list 'Lsyl (cdar cs) 'anl) (loop (cdr cs)))))))
						(and red hs
							# ((K . T) ...) from P outwards
							(let walk ((T (car red)) (ks '()))
								(cond
									((equal? T P)
										(and (pair? ks)
											(lets ((s0 (list 'sylc (list '! (k- "sx_sizeBase" (caar ks)) P (cdar ks)) hs '(La1i mEqId)))
													(sd (fold (λ (s kt) (cons (cdr kt) (list 'Lmpd '(La1i mEqId) (list 'sylc (list '! (k- "sx_sizeStep" (car kt)) P (car s) (cdr kt)) hs (cdr s)))))
														(cons (cdar ks) s0) (cdr ks)))
													(e (list 'Lsyl 'sx_sizeEq (cdr red))))
												(list 'mpbird (list 'aneqd (list 'Lsyl 'bNatCong e) (list 'sylc 'sxz_ltEq e '(La1i mEqId))) (list 'Lsyl 'anr (cdr sd))))))
									((and (pair? T) (= (length T) 2) (arg-k (car T))) (walk (cadr T) (cons (cons (arg-k (car T)) T) ks)))
									(else #f))))))))

		# sethood of e (over X, calls of R as f): a proof of ws_isSet X -> ws_isSet e, or #f
		(define (set-proof env u rules f-set e)
			(define (env-set h)
				(let ((t (and (symbol? h) (env-term env h))))
					(and t
						(let loop ((ns (list (sym h "_set") (sym h "Set"))))
							(cond
								((null? ns) #f)
								((thm-of env (car ns))
									=> (λ (s)
										(if (and (null? (cadr s)) (= (length (car s)) (length (term-args t))))
											(let count ((c (caddr s)) (k 0))
												(if (and (pair? c) (eq? (car c) 'wi)) (count (caddr c) (+ k 1))
													(and (or (= k 0) (= k (length (term-args t)))) (cons h (cons (car ns) (map (λ (b) (if (= k 0) '- 's)) (term-args t)))))))
											(loop (cdr ns)))))
								(else (loop (cdr ns))))))))
			(define (go e)
				(cond
					((eq? e 'X) 'Lid)
					((not (pair? e)) #f)
					((and (eq? (car e) 'rec_app) (eq? (cadr e) 'R)) (list 'La1i (list '! f-set (caddr e))))
					((eq? (car e) 'ws_if) (let ((a (go (caddr e))) (b (go (cadddr e)))) (and a b (list 'sylc '(!! rec_ifSet y) a b))))
					((or (assq (car e) rules) (env-set (car e)))
						=> (λ (r)
							(let ((ps (map (λ (ak) (if (eq? (cdr ak) 's) (go (car ak)) 'none)) (zip (cdr e) (cddr r)))))
								(and (all (λ (p) p) ps) (chain (cadr r) (filter (λ (p) (not (eq? p 'none))) ps))))))
					((u (car e)) (go (unfold u e)))
					(else #f)))
			(go e))

		(define (thm vis name binders hyps concl proof) (list vis (list 'theorem name binders hyps concl) proof))
		(define (def name binders dummies value) (list 'pub (list 'def name binders '(class ()) dummies value) #f))
		(define (reg n s) (list 'reg n s '()))
		(define (bnd n) (list 'bound n 'set '()))
		(define (opt opts k d) (let ((o (assq k opts))) (if o (cdr o) d)))

		(define (rec-fn-in no env table f body measure decs opts)
			(lets ((n- (λ parts (apply sym (cons f parts))))
					(helpers (opt opts 'helpers '()))
					(u (unfolder env helpers))
					(mutation (let ((m (opt opts 'mutation '()))) (and (pair? m) (car m))))
					# (tag-site PROC): termination by rec_hypTag, PROC of a call site gives (lower . PROOF) or (same . PROOF)
					(tag-site (let ((o (opt opts 'tag-site #f))) (and o (car o))))
					(step (n- "_step")) (fL (n- "_L")) (fT (n- "_T")) (fG (n- "_G"))
					(Lat (n- "_Lat")) (cong (n- "_cong")) (Tat (n- "_Tat")) (loc (n- "_loc")) (sets (n- "_sets"))
					(small (n- "_small")) (hM (n- "_hM")) (hyp (n- "_hyp")) (eqx (n- "_eqx")) (eqst (n- "_eqst"))
					(feq (n- "_eq")) (fset (n- "_set")) (sset (n- "_stepSet")) (fEq (n- "Eq"))
					(fu (let ((o (opt opts 'unary '()))) (if (pair? o) (car o) f)))
					(cx '(cv x))
					(ibody (inline u body))
					(all (sites no ibody '(wtru) (list (cons 'X cx))))
					(ss (if (and (equal? mutation "calls") (pair? all)) (reverse (cdr (reverse all))) all))
					(K (fold (λ (S s) (list 'rec_cs (car s) (cdr s) S)) '(mz) ss))
					(Kof (λ (v) (subst K (list (cons cx (list 'cv v))))))
					(n (length ss))
					(M (λ (v) (subst measure (list (cons 'X (list 'cv v))))))
					(hc (λ (R S v z) (list 'wal z (list 'wi (list 'iterEdge z v (list fL)) (list 'wceq (list 'rec_app R (list 'cv z)) (list 'rec_app S (list 'cv z)))))))
					# f_cong's walk: G_0 = X = x /\ Hc; a call site i in context ctx: rec_call with f_L's membership
					(call (λ (ctx i t)
						(lets ((sel (let loop ((k n) (p (list 'sylc 'rec_csI1 (list 'Lsyl (guard-proof ctx) 'anl) 'anr)))
										# a site left out of f_L takes the last one's place, which the checker rejects
										(if (<= k (min i n)) p (loop (- k 1) (list 'Lsyl 'rec_csI2 p)))))
								(h2 (list 'exp (list 'Lsyl (list 'bi2i (list '! Lat 'w 'x)) sel))))
							(lets ((pt i2 (walk no env u table (list (cons 'X 'anl)) #f #f t 'c ctx i)))
								(values (list 'mEqTrd (list 'Lsyl 'rec_appEqA pt) (list '!! 'rec_call 'z 'w (at ctx 'anr) h2)) (+ i 1))))))
					(cp ic (walk no env u table (list (cons 'X 'anl)) 'R call ibody 'c '() 1))
					(kp k2 (walk no env u table (list (cons '(cv x1) '(Lsyl (bi2i mSetEq) anr))) #f #f (Kof 'x1) 'c '() 1))
					(mp m2 (walk no env u table (list (cons cx '(bi2i mSetEq))) #f #f (M 'x) 'c '() 1))
					(decs (if (eq? decs 'auto) (map (λ (s) 'auto) all) decs))
					(decn (λ (i) (n- "_dec" i)))
					(edge (λ (a b) (list 'iterEdge a b (list fL))))
					(spf (set-proof env u (append (opt opts 'set-rules '()) rec-set-rules) fset body))
					(names (append (list step fL fT fG fu Lat cong Tat loc sets small hM hyp eqx eqst feq fset fEq)
						(if spf (list sset) '()) (map decn (iota 1 1 (+ (length all) 1))))))
				(if (not (= (length decs) (length all))) (no (list "call sites and decreases differ:" f (length all) "call sites and" (length decs) "decreases")))
				(for-each
					(λ (nm)
						(if (or (env-term env nm) (env-thm env nm) (u nm)) (no (list "the name is taken:" nm)))
						(if (memq nm (cdr (memq nm names))) (no (list "a name made twice:" nm))))
					names)
				(append
					(list
						(def step (list (reg 'R 'class) (reg 'X 'class)) '() body)
						(def fL '() '((z1 set) (x1 set)) (list 'relationClass 'z1 'x1 (list 'welc 'z1 (Kof 'x1))))
						(def fT '() '((r set) (x set)) (list 'rec_T 'r 'x (list step '(cv r) '(cv x))))
						(def fG '() '() (list 'rec_G (list fT) (list fL)))
						(def fu (list (reg 'X 'class)) '() (list 'rec_app (list fG) 'X))
						(thm 'local Lat (list (reg 'a 'set) (reg 'b 'set)) '() (list 'wb (edge 'a 'b) (list 'welc 'a (Kof 'b)))
							(list '!! 'relationAt 'z1 'x1 (list 'exp (list 'bitrd '(Lsyl rec_ecEq anl) (list 'Lsyl 'bCEval kp)))))
						(thm 'pub cong (list (reg 'R 'class) (reg 'S 'class) (reg 'X 'class) (reg 'x 'set) (bnd 'z)) '()
							(list 'wi (list 'wceq 'X cx) (list 'wi (hc 'R 'S 'x 'z) (list 'wceq (list step 'R 'X) (list step 'S cx))))
							(list 'exp cp))
						(thm 'local Tat (list (reg 'a 'set) (reg 'b 'set)) '()
							(list 'wceq (list 'rec_app (list fT) '(ws_pr (cv a) (cv b))) (list 'rec_st (list step '(cv a) '(cv b))))
							(list '!! 'rec_TAt 'r 'x
								(list 'exp (list 'Lmpd (list 'Lsyl (list '!! 'iald 'zz '(exp (Lsyl (Lsyl rec_appEqR (bi2i mSetEq)) anl))) 'anl)
									(list 'Lsyl (list '! cong '_ '_ '_ 'b 'zz) '(Lsyl (bi2i mSetEq) anr))))))
						(thm 'local loc '() '() (list 'rec_loc (list fT) (list fL))
							(list '!! 'ax_gen 'r (list '!! 'ax_gen 's (list '!! 'ax_gen 'x
								(list 'Lsyl (list 'rec_TEq (list '! Tat 'r 'x) (list '! Tat 's 'x)) (list '! cong '_ '_ '_ 'x 'z 'mEqId))))))
						(thm 'local sets '() '() (list 'rec_sets (list fT))
							(list '!! 'ax_gen 'r (list '!! 'ax_gen 'x (list '!! 'rec_setTr 'y (list '! Tat 'r 'x)))))
						(thm 'local small '() '() (list 'rec_small (list fL))
							(list '!! 'rec_smallK 'x 'z 's (list '! Lat 'z 'x)
								(fold (λ (p s) (list 'rec_csSet p)) '(ws_natSet pZeroNat) ss)))
						(thm 'local hM (list (bnd 'x) (bnd 'z)) '() (list 'wi '(weq x z) (list 'wceq (M 'x) (M 'z))) mp))
					(map (λ (i)
							(lets ((s (list-ref all (- i 1))) (d (list-ref decs (- i 1)))
									(p (λ () (if (eq? d 'auto)
											(or (fold (λ (p l) (or p (dec-by env l (car s) (cdr s) M))) #f (opt opts 'dec-lemmas rec-dec-lemmas))
												(dec-chain env (car s) (cdr s) M)
												(no (list "no decrease lemma for call site" i (cdr s))))
											d)))
									(md (list 'wa (list 'pNat (M 'z)) (list 'paLT (M 'z) (M 'x))))
									(fz '(ws_fst (cv z))) (fx '(ws_fst (cv x))))
								(thm 'local (decn i) (list (reg 'x 'set) (reg 'z 'set)) '()
									(list 'wi (list 'wa (car s) (list 'wceq '(cv z) (cdr s)))
										(if tag-site
											(list 'or (list 'wa (list 'pNat fz) (list 'paLT fz fx))
												(list 'wa (list 'wa (list 'wceq fz fx) (list 'pNat fx)) md))
											md))
									(if tag-site
										(let ((r (tag-site s)))
											(if (eq? (car r) 'lower) (list 'orld (cdr r)) (list 'orrd (list 'iand (cdr r) (p)))))
										(p)))))
						(iota 1 1 (+ (length all) 1)))
					(list
						(thm 'local hyp '() '() (list 'rec_hyp (list fT) (list fL))
							(list '!! (if tag-site 'rec_hypTag 'rec_hypM) 'x 'z (list '!! hM 'x 'z)
								(list 'Lsyl
									(fold (λ (p i) (list 'rec_csE (list '! (decn i) 'x 'z) p)) 'rec_mzE (iota 1 1 (+ n 1)))
									(list 'bi1i (list '! Lat 'z 'x)))
								(list 'iani (list 'iani loc sets) small)))
						(thm 'local eqx (list (reg 'x 'set)) '() (list 'wceq (list 'rec_app (list fG) cx) (list 'rec_st (list step (list fG) cx)))
							(list '!! 'rec_eq 'r 'z hyp
								(list '!! 'ax_gen 'r (list 'Lsyl (list 'rec_TEq1 (list '! Tat 'r 'x)) (list '! cong '_ '_ '_ 'x 'z 'mEqId)))))
						(thm 'pub eqst (list (reg 'X 'class)) '() (list 'wi '(ws_isSet X) (list 'wceq (list fu 'X) (list 'rec_st (list step (list fG) 'X))))
							(list '!! 'eex 'x (list 'mEqTrd '(Lsyl rec_appEqA Teqcom)
								(list 'mEqTrd (list 'La1i (list '! eqx 'x))
									(list 'Lsyl 'rec_stEq (list 'Lsyl 'Teqcom (list 'Lmpd '(La1i (!! ax_gen z (La1i mEqId)))
										(list 'Lsyl (list '! cong '_ '_ '_ 'x 'z) 'Teqcom))))))))
						(thm 'pub feq (list (reg 'X 'class)) '()
							(list 'wi '(ws_isSet X) (list 'wi (list 'ws_isSet (list step (list fG) 'X)) (list 'wceq (list fu 'X) (list step (list fG) 'X))))
							(list 'exp (list 'mEqTrd (list 'Lsyl eqst 'anl) '(Lsyl rec_stId anr))))
						(thm 'pub fset (list (reg 'X 'class)) '() (list 'ws_isSet (list fu 'X)) (list '!! 'rec_appSet 'y eqst))
						(thm 'pub fEq (list (reg 'X 'class) (reg 'Y 'class)) '() (list 'wi '(wceq X Y) (list 'wceq (list fu 'X) (list fu 'Y))) 'rec_appEqA))
					(if spf
						(list (thm 'pub sset (list (reg 'X 'class)) '() (list 'wi '(ws_isSet X) (list 'ws_isSet (list step (list fG) 'X))) spf))
						'()))))

		# the declarations, or (rec-refused MESSAGE DATA...)
		(define (rec-fn-try env table f body measure decs . opts)
			(call/cc (λ (k) (rec-fn-in (λ (m) (k (cons (quote rec-refused) m))) env table f body measure decs opts))))
		(define (rec-fn . args)
			(let ((r (apply rec-fn-try args)))
				(if (and (pair? r) (eq? (car r) (quote rec-refused))) (refuse "rec-fn" (list-ref args 2) (cdr r)) r)))

		# --Mutual recursion: MEMBERS ((g BODY) ...), a call `g t` written (rec_app (R g) t), 1 MEASURE over X for all;
		# 1 function NAME over (ws_pr TAG_g X), TAG_g the g's index as a numeral, made by rec-fn, then per member
		# def g (X) = NAME (ws_pr TAG_g X), pub g_eq: ws_isSet X -> g X = BODY (calls as `g t`; with no NAME_stepSet
		# also ws_isSet (NAME_step NAME_G (ws_pr TAG_g X)) ->), gEq; DECS per call site of NAME (members in order).
		# Option (tag), for a unit on bootstrap/sx/rec/tag: a call on an earlier member takes any argument, on its own member a
		# smaller MEASURE (its DEC), on a later one it is refused
		(define (tag k) (if (= k 0) '(mz) (list 'ms (tag (- k 1)))))
		(define (tag-nat k) (if (= k 0) 'pZeroNat (list 'pSuccNat (tag-nat (- k 1)))))
		# ~ TAG_k = TAG_j, j < k
		(define (tag-ne j k)
			(if (= j 0) (list 'pPeano1 (tag-nat (- k 1)))
				(list 'mtbir (list 'pPeano2 (tag-nat (- k 1)) (tag-nat (- j 1))) (tag-ne (- j 1) (- k 1)))))
		(define (rec-group-in no env table name members measure decs opts)
			(lets ((names (map car members))
					(idx (λ (g) (let loop ((ns names) (k 0)) (cond ((null? ns) (no (list "a call of no member:" g))) ((eq? (car ns) g) k) (else (loop (cdr ns) (+ k 1)))))))
					# CALL: (λ (g t) term) for (rec_app (R g) t); X becomes XT
					(tr (λ (e XT call)
						(let go ((e e))
							(cond
								((eq? e 'X) XT)
								((and (pair? e) (eq? (car e) 'rec_app) (pair? (cadr e)) (eq? (car (cadr e)) 'R))
									(call (cadr (cadr e)) (go (caddr e))))
								((or (eq? e 'R) (and (pair? e) (memq 'R e))) (no (list "R outside a call (rec_app (R g) t):" e)))
								((pair? e) (cons (car e) (map go (cdr e))))
								(else e)))))
					(hcall (λ (g t) (list 'rec_app 'R (list 'ws_pr (tag (idx g)) t))))
					(n (length members))
					# (tag): a call lowers the tag (any argument) or keeps it and lowers MEASURE; every branch tests its tag
					(lex (and (assq 'tag opts) #t))
					(hbody (let loop ((ms members) (k 0))
						(let ((b (tr (cadar ms) '(ws_snd X) hcall)))
							(if (and (null? (cdr ms)) (not lex)) b
								(list 'ws_if (list 'wceq '(ws_fst X) (tag k)) b (if (null? (cdr ms)) '(mz) (loop (cdr ms) (+ k 1))))))))
					(tag-of (λ (e) (let loop ((e e) (k 0))
						(cond ((equal? e '(mz)) k) ((and (pair? e) (eq? (car e) 'ms) (pair? (cdr e))) (loop (cadr e) (+ k 1))) (else #f)))))
					# GUARD -> its conjunct ws_fst x = TAG: (TAG . PROOF)
					(tag-conj (λ (g)
						(let loop ((g g) (pf 'Lid))
							(and (pair? g) (eq? (car g) 'wa)
								(let ((c (caddr g)))
									(if (and (pair? c) (eq? (car c) 'wceq) (equal? (cadr c) '(ws_fst (cv x))) (tag-of (caddr c)))
										(cons (caddr c) (list 'Lsyl 'anr pf))
										(loop (cadr g) (list 'Lsyl 'anl pf))))))))
					(tag-lt (λ (j k)
						(let loop ((k k))
							(if (= k (+ j 1)) (list 'ax_mp (tag-nat j) 'ordLtSuccSelf)
								(list 'ax_mp (list 'ax_mp (tag-nat (- k 1)) 'ordLtSuccSelf)
									(list 'ax_mp (loop (- k 1)) (list 'ax_mp (tag-nat j) 'ordTrans)))))))
					(tag-site (λ (s)
						(lets ((a (cdr s)) (c (tag-conj (car s)))
								(j (and (pair? a) (eq? (car a) 'ws_pr) (tag-of (cadr a)))))
							(if (not (and c j)) (no (list "a call site with no tag:" a)))
							(lets ((k (tag-of (car c))) (fx (list 'Lsyl (cdr c) 'anl)) (fz '(mEqTrd (Lsyl ws_fstEq anr) (La1i ws_fstPr))))
								(cond
									((< j k)
										(cons 'lower (list 'iand (list 'mpbird (list 'Lsyl 'bNatCong fz) (list 'La1i (tag-nat j)))
											(list 'mpbird (list 'Lsyl 'word_ltCongL fz) (list 'mpbird (list 'Lsyl 'ordLtCongR fx) (list 'La1i (tag-lt j k)))))))
									((= j k)
										(cons 'same (list 'iand (list 'mEqTrd fz (list 'Lsyl 'Teqcom fx)) (list 'mpbird (list 'Lsyl 'bNatCong fx) (list 'La1i (tag-nat k))))))
									(else (no (list "a call raises the tag, member" k "calls member" j))))))))
					(hm (tr measure '(ws_snd X) hcall))
					(n- (λ (h . parts) (apply sym (cons h parts))))
					(_ (for-each (λ (g) (if (or (env-term env g) (env-thm env g) (env-thm env (n- g "_eq")) (env-thm env (n- g "Eq")) (memq g (cons name (cdr (memq g names)))))
							(no (list "the name is taken:" g)))) names))
					(items (rec-fn-in no env table name hbody hm decs (if lex (cons (list 'tag-site tag-site) opts) opts)))
					(step (n- name "_step")) (G (n- name "_G")) (heq (n- name "_eq")) (hEq (n- name "Eq")) (sset (n- name "_stepSet"))
					(sset? (any (λ (it) (and (eq? (car (cadr it)) 'theorem) (eq? (cadr (cadr it)) sset))) items))
					(u (unfolder env '())))
				(let ((per (map
						(λ (mk)
							(lets ((m (car mk)) (k (cdr mk)) (g (car m)) (X2 (list 'ws_pr (tag k) 'X))
									(rhs (tr (cadr m) 'X (λ (h t) (list h t))))
									# the branch of member k: the tests before it fail, its own holds unless it is the last
									(sel (let loop ((j 0) (acc '(La1i mEqId)))
										(cond
											((< j k) (loop (+ j 1) (list 'mEqTrd acc (list 'La1i (list 'ws_ifF (list 'mtbir '(Teqeq1 ws_fstPr) (tag-ne j k)))))))
											((or lex (< k (- n 1))) (list 'mEqTrd acc '(La1i (ws_ifT ws_fstPr))))
											(else acc))))
									(bk (subst (tr (cadr m) (list 'ws_snd X2) hcall) (list (cons 'R (list G)))))
									(wp i (walk no env u table (list (cons (list 'ws_snd X2) '(La1i ws_sndPr))) #f #f bk 'c '() 1)))
								(list
									(def g (list (reg 'X 'class)) '() (list name X2))
									# with NAME_stepSet the step's sethood is no premise
									(if sset?
										(lets ((px (list 'sylc 'ws_prSet (list 'La1i (list 'ws_natSet (tag-nat k))) 'Lid)))
											(thm 'pub (n- g "_eq") (list (reg 'X 'class)) '()
												(list 'wi '(ws_isSet X) (list 'wceq (list g 'X) rhs))
												(list 'mEqTrd (list 'sylc heq px (list 'Lsyl sset px)) (list 'mEqTrd sel wp))))
										(thm 'pub (n- g "_eq") (list (reg 'X 'class)) '()
											(list 'wi '(ws_isSet X) (list 'wi (list 'ws_isSet (list step (list G) X2)) (list 'wceq (list g 'X) rhs)))
											(list 'exp (list 'mEqTrd (list 'sylc heq (list 'sylc 'ws_prSet (list 'La1i (list 'ws_natSet (tag-nat k))) 'anl) 'anr)
												(list 'mEqTrd sel wp)))))
									(thm 'pub (n- g "Eq") (list (reg 'X 'class) (reg 'Y 'class)) '() (list 'wi '(wceq X Y) (list 'wceq (list g 'X) (list g 'Y)))
										(list 'Lsyl hEq '(sylc ws_prEq (La1i mEqId) Lid))))))
						(zip members (iota 0 1 n)))))
					(append items (map car per) (apply append (map cdr per))))))
		(define (rec-group-try env table name members measure decs . opts)
			(call/cc (λ (k) (rec-group-in (λ (m) (k (cons (quote rec-refused) m))) env table name members measure decs opts))))
		(define (rec-group . args)
			(let ((r (apply rec-group-try args)))
				(if (and (pair? r) (eq? (car r) (quote rec-refused))) (refuse "rec-group" (list-ref args 2) (cdr r)) r)))))
