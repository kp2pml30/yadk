# The generator of a recursive function on unit (SX rec fn): from its body, its natural measure and 1 proof per
# call site that the call decreases the measure, the declarations (generate F ...) takes, nothing printed or parsed:
#   def f_step (R X: class) = BODY, a call `f t` written (rec_app R t); def f_L, the calls (relationClass over a
#   rec_cs chain with the path guard of each call site); def f_T = rec_T r x (f_step r x); def f_G = rec_G f_T f_L;
#   def f (X) = rec_app f_G X
#   pub f_cong, f_eqst, f_eq, fEq; local f_Lat, f_Tat, f_loc, f_sets, f_small, f_dec<i>, f_hM, f_hyp, f_eqx
# f_cong comes from a congruence walk of the body: 1 step per node, 1 rec_call per call site. A decrease proof
# DEC_i proves f_dec<i>: g_i /\ z = t_i -> pNat M[z] /\ paLT M[z] M[x], for x and z sets.
# (rec-fn env table NAME BODY MEASURE DECS MUTATION), MUTATION "calls" leaves the last call site out of f_L
(define-library (SX rec gen)
	(import (owl toplevel))
	(export rec-fn rec-cong-table rec-cong-add)
	(begin
		(define (sym . parts)
			(string->symbol (string-concatenate (map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		# congruence rules (HEAD LEMMA KIND ...), KIND c (class), w (wff) or - (fixed); LEMMA closed, its premises
		# in the order of the c and w arguments
		(define (rec-cong-add table rules) (fold (λ (t r) (put t (car r) (cdr r))) table rules))
		(define rec-cong-table
			(rec-cong-add empty
				'((ws_pr ws_prEq c c) (ws_fst ws_fstEq c) (ws_snd ws_sndEq c) (ms Tsuceq c) (rec_pd rec_pdEq c)
					(rec_st rec_stEq c) (rec_cs rec_csEq w c c) (rec_app rec_appEqA - c) (pNat bNatCong c))))
		# wff heads: proof constructors from the arguments' proofs
		(define wff-heads
			'((wceq Teqeqd c c) (wn noteqd w) (wa aneqd w w) (or oreqd w w) (wi imeqd w w) (wb bieqd w w)))

		(define (subst e m)
			(cond
				((assoc e m) => cdr)
				((pair? e) (cons (car e) (map (λ (a) (subst a m)) (cdr e))))
				(else e)))
		(define (has? e ks) (or (and (assoc e ks) #t) (and (pair? e) (any (λ (a) (has? a ks)) (cdr e)))))

		# G_d -> G_0 for a context with d guards pushed
		(define (down d) (if (= d 0) 'Lid (let loop ((k 1) (p 'anl)) (if (= k d) p (loop (+ k 1) (list 'Lsyl p 'anl))))))
		(define (at d p) (if (= d 0) p (list 'Lsyl p (down d))))
		(define (chain lem ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl lem (car ps)) (cdr ps)))

		# the walk: G_d -> e = e' (KIND c) or G_d -> (e <-> e') (w); leaves: ((TERM . BASE) ...), BASE: G_0 -> leaf
		# equation; call: (d i t) → (values proof i'), for (rec_app R t); i counts the call sites in walk order
		(define (walk table leaves rec call e kind d i)
			(define (same) (if (eq? kind 'w) 'biidd '(La1i mEqId)))
			(define (walk-args table leaves rec call as kinds d i)
				(cond
					((null? as) (values (quote ()) i))
					((eq? (car kinds) (quote -))
						(if (has? (car as) (append leaves (if rec (list (cons rec #t)) (quote ()))))
							(error "rec-fn: a fixed argument varies:" (car as))
							(walk-args table leaves rec call (cdr as) (cdr kinds) d i)))
					(else
						(lets ((p i (walk table leaves rec call (car as) (car kinds) d i))
								(ps i (walk-args table leaves rec call (cdr as) (cdr kinds) d i)))
							(values (cons p ps) i)))))
			(cond
				((assoc e leaves) => (λ (l) (values (at d (cdr l)) i)))
				((and rec (pair? e) (eq? (car e) 'rec_app) (eq? (cadr e) rec)) (call d i (caddr e)))
				((not (or (has? e leaves) (and rec (has? e (list (cons rec #t)))))) (values (same) i))
				((and (pair? e) (eq? (car e) 'ws_if))
					(lets ((pp i (walk table leaves rec call (cadr e) 'w d i))
							(pa i (walk table leaves rec call (caddr e) 'c (+ d 1) i))
							(pb i (walk table leaves rec call (cadddr e) 'c (+ d 1) i)))
						(values (list 'rec_ifCd pp pa pb) i)))
				((and (pair? e) (assq (car e) wff-heads))
					=> (λ (h)
						(lets ((ps i (walk-args table leaves rec call (cdr e) (cddr h) d i)))
							(values (if (eq? (car e) 'wceq) (cons 'Teqeqd ps) (cons (cadr h) ps)) i))))
				((and (pair? e) (get table (car e) #f))
					=> (λ (r)
						(lets ((ps i (walk-args table leaves rec call (cdr e) (cdr r) d i)))
							(values (chain (car r) ps) i))))
				(else (error "rec-fn: no congruence for" e))))

		# the call sites of body e under guard g, in walk order: ((g . t) ...), e over R and X, results over x
		(define (sites e g m)
			(cond
				((and (pair? e) (eq? (car e) 'rec_app) (eq? (cadr e) 'R))
					(if (has? (caddr e) '((R . #t))) (error "rec-fn: a call inside a call's argument:" e)
						(list (cons g (subst (caddr e) m)))))
				((and (pair? e) (eq? (car e) 'ws_if))
					(let ((p (subst (cadr e) m)))
						(append (sites (cadr e) g m) (sites (caddr e) (list 'wa g p) m) (sites (cadddr e) (list 'wa g (list 'wn p)) m))))
				((pair? e) (apply append (map (λ (a) (sites a g m)) (cdr e))))
				(else '())))

		(define (guard-proof d) (if (= d 0) '(La1i tru) (list 'anim1 (guard-proof (- d 1)))))

		(define (thm vis name binders hyps concl proof) (list vis (list 'theorem name binders hyps concl) proof))
		(define (def name binders dummies value) (list 'pub (list 'def name binders '(class ()) dummies value) #f))
		(define (reg n s) (list 'reg n s '()))
		(define (bnd n) (list 'bound n 'set '()))

		(define (rec-fn env table f body measure decs mutation)
			(lets ((n- (λ parts (apply sym (cons f parts))))
					(step (n- "_step")) (fL (n- "_L")) (fT (n- "_T")) (fG (n- "_G"))
					(Lat (n- "_Lat")) (cong (n- "_cong")) (Tat (n- "_Tat")) (loc (n- "_loc")) (sets (n- "_sets"))
					(small (n- "_small")) (hM (n- "_hM")) (hyp (n- "_hyp")) (eqx (n- "_eqx")) (eqst (n- "_eqst"))
					(feq (n- "_eq")) (fEq (n- "Eq"))
					(cx '(cv x))
					(all (sites body '(wtru) (list (cons 'X cx))))
					(ss (if (and (equal? mutation "calls") (pair? all)) (reverse (cdr (reverse all))) all))
					(K (fold (λ (S s) (list 'rec_cs (car s) (cdr s) S)) '(mz) ss))
					(Kof (λ (v) (subst K (list (cons cx (list 'cv v))))))
					(n (length ss))
					(M (λ (v) (subst measure (list (cons 'X (list 'cv v))))))
					(hc (λ (R S v z) (list 'wal z (list 'wi (list 'iterEdge z v (list fL)) (list 'wceq (list 'rec_app R (list 'cv z)) (list 'rec_app S (list 'cv z)))))))
					# f_cong's walk: G_0 = X = x /\ Hc; a call site i at depth d: rec_call with f_L's membership
					(call (λ (d i t)
						(lets ((t2 (subst t (list (cons 'X cx))))
								# a site left out of f_L takes the last one's place, which the checker rejects
								(sel (let loop ((k n) (p (list 'sylc 'rec_csI1 (list 'Lsyl (guard-proof d) 'anl) 'anr)))
										(if (<= k (min i n)) p (loop (- k 1) (list 'Lsyl 'rec_csI2 p)))))
								(h2 (list 'exp (list 'Lsyl (list 'bi2i (list '! Lat 'w 'x)) sel))))
							(lets ((pt i2 (walk table (list (cons 'X 'anl)) #f #f t 'c d i)))
								(values (list 'mEqTrd (list 'Lsyl 'rec_appEqA pt) (list '!! 'rec_call 'z 'w (at d 'anr) h2)) (+ i 1))))))
					(cp ic (walk table (list (cons 'X 'anl)) 'R call body 'c 0 1))
					(kp k2 (walk table (list (cons '(cv x1) '(Lsyl (bi2i mSetEq) anr))) #f #f (Kof 'x1) 'c 0 1))
					(mp m2 (walk table (list (cons cx '(bi2i mSetEq))) #f #f (M 'x) 'c 0 1))
					(decn (λ (i) (n- "_dec" i)))
					(edge (λ (a b) (list 'iterEdge a b (list fL)))))
				(if (not (= (length decs) (length all))) (error "rec-fn:" f "has" (length all) "call sites and" (length decs) "decrease proofs"))
				(append
					(list
						(def step (list (reg 'R 'class) (reg 'X 'class)) '() body)
						(def fL '() '((z1 set) (x1 set)) (list 'relationClass 'z1 'x1 (list 'welc 'z1 (Kof 'x1))))
						(def fT '() '((r set) (x set)) (list 'rec_T 'r 'x (list step '(cv r) '(cv x))))
						(def fG '() '() (list 'rec_G (list fT) (list fL)))
						(def f (list (reg 'X 'class)) '() (list 'rec_app (list fG) 'X))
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
							(let ((s (list-ref all (- i 1))))
								(thm 'local (decn i) (list (reg 'x 'set) (reg 'z 'set)) '()
									(list 'wi (list 'wa (car s) (list 'wceq '(cv z) (cdr s))) (list 'wa (list 'pNat (M 'z)) (list 'paLT (M 'z) (M 'x))))
									(list-ref decs (- i 1)))))
						(iota 1 1 (+ (length all) 1)))
					(list
						(thm 'local hyp '() '() (list 'rec_hyp (list fT) (list fL))
							(list '!! 'rec_hypM 'x 'z (list '!! hM 'x 'z)
								(list 'Lsyl
									(fold (λ (p i) (list 'rec_csE (list '! (decn i) 'x 'z) p)) 'rec_mzE (iota 1 1 (+ n 1)))
									(list 'bi1i (list '! Lat 'z 'x)))
								(list 'iani (list 'iani loc sets) small)))
						(thm 'local eqx (list (reg 'x 'set)) '() (list 'wceq (list 'rec_app (list fG) cx) (list 'rec_st (list step (list fG) cx)))
							(list '!! 'rec_eq 'r 'z hyp
								(list '!! 'ax_gen 'r (list 'Lsyl (list 'rec_TEq1 (list '! Tat 'r 'x)) (list '! cong '_ '_ '_ 'x 'z 'mEqId)))))
						(thm 'pub eqst (list (reg 'X 'class)) '() (list 'wi '(ws_isSet X) (list 'wceq (list f 'X) (list 'rec_st (list step (list fG) 'X))))
							(list '!! 'eex 'x (list 'mEqTrd '(Lsyl rec_appEqA Teqcom)
								(list 'mEqTrd (list 'La1i (list '! eqx 'x))
									(list 'Lsyl 'rec_stEq (list 'Lsyl 'Teqcom (list 'Lmpd '(La1i (!! ax_gen z (La1i mEqId)))
										(list 'Lsyl (list '! cong '_ '_ '_ 'x 'z) 'Teqcom))))))))
						(thm 'pub feq (list (reg 'X 'class)) '()
							(list 'wi '(ws_isSet X) (list 'wi (list 'ws_isSet (list step (list fG) 'X)) (list 'wceq (list f 'X) (list step (list fG) 'X))))
							(list 'exp (list 'mEqTrd (list 'Lsyl eqst 'anl) '(Lsyl rec_stId anr))))
						(thm 'pub fEq (list (reg 'X 'class) (reg 'Y 'class)) '() (list 'wi '(wceq X Y) (list 'wceq (list f 'X) (list f 'Y))) 'rec_appEqA)))))))
