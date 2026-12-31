# Tactics for relations that are written as ∃, ∧ and ∨ of equalities, such as the steps of a thread.
# `(by cases (open D ..) (use S ..) H ..)` proves `E → Q`: it opens the ∃, ∧ and ∨ of E, also those in the values of the definitions D, and takes the
# equalities of terms made by `pair` and of numbers apart, which closes the cases that can't be. In each case that is left all conjuncts of `C` of an H of
# `C → Q` are to be there, or those of Q. H names what was opened by its own variables, and a variable that is opened and equal to a term is that term.
# S are steps of `E → P` or `P` that are known too.
# `(by builds (open D ..) (use S ..))` proves `E → Q` for a Q of ∃, ∧ and ∨: the witnesses are the set variables with which all parts are conjuncts of E or
# of an S, or equalities that follow from those
(define-library (model yair raw cases)
	(import (owl toplevel)
		(core file)
		(mm0 env)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-ne)
		(prefix (only (logic relation tactic) F) logic/relation/tactic:)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (logic bytes literal helpers) F) logic/bytes/literal/helpers:)
		(prefix (only (model yair raw deps) F) model/yair/raw/deps:))
	(export F form? conjuncts-of)
	(begin
		(define F (unit "model/yair/raw/cases"))
		(import-unit F model/yair/raw/deps:F)
		(import-unit F logic/word/lia:F)
		(import-unit F logic/bytes/literal/helpers:F)
		(theorem F yc_both ((G a b q wff) (p #"G → a → b → q")) #"G → a ∧ b → q" (proof (by taut p)))
		(theorem F yc_split ((G a b q wff) (l #"G → a → q") (r #"G → b → q")) #"G → a ∨ b → q" (proof (by taut l r)))
		(theorem F yc_com ((G a b q wff) (p #"G → a → b → q")) #"G → b → a → q" (proof (by taut p)))
		(theorem F yc_with ((G a b q wff) (c #"b → a") (p #"G → a → q")) #"G → b → q" (proof (by taut c p)))
		(theorem F yc_give ((G a q wff) (p #"G → a → q") (h #"G → a")) #"G → q" (proof (by taut p h)))
		(theorem F yc_named ((bound x z set) (P (wff x)) (R (wff z)) (c #"z = x → (R ↔ P)")) #"(∃ x P) → ∃ z R"
			(proof (e #"P → ∃ z R" (!! tc_exi z c Lid)) (!! eex x e)))
		(theorem F yc_not ((G a q wff) (p #"G → a") (n #"¬ a")) #"G → q" (proof (by taut p n)))
		(theorem F yc_clash ((G a q wff) (p #"G → a") (n #"G → ¬ a")) #"G → q" (proof (by taut p n)))
		(theorem F yc_iff ((G E a b wff) (e #"E → (a ↔ b)") (g #"G → E") (p #"G → a")) #"G → b" (proof (by taut e g p)))
		(theorem F yc_back ((G E a b wff) (e #"E → (a ↔ b)") (g #"G → E") (p #"G → b")) #"G → a" (proof (by taut e g p)))
		(theorem F yc_nat_set ((A class) (h #"pNat A")) #"is_set A" (proof (s #"xSet A" (xSetN h)) s))
		(theorem F yc_pair_none ((A B class) (h #"is_set A")) #"¬ pair A B = mz" '(xPairNe h))
		(theorem F yc_false ((G q wff) (p #"G → ¬ T.")) #"G → q" (proof (by taut p)))

		(define (form? x head) (and (pair? x) (eq? (car x) head)))
		(define (tactic-of f name) (list-ref (find (λ (d) (and (eq? (car d) 'tactic) (eq? (list-ref d 2) name))) (get f 'decls '())) 4))
		(define subst-by (tactic-of logic/relation/tactic:F 'subst))
		(define congr-by (tactic-of logic/nat/peano/logic/cong:F 'congr))
		(define (call proc goal ctx) (lets ((p c (proc goal (put ctx 'hyps '()) '() #f))) p))

		# --Terms
		# what a substitution has for a variable: another set variable, `(class C)` for a class variable C, or a term
		(define (term-of t) (if (form? t 'class) (cadr t) t))
		(define (rename e sub)
			(cond
				((form? e 'cv) (let ((v (assq (cadr e) sub))) (cond ((not v) e) ((symbol? (cdr v)) (list 'cv (cdr v))) (else (term-of (cdr v))))))
				((pair? e) (cons (car e) (map (λ (x) (rename x sub)) (cdr e))))
				((assq e sub) => (λ (v) (if (symbol? (cdr v)) (cdr v) e)))
				(else e)))
		(define (mentions? e x) (if (pair? e) (any (λ (y) (mentions? y x)) (cdr e)) (eq? e x)))
		(define (def-of env e) (let ((d (and (pair? e) (env-term env (car e))))) (and d (eq? (decl-kind d) 'def) (list-ref d 5) d)))
		(define (numbered prefix n) (string->symbol (string-append prefix (number->string n))))
		# as `rename`, where a set variable may stand for a class variable
		(define (rename-all e sub)
			(cond
				((pair? e) (cons (car e) (map (λ (x) (rename-all x sub)) (cdr e))))
				((assq e sub) => cdr)
				(else e)))
		# the value of the application e of a definition and the next free number, its dummies being PREFIX and a number from n on
		(define (unfold env e prefix n)
			(lets ((d (def-of env e)) (ds (list-ref d 4)))
				(values
					(rename-all (list-ref d 5)
						(append (zip (λ (b v) (cons (binder-name b) v)) (term-args d) (cdr e))
							(zip (λ (v i) (cons (car v) (numbered prefix (+ n i)))) ds (iota 0 1 (length ds)))))
					(+ n (length ds)))))
		(define (conjuncts-of e) (if (form? e 'wa) (append (conjuncts-of (cadr e)) (conjuncts-of (caddr e))) (list e)))
		(define (conj ps) (if (null? (cdr ps)) (car ps) (list 'wa (car ps) (conj (cdr ps)))))

		# (VALUE . PROOF) of a number, PROOF of `e = N`, N by `Tb0` and `Tb1`, or #false
		(define (number-of env e)
			(cond
				((not (pair? e)) #f)
				((form? e 'mz) '(0 . mEqId))
				((memq (car e) '(Tb0 Tb1))
					(let ((x (number-of env (cadr e))))
						(and x (if (eq? (cdr x) 'mEqId) (cons (+ (* 2 (car x)) (if (form? e 'Tb0) 0 1)) 'mEqId) #f))))
				((form? e 'ms)
					(let ((x (number-of env (cadr e))))
						(and x (cons (+ (car x) 1) `(Teqtr (mSuccEq ,(cdr x)) ,(bkM-suc (car x)))))))
				((and (null? (cdr e)) (def-of env e)) => (λ (d) (number-of env (list-ref d 5))))
				(else #f)))
		# `pair A B` where e is that, by definitions, or #false
		(define (pair-of env e)
			(cond
				((not (pair? e)) #f)
				((memq (car e) '(pair pr)) (cons 'pair (cdr e)))
				((memq (car e) '(mz ms Tb0 Tb1 cv)) #f)
				((def-of env e) => (λ (d) (and (null? (list-ref d 4)) (lets ((v n (unfold env e "_u" 0))) (pair-of env v)))))
				(else #f)))
		(define (nat-of env e)
			(cond
				((form? e 'mz) 'pZeroNat)
				((form? e 'ms) (list 'pSuccNat (nat-of env (cadr e))))
				((form? e 'Tb0) (list 'gd0 (nat-of env (cadr e))))
				((form? e 'Tb1) (list 'gd1 (nat-of env (cadr e))))
				(else (nat-of env (list-ref (def-of env e) 5)))))
		# a proof of `is_set e`, or #false
		(define (set-of ctx e)
			(define env (get ctx 'env #f))
			(cond
				((form? e 'cv) 'set_is_set)
				((find (λ (h) (equal? (cadr h) (list 'is_set e))) (get ctx 'hyps '())) => car)
				((number-of env e) => (λ (x) (list 'yc_nat_set (nat-of env e))))
				((pair-of env e) 'ym_pair_set)
				((form? e 'empty_class) 'empty_is_set)
				(else #f)))
		# a proof of `¬ a = b` for 2 numbers, x and y what `number-of` gives
		(define (numbers-ne x y)
			(let ((ne (bkM-ne (car x) (car y))))
				(if (and (eq? (cdr x) 'mEqId) (eq? (cdr y) 'mEqId)) ne `(mt (Teqeq12i ,(cdr x) ,(cdr y)) ,ne))))
		(theorem F Teqeq12i ((A B C D class) (h #"A = C") (k #"B = D")) #"A = B → C = D"
			(proof
				(a #"A = B → C = A" (La1i (Teqcom h)))
				(mEqTrd (mEqTrd a Lid) (La1i k))))

		# --Facts: (STATEMENT LEVEL . PROOF), PROOF of `G → STATEMENT`, G the context of LEVEL, which later contexts extend on the right
		(define (fact e n p) (cons e (cons n p)))
		(define (at f n) (let loop ((k (cadr f)) (p (cddr f))) (if (= k n) p (loop (+ k 1) (list 'anwl p)))))
		(define (by-way step p) (if (eq? p 'Lid) step (list 'Lsyl step p)))
		(define (part f side n) (fact (list-ref (car f) (if (eq? side 'anl) 1 2)) (cadr f) (by-way side (cddr f))))
		(define (converted e f) (fact e (cadr f) `(Lsyl (! Lid ,e) ,(cddr f))))

		(define (option args name) (fold append '() (map cdr (filter (λ (a) (form? a name)) args))))
		# the facts that the steps named in `use` give
		(define (used ctx args e0)
			(map
				(λ (name)
					(let ((s (cadr (assq name (get ctx 'hyps '())))))
						(if (and (form? s 'wi) (equal? (cadr s) e0)) (fact (caddr s) 1 name) (fact s 1 (list 'La1i name)))))
				(option args 'use)))
		(define (show f) (str (car f)))

		# the substitution that the equalities `sig`, ((VAR TERM LEVEL . PROOF) ..), are, with all of them done in each other
		(define (closed-sub sig)
			(let loop ((k (length sig)) (sub (map (λ (s) (cons (car s) (let ((t (cadr s))) (cond ((form? t 'cv) (cadr t)) ((symbol? t) (list 'class t)) (else t))))) sig)))
				(if (= k 0) sub
					(loop (- k 1) (map (λ (s) (cons (car s) (if (symbol? (cdr s)) (let ((v (assq (cdr s) sub))) (if v (cdr v) (cdr s))) (rename (cdr s) sub)))) sub)))))
		# whether all the substitution reaches in e: a term stands for a variable where a class may be
		(define (vars-in e) (if (pair? e) (fold append '() (map vars-in (cdr e))) (list e)))

		# e by the statement of a pattern with user variables: rho, ((VAR . NAME) ..), extended, or #false. VAR starts with _v, as `unfold` names what a definition binds
		(define (opened? x) (and (symbol? x) (let ((s (symbol->string x))) (and (> (string-length s) 2) (string=? (substring s 0 2) "_v")))))
		(define (unify env f c rho bound)
			(cond
				((not rho) #f)
				((and (symbol? f) (symbol? c))
					(let ((b (assq f bound)))
						(cond
							(b (and (eq? (cdr b) c) rho))
							((opened? f)
								(let ((r (assq f rho)))
									(cond (r (and (eq? (cdr r) c) rho)) ((any (λ (r) (eq? (cdr r) c)) rho) #f) (else (cons (cons f c) rho)))))
							((eq? f c) rho)
							(else #f))))
				((not (and (pair? f) (pair? c))) #f)
				((not (eq? (car f) (car c))) #f)
				((memq (car f) '(wal wex cab weu)) (unify env (caddr f) (caddr c) rho (cons (cons (cadr f) (cadr c)) bound)))
				((not (= (length f) (length c))) #f)
				(else (fold (λ (rho p) (unify env (car p) (cdr p) rho bound)) rho (zip cons (cdr f) (cdr c))))))

		# --Cases
		(define (cases-of goal ctx args)
			(define env (get ctx 'env #f))
			(define open (option args 'open))
			# where the names of the ∃ to open are given, the rest is taken as it is
			(define only (option args 'only))
			(define (split? e) (and (form? e 'or) (null? only)))
			(define q (caddr goal))
			# what the ∃ of the goal and of the steps used bind themselves
			(define own
				(let loop ((es (cons (cadr goal) (map car (used ctx args (cadr goal))))) (out '()))
					(cond
						((null? es) out)
						((form? (car es) 'wex) (loop (cons (caddr (car es)) (cdr es)) (cons (cadr (car es)) out)))
						((or (form? (car es) 'wa) (form? (car es) 'or)) (loop (append (cdr (car es)) (cdr es)) out))
						(else (loop (cdr es) out)))))
			(define hs
				(append (map (λ (h) (cons h (cadr (assq h (get ctx 'hyps '()))))) (filter symbol? args)) (list (cons #f (list 'wi q q)))))
			# the proof of the fact f with the substitution done, statement to: `G → to`
			(define (rewritten f to sig sub n)
				(define (var-part s) (symbol? (cdr s)))
				(lets
					((vs (vars-in (car f)))
						(here (filter (λ (s) (memq (car s) vs)) sub))
						(plain (filter var-part here)) (terms (filter (λ (s) (not (var-part s))) here))
						(eq-of (λ (s) (list 'wceq (list 'cv (car s)) (if (symbol? (cdr s)) (list 'cv (cdr s)) (term-of (cdr s))))))
						(mid (rename (car f) plain))
						(p (at f n))
						(p (if (or (null? plain) (equal? mid (car f))) p
								`(yc_iff ,(call subst-by (list 'wi (conj (map eq-of plain)) (list 'wb (car f) mid)) ctx) ,(all-of (map (λ (s) (sig-proof (car s) sig sub n)) plain)) ,p)))
						(p (if (or (null? terms) (equal? mid to)) p
								(let ((c (call congr-by (list 'wi (conj (map eq-of terms)) (list 'wb mid to)) ctx)))
									(and c `(yc_iff ,c ,(all-of (map (λ (s) (sig-proof (car s) sig sub n)) terms)) ,p))))))
					p))
			(define (all-of ps) (if (null? (cdr ps)) (car ps) (list 'iand (car ps) (all-of (cdr ps)))))
			# a proof of `G → v = T`, T what the closed substitution has for v
			(define (sig-proof v sig sub n)
				(lets ((s (assq v sig)) (t (cadr s)) (p (at (cons t (cddr s)) n)) (to (let ((to (cdr (assq v sub)))) (if (symbol? to) to (term-of to)))))
					(cond
						((form? t 'cv) (if (eq? (cadr t) to) p (if (assq (cadr t) sig) `(mEqTrd ,p ,(sig-proof (cadr t) sig sub n)) p)))
						((equal? t to) p)
						(else
							(lets ((here (filter (λ (s) (memq (car s) (vars-in t))) sub))
									(eqs (map (λ (s) (list 'wceq (list 'cv (car s)) (if (symbol? (cdr s)) (list 'cv (cdr s)) (term-of (cdr s))))) here)))
								`(mEqTrd ,p (Lsyl ,(call congr-by (list 'wi (conj eqs) (list 'wceq t to)) ctx) ,(all-of (map (λ (s) (sig-proof (car s) sig sub n)) here)))))))))
			# (TERM . RHO) for the first H whose conjuncts are all there, or #false
			(define (matched n facts sig rho0)
				(define sub (closed-sub sig))
				(define vars-sub (filter (λ (s) (symbol? (cdr s))) sub))
				(define all-facts
					(let ((eqs (map (λ (s) (cons (list 'wceq (list 'cv (car s)) (cadr s)) (cddr s))) sig)))
						# each fact with the variables that are others done, then with those that are terms too
						(append
							(map (λ (f) (cons (rename (car f) vars-sub) f)) (append facts eqs))
							(map (λ (f) (cons (rename (car f) sub) f)) facts)
							(map (λ (f) (cons (car f) f)) eqs))))
				(define (flipped e) (and (form? e 'wceq) (list 'wceq (caddr e) (cadr e))))
				(define (proof-of to f) (if (equal? to (cadr f)) (at (cdr f) n) (rewritten (cdr f) to sig sub n)))
				(define (cover cs rho ps)
					(if (null? cs) (cons (all-of (reverse ps)) rho)
						(let ((c (car cs)))
							(if (and (form? c 'wceq) (equal? (cadr c) (caddr c))) (cover (cdr cs) rho (cons '(La1i mEqId) ps))
								(let loop ((fs all-facts))
									(if (null? fs) #f
										(lets ((f (car fs)) (r (unify env (car f) c rho '()))
												(got (and r (let ((p (proof-of (car f) f))) (and p (cover (cdr cs) r (cons p ps)))))))
											(or got
												(let ((r (and (flipped (car f)) (unify env (flipped (car f)) c rho '()))))
													(or (and r (let ((p (proof-of (car f) f))) (and p (cover (cdr cs) r (cons (list 'opsSym p) ps))))) (loop (cdr fs))))))))))))
				(let loop ((hs hs))
					(if (null? hs) #f
						(lets ((h (car hs)) (e (cdr h)))
							(cond
								((not (and (form? e 'wi) (equal? (caddr e) q))) (loop (cdr hs)))
								((cover-tree (cadr e) cover rho0) => (λ (r) (cons (if (car h) (list 'Lsyl (car h) (car r)) (car r)) (cdr r))))
								(else (loop (cdr hs))))))))
			# a proof of the conjunction e as it is written, from the proofs of its conjuncts
			(define (cover-tree e cover rho)
				(let ((r (cover (conjuncts-of e) rho '())))
					(and r
						(cons
							(lets ((k (length (conjuncts-of e))))
								(define (split e at)
									(if (form? e 'wa)
										(lets ((a at (split (cadr e) at)) (b at (split (caddr e) at))) (values (list 'iand a b) at))
										(values (if (null? (cdr at)) (car at) (car at)) (cdr at))))
								(lets ((t rest (split e (parts-of (car r) k)))) t))
							(cdr r)))))
			(define (parts-of p k) (if (= k 1) (list p) (cons (cadr p) (parts-of (caddr p) (- k 1)))))
			(define (merged a b)
				(cond
					((string? a) a)
					((null? b) a)
					((assq (car (car b)) a) => (λ (x) (if (eq? (cdr x) (cdr (car b))) (merged a (cdr b)) (str (cdr x) " and " (cdr (car b)) " name 1 variable in 2 cases"))))
					(else (merged (cons (car b) a) (cdr b)))))
			(define (wrap r f) (if (string? r) r (cons (f (car r)) (cdr r))))
			# the result r of a part of a proof, by f, with the variables _vN from fresh to before next named as it says, for another part may have them too
			(define (local-names fresh next r f)
				(if (string? r) r
					(let ((here? (λ (x) (memq (car x) (map (λ (i) (numbered "_v" i)) (iota fresh 1 next))))))
						(cons (rename-all (f (car r)) (filter here? (cdr r))) (filter (λ (x) (not (here? x))) (cdr r))))))
			# From a proof of `G → a2 → .. → ak → a1 → R` one of `G → a1 → a2 → .. → ak → R`
			(define (turned p k)
				(cond ((= k 0) p) ((= k 1) (list 'yc_com p)) (else (list 'yc_com (list 'exp (turned (list 'imp p) (- k 1)))))))
			# (TERM . RHO), TERM a proof of `G → e1 → .. → Q` for the statements e1 .. of `ahead`, or a string. `new` are facts to look at. No ∃ comes into a
			# context, for what it binds could not be opened there. `fresh` is the first free number of a name; 2 cases have the same names, for a proof may
			# have 55 of them
			(define (solve n fresh new ahead facts sig rho)
				(cond
					((pair? new)
						(lets ((f (car new)) (e (car f)) (go (λ (facts) (solve n fresh (cdr new) ahead facts sig rho))))
							(cond
								((form? e 'wa) (solve n fresh (append (list (part f 'anl n) (part f 'anr n)) (cdr new)) ahead facts sig rho))
								((form? e 'wtru) (go facts))
								((and (form? e 'wn) (form? (cadr e) 'wtru)) (cons (list 'yc_false (at f n)) rho))
								((form? e 'wceq) (equate f n fresh (cdr new) ahead facts sig rho))
								((find (λ (g) (or (equal? (car g) (list 'wn e)) (equal? e (list 'wn (car g))))) facts)
									=> (λ (g) (if (form? e 'wn) (cons `(yc_clash ,(at g n) ,(at f n)) rho) (cons `(yc_clash ,(at f n) ,(at g n)) rho))))
								(else (go (cons f facts))))))
					((and (pair? ahead) (not (split? (car ahead))))
						(lets ((e (car ahead)) (rest (cdr ahead)) (go (λ (ahead) (solve n fresh '() ahead facts sig rho))))
							(cond
								((form? e 'wa) (wrap (go (cons (cadr e) (cons (caddr e) rest))) (λ (p) (list 'yc_both p))))
								((and (form? e 'wex) (or (null? only) (memq (cadr e) only)))
									(let ((x (cadr e)) (p (caddr e)) (p0 (caddr e)))
										(if (or (not (any (λ (h) (mentions? (cdr h) x)) hs)) (mentions? q x) (any (λ (f) (mentions? (car f) x)) facts) (any (λ (e) (mentions? e x)) rest)
												(any (λ (s) (or (eq? (car s) x) (mentions? (cadr s) x))) sig))
											# another ∃ of its name is open or waits, or no H knows the name
											(lets ((z (numbered "_v" fresh)) (b (rename-all p (list (cons x z))))
													(c2 (call subst-by `(wi (wceq (cv ,z) (cv ,x)) (wb ,b ,p)) ctx)))
												(if c2 (local-names fresh (+ fresh 1) (solve n (+ fresh 1) '() (cons b rest) facts sig rho) (λ (p) `(yc_with (! yc_named ,x ,z ,p0 ,b ,c2) (!! opsElim ,z ,p))))
													(str "no congruence for a part of " p)))
											(wrap (go (cons p rest)) (λ (p) (list '!! 'opsElim x p))))))
								((and (pair? e) (memq (car e) open))
									(lets ((v next (unfold env e "_v" fresh)))
										(local-names fresh next (solve n next '() (cons v rest) facts sig rho) (λ (p) `(yc_with (! Lid ,v) ,p)))))
								(else (wrap (solve (+ n 1) fresh (list (fact e (+ n 1) 'anr)) rest facts sig rho) (λ (p) (list 'exp p)))))))
					((and (pair? ahead) (any (λ (e) (not (split? e))) (cdr ahead)))
						(wrap (solve n fresh '() (append (cdr ahead) (list (car ahead))) facts sig rho) (λ (p) (turned p (length (cdr ahead))))))
					((matched n facts sig rho)
						=> (λ (r) (wrap r (λ (p) (fold (λ (p e) (list 'a1d p)) p ahead)))))
					((pair? ahead)
						(lets
							((side (λ (e) (solve n fresh '() (cons e (cdr ahead)) facts sig rho)))
								(l (side (cadr (car ahead)))))
							(if (string? l) l
								(let ((r (side (caddr (car ahead)))))
									(if (string? r) r
										(let ((rho (merged (cdr l) (cdr r)))) (if (string? rho) rho (cons `(yc_split ,(car l) ,(car r)) rho))))))))
					(else
						(let ((sub (closed-sub sig)))
							(fold (λ (s f) (string-append s "\n  " (str (rename (car f) sub)))) "no step fits where these hold:"
								(append facts (map (λ (s) (fact (list 'wceq (list 'cv (car s)) (cadr s)) 0 #f)) sig)))))))
			(define (resolve e p sig n)
				# (E . PROOF) of `G → E = e`'s left side, with the variables that are terms done
				(let ((s (and (form? e 'cv) (assq (cadr e) sig))))
					(if s (resolve (cadr s) (let ((q (at (cons #f (cddr s)) n))) (if p `(mEqTrd ,p ,q) q)) sig n) (cons e p))))
			(define (equate f n fresh todo ahead facts sig rho)
				(lets
					((ra (resolve (cadr (car f)) #f sig n)) (rb (resolve (caddr (car f)) #f sig n))
						(a (car ra)) (b (car rb)) (p (at f n))
						(p (if (cdr ra) `(mEqTrd (opsSym ,(cdr ra)) ,p) p)) (p (if (cdr rb) `(mEqTrd ,p ,(cdr rb)) p))
						(go (λ (new keep sig) (solve n fresh (append new todo) ahead (append keep facts) sig rho)))
						(free? (λ (x y) (and (form? x 'cv) (or (opened? (cadr x)) (memq (cadr x) own)) (not (mentions? y (cadr x))))))
						(na (number-of env a)) (nb (number-of env b)) (pa (pair-of env a)) (pb (pair-of env b)))
					(cond
						((equal? a b) (go '() '() sig))
						((and na nb) (if (= (car na) (car nb)) (go '() '() sig) (cons `(yc_not ,p ,(numbers-ne na nb)) rho)))
						((and pa nb (set-of ctx (cadr pa)) (= (car nb) 0) (eq? (cdr nb) 'mEqId)) (cons `(yc_not (Lsyl (! Lid (wceq ,pa (mz))) ,p) (yc_pair_none ,(set-of ctx (cadr pa)))) rho))
						((and pb na (set-of ctx (cadr pb)) (= (car na) 0) (eq? (cdr na) 'mEqId)) (cons `(yc_not (Lsyl (! Lid (wceq ,pb (mz))) (opsSym ,p)) (yc_pair_none ,(set-of ctx (cadr pb)))) rho))
						((and pa pb)
							(lets
								((p `(Lsyl (! Lid (wceq ,pa ,pb)) ,p)) (a1 (cadr pa)) (a2 (caddr pa)) (b1 (cadr pb)) (b2 (caddr pb))
									(sa (set-of ctx a1)) (sb (set-of ctx a2)) (sc (set-of ctx b1)) (sd (set-of ctx b2))
									(left (λ (q) (fact (list 'wceq a1 b1) n q))) (right (λ (q) (fact (list 'wceq a2 b2) n q)))
									(both (λ (q) (list (left `(Lsyl anl ,q)) (right `(Lsyl anr ,q))))))
								(cond
									((and sa sb sc sd) (go (both `(Lsyl (pair_inj ,sa ,sb ,sc ,sd) ,p)) '() sig))
									((and (form? b1 'cv) sb sd) (go (both `(Lsyl (ym_pair_sets ,sb ,sd) ,p)) '() sig))
									((and (form? a1 'cv) sb sd)
										(let ((q `(Lsyl (ym_pair_sets ,sd ,sb) (opsSym ,p)))) (go (list (left `(opsSym (Lsyl anl ,q))) (right `(opsSym (Lsyl anr ,q)))) '() sig)))
									((form? b1 'cv) (go (list (left `(Lsyl ym_pair_left ,p))) '() sig))
									((form? a1 'cv) (go (list (left `(opsSym (Lsyl ym_pair_left (opsSym ,p))))) '() sig))
									(else (go '() (list (fact (list 'wceq a b) n p)) sig)))))
						((and (free? a b) (or (opened? (cadr a)) (not (free? b a)))) (go '() '() (cons (cons (cadr a) (cons b (cons n p))) sig)))
						((free? b a) (go '() '() (cons (cons (cadr b) (cons a (cons n (list 'opsSym p)))) sig)))
						(else
							# 2 terms of 1 variable
							(lets
								((v (cond ((form? a 'cv) a) ((form? b 'cv) b) (else #f))) (t (if (eq? v a) b a)) (q (if (eq? v a) p (list 'opsSym p)))
									(old (and v (or (pair-of env t) (number-of env t))
											(find (λ (g) (and (form? (car g) 'wceq) (equal? (cadr (car g)) v) (or (pair-of env (caddr (car g))) (number-of env (caddr (car g)))))) facts))))
								(if old (go (list (fact (list 'wceq t (caddr (car old))) n `(mEqTrd (opsSym ,q) ,(at old n)))) '() sig)
									(go '() (list (if v (fact (list 'wceq v t) n q) (fact (list 'wceq a b) n p))) sig)))))))
			(lets ((e0 (cadr goal)) (us (used ctx args e0)) 
					# no opened variable gets the name of a free one of the goal
					(taken (map (λ (x) (cons x x)) (filter (λ (x) (not (memq x own))) (vars-in goal))))
					(r (solve 0 1 '() (cons e0 (map car us)) '() '() taken)))
				(if (string? r) r
					(let ((p (list 'ax_mp 'tru (rename-all (car r) (cdr r)))))
						(list (fold (λ (p u) `(yc_give ,p ,(cddr u))) p us))))))
		(tactic F cases
			(λ (goal ctx args cert)
				(if (form? goal 'wi)
					(let ((r (cases-of goal ctx args))) (if (string? r) (values #f r) (values (car r) #f)))
					(values #f "it takes a goal `E → Q`"))))

		(define (metas-of t)
			(cond ((not (pair? t)) '()) ((eq? (car t) 'ex) (cons (list-ref t 2) (metas-of (list-ref t 4)))) ((memq (car t) '(and left right)) (fold append '() (map metas-of (cdr t))))
				((eq? (car t) 'open) (metas-of (caddr t))) (else '())))
		# `(by member)` proves `a ∈ C ↔ Q`, `pair a b ∈ C ↔ Q`, `related C a b ↔ Q` or `bytes_at C a b ↔ Q`, C a class of the sets or pairs with a property by definition,
		# and Q that property of a and b
		(define (class-value env e head)
			(cond ((form? e head) e) ((def-of env e) => (λ (d) (lets ((v n (unfold env e "_v" 1))) (class-value env v head)))) (else #f)))
		# ((NAME . NEW) ..) for the names that the ∀, ∃ and classes of e bind and those that q, the same statement, has there
		(define (binders e q)
			(cond
				((not (and (pair? e) (pair? q) (eq? (car e) (car q)) (= (length e) (length q)))) '())
				((memq (car e) '(wal wex cab weu)) (cons (cons (cadr e) (cadr q)) (binders (caddr e) (caddr q))))
				(else (fold append '() (zip binders (cdr e) (cdr q))))))
		(tactic F member
			(λ (goal ctx args cert)
				(define env (get ctx 'env #f))
				(define l (and (form? goal 'wb) (cadr goal)))
				(define q (and l (caddr goal)))
				# the class e with the names of q in its property, sub its own members' names in the goal
				(define (as-in-goal v sub p) (rename-all v (filter (λ (b) (not (assq (car b) sub))) (binders (rename p sub) q))))
				(define (at-2 name head c a b)
					(let ((v (class-value env c head)))
						(and v
							(lets ((x (list-ref v 1)) (y (list-ref v 2)) (v (as-in-goal v (list (cons x a) (cons y b)) (list-ref v 3))) (p (list-ref v 3)))
								(list '!! name x y
									(call subst-by `(wi (wa (wceq (cv ,x) (cv ,a)) (wceq (cv ,y) (cv ,b))) (wb ,p ,(rename p (list (cons x a) (cons y b))))) ctx))))))
				(define (var e) (if (form? e 'cv) (cadr e) e))
				(define proof
					(cond
						((form? l 'related) (at-2 'related_relation 'relation (list-ref l 1) (var (list-ref l 2)) (var (list-ref l 3))))
						((form? l 'bytes_at) (let ((p (at-2 'ym_rel_class 'relationClass (list-ref l 1) (list-ref l 2) (list-ref l 3)))) (and p (list 'bitr 'xEdge p))))
						((and (form? l 'wcel) (memq (car (cadr l)) '(pair pr))) (at-2 'ym_rel_class 'relationClass (caddr l) (var (cadr (cadr l))) (var (caddr (cadr l)))))
						((form? l 'wcel)
							(let ((v (class-value env (caddr l) 'cab)) (a (var (cadr l))))
								(and v
									(lets ((x (cadr v)) (v (as-in-goal v (list (cons x a)) (caddr v))) (p (caddr v)))
										`(!! in_abs ,x ,(call subst-by `(wi (wceq (cv ,x) (cv ,a)) (wb ,p ,(rename p (list (cons x a))))) ctx))))))
						(else #f)))
				(if proof (values proof #f) (values #f "no class with a property of set variables"))))

		# --Builds
		(define (meta? x) (and (symbol? x) (let ((s (symbol->string x))) (and (> (string-length s) 2) (string=? (substring s 0 2) "_m")))))
		(define (value-of x m) (let ((v (and (meta? x) (assq x m)))) (if v (value-of (cdr v) m) x)))
		(define (filled e m) (if (pair? e) (cons (car e) (map (λ (y) (filled y m)) (cdr e))) (value-of e m)))
		(define (builds-of goal ctx args)
			(define env (get ctx 'env #f))
			(define open (option args 'open))
			(define e0 (cadr goal))
			(define facts
				(let loop ((todo (cons (fact e0 1 'Lid) (used ctx args e0))) (out '()))
					(cond
						((null? todo) (reverse out))
						((form? (car (car todo)) 'wa) (loop (append (list (part (car todo) 'anl 1) (part (car todo) 'anr 1)) (cdr todo)) out))
						(else (loop (cdr todo) (cons (car todo) out))))))
			(define eqs (filter (λ (f) (form? (car f) 'wceq)) facts))
			# m extended so that a and b are the same, as success continuations: (sk M) → a result or #false
			(define (same a b m bound sk)
				(let ((a (value-of a m)) (b (value-of b m)))
					(cond
						((and (symbol? a) (symbol? b))
							(cond
								((eq? a b) (sk m))
								((assq a bound) => (λ (p) (and (eq? (cdr p) b) (sk m))))
								((meta? a) (sk (cons (cons a b) m)))
								((meta? b) (sk (cons (cons b a) m)))
								(else #f)))
						((not (and (pair? a) (pair? b))) #f)
						((and (eq? (car a) (car b)) (memq (car a) '(wal wex cab weu)))
							(same (caddr a) (caddr b) m (cons (cons (cadr a) (cadr b)) bound) sk))
						((and (eq? (car a) (car b)) (= (length a) (length b))
								(let loop ((as (cdr a)) (bs (cdr b)) (m m))
									(if (null? as) (sk m) (same (car as) (car bs) m bound (λ (m) (loop (cdr as) (cdr bs) m)))))) => self)
						(else #f))))
			# the same up to the equalities that are facts
			(define (equal-by a b m sk)
				(or (same a b m '() sk)
					(lets ((pa (pair-of env a)) (pb (pair-of env b)) (var? (λ (x) (form? x 'cv))))
						(cond
							((and pa pb) (equal-by (cadr pa) (cadr pb) m (λ (m) (equal-by (caddr pa) (caddr pb) m sk))))
							((or (var? a) (var? b))
								(let ((v (if (var? a) a b)) (t (if (var? a) b a)))
									(let loop ((es eqs))
										(and (pair? es)
											(let ((l (cadr (car (car es)))) (r (caddr (car (car es)))))
												(or (same v l m '() (λ (m) (same t r m '() sk))) (same v r m '() (λ (m) (same t l m '() sk))) (loop (cdr es))))))))
							((and (pair? a) (pair? b) (eq? (car a) (car b)) (= (length a) (length b)))
								(let loop ((as (cdr a)) (bs (cdr b)) (m m))
									(if (null? as) (sk m) (if (and (pair? (car as)) (pair? (car bs))) (equal-by (car as) (car bs) m (λ (m) (loop (cdr as) (cdr bs) m)))
										(same (car as) (car bs) m '() (λ (m) (loop (cdr as) (cdr bs) m)))))))
							(else #f)))))
			# (sk TREE M N), TREE how e is proved
			(define (search e m n sk)
				(define (by-fact)
					(let loop ((fs facts))
						(and (pair? fs)
							(or (same (car (car fs)) e m '() (λ (m) (sk (list 'fact (car fs)) m n)))
								(and (form? e 'wceq) (form? (car (car fs)) 'wceq)
									(same (list 'wceq (caddr (car (car fs))) (cadr (car (car fs)))) e m '() (λ (m) (sk (list 'flip (car fs)) m n))))
								(loop (cdr fs))))))
				(cond
					((form? e 'wtru) (sk '(true) m n))
					((form? e 'wa) (search (cadr e) m n (λ (a m n) (search (caddr e) m n (λ (b m n) (sk (list 'and a b) m n))))))
					((form? e 'or)
						(or (by-fact) (search (cadr e) m n (λ (a m n) (sk (list 'left a) m n))) (search (caddr e) m n (λ (a m n) (sk (list 'right a) m n)))))
					((form? e 'wex)
						(or (by-fact)
							(lets ((x (cadr e)) (z (numbered "_m" n)) (p (caddr e)))
								(search (rename-all p (list (cons x z))) m (+ n 1) (λ (t m n) (sk (list 'ex x z p t) m n))))))
					((and (pair? e) (memq (car e) open))
						(lets ((v _ (unfold env e "_w" (* n 100)))) (search v m (+ n 1) (λ (t m n) (sk (list 'open v t) m n)))))
					((form? e 'wceq)
						(or (by-fact) (equal-by (cadr e) (caddr e) m (λ (m) (sk (list 'equal e) m n)))))
					(else (by-fact))))
			(define (build t m)
				(case (car t)
					((true) '(La1i tru))
					((and) (list 'iand (build (cadr t) m) (build (caddr t) m)))
					((left) (list 'Lsyl 'orl (build (cadr t) m)))
					((right) (list 'Lsyl 'orr (build (cadr t) m)))
					((fact) (cddr (cadr t)))
					((flip) (list 'opsSym (cddr (cadr t))))
					((open) `(Lsyl (! Lid ,(filled (cadr t) m)) ,(build (caddr t) m)))
					((equal)
						(let ((a (filled (cadr (cadr t)) m)) (b (filled (caddr (cadr t)) m)))
							(if (equal? a b) '(La1i mEqId) (call-with congr-by (list 'wi e0 (list 'wceq a b))))))
					((ex)
						(lets ((x (list-ref t 1)) (a (value-of (list-ref t 2) m)) (p (filled (list-ref t 3) m)) (q (rename-all p (list (cons x a)))))
							`(! tc_exi ,x ,a ,e0 ,q ,p ,(call subst-by (list 'wi (list 'wceq (list 'cv x) (list 'cv a)) (list 'wb p q)) ctx) ,(build (list-ref t 4) m))))))
			(define (call-with proc goal) (lets ((p c (proc goal ctx '() #f))) p))
			(search (caddr goal) '() 1 (λ (t m n) (if (any meta? (map (λ (x) (value-of x m)) (metas-of t))) #f (list (build t m))))))
		(tactic F builds
			(λ (goal ctx args cert)
				(let ((r (and (form? goal 'wi) (builds-of goal ctx args))))
					(if r (values (car r) #f) (values #f "no witnesses with which the facts give it")))))
		# `(by tuple)` proves `x = T → (x ∈ C ↔ Q)`, C by definition `{z | ∃ a .. (z = S ∧ P)}`, S and T made by `pair` of set variables, Q what P is for T
		(theorem F yc_tuple ((G a b c wff) (m #"a ↔ b") (f #"G ∧ b → c") (k #"G ∧ c → b")) #"G → (a ↔ c)" (proof (by taut m f k)))
		(define (outer e) (if (form? e 'wex) (cons (cadr e) (outer (caddr e))) '()))
		(define (inner e) (if (form? e 'wex) (inner (caddr e)) (caddr e)))
		(tactic F tuple
			(λ (goal ctx args cert)
				(lets
					((env (get ctx 'env #f)) (g (cadr goal)) (l (cadr (caddr goal))) (q (caddr (caddr goal))) (a (cadr (cadr l)))
						(v (class-value env (caddr l) 'cab)) (v (rename-all v (binders (inner (caddr v)) q))) (x (cadr v)) (p (caddr v)) (b (rename p (list (cons x a))))
						(m `(!! in_abs ,x ,(call subst-by `(wi (wceq (cv ,x) (cv ,a)) (wb ,p ,b)) ctx)))
						(f (cases-of `(wi (wa ,g ,b) ,q) ctx (list (cons 'only (outer b)))))
						(k (builds-of `(wi (wa ,g ,q) ,b) ctx '())))
					(cond ((string? f) (values #f f)) ((not k) (values #f "no witnesses for its tuple")) (else (values `(yc_tuple ,m ,(car f) ,(car k)) #f))))))))
