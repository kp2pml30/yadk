# `(by decide LEMMA ...)` proves H -> C by the cases of H: a case ends where 2 of its facts exclude each other, any other one has to
# give C. Facts are equations of tuples, ranges of octets, and what the lemmas say of the others. For 2 derivations in H by 1
# definition this proves that they give the same. A definition in place of a lemma is not unfolded, `(back LEMMA ...)` are used from
# their conclusions, `(through LEMMA ...)` also for facts that are their premises by equations, and `(same LEMMA ...)` are
# `A = B /\ (C = D /\ ...) -> (P A C ... <-> P B D ...)` for more P, or with = for classes, without an equation where both sides have
# the same variable. `(sets LEMMA ...)` prove `xSet (F A ...)` from that of each A. Names that only an equation X = B of the premises has are the parts of what X is
(define-library (frontend lisp source decide)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(mm0 env)
		(only (frontend sx text terms) up at fst snd tr tr2 sym el el-ex leaf nat suc lt ne num-set refl cases* down downs)
		(only (logic word lia) lia-add lia-mul)
		(prefix (only (frontend lisp source ground) F) frontend/lisp/source/ground:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/decide"))
		(import-unit F frontend/lisp/source/ground:F)
		(import-unit F frontend/sx/text/unique:F)
		(theorem F ldLow ((A B C class) (na #"pNat A") (nb #"pNat B") (l #"paLT A (ms B)")) #"pNat C -> paLT B (ms C) -> paLT A (ms C)"
			(proof (by lia :cert ((1 1) (0 1)))))
		(theorem F ldHigh ((A B C class) (na #"pNat A") (nb #"pNat B") (l #"paLT A (ms B)")) #"pNat C -> paLT C (ms A) -> paLT C (ms B)"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F ldOver ((A B C class) (na #"pNat A") (nb #"pNat B") (l #"paLT A B")) #"pNat C -> paLT B (ms C) -> paLT A C"
			(proof (by lia :cert ((1 1) (0 1)))))
		(theorem F ldFrom ((A B C class) (na #"pNat A") (nb #"pNat B") (l #"ms A = B")) #"pNat C -> paLT A C -> paLT B (ms C)"
			(proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F ldConsC ((X Y S T class)) #"X = Y /\ S = T -> seq_cons X S = seq_cons Y T" (proof (by congr)))
		(theorem F ldRecEnvC ((R S G H class)) #"R = S /\ G = H -> lm_recEnv R G = lm_recEnv S H" (proof (by congr)))

		(theorem F ldLeft ((A B G Q wff) (h #"G /\ A -> B -> Q")) #"A /\ B -> G -> Q" '(exp (sylc h (iand anr (Lsyl anl anl)) (Lsyl anr anl))))
		(theorem F ldRight ((A B G Q wff) (h #"G /\ B -> A -> Q")) #"A /\ B -> G -> Q" '(exp (sylc h (iand anr (Lsyl anr anl)) (Lsyl anl anl))))
		(theorem F ldBoth ((A B G Q wff) (h #"A -> G -> B -> Q")) #"A /\ B -> G -> Q" '(exp (Lmpd (Lsyl anr anl) (Lmpd anr (Lsyl h (Lsyl anl anl))))))
		# A number but 0 has the empty set in it, a pair has not
		(theorem F ldIn1 ((s set) (N class)) #"s ec. ms N <-> s ec. N \/ s = N"
			'(!! mBeta x (oreqd clCong bEqSet1)))
		(theorem F ldPairNo ((s set) (A B class) (Q wff) (bound a y set) (h #"xSet A")) #"s = mz /\ s ec. pr A B -> Q"
			(let ((in (λ (is p) `(sylc absurd (La1i mNoBits) (mpbid (Lsyl bCEval ,(fst (up 2))) (Lsyl (bi2i mMember)
							(mpbird (Lsyl (!! get y (Lsyl bi1 (bieqd elemEq ,is))) anr) ,p)))))))
				`(!! opsUse a (La1i h) ,(cases* `(Lsyl (bi1i (!! xMemC y)) ,(snd (up 1))) (in 'bEqSet1 (at 2 1)) (in '(oreqd bEqSet1 bEqSet1) `(orld ,(at 2 1)))))))
		(theorem F ldPairNum ((Q wff) (A B N class) (bound s set) (h #"xSet A") (n #"s = mz -> s ec. N")) #"pr A B = N -> Q"
			`(!! opsUse s (La1i ,(num-set 0)) (Lsyl (!! ldPairNo a y h) (iand anr (mpbird (Lsyl bCEval anl) (Lsyl n anr))))))
		(define (zero-in n)
			(let ((moved (λ (p) `(Lsyl (bi1i (ax_mp ,(suc (- n 1)) bCEval)) (Lsyl (bi2i ldIn1) ,p)))))
				(moved (if (= n 1) 'orr `(Lsyl orl ,(zero-in (- n 1)))))))
		(define (pair-no s n) (if (= n 0) `(xPairNe ,s) `(ax_mp (!! ldPairNum s ,s ,(zero-in n)) inot)))

		# A normal form is a number, a pair, the symbol of a set variable, or `(the CLASS SET)`, SET the proof that it is a set or #f
		(define (the? v) (and (pair? v) (eq? (car v) 'the)))
		(define (key? v) (or (symbol? v) (the? v)))
		(define (set-of v)
			(cond
				((number? v) (num-set v))
				((symbol? v) 'xSetS)
				((the? v) (caddr v))
				(else (lets ((a (set-of (car v))) (b (set-of (cdr v)))) (and a b `(xSetP ,a ,b))))))
		(define (subst e sub) (if (pair? e) (cons (car e) (map (λ (x) (subst x sub)) (cdr e))) (let ((v (assq e sub))) (if v (cdr v) e))))
		(define class-congruences
			(list
				(cons 'ms (λ (a) `(Lsyl Tsuceq ,a))) (cons 'pAdd (λ (a b) `(sylc pAddEq ,a ,b))) (cons 'pMul (λ (a b) `(sylc pMulEq ,a ,b)))
				(cons 'yb_set (λ (g x v) `(Lsyl smSetC (iand (iand ,g ,x) ,v)))) (cons 'lt_add (λ (a b) `(Lsyl lnAddC (iand ,a ,b))))
				(cons 'lt_both (λ (a b) `(Lsyl lnBothC (iand ,a ,b)))) (cons 'lt_names (λ (a) `(Lsyl lnNamesC ,a)))
				(cons 'lt_globals (λ () refl)) (cons 'seq_cons (λ (a b) `(Lsyl ldConsC (iand ,a ,b))))
				(cons 'lm_recEnv (λ (a b) `(Lsyl ldRecEnvC (iand ,a ,b))))))
		(define set-lemmas
			(list
				(cons 'yb_set (λ (g x v) `(smSetSet ,g (xSetP ,x ,v)))) (cons 'lt_add (λ (a b) `(lnAddSet ,a ,b)))
				(cons 'lt_both (λ (a b) `(lnBothSet ,a ,b))) (cons 'lt_names (λ (a) `(lnNamesAll ,a)))))

		# A proof is a procedure from the number of the facts behind H to a term
		(define (fst* p) (λ (d) (fst (p d))))
		(define (snd* p) (λ (d) (snd (p d))))
		(define relation-congruences
			(ilist (cons 'wcel (λ (t s) `(Lsyl lnInC (iand ,t ,s))))
				(cons 'sx_ind (λ (r a) `(Lsyl sx_indCong ,a)))
				(cons 'paLT (λ (a b) `(bitrd (Lsyl word_ltCongL ,a) (Lsyl ordLtCongR ,b))))
				(map (λ (x) (cons (car x) (λ (s) `(Lsyl ,(cdr x) ,s))))
					'((sxrSeq . sxrSeqC) (lt_isSymbol . lnSymbolC) (lt_isPair . lnPairC) (lt_isLam . lnLamC)))))
		# FAIL leaves with the facts of a case without a proof
		(define (decider env sets lemmas fail)
			(define (under tag) (foldr append '() (map cdr (filter (λ (l) (and (pair? l) (eq? (car l) tag))) lemmas))))
			# the lemmas `(same ...)` that conclude an equation, `wceq`, or an equivalence, `wb`
			(define (given-same head)
				(foldr
					(λ (name l)
						(let ((c (caddr (list-ref (env-thm env name) 4))))
							(if (eq? (car c) head)
								(let ((fixed (zip equal? (cdr (cadr c)) (cdr (caddr c)))))
									(cons
										(cons (car (cadr c))
											(λ ps
												(let ((ps (reverse (foldr append '() (zip (λ (same p) (if same '() (list p))) fixed ps)))))
													`(Lsyl ,name ,(fold (λ (b a) `(iand ,a ,b)) (car ps) (cdr ps))))))
										l))
								l)))
					'() (under 'same)))
			(define congruences (append (given-same 'wceq) class-congruences))
			(define (unfold-with e names)
				(let ((d (and (pair? e) (env-term env (car e)))))
					(and d (eq? (decl-kind d) 'def) (list-ref d 5) (not (assq (car e) congruences))
						(let ((ds (map car (list-ref d 4))))
							(subst (list-ref d 5) (append (zip (λ (b x) (cons (binder-name b) x)) (term-args d) (cdr e)) (zip cons ds (names ds))))))))
			(define (unfold e) (unfold-with e (λ (ds) (map (λ (x) (string->symbol (str "g_" (car e) "_" x))) ds))))
			# F unfolded, with new names for the bound ones, which are the same in all cases behind it
			(define (unfold-new f st k)
				(lets ((n (get st 'n 1)) (name (λ (i) (string->symbol (str "o" i)))) (u (unfold-with f (λ (ds) (map name (iota n 1 (+ n (length ds))))))))
					(and u
						(let ((m (+ n (length (list-ref (env-term env (car f)) 4)))))
							(k u (put (more st 'names (cons (car f) (map name (iota n 1 m)))) 'n m))))))
			# the goal F unfolded, with the names of the last fact by the same definition
			(define (unfold-goal f st)
				(let ((old (assq (car f) (get st 'names '())))) (if old (unfold-with f (λ (ds) (cdr old))) (unfold f))))
			(define given-sets
				(foldr (λ (name l) (cons (cons (car (cadr (list-ref (env-thm env name) 4))) (λ ps (cons name ps))) l)) set-lemmas (under 'sets)))
			(define (class-set e)
				(let ((c (and (pair? e) (assq (car e) given-sets))))
					(and c (let ((ss (map (λ (x) (set-of (norm x))) (cdr e)))) (and (all (λ (s) s) ss) (apply (cdr c) ss))))))
			(define (norm e)
				(define (number f a) (let ((v (norm a))) (if (number? v) (f v) (list 'the e (class-set e)))))
				(cond
					((symbol? e) (let ((h (assq e sets))) (list 'the e (and h (cdr h)))))
					((eq? (car e) 'cv) (cadr e))
					((eq? (car e) 'mz) 0)
					((eq? (car e) 'pr) (cons (norm (cadr e)) (norm (caddr e))))
					((eq? (car e) 'ms) (number (λ (a) (+ a 1)) (cadr e)))
					((eq? (car e) 'Tb0) (number (λ (a) (* 2 a)) (cadr e)))
					((eq? (car e) 'Tb1) (number (λ (a) (+ 1 (* 2 a))) (cadr e)))
					((and (memq (car e) '(pAdd pMul)) (all number? (map norm (cdr e))))
						(let ((vs (map norm (cdr e)))) (if (eq? (car e) 'pAdd) (+ (car vs) (cadr vs)) (* (car vs) (cadr vs)))))
					(else (let* ((u (unfold e)) (v (and u (norm u)))) (if (and v (or (not (the? v)) (caddr v))) v (list 'the e (class-set e)))))))
			# G -> E = the numeral of its value; for the others `norm` is by definition
			(define (literal e)
				(case (if (number? (norm e)) (if (pair? e) (car e) 'none) 'none)
					((ms) `(mEqTrd (Lsyl Tsuceq ,(literal (cadr e))) (La1i ,(suc (norm (cadr e))))))
					((pAdd) `(mEqTrd (sylc pAddEq ,(literal (cadr e)) ,(literal (caddr e))) (La1i ,(lia-add (norm (cadr e)) (norm (caddr e))))))
					((pMul) `(mEqTrd (sylc pMulEq ,(literal (cadr e)) ,(literal (caddr e))) (La1i ,(lia-mul (norm (cadr e)) (norm (caddr e))))))
					((none cv mz pr Tb0 Tb1) refl)
					(else (let ((u (unfold e))) (if u (literal u) refl)))))

			# -- Ranges: `(= N)`, `(in B E)`, `(above N)`, `(or S T)`, of the class that is the subject
			(define (tree f)
				(define (num e) (let ((v (norm e))) (and (number? v) v)))
				(define (sub? a b) (equal? a b))
				(case (car f)
					((wceq) (let ((s (cadr f)) (n (num (caddr f)))) (and n (key? (norm s)) (cons s (list '= n)))))
					((or) (let ((a (tree (cadr f)))) (and a (let ((b (tree (caddr f)))) (and b (sub? (car a) (car b)) (cons (car a) (list 'or (cdr a) (cdr b))))))))
					((wa)
						(let ((a (cadr f)) (b (caddr f)))
							(and (eq? (car a) 'paLT) (eq? (car b) 'paLT) (pair? (caddr a)) (eq? (car (caddr a)) 'ms) (pair? (caddr b)) (eq? (car (caddr b)) 'ms)
								(equal? (cadr (caddr a)) (cadr b)) (num (cadr a)) (num (cadr (caddr b))) (cons (cadr b) (list 'in (num (cadr a)) (num (cadr (caddr b))))))))
					((paLT) (and (num (cadr f)) (key? (norm (caddr f))) (cons (caddr f) (list 'above (num (cadr f))))))
					((wn wex wal wi wcel welc wel sx_ind pNat) #false)
					(else (and (not (memq (car f) heads)) (let ((u (unfold f))) (and u (tree u)))))))
			(define (low t) (case (car t) ((above) (+ 1 (cadr t))) (else (cadr t))))
			(define (high t) (case (car t) ((above) #false) ((=) (cadr t)) (else (caddr t))))
			# of a proof that the subject, a natural by C, is in the leaf T
			(define (from-low t p c) (if (eq? (car t) 'above) `(sylc (ldFrom ,(nat (cadr t)) ,(nat (+ 1 (cadr t))) ,(suc (cadr t))) ,c ,p) (fst p)))
			(define (le a b) (lt a (+ b 1)))
			(define (closed-le a b) `(mpbir (ax_mp ,(suc b) ordLtCongR) ,(le a b)))
			# that it is above N
			(define (over n s p c) (if (and (eq? (car s) 'above) (= n (cadr s))) p `(sylc (ldOver ,(nat n) ,(nat (low s)) ,(lt n (low s))) ,c ,(from-low s p c))))
			# anything, from P and Q for leaves without an octet in both
			(define (apart s p t q c)
				(cond
					((eq? (car s) '=)
						(if (eq? (car t) '=) `(sylc absurd (La1i ,(ne (cadr s) (cadr t))) ,(tr2 p q)) (apart t q s p c)))
					((eq? (car t) '=)
						(let ((n (cadr t)))
							(if (< n (low s))
								`(sylc absurd (La1i (ordIrrefl ,(nat n)))
									(mpbid (Lsyl ordLtCongR ,q) ,(over n s p c)))
								`(sylc absurd (La1i ,(let ((e (+ 1 (high s)))) (if (= n e) `(ordIrrefl ,(nat n)) `(sxrLtAsym ,(nat e) ,(lt e n)))))
									(mpbid (La1i (ax_mp ,(suc (high s)) ordLtCongR)) (mpbid (Lsyl word_ltCongL ,q) ,(snd p)))))))
					((and (high t) (< (high t) (low s))) (apart t q s p c))
					(else `(sylc (sxuApart ,(nat (high s)) ,(lt (high s) (low t))) ,c (iand ,(snd p) ,(from-low t q c))))))
			(define (meet? s t) (and (or (not (high s)) (<= (low t) (high s))) (or (not (high t)) (<= (low s) (high t)))))
			(define (disjoint? s t)
				(cond ((eq? (car s) 'or) (and (disjoint? (cadr s) t) (disjoint? (caddr s) t))) ((eq? (car t) 'or) (disjoint? t s)) (else (not (meet? s t)))))
			# E, or #f, proves that the subject of T is that of S
			(define (exclude s p t q c e)
				(define (moved t q)
					(cond
						((not e) q)
						((eq? (car t) '=) (tr2 e q))
						((eq? (car t) 'above) `(mpbid (Lsyl ordLtCongR ,e) ,q))
						(else `(iand (mpbid (Lsyl ordLtCongR (Lsyl Tsuceq ,e)) ,(fst q)) (mpbid (Lsyl word_ltCongL ,e) ,(snd q))))))
				(define (each side) (exclude (if (eq? (car s) 'or) (side s) s) (if (eq? (car s) 'or) 'anr (down p)) (if (eq? (car s) 'or) t (side t))
					(if (eq? (car s) 'or) (down q) 'anr) (down c) (and e (down e))))
				(cond
					((eq? (car s) 'or) (cases* p (each cadr) (each caddr)))
					((eq? (car t) 'or) (cases* q (each cadr) (each caddr)))
					(else (apart s p t (moved t q) c))))
			(define (inside? s t)
				(cond
					((eq? (car s) 'or) (and (inside? (cadr s) t) (inside? (caddr s) t)))
					((eq? (car t) 'or) (or (inside? s (cadr t)) (inside? s (caddr t))))
					(else (and (<= (low t) (low s)) (or (not (high t)) (and (high s) (<= (high s) (high t))))))))
			(define (include s p t c)
				(cond
					((eq? (car s) 'or) (cases* p (include (cadr s) 'anr t (down c)) (include (caddr s) 'anr t (down c))))
					((eq? (car t) 'or) (if (inside? s (cadr t)) `(orld ,(include s p (cadr t) c)) `(orrd ,(include s p (caddr t) c))))
					((eq? (car t) '=) p)
					((eq? (car s) '=)
						(lets ((n (cadr s)) (up `(mEqTrd (Lsyl Tsuceq ,p) (La1i ,(suc n)))))
							(if (eq? (car t) 'above) `(mpbird (Lsyl ordLtCongR ,p) (La1i ,(lt (cadr t) n)))
								`(iand (mpbird (Lsyl ordLtCongR ,up) (La1i ,(lt (cadr t) (+ n 1)))) (mpbird (Lsyl word_ltCongL ,p) (La1i ,(closed-le n (caddr t))))))))
					((eq? (car t) 'above) (over (cadr t) s p c))
					(else `(iand (sylc (ldLow ,(nat (low t)) ,(nat (low s)) ,(closed-le (low t) (low s))) ,c ,(fst p))
						(sylc (ldHigh ,(nat (high s)) ,(nat (high t)) ,(closed-le (high s) (high t))) ,c ,(snd p))))))

			# -- The state: how many facts there are, the next name, `classes` with (KEY VALUE . PROOF) for KEY = VALUE, `ranges` and
			# `outside` with ((SUBJECT . TREE) . PROOF), the last ones negated, `nots`, `atoms`, `ors` with (FORMULA . PROOF), `used`
			(define (more st key x) (put st key (cons x (get st key '()))))
			(define (deeper st) (put st 'd (+ 1 (get st 'd 0))))
			(define (depth st) (get st 'd 0))
			# the value of V now, and the proof of V = it, #f for the same
			(define (resolve v st)
				(let ((c (and (key? v) (find (λ (c) (equal? (if (the? v) (cadr v) v) (car c))) (get st 'classes '())))))
					(if c
						(lets ((w p (resolve (cadr c) st)) (q (cddr c))) (values w (if p (λ (d) (tr (q d) (p d))) q)))
						(values v #false))))
			(define (key v) (if (the? v) (cadr v) v))
			(define (occurs? x e) (if (pair? e) (any (λ (y) (occurs? x y)) e) (eq? x e)))
			# K of the state with A = B by P, or a proof of anything where they differ. The value of a name is what it is made of
			(define (equate a b p st k)
				(lets ((v pa (resolve a st)) (w pb (resolve b st)) (q (λ (d) (let ((q (if pa (tr2 (pa d) (p d)) (p d)))) (if pb (tr q (pb d)) q)))))
					(cond
						((equal? v w) (k st))
						((and (key? v) (not (and (the? v) (symbol? w) (not (occurs? w (cadr v)))))) (k (more st 'classes (ilist (key v) w q))))
						((key? w) (k (more st 'classes (ilist (key w) v (λ (d) (sym (q d)))))))
						((and (number? v) (number? w)) `(sylc absurd (La1i ,(ne v w)) ,(q (depth st))))
						((number? w) (let ((s (set-of (car v)))) (if s `(sylc absurd (La1i ,(pair-no s w)) ,(q (depth st))) (k st))))
						((number? v) (let ((s (set-of (car w)))) (if s `(sylc absurd (La1i ,(pair-no s v)) ,(sym (q (depth st)))) (k st))))
						(else
							(let ((ss (map set-of (list (car v) (cdr v) (car w) (cdr w)))))
								(if (all (λ (x) x) ss)
									(let ((i (λ (d) `(xInjD ,@ss ,(q d)))))
										(equate (car v) (car w) (fst* i) st (λ (st) (equate (cdr v) (cdr w) (snd* i) st k))))
									(k st)))))))
			# the proof that A = B for normal forms, #f for none
			(define (same a b st)
				(lets ((v pa (resolve a st)) (w pb (resolve b st))
						(m
							(cond
								((equal? v w) (λ (d) refl))
								((and (pair? v) (pair? w) (not (the? v)) (not (the? w)))
									(lets ((x (same (car v) (car w) st)) (y (and x (same (cdr v) (cdr w) st)))) (and y (λ (d) `(sylc xPairEq ,(x d) ,(y d))))))
								((and (the? v) (the? w) (pair? (cadr v)) (pair? (cadr w)) (eq? (car (cadr v)) (car (cadr w))) (assq (car (cadr v)) congruences)) =>
									(λ (c)
										(let ((ps (zip (λ (x y) (same (norm x) (norm y) st)) (cdr (cadr v)) (cdr (cadr w)))))
											(and (all (λ (p) p) ps) (λ (d) (apply (cdr c) (map (λ (p) (p d)) ps)))))))
								(else #false))))
					(and m (if (or pa pb) (λ (d) (let ((q (if pa (tr (pa d) (m d)) (m d)))) (if pb (tr q (sym (pb d))) q))) m))))
			(define (same-class a b st) (if (equal? a b) (λ (d) refl) (same (norm a) (norm b) st)))
			(define (natural s st)
				(let ((a (find (λ (a) (and (eq? (car (car a)) 'pNat) (equal? (cadr (car a)) s))) (get st 'atoms '())))) (and a (cdr a))))
			# a proof of anything from 2 ranges of the same subject by another name, or from a range and the number that the subject is
			(define (ranges-differ st)
				(let loop ((rs (get st 'ranges '())))
					(if (null? rs) #false
						(or
							(lets ((r (car rs)) (s (car (car r))) (n p (resolve (norm s) st)))
								(and (number? n) p (disjoint? (cdr (car r)) (list '= n))
									(let ((d (depth st))) (exclude (cdr (car r)) ((cdr r) d) (list '= n) (p d) ((is-nat s st) d) #false))))
							(let* ((r (car rs)) (s (car (car r))) (c (natural s st))
									(bad (and c
										(find
											(λ (q)
												(and (disjoint? (cdr (car r)) (cdr (car q))) (not (equal? s (car (car q)))) (same-class s (car (car q)) st)))
											(get st 'ranges '())))))
								(and bad
									(let ((d (depth st)))
										(exclude (cdr (car r)) ((cdr r) d) (cdr (car bad)) ((cdr bad) d) (c d) (sym ((same-class s (car (car bad)) st) d))))))
							(loop (cdr rs))))))
			# F from the facts, #f if this does not find it
			(define (derive f st)
				(let* ((t (and (not (eq? (car f) 'wceq)) (tree f))) (c (and t (natural (car t) st))))
					(if c
						(let ((r (find (λ (r) (and (equal? (car (car r)) (car t)) (inside? (cdr (car r)) (cdr t)))) (get st 'ranges '()))))
							(and r (λ (d) (include (cdr (car r)) ((cdr r) d) (cdr t) (c d)))))
						(derive-other f st))))
			# ~ A = B from ~ C = D, where A is C and B is D
			(define (differ g st)
				(let loop ((ns (get st 'nots '())))
					(if (null? ns) #false
						(lets ((n (car (car ns))) (a (and (eq? (car n) 'wceq) (same-class (cadr g) (cadr n) st)))
								(b (and a (same-class (caddr g) (caddr n) st))))
							(if b (λ (d) `(mpbird (noteqd (bitrd (Lsyl Teqeq1 ,(a d)) (Lsyl Teqeq2 ,(b d)))) ,((cdr (car ns)) d))) (loop (cdr ns)))))))
			(define (binders f)
				(cond
					((not (pair? f)) '())
					((memq (car f) '(wal wex)) (cons (cadr f) (binders (caddr f))))
					(else (foldr append '() (map binders (cdr f))))))
			# F from the fact A by the same definition
			(define (moved f a st)
				(if (equal? (car a) f) (cdr a)
					(let ((c (assq (car f) relations)) (ps (zip (λ (x y) (same-class x y st)) (cdr (car a)) (cdr f))))
						(and c (all (λ (p) p) ps) (λ (d) `(mpbid ,(apply (cdr c) (map (λ (p) (p d)) ps)) ,((cdr a) d)))))))
			# ~ G from the same of other names
			(define (differ-other g st)
				(let ((c (assq (car g) relations)))
					(and c
						(fold
							(λ (p n)
								(or p
									(and (eq? (car (car n)) (car g))
										(let ((ps (zip (λ (x y) (same-class x y st)) (cdr g) (cdr (car n)))))
											(and (all (λ (p) p) ps) (λ (d) `(mpbird (noteqd ,(apply (cdr c) (map (λ (p) (p d)) ps))) ,((cdr n) d))))))))
							#false (get st 'nots '())))))
			# F as an application of the definition NAME, #f if it is none
			(define (folded name f)
				(let ((d (env-term env name)) (xs (binders f)))
					(and d (eq? (decl-kind d) 'def) (list-ref d 5) (= (length (list-ref d 4)) (length xs))
						(lets ((vars (map binder-name (term-args d)))
								(sub (match (subst (list-ref d 5) (zip cons (map car (list-ref d 4)) xs)) f vars '())))
							(and sub (all (λ (x) (assq x sub)) vars) (cons name (map (λ (x) (cdr (assq x sub))) vars)))))))
			(define (derive-other f st)
				(case (car f)
					((wa) (lets ((a (derive (cadr f) st)) (b (and a (derive (caddr f) st)))) (and b (λ (d) `(iand ,(a d) ,(b d))))))
					((or)
						(let ((a (derive (cadr f) st)))
							(if a (λ (d) `(! orld _ _ ,(caddr f) ,(a d)))
								(let ((b (derive (caddr f) st))) (and b (λ (d) `(! orrd _ ,(cadr f) _ ,(b d))))))))
					((wex) (witness (cadr f) (caddr f) st))
					# only as what a definition among the facts says
					((wal)
						(let ((p (fold (λ (p a) (or p (let ((g (folded (car (car a)) f))) (and g (moved g a st))))) #false (get st 'atoms '()))))
							(and p (λ (d) `(Lsyl (! Lid ,f) ,(p d))))))
					((wceq) (same-class (cadr f) (caddr f) st))
					((welc) (let ((p (derive (list 'wcel (list 'cv (cadr f)) (caddr f)) st))) (and p (λ (d) `(Lsyl sx_elAt ,(p d))))))
					((wn)
						(let ((g (cadr f)))
							(case (car g)
								((welc) (let ((p (derive (list 'wn (list 'wcel (list 'cv (cadr g)) (caddr g))) st))) (and p (λ (d) `(mtd ,(p d) (La1i sx_elOf))))))
								((or) (let ((p (derive (list 'wa (list 'wn (cadr g)) (list 'wn (caddr g))) st))) (and p (λ (d) `(Lsyl (bi2i notor) ,(p d))))))
								(else
									(let ((a (find (λ (n) (equal? (car n) g)) (get st 'nots '()))))
										(cond (a (cdr a)) ((eq? (car g) 'wceq) (differ g st)) (else (differ-other g st))))))))
					((pNat) (is-nat (cadr f) st))
					((xSet)
						(let ((s (set-of (norm (cadr f)))) (a (find (λ (a) (equal? (car a) f)) (get st 'atoms '()))))
							(cond (s (λ (d) `(La1i ,s))) (a (cdr a)) (else (derive-back f st)))))
					(else
						(let ((a (find (λ (a) (and (eq? (car (car a)) (car f)) (all (λ (x) x) (zip (λ (x y) (same-class x y st)) (cdr (car a)) (cdr f))))) (get st 'atoms '()))))
							(cond
								((not a) (or (derive-back f st) (and (not (memq (car f) '(wcel welc wel sx_ind pNat paLT))) (let ((u (unfold-goal f st))) (and u (derive u st))))))
								((equal? (car a) f) (cdr a))
								((assq (car f) relations) =>
									(λ (c)
										(let ((ps (zip (λ (x y) (same-class x y st)) (cdr (car a)) (cdr f))))
											(λ (d) `(mpbid ,(apply (cdr c) (map (λ (p) (p d)) ps)) ,((cdr a) d))))))
								(else #false))))))
			# that the class E is a natural
			(define (is-nat e st)
				(lets ((v (norm e)) (w p (resolve v st)) (by (λ (eq q) (λ (d) `(mpbird (Lsyl lgNatC ,(eq d)) ,(q d)))))
						(a (find (λ (a) (and (eq? (car (car a)) 'pNat) (same-class (cadr (car a)) e st))) (get st 'atoms '()))))
					(cond
						((number? v) (by (λ (d) (literal e)) (λ (d) `(La1i ,(nat v)))))
						((number? w) (by p (λ (d) `(La1i ,(nat w)))))
						(a (by (same-class e (cadr (car a)) st) (cdr a)))
						((and (the? w) (pair? (cadr w)) (memq (car (cadr w)) '(pAdd pMul)))
							(lets ((e (cadr w)) (a (is-nat (cadr e) st)) (b (and a (is-nat (caddr e) st)))
									(q (λ (d) `(sylc ,(if (eq? (car e) 'pAdd) 'pAddNat 'pMulNat) ,(a d) ,(b d)))))
								(and b (if p (by p q) q))))
						(else #false))))
			# E. x F, with a name that an equation of F gives for x, or that x has in a fact by the same definition
			(define (witness x f st)
				(define (search e v0 ok?)
					(lets ((v p (resolve v0 st)))
						(cond
							((equal? e x) (let ((v (if (symbol? v0) v0 v))) (and (ok? v) v)))
							((and (the? e) (the? v) (pair? (cadr e)) (pair? (cadr v)) (eq? (car (cadr e)) (car (cadr v))))
								(fold (λ (r p) (or r (search (norm (car p)) (norm (cdr p)) ok?))) #false (zip cons (cdr (cadr e)) (cdr (cadr v)))))
							((and (pair? e) (not (the? e)) (pair? v) (not (the? v))) (or (search (car e) (car v) ok?) (search (cdr e) (cdr v) ok?)))
							(else #false))))
				# that 2 tuples have a number where the other one has something else
				(define (clash? a0 b0)
					(lets ((a p (resolve a0 st)) (b q (resolve b0 st)) (tuple? (λ (t) (and (pair? t) (not (the? t))))))
						(cond
							((and (number? a) (number? b)) (not (= a b)))
							((and (tuple? a) (tuple? b)) (or (clash? (car a) (car b)) (clash? (cdr a) (cdr b))))
							(else (or (and (number? a) (tuple? b)) (and (tuple? a) (number? b)))))))
				(define (given ok?)
					(let loop ((f f))
						(case (car f)
							((wceq)
								(let ((a (norm (cadr f))) (b (norm (caddr f))))
									(if (clash? a b) '() (filter (λ (v) v) (list (search b a ok?) (search a b ok?))))))
							((wa or) (append (loop (cadr f)) (loop (caddr f))))
							((wex) (loop (caddr f)))
							(else '()))))
				# what x is in the facts by a relation of F
				(define (related f)
					(case (car f)
						((wa or) (append (related (cadr f)) (related (caddr f))))
						((wex) (related (caddr f)))
						((wceq wn wal wi) '())
						(else
							(foldr
								(λ (a l)
									(let ((v (and (eq? (car (car a)) (car f))
											(fold (λ (r p) (or r (search (norm (car p)) (norm (cdr p)) (λ (v) v)))) #false (zip cons (cdr f) (cdr (car a)))))))
										(if v (cons v l) l)))
								'() (get st 'atoms '())))))
				(define (with v)
					(define (for v st) (derive (subst f (list (cons x v))) st))
					(cond
						((or (eq? v x) (memq v (get st 'bound '()))) (let ((p (for v st))) (and p (λ (d) `(Lsyl (!! iex ,v) ,(p d))))))
						((set-of v) =>
							# a name for it, that of the goal if it is free, in 1 fact more
							(λ (set)
								(lets ((old (depth st)) (new (+ old 1)) (n (get st 'n 1)) (z (if (memq x (get st 'bound '())) (string->symbol (str "o" n)) x))
										(p (for z (more (more (put (deeper st) 'n (+ n 1)) 'bound z) 'classes (ilist z v (λ (d) (at d new)))))))
									(and p (λ (d) (downs (- d old) `(Lmpd (La1i ,set) (!! eximd ,z (exp ,(p new))))))))))
						(else #false)))
				(let loop ((vs (foldr append '()
							(list (given symbol?) (if (any (λ (n) (memq x (cdr n))) (get st 'names '())) (list x) '()) (given pair?) (given number?) (related f))))
						(tried '()))
					(cond ((null? vs) #false) ((member? (car vs) tried) (loop (cdr vs) tried)) (else (or (with (car vs)) (loop (cdr vs) (cons (car vs) tried)))))))

			# -- Facts
			(define (exists? f) (case (car f) ((wex) #true) ((wa or) (or (exists? (cadr f)) (exists? (caddr f)))) (else #false)))
			# F -> G -> Q, where K proves G -> Q with the facts of F in G. A quantifier never gets into G, as its name is opened there
			(define (take f st k)
				(define (keep f body) (let* ((st (deeper st)) (d (depth st))) (add f (λ (e) (at e d)) st body)))
				(define (then f) (λ (st) (list 'Lcom12 (take f st k))))
				(cond
					((not (exists? f)) (leaf (keep f k)))
					((eq? (car f) 'wex) (el-ex (list (cadr f)) (take (caddr f) (more st 'bound (cadr f)) k)))
					((eq? (car f) 'or) (list 'eori (take (cadr f) st k) (take (caddr f) st k)))
					((not (exists? (cadr f))) (list 'ldLeft (keep (cadr f) (then (caddr f)))))
					((not (exists? (caddr f))) (list 'ldRight (keep (caddr f) (then (cadr f)))))
					(else (list 'ldBoth (take (cadr f) st (then (caddr f)))))))
			(define (add f p st k)
				(define (range t)
					(let* ((s (car t)) (c (natural s st)) (d (depth st)) (at? (λ (r) (equal? (car (car r)) s))))
						(let ((bad (and c (find (λ (r) (and (at? r) (disjoint? (cdr t) (cdr (car r))))) (get st 'ranges '())))))
							(if bad (exclude (cdr t) (p d) (cdr (car bad)) ((cdr bad) d) (c d) #false)
								(let ((out (and c (find (λ (r) (and (at? r) (inside? (cdr t) (cdr (car r))))) (get st 'outside '())))))
									(if out `(sylc absurd ,((cdr out) d) ,(include (cdr t) (p d) (cdr (car out)) (c d)))
										(let ((st (more st 'ranges (cons t p))))
											(if (eq? (car f) 'wceq) (equation st) (k st)))))))))
				(define (equation st)
					(let ((lit (λ (d) `(mEqTrd (opsSym ,(literal (cadr f))) (mEqTrd ,(p d) ,(literal (caddr f)))))))
						(equate (norm (cadr f)) (norm (caddr f)) (if (or (pair? (cadr f)) (pair? (caddr f))) lit p) st k)))
				(let ((t (tree f)))
					(cond
						(t (range t))
						((exists? f) (el (p (depth st)) (take f st k)))
						(else
							(case (car f)
								((wa) (add (cadr f) (fst* p) st (λ (st) (add (caddr f) (snd* p) st k))))
								((or) (k (put st 'ors (append (get st 'ors '()) (list (cons f p))))))
								((wceq) (equation st))
								((wn) (deny (cadr f) p st k))
								((welc) (add (list 'wcel (list 'cv (cadr f)) (caddr f)) (λ (d) `(Lsyl sx_elOf ,(p d))) st k))
								((wel) (add (list 'wcel (list 'cv (cadr f)) (list 'cv (caddr f))) (λ (d) `(Lsyl sx_elOf (Lsyl (bi2i mMember) ,(p d)))) st k))
								((wcel) (member f p st k))
								((wal) (k (more st 'alls (cons f p))))
								(else
									(if (or (memq (car f) '(sx_ind pNat paLT)) (memq (car f) heads)) (k (more st 'atoms (cons f p)))
										(or (unfold-new f st (λ (u st) (add u (λ (d) `(Lsyl (! Lid ,u) ,(p d))) st k))) (k (more st 'atoms (cons f p)))))))))))
			(define (deny f p st k)
				(let ((t (tree f)))
					(cond
						((and t (not (eq? (car f) 'wceq)))
							(lets ((c (natural (car t) st)) (d (depth st))
									(in (and c (find (λ (r) (and (equal? (car (car r)) (car t)) (inside? (cdr (car r)) (cdr t)))) (get st 'ranges '())))))
								(if in `(sylc absurd ,(p d) ,(include (cdr (car in)) ((cdr in) d) (cdr t) (c d))) (k (more st 'outside (cons t p))))))
						((eq? (car f) 'or)
							(let ((p (λ (d) `(Lsyl (bi1i notor) ,(p d))))) (deny (cadr f) (fst* p) st (λ (st) (deny (caddr f) (snd* p) st k)))))
						# a definition of E. x stays, so that it can be proved with any name for x
						((or (memq (car f) '(wceq wex wa wcel wn wal)) (memq (car f) heads) (let ((u (unfold f))) (and u (eq? (car u) 'wex)))) (k (more st 'nots (cons f p))))
						((eq? (car f) 'welc) (deny (list 'wcel (list 'cv (cadr f)) (caddr f)) (λ (d) `(mtd ,(p d) (La1i sx_elAt))) st k))
						(else (or (unfold-new f st (λ (u st) (deny u (λ (d) `(Lsyl (! Lid ,(list 'wn u)) ,(p d))) st k))) (k (more st 'nots (cons f p))))))))
			# T e. P: by `A. z (z es. i -> z ec. Q)` also T e. Q for the set i, and `sx_ind R T` for `sxuOf R`
			(define (member f p st k)
				(lets ((t (cadr f)) (s (caddr f)) (st (more st 'atoms (cons f p)))
						(a (and (pair? s) (eq? (car s) 'cv) (find (λ (a) (eq? (caddr (cadr (caddr (car a)))) (cadr s))) (get st 'alls '())))))
					(cond
						(a (let ((q (caddr (caddr (caddr (car a)))))) (member (list 'wcel t q) (λ (d) `(sylc (!! sxuSub ,(cadr (car a))) ,((cdr a) d) ,(p d))) st k)))
						((and (pair? s) (eq? (car s) 'sxuOf)) (k (more st 'atoms (cons (list 'sx_ind (cadr s) t) (λ (d) `(Lsyl sxuOfAt ,(p d)))))))
						(else (k st)))))

			# -- Lemmas `(NAME VARIABLES PATTERNS OTHERS CONCLUSION WHOLE)` for a conjunction of PATTERNS, atoms, and of others
			(define (conjuncts f) (if (eq? (car f) 'wa) (append (conjuncts (cadr f)) (conjuncts (caddr f))) (list f)))
			(define (lemma name)
				(lets ((t (env-thm env name)) (s (list-ref t 4)) (all (if (eq? (car s) 'wi) (conjuncts (cadr s)) '()))
						(pattern? (λ (x) (not (memq (car x) '(wceq wn wex pNat xSet or))))))
					(list name (map binder-name (term-args t)) (filter pattern? all) (remove pattern? all) (if (eq? (car s) 'wi) (caddr s) s) (and (pair? all) (cadr s)))))
			(define known (map lemma (append (remove (λ (name) (or (pair? name) (env-term env name))) lemmas) (under 'through))))
			(define backward (map lemma (under 'back)))
			(define relations (append (given-same 'wb) relation-congruences))
			# the class of a normal form
			(define (class-of v)
				(cond
					((symbol? v) (list 'cv v))
					((the? v) (cadr v))
					((pair? v) (list 'pr (class-of (car v)) (class-of (cdr v))))
					((= v 0) '(mz))
					(else (list (if (even? v) 'Tb0 'Tb1) (class-of (quotient v 2))))))
			# SUB with what the variables VARS in the normal form W are where it is V, #f if it is not
			(define (fit w v0 vars sub st)
				(lets ((v p (resolve v0 st)) (x (key w)))
					(cond
						((not sub) #false)
						((and (symbol? x) (memq x vars))
							(lets ((b (assq x sub)) (name (if (symbol? v0) v0 (and (symbol? v) v))) (e (if (symbol? w) name (if name (list 'cv name) (class-of v0)))))
								(if b (and (same (if (symbol? w) (cdr b) (norm (cdr b))) v0 st) sub) (and e (cons (cons x e) sub)))))
						((and (the? w) (the? v) (pair? (cadr w)) (pair? (cadr v)) (eq? (car (cadr w)) (car (cadr v))) (assq (car (cadr w)) congruences))
							(fold (λ (sub p) (fit (norm (car p)) (norm (cdr p)) vars sub st)) sub (zip cons (cdr (cadr w)) (cdr (cadr v)))))
						((and (pair? w) (pair? v) (not (the? w)) (not (the? v))) (fit (cdr w) (cdr v) vars (fit (car w) (car v) vars sub st) st))
						(else (and (same w v st) sub)))))
			(define (names-any? t vars) (if (pair? t) (or (names-any? (car t) vars) (names-any? (cdr t) vars)) (memq t vars)))
			(define (fit-all ws vs vars sub st)
				(fold (λ (sub p) (if (and (equal? (car p) (cdr p)) (not (names-any? (car p) vars))) sub (fit (norm (car p)) (norm (cdr p)) vars sub st)))
					sub (zip cons ws vs)))
			# the formulas FS with SUB, and with what an equation X = B among them gives for the names of B, as (FORMULA . PROOF)
			(define (derive-all fs vars sub st k)
				(if (null? fs) (k sub '())
					(lets ((f (car fs)) (sub (if (eq? (car f) 'wceq) (or (fit (norm (caddr f)) (norm (subst (cadr f) sub)) vars sub st) sub) sub))
							(p (derive (subst f sub) st)))
						(and p (derive-all (cdr fs) vars sub st (λ (sub ps) (k sub (cons (cons f p) ps))))))))
			# the use of the lemma L where PS are its premises
			(define (applied l ps)
				(λ (d)
					(list 'Lsyl (car l)
						(let build ((f (list-ref l 5)))
							(if (eq? (car f) 'wa) `(iand ,(build (cadr f)) ,(build (caddr f))) ((cdr (assoc f ps)) d))))))
			# F, by a lemma that concludes it
			(define (derive-back f st)
				(let loop ((ls backward))
					(if (null? ls) #false
						(lets ((l (car ls)) (c (list-ref l 4))
								(sub (and (eq? (car c) (car f)) (fit-all (cdr c) (cdr f) (cadr l) '() st)))
								(p (and sub (if (list-ref l 5) (derive-all (append (cadddr l) (caddr l)) (cadr l) sub st (λ (sub ps) (applied l ps))) (λ (d) (list 'La1i (car l)))))))
							(if p
								(let ((g (subst c sub)))
									(if (equal? g f) p
										(let ((ps (zip (λ (x y) (same-class x y st)) (cdr g) (cdr f))))
											(λ (d) `(mpbid ,(apply (cdr (assq (car f) relations)) (map (λ (p) (p d)) ps)) ,(p d))))))
								(loop (cdr ls)))))))
			(define heads (append (filter (λ (name) (and (symbol? name) (env-term env name))) lemmas) (map car (foldr append '() (map caddr known)))
					(map (λ (l) (car (list-ref l 4))) backward)))
			(define (match pat e vars sub)
				(cond
					((not sub) #false)
					((and (symbol? pat) (memq pat vars)) (let ((v (assq pat sub))) (if v (and (equal? (cdr v) e) sub) (cons (cons pat e) sub))))
					((and (pair? pat) (pair? e) (eq? (car pat) (car e))) (fold (λ (sub pe) (match (car pe) (cdr pe) vars sub)) sub (zip cons (cdr pat) (cdr e))))
					(else (and (equal? pat e) sub))))
			# K of the state with what the lemmas say, once each
			(define (learn st k)
				(define (try l pats sub ps atoms)
					# the first use of L whose conclusion is new, as (KEY CONCLUSION . PROOF)
					(if (null? pats)
						(let ((key (cons (car l) (reverse (map car ps)))))
							(and (not (member? key (get st 'used '())))
								(derive-all (cadddr l) (cadr l) sub st
									(λ (sub others) (ilist key (subst (list-ref l 4) sub) (applied l (append (reverse (map cdr ps)) others)))))))
						(let loop ((as atoms))
							(if (null? as) #false
								(or
									(lets ((sub ((if (memq (car l) (under 'through)) match-in match) (car pats) (car (car as)) (cadr l) sub))
											(p (and sub (moved (subst (car pats) sub) (car as) st))))
									(and p (try l (cdr pats) sub (cons (cons (car (car as)) (cons (car pats) p)) ps) atoms)))
									(loop (cdr as)))))))
				# the atom E as the pattern PAT by what the names in it are
				(define (match-in pat e vars sub)
					(and (eq? (car pat) (car e)) (fit-all (cdr pat) (cdr e) vars sub st)))
				(let loop ((ls known))
					(if (null? ls) (k st)
						(let ((r (try (car ls) (caddr (car ls)) '() '() (get st 'atoms '()))))
							(if r (add (cadr r) (cddr r) (more st 'used (car r)) (λ (st) (learn st k))) (loop (cdr ls)))))))
			(define (member? x l) (any (λ (y) (equal? x y)) l))
			(define (refuted st)
				(let loop ((ns (get st 'nots '())))
					(if (null? ns) #false
						(let ((p (derive (car (car ns)) st))) (if p `(sylc absurd ,((cdr (car ns)) (depth st)) ,(p (depth st))) (loop (cdr ns)))))))
			(define (finish goal st)
				(learn st
					(λ (st)
						(or (refuted st) (ranges-differ st)
							(let ((ors (get st 'ors '())))
								(if (null? ors)
									(let ((p (derive goal st))) (if p (p (depth st)) (stuck goal st)))
									(lets ((f p (values (car (car ors)) (cdr (car ors)))) (d (depth st)) (st (deeper st))
											(half (λ (g)
												(if (and (eq? (car g) 'or) (not (tree g)))
													(finish goal (put st 'ors (cons (cons g (λ (e) (at e (+ d 1)))) (cdr ors))))
													(add g (λ (e) (at e (+ d 1))) (put st 'ors (cdr ors)) (λ (st) (finish goal st)))))))
										(cases* (p d) (half (cadr f)) (half (caddr f))))))))))
			(define (stuck goal st)
				(fail (list 'goal goal 'classes (map (λ (c) (list (car c) (cadr c))) (get st 'classes '()))
					'atoms (map car (get st 'atoms '())) 'nots (map car (get st 'nots '())) 'ranges (map car (get st 'ranges '())) 'outside (map car (get st 'outside '())))))
			(λ (goal) (add (cadr goal) up (list->ff '()) (λ (st) (finish (caddr goal) st)))))
		(tactic F decide
			(λ (goal ctx args cert)
				(lets ((sets (filter (λ (h) (and (pair? (cadr h)) (eq? (car (cadr h)) 'xSet) (symbol? (cadr (cadr h))))) (get ctx 'hyps '())))
						(env (get ctx 'env #false)) (unknown (remove (λ (name) (or (pair? name) (env-thm env name) (env-term env name))) args)))
					(cond
						((not (eq? (car goal) 'wi)) (values #false "not an implication"))
						((pair? unknown) (values #false (str "no such lemma or definition: " unknown)))
						(else
							(let ((r
										(call/cc
											(λ (leave)
												(cons #true
													((decider env (map (λ (h) (cons (cadr (cadr h)) (car h))) sets) args (λ (case) (leave (cons #false case))))
														goal))))))
								(if (car r) (values (cdr r) #false) (values #false (str "no proof in this case: " (cdr r))))))))))

		(theorem F ldDecimal ((C V class)) #"pNat C /\ sxt_digit lr_ten C V -> sxt_decimal C" (proof (by decide)))
		(theorem F ldHex ((C V class)) #"pNat C /\ sxt_digit u10 C V -> sxt_decimal C \/ (sxt_from sxt_a C sxt_f \/ sxt_from sxt_cA C sxt_cF)" (proof (by decide)))
		(theorem F ldDigitFun ((B C D V W class)) #"(pNat C /\ C = D) /\ (sxt_digit B C V /\ sxt_digit B D W) -> V = W"
			`(Lsyl sxuDigitFun (iand (iand (Lsyl ws_natSet ,(fst 'anl)) ,(fst 'anr)) (mpbird (Lsyl sxrDigitC (iand (iand ,refl ,(snd 'anl)) ,refl)) ,(snd 'anr)))))))
