# The machine of machine.mm0 has at most 1 next state in the states of these programs: a theorem per form of state, both ways
(define-library (frontend sx source example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend sx source machine) F) frontend/sx/source/machine:)
		(prefix (only (model linux io-history) F) model/linux/io-history:))
	(export F)
	(begin
		(define F (unit "frontend/sx/source/example"))
		(import-unit F frontend/sx/source/machine:F)
		(import-unit F model/linux/io-history:F)

		# As in model/yair/bottom/example.scm: `(at d i)` proves Pi in A /\ P1 /\ ... /\ Pd, `(up d)` proves A
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (el-and k) (list 'xAnd k))
		(define (el-or ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) (list 'Lcom12 (list 'exp body)))
		(define (uses names p body) (el p (el-ex names (leaf body))))
		(define (split p l r) (list 'Lmpd p (list 'eord (list 'exp l) (list 'exp r))))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (wits xs body) (foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))
		(define (tr2 a b) (list 'sylc 'Teqtr3 a b))
		(define (to a b) (list 'mEqTrd a (list 'opsSym b)))
		(define (eqs p) (list 'Lsyl '(bi2i mSetEq) p))
		(define (put-as d b body) (list '! 'put d b '_ '_ (list 'Lcom12 (list 'exp (list 'Lmpd (eqs 'anr) (list 'exp body))))))
		(define (nat n)
			(if (= n 0) 'pZeroNat (list (if (= (modulo n 2) 0) 'gd0 'gd1) (nat (quotient n 2)))))
		(define (suc n)
			(let ((h (quotient n 2)))
				(cond
					((= n 0) '(Teqcom Tb10))
					((= (modulo n 2) 0) (list 'Tsucb0 (nat h)))
					(else (list 'Teqtr (list 'Tsucb1 (nat h)) (list 'Tb0eq (suc h)))))))
		(define (add a b)
			(lets ((x (quotient a 2)) (y (quotient b 2)) (nx (nat x)) (ny (nat y)) (i (modulo a 2)) (j (modulo b 2)))
				(cond
					((= a 0) (list 'Tadd01 (nat b)))
					((= b 0) (list 'Tadd0 (nat a)))
					((= (+ i j) 0) (list 'Teqtr (list 'Taddb00 nx ny) (list 'Tb0eq (add x y))))
					((= i 0) (list 'Teqtr (list 'Taddb01 nx ny) (list 'Tb1eq (add x y))))
					((= j 0) (list 'Teqtr (list 'Taddb10 nx ny) (list 'Tb1eq (add x y))))
					(else
						(list 'Teqtr (list 'Taddb11 nx ny)
							(list 'Tb0eq (list 'Teqtr (list 'Tsuceq (add x y)) (suc (+ x y)))))))))
		(define (lt a b)
			(let ((d (- (- b a) 1)))
				(list 'gLt (nat d) (list 'Teqtr (list 'Taddeq1 (suc a)) (add (+ a 1) d)))))
		(define (ne a b)
			(if (< a b) (list 'xLtNe (nat a) (lt a b)) (list 'mt 'Teqcom (list 'xLtNe (nat b) (lt b a)))))
		(define (n k) (list 'xSetN (nat k)))
		(define refl '(La1i mEqId))
		# Anything, from X = <I, ..> and X = <J, ..>, or from <I, ..> = <J, ..>
		(define (clash i j e f) (list 'xTag (n i) (n j) (ne i j) e f))
		(define (clash= i j e) (clash i j refl e))

		# A tuple is a pair, its leaves numerals and variables. For a tuple T of classes and the same one of sets: that T is a
		# set, if F proves it of a variable; that both are equal, if F proves it of each; and from that they are, the list of
		# each variable with the proof that its class is its set
		(define (hyp x) (string->symbol (string-append "h" (symbol->string x))))
		(define (tset t f)
			(cond ((number? t) (n t)) ((pair? t) (list 'xSetP (tset (car t) f) (tset (cdr t) f))) (else (f t))))
		(define (var x) 'xSetS)
		(define (tcong t f)
			(cond ((number? t) refl) ((pair? t) (list 'sylc 'xPairEq (tcong (car t) f) (tcong (cdr t) f))) (else (f t))))
		(define (tinj t e)
			(cond
				((number? t) '())
				((pair? t)
					(let ((i (list 'xInjD (tset (car t) hyp) (tset (cdr t) hyp) (tset (car t) var) (tset (cdr t) var) e)))
						(append (tinj (car t) (fst i)) (tinj (cdr t) (snd i)))))
				(else (list (cons t e)))))
		(define (of l) (λ (x) (cdr (assq x l))))

		# The rules of `sxm_evStep` by the expression, and those of `sxm_rtStep` by what waits: bound names and the tuple
		(define evs
			'((var (x) (0 . x)) (let (x a b) (1 x a . b)) (con (x a) (2 x . a)) (call (x a) (3 x . a)) (match (a r b) (4 a r . b))
				(nil () (5 . 0)) (arg (a b) (6 a . b))))
		(define rts
			'((let (x b g) (0 x b . g)) (con (x) (1 . x)) (call (x a b h) (2 . x)) (match (r b g j h a) (3 r b . g)) (arg (b g) (4 b . g))
				(rest (x) (5 . x))))
		(define (tag r) (car (caddr r)))
		(define (state ev? r) (if ev? `(0 ,(caddr r) g . k) `(1 v ,(caddr r) . k)))
		(define (outer ev?) (if ev? '(g k) '(v k)))
		# From S = the tuple of rule R and a step from it, E its rule applied: anything where E is another rule, else REAL of the
		# equations of its variables. The context has the step at 1, the rule at 3; of `var` its state at 3 and the value `a` at 4
		(define (rule ev? r real)
			(define (case e? q)
				(let ((var? (eq? (car q) 'var)))
					(el-ex (cadr q)
						((if var? (λ (p) (el-and (el-ex '(a) (leaf p)))) leaf)
						(let ((e (if var? (tr2 `(mEqTrd ,(fst (at 4 2)) ,(up 4)) (at 4 3))
										(tr2 `(mEqTrd ,(fst (at 3 2)) ,(up 3)) (if (and (not e?) (eq? (car q) 'call)) (fst (fst 'anr)) (fst 'anr))))))
							(cond
								((not (eq? e? ev?)) (clash= (if ev? 0 1) (if e? 0 1) e))
								((eq? (car q) (car r)) (real (tinj (state ev? r) e)))
								(else
									(lets ((c (tset (state ev? r) hyp)) (d (tset (state ev? q) var))
											(i (list 'xInjD (cadr c) (caddr c) (cadr d) (caddr d) e))
											(c2 (caddr c)) (d2 (caddr d))
											(j (list 'xInjD (cadr c2) (caddr c2) (cadr d2) (caddr d2) (snd i))))
										(clash= (tag r) (tag q)
											(if ev? (fst j)
												(let ((c3 (caddr c2)) (d3 (caddr d2)))
													(fst (list 'xInjD (cadr c3) (caddr c3) (cadr d3) (caddr d3) (snd j))))))))))))))
			(el '(Lsyl (!! xRelE p q xSetS xSetS) (Lsyl (bi1i xEdge) anr))
				(el-ex '(p q)
					(el-and
						(el-or
							(list (el-ex '(g k) (el-or (map (λ (q) (case #true q)) evs)))
								(el-ex '(v k) (el-or (map (λ (q) (case #false q)) rts)))))))))
		(define (nth-or i n p)
			(if (= n 1) p (if (= i (- n 1)) (list 'orrd p) (list 'orld (nth-or i (- n 1) p)))))
		(define (index r l i) (if (eq? (car r) (caar l)) i (index r (cdr l) (+ i 1))))
		(define (spot x l i) (if (eq? x (car l)) i (spot x (cdr l) (+ i 1))))
		# The step, from s = S and t = T: BODY proves the rule's conditions from the equations of its variables, all of them sets
		# by their hypotheses. MORE are other variables, each with its hypothesis
		(define (makes ev? r more body)
			(lets ((all (append '(p q) (append (outer ev?) (append (cadr r) (map car more))))) (d (+ 1 (length all)))
					(place (λ (x) (at d (spot x all 2))))
					(ws (map (λ (x) (list x (cond ((memq x '(p q)) 'xSetS) ((assq x more) (cadr (assq x more))) (else (hyp x))))) all)))
				`(Lsyl (bi2i xEdge)
					,(wits ws
						`(Lsyl (!! xRelI p q xSetS xSetS) ,(ex '(p q)
							`(iand (iand ,(place 'p) ,(place 'q))
								,(list (if ev? 'orld 'orrd)
									(ex (outer ev?)
										(nth-or (index r (if ev? evs rts) 0) (length (if ev? evs rts))
											(ex (cadr r)
												(body place d
													(to `(mEqTrd ,(place 'p) ,(up d)) (tcong (state ev? r) place))
													(λ (t) (to `(mEqTrd ,(place 'q) ,(at d 1)) (tcong t place)))))))))))))))
		# A rule without conditions, to the tuple T
		(define (plain ev? r t)
			(let ((r (assq r (if ev? evs rts))))
				`(ibid
					(exp ,(rule ev? r (λ (l) (to `(mEqTrd (opsSym ,(snd (at 3 2))) ,(snd 'anr)) (tcong t (of l))))))
					(exp ,(makes ev? r '() (λ (place d from-s t-is) `(iand ,from-s ,(t-is t))))))))
		(theorem F smCon ((P X A G K class) (s t set) (hx #"xSet X") (ha #"xSet A") (hg #"xSet G") (hk #"xSet K"))
			#"s = sxm_ev (sxm_con X A) G K -> (iterEdge s t (sxm_step P) <-> t = sxm_ev A G (pr (sxm_kCon X) K))"
			(with-dummies (d1 d2) (plain #true 'con '(0 a g (1 . x) . k))))
		(theorem F smCall ((P X A G K class) (s t set) (hx #"xSet X") (ha #"xSet A") (hg #"xSet G") (hk #"xSet K"))
			#"s = sxm_ev (sxm_call X A) G K -> (iterEdge s t (sxm_step P) <-> t = sxm_ev A G (pr (sxm_kCall X) K))"
			(with-dummies (d1 d2) (plain #true 'call '(0 a g (2 . x) . k))))
		(theorem F smMatch ((P A R B G K class) (s t set) (ha #"xSet A") (hr #"xSet R") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = sxm_ev (sxm_match A R B) G K -> (iterEdge s t (sxm_step P) <-> t = sxm_ev A G (pr (sxm_kMatch R B G) K))"
			(with-dummies (d1) (plain #true 'match '(0 a g (3 r b . g) . k))))
		(theorem F smNil ((P G K class) (s t set) (hg #"xSet G") (hk #"xSet K"))
			#"s = sxm_ev sxm_nil G K -> (iterEdge s t (sxm_step P) <-> t = sxm_rt mz K)"
			(with-dummies (d1 d2 d3 d4) (plain #true 'nil '(1 0 . k))))
		(theorem F smArg ((P A B G K class) (s t set) (ha #"xSet A") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = sxm_ev (sxm_arg A B) G K -> (iterEdge s t (sxm_step P) <-> t = sxm_ev A G (pr (sxm_kArg B G) K))"
			(with-dummies (d1 d2) (plain #true 'arg '(0 a g (4 b . g) . k))))
		(theorem F smGiveCon ((P X V K class) (s t set) (hx #"xSet X") (hv #"xSet V") (hk #"xSet K"))
			#"s = sxm_rt V (pr (sxm_kCon X) K) -> (iterEdge s t (sxm_step P) <-> t = sxm_rt (pr X V) K)"
			(with-dummies (d1 d2 d3 d4 d5 d6) (plain #false 'con '(1 (x . v) . k))))
		(theorem F smGiveArg ((P V B G K class) (s t set) (hv #"xSet V") (hb #"xSet B") (hg #"xSet G") (hk #"xSet K"))
			#"s = sxm_rt V (pr (sxm_kArg B G) K) -> (iterEdge s t (sxm_step P) <-> t = sxm_ev B G (pr (sxm_kRest V) K))"
			(with-dummies (d1 d2 d3 d4 d5) (plain #false 'arg '(0 b g (5 . v) . k))))
		(theorem F smGiveRest ((P X V K class) (s t set) (hx #"xSet X") (hv #"xSet V") (hk #"xSet K"))
			#"s = sxm_rt V (pr (sxm_kRest X) K) -> (iterEdge s t (sxm_step P) <-> t = sxm_rt (pr X V) K)"
			(with-dummies (d1 d2 d3 d4 d5 d6) (plain #false 'rest '(1 (x . v) . k))))

		# The rules with conditions, for a tuple whose conditions have 1 solution
		(define (sym p) (list 'opsSym p))
		(define (pair a b) (list 'sylc 'xPairEq a b))
		# PR in G, of the pair X, Y in H, from equations
		(define (moved h-is x-is p) `(sylc xElR ,h-is (sylc xElL ,(pair x-is refl) ,p)))
		(theorem F smElC ((A B C class)) #"A = B -> (C e. A <-> C e. B)"
			'(ibid xElR (Lsyl xElR (opsSym Lid))))
		(theorem F smBindC ((Q R V W G H J K class))
			#"(Q = R /\ V = W) /\ (G = H /\ J = K) -> (sxm_binds Q V G J <-> sxm_binds R W H K)"
			`(Lsyl sx_indCong ,(pair (pair (fst 'anl) (snd 'anl)) (pair (fst 'anr) (snd 'anr)))))
		(theorem F smNthC ((J K B C A D class)) #"(J = K /\ B = C) /\ A = D -> (sxm_nth J B A <-> sxm_nth K C D)"
			`(Lsyl sx_indCong ,(pair (fst 'anl) (pair (snd 'anl) 'anr))))
		(theorem F smFirstC ((R S V W G H class) (j h set)) #"(R = S /\ V = W) /\ G = H -> (sxm_first R V G j h <-> sxm_first S W H j h)"
			(lets ((in '(Lsyl smElC (Lsyl anl anl))) (binds `(Lsyl smBindC (iand (iand ,refl (Lsyl anr anl)) (iand anr ,refl)))))
				`(!! exeqd n @ !! exeqd q @ aneqd ,in @ aneqd ,binds @ !! aleqd m @ !! aleqd p @ !! aleqd k @ imeq2d @
					imeqd ,in (noteqd (!! exeqd i ,binds)))))
		(theorem F smVar ((bound a set) (P X G K W class) (s t set) (hx #"xSet X") (hg #"xSet G") (hk #"xSet K") (ha #"xSet W")
				(e #"pr X a e. G <-> a = W"))
			#"s = sxm_ev (sxm_var X) G K -> (iterEdge s t (sxm_step P) <-> t = sxm_rt W K)"
			(with-dummies (d1 d2) `(ibid
				(exp ,(rule #true (assq 'var evs)
						(λ (l)
							(let ((f (of l)))
									(to `(mEqTrd (opsSym ,(snd (at 4 2))) ,(snd 'anr))
										(tcong '(1 a . k)
											(λ (x) (if (eq? x 'a) (sym `(Lsyl (bi1i e) ,(moved (sym (f 'g)) (sym (f 'x)) (fst 'anr)))) (f x)))))))))
				(exp ,(makes #true (assq 'var evs) '((a ha))
						(λ (place d from-s t-is)
							`(iand ,from-s
								,(ex '(a) `(iand ,(moved (sym (place 'g)) (sym (place 'x)) `(Lsyl (bi2i e) ,(place 'a))) ,(t-is '(1 a . k)))))))))))
		(theorem F smGiveCall ((bound a b h set) (P X V K Q B H class) (s t set) (hx #"xSet X") (hv #"xSet V") (hk #"xSet K")
				(ha #"xSet Q") (hb #"xSet B") (hh #"xSet H") (e #"pr X (pr a b) e. P <-> a = Q /\ b = B") (c #"sxm_binds Q V mz h <-> h = H"))
			#"s = sxm_rt V (pr (sxm_kCall X) K) -> (iterEdge s t (sxm_step P) <-> t = sxm_ev B H K)"
			(with-dummies (d1 d2 d3) `(ibid
				(exp ,(rule #false (assq 'call rts)
						(λ (l)
							(lets ((f (of l)) (fun `(Lsyl (bi1i e) ,(moved refl (sym (f 'x)) (snd (fst 'anr)))))
									(env `(Lsyl (bi1i c) (mpbid (Lsyl smBindC (iand (iand ,(fst fun) ,(sym (f 'v))) (iand ,refl ,refl))) ,(fst (snd 'anr))))))
								(to `(mEqTrd (opsSym ,(snd (at 3 2))) ,(snd (snd 'anr)))
									(tcong '(0 b h . k) (λ (x) (cond ((eq? x 'b) (sym (snd fun))) ((eq? x 'h) (sym env)) (else (f x))))))))))
				(exp ,(makes #false (assq 'call rts) '()
						(λ (place d from-s t-is)
							`(iand (iand ,from-s ,(moved refl (sym (place 'x)) `(Lsyl (bi2i e) (iand ,(place 'a) ,(place 'b)))))
								(iand (mpbird (Lsyl smBindC (iand (iand ,(place 'a) ,(place 'v)) (iand ,refl ,refl))) (Lsyl (bi2i c) ,(place 'h)))
									,(t-is '(0 b h . k))))))))))
		(theorem F smGiveMatch ((bound a j h set) (P R B G V K J H A class) (s t set) (hr #"xSet R") (hb #"xSet B") (hg #"xSet G")
				(hv #"xSet V") (hk #"xSet K") (hj #"xSet J") (hh #"xSet H") (ha #"xSet A") (e #"sxm_first R V G j h <-> j = J /\ h = H")
				(c #"sxm_nth J B a <-> a = A"))
			#"s = sxm_rt V (pr (sxm_kMatch R B G) K) -> (iterEdge s t (sxm_step P) <-> t = sxm_ev A H K)"
			(with-dummies (d1) `(ibid
				(exp ,(rule #false (assq 'match rts)
						(λ (l)
							(lets ((f (of l))
									(row `(Lsyl (bi1i e)
											(mpbird (Lsyl smFirstC (iand (iand ,(f 'r) ,(f 'v)) ,(f 'g))) ,(fst (fst (snd 'anr))))))
									(body `(Lsyl (bi1i c)
											(mpbid (Lsyl smNthC (iand (iand ,(fst row) ,(sym (f 'b))) ,refl)) ,(snd (fst (snd 'anr)))))))
								(to `(mEqTrd (opsSym ,(snd (at 3 2))) ,(snd (snd 'anr)))
									(tcong '(0 a h . k) (λ (x) (cond ((eq? x 'a) (sym body)) ((eq? x 'h) (sym (snd row))) (else (f x))))))))))
				(exp ,(makes #false (assq 'match rts) '()
						(λ (place d from-s t-is)
							`(iand ,from-s
								(iand
									(iand (mpbird (Lsyl smFirstC (iand (iand ,(place 'r) ,(place 'v)) ,(place 'g))) (Lsyl (bi2i e) (iand ,(place 'j) ,(place 'h))))
										(mpbird (Lsyl smNthC (iand (iand ,(place 'j) ,(place 'b)) ,refl)) (Lsyl (bi2i c) ,(place 'a))))
									,(t-is '(0 a h . k))))))))))
		(theorem F smGiveNone ((bound j h set) (P R B G V K class) (s t set) (hr #"xSet R") (hb #"xSet B") (hg #"xSet G")
				(hv #"xSet V") (hk #"xSet K") (e #"~ sxm_first R V G j h"))
			#"s = sxm_rt V (pr (sxm_kMatch R B G) K) -> ~ iterEdge s t (sxm_step P)"
			`(Lsyl inot
				(exp ,(rule #false (assq 'match rts)
						(λ (l)
							(let ((f (of l)))
								`(sylc absurd (La1i e) (mpbird (Lsyl smFirstC (iand (iand ,(f 'r) ,(f 'v)) ,(f 'g))) ,(fst (fst (snd 'anr)))))))))))

		# How a pattern matches: `sxm_bindRule` inverted, and its rules
		(theorem F smRuleAt ((bound q r v w g h k t x set) (i y set))
			#"iterEdge i y sxm_bindRule <-> (E. v E. g (y = sxm_bind sxm_pAny v g g) \/ E. x E. v E. g (y = sxm_bind (sxm_pVar x) v g (yb_set g x v)) \/ E. t E. q E. v E. g E. h (sxm_bind q v g h e. i /\ y = sxm_bind (sxm_pCon t q) (pr t v) g h) \/ E. g (y = sxm_bind sxm_pNil mz g g) \/ E. q E. r E. v E. w E. g E. h E. k ((sxm_bind q v g k e. i /\ sxm_bind r w k h e. i) /\ y = sxm_bind (sxm_pArg q r) (pr v w) g h))"
			(lets ((all (λ (names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))) (y `(Lsyl Teqeq1 ,(eqs 'anr))) (in `(Lsyl smElC ,(eqs 'anl))))
				`(!! relationAt i1 y1 @ exp @
					oreqd (oreqd (oreqd (oreqd ,(all '(v g) y) ,(all '(x v g) y)) ,(all '(t q v g h) `(aneqd ,in ,y))) ,(all '(g) y))
						,(all '(q r v w g h k) `(aneqd (aneqd ,in ,in) ,y)))))
		(define rule-at '(!! smRuleAt q1 r1 v1 w1 g1 h1 k1 t1 x1))
		(theorem F smIn ((i j set) (T class) (bound z set)) #"A. z (z es. i -> z es. j) -> T e. i -> T e. j"
			'(exp @ Lsyl (bi2i (!! df_clel u)) @ Lmpd (Lsyl (bi1i (!! df_clel u)) anr) @ !! eximd u @ exp @ iand (Lsyl anl anr) @
				Lsyl (bi2i mMember) @ sylc inclAt (Lsyl anl anl) (Lsyl (bi1i mMember) (Lsyl anr anr))))
		(theorem F smMono () #"sx_mono sxm_bindRule"
			(lets ((ex2 (λ (names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))) (in '(Lsyl (!! smIn z) anl)))
				`(!! ax_gen i @ !! ax_gen j @ !! iald y @ exp @ Lsyl (bi2i ,rule-at) @ Lmpd (Lsyl (bi1i ,rule-at) anr) @
					orimd (orimd (orimd (La1i Lid) ,(ex2 '(t1 q1 v1 g1 h1) `(anim1d ,in))) (La1i Lid))
						,(ex2 '(q1 r1 v1 w1 g1 h1 k1) `(anim1d (animd ,in ,in))))))
		# T is derived where a set of derived ones has it; T is in I where one that is T is
		(theorem F smAllIn ((bound z set) (R T class) (j set)) #"A. z (z es. j -> sx_ind R z) /\ T e. j -> sx_ind R T"
			(uses '(u) '(Lsyl (bi1i (!! df_clel u)) anr)
				`(mpbid (Lsyl sx_indCong ,(fst 'anr)) (sylc (!! sx_allAt z) (Lsyl anl anl) (Lsyl (bi1i mMember) ,(snd 'anr))))))
		(theorem F smMem ((x i set) (T class)) #"x = T /\ x es. i -> T e. i"
			`(Lsyl (bi2i (!! df_clel u))
				,(put-as 'u 'x `(iand (mEqTrd anr ,(fst (up 2))) (mpbird (Lsyl xClel ,(at 2 1)) (Lsyl (bi2i mMember) ,(snd (up 2))))))))
		(theorem F smSetC ((G H A B V W class)) #"(G = H /\ A = B) /\ V = W -> yb_set G A V = yb_set H B W"
			`(!! mAbsCond p @ !! exeqd a @ !! exeqd v @ aneq2d @
				oreqd (aneqd (Lsyl Teqeq2 (Lsyl anr anl)) (Lsyl Teqeq2 anr)) (aneqd (noteqd (Lsyl Teqeq2 (Lsyl anr anl))) (Lsyl smElC (Lsyl anl anl)))))
		# that `yb_set` of sets is a set, as `abp_setSet` of backend/amd64-bootstrap/proof/bottom.scm
		(theorem F smSetSet ((G A V class) (hg #"xSet G") (hp #"xSet (pr A V)")) #"xSet (yb_set G A V)"
			(let ((tp '(Lsyl (bi1i xOp) (Lsyl anl (Lsyl anr anl)))))
				`(ax_mp tru @ !! opsUse g (La1i hg) @ !! opsUse k (La1i hp) @ !! opsUse q (La1i (!! insertExists q)) @
					Lsyl (!! bsSep s t) @ !! iald t @ exp @ mpbird (Lsyl (! insertAt g k q t) ,(at 4 3)) @
					Lmpd (Lsyl (bi1i (!! relationBit a b)) ,(at 4 4)) @ Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ Lmpd (Lsyl anr anr) @ eord
					(exp @ orrd @ Lsyl (bi1i mSetEq) @ mEqTrd ,tp @ mEqTrd (sylc xPairEq (Lsyl anl anr) (Lsyl anr anr)) (opsSym ,(at 6 2)))
					(exp @ orld @ Lsyl (bi1i mMember) @ Lsyl (!! eex x @ mpbid (Lsyl xClel @ Lsyl (bi1i mSetEq) anl) anr) @
						Lsyl (bi1i (!! df_clel x)) @ sylc xElL (opsSym ,tp) @ sylc xElR (opsSym ,(at 6 1)) (Lsyl anr anr)))))
		(theorem F smInv ((bound y j z set) (X class))
			#"sx_ind sxm_bindRule X -> E. y (y = X /\ E. j (A. z (z es. j -> sx_ind sxm_bindRule z) /\ iterEdge j y sxm_bindRule))"
			'(ax_mp smMono (!! sx_indInv y j z)))
		(define (sets . xs) (let ((r (reverse xs))) (fold (λ (t x) (list 'xSetP x t)) (car r) (cdr r))))
		(define V 'xSetS)
		# the cases of the rule: the pattern's constructor, the bound names, and that pattern, value and new environment are sets
		(define binds
			(list (list 0 '(v1 g1) (sets (n 0) (n 0)) V V) (list 1 '(x1 v1 g1) (sets (n 1) V) V `(smSetSet ,V ,(sets V V)))
				(list 2 '(t1 q1 v1 g1 h1) (sets (n 2) V V) (sets V V) V) (list 3 '(g1) (sets (n 3) (n 0)) (n 0) V)
				(list 4 '(q1 r1 v1 w1 g1 h1 k1) (sets (n 4) V V) (sets V V) V)))
		# from a match with a pattern of constructor TAG, a set by PS, of the value V with G and h: REAL of the equations of the
		# pattern, the value, G and h with those of the case. The context has a match in all of a set at 2 and the case at 4
		(define (inverted tag ps real)
			(el '(!! smInv y j z)
				(el-ex '(y)
					(el-and
						(el-ex '(j)
							(el-and
								(leaf
									(el `(Lsyl (bi1i ,rule-at) anr)
										(el-or
											(map
												(λ (c)
													(lets ((e (tr2 (at 4 1) (if (memv (car c) '(2 4)) (snd 'anr) 'anr))) (p (caddr c)) (v (cadddr c)) (h (list-ref c 4))
															(i (list 'xInjD (list 'xSetP ps 'hv) (list 'xSetP 'hg V) (list 'xSetP p v) (list 'xSetP V h) e))
															(l (list 'xInjD ps 'hv p v (fst i))) (r (list 'xInjD 'hg V V h (snd i))))
														(el-ex (cadr c) (leaf (if (= tag (car c)) (real (fst l) (snd l) (fst r) (snd r)) (clash= tag (car c) (fst l)))))))
												binds))))))))))
		(define (inside p) `(Lsyl (!! smAllIn z) (iand ,(at 4 2) ,p)))
		# the match Y by its rule I, from A = the equations for the names NS of the case, with those the pattern is made of
		(define (ruled i ns body)
			`(!! iald i @ Lsyl (bi2i ,rule-at) ,(nth-or i 5 (ex (map car ns) body))))
		(theorem F smBindVar ((X V G class) (h set) (hx #"xSet X") (hv #"xSet V") (hg #"xSet G"))
			#"sxm_binds (sxm_pVar X) V G h <-> h = yb_set G X V"
			`(ibii
				,(inverted 1 (sets (n 1) 'hx)
						(λ (p v g h) (to h `(Lsyl smSetC (iand (iand ,g ,(snd (list 'xInjD (n 1) 'hx (n 1) V p))) ,v)))))
				(Lmpd (La1i ,(list 'xSetP (list 'xSetP (sets (n 1) 'hx) 'hv) '(xSetP hg xSetS)))
					(!! sx_indI0c y @ exp
						,(wits '((x1 hx) (v1 hv) (g1 hg))
							(ruled 1 '((x1) (v1) (g1))
								(to (at 4 1)
									(pair (pair (pair refl (at 4 2)) (at 4 3))
										(pair (at 4 4) `(mEqTrd (Lsyl smSetC (iand (iand ,(at 4 4) ,(at 4 2)) ,(at 4 3))) (opsSym ,(up 4))))))))))))
		(theorem F smBindNil ((V G class) (h set) (hv #"xSet V") (hg #"xSet G")) #"sxm_binds sxm_pNil V G h <-> V = mz /\ h = G"
			`(ibii
				,(inverted 3 (sets (n 3) (n 0)) (λ (p v g h) `(iand ,v ,(to h g))))
				(Lmpd (La1i ,(list 'xSetP (list 'xSetP (sets (n 3) (n 0)) 'hv) '(xSetP hg xSetS)))
					(!! sx_indI0c y @ exp
						,(wits '((g1 hg))
							(ruled 3 '((g1)) (to (at 2 1) (pair (pair refl (sym (fst (up 2)))) (pair 'anr (to 'anr (snd (up 2))))))))))))
		(define (deep k p) (list 'Lsyl p (up k)))
		(theorem F smBindCon ((bound v set) (T Q V G class) (h set) (ht #"xSet T") (hq #"xSet Q") (hv #"xSet V") (hg #"xSet G"))
			#"sxm_binds (sxm_pCon T Q) V G h <-> E. v (V = pr T v /\ sxm_binds Q v G h)"
			`(ibii
				,(inverted 2 (sets (n 2) 'ht 'hq)
						(λ (p v g h)
							(let ((tq (list 'xInjD 'ht 'hq V V (snd (list 'xInjD (n 2) '(xSetP ht hq) (n 2) (sets V V) p)))))
								(put-as 'v 'v1
									`(iand (mEqTrd ,(deep 2 v) ,(pair (sym (deep 2 (fst tq))) (sym 'anr)))
										(mpbird (Lsyl smBindC (iand (iand ,(deep 2 (snd tq)) anr) (iand ,(deep 2 g) ,(deep 2 h))))
											,(deep 2 (inside (fst 'anr)))))))))
				(!! eex v
					(Lmpd (La1i ,(list 'xSetP (list 'xSetP (sets (n 2) 'ht 'hq) 'hv) '(xSetP hg xSetS))) (Lmpd anr
							(!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp
								,(wits `((t1 ht) (q1 hq) (v1 ,V) (g1 hg) (h1 ,V))
									`(Lsyl (bi2i ,rule-at)
										,(nth-or 2 5
												(ex '(t1 q1 v1 g1 h1)
													`(iand
														(sylc xElL ,(pair (pair (sym (at 8 5)) (sym (at 8 6))) (pair (sym (at 8 7)) (sym (at 8 8))))
															(Lsyl smMem (iand ,(at 8 1) ,(at 8 3))))
														,(to (at 8 2)
															(pair (pair (pair refl (pair (at 8 4) (at 8 5))) (to (pair (at 8 4) (at 8 6)) (fst (up 8))))
																(pair (at 8 7) (at 8 8)))))))))))))))
		(theorem F smBindArg ((bound v w k set) (Q R V G class) (h set) (hq #"xSet Q") (hr #"xSet R") (hv #"xSet V") (hg #"xSet G"))
			#"sxm_binds (sxm_pArg Q R) V G h <-> E. v E. w E. k (V = pr v w /\ (sxm_binds Q v G k /\ sxm_binds R w k h))"
			`(ibii
				,(inverted 4 (sets (n 4) 'hq 'hr)
						(λ (p v g h)
							(let ((qr (list 'xInjD 'hq 'hr V V (snd (list 'xInjD (n 4) '(xSetP hq hr) (n 4) (sets V V) p)))))
								(put-as 'v 'v1 (put-as 'w 'w1 (put-as 'k 'k1
									`(iand (mEqTrd ,(deep 6 v) ,(pair (sym (at 10 6)) (sym (at 10 8))))
										(iand
											(mpbird (Lsyl smBindC (iand (iand ,(deep 6 (fst qr)) ,(at 10 6)) (iand ,(deep 6 g) ,(at 10 10))))
												,(deep 6 (inside (fst (fst 'anr)))))
											(mpbird (Lsyl smBindC (iand (iand ,(deep 6 (snd qr)) ,(at 10 8)) (iand ,(at 10 10) ,(deep 6 h))))
												,(deep 6 (inside (snd (fst 'anr)))))))))))))
				(!! eex v @ !! eex w @ !! eex k
					(Lmpd (La1i ,(list 'xSetP (list 'xSetP (sets (n 4) 'hq 'hr) 'hv) '(xSetP hg xSetS))) (Lmpd (Lsyl anr anr) (Lmpd (Lsyl anl anr)
							(!! sx_indI2c x z y @ exp @ exp @ exp @ !! iald i @ exp @ exp
								,(wits `((q1 hq) (r1 hr) (v1 ,V) (w1 ,V) (g1 hg) (h1 ,V) (k1 ,V))
									`(Lsyl (bi2i ,rule-at)
										,(nth-or 4 5
												(ex '(q1 r1 v1 w1 g1 h1 k1)
													`(iand
														(iand
															(sylc xElL ,(pair (pair (sym (at 12 6)) (sym (at 12 8))) (pair (sym (at 12 10)) (sym (at 12 12))))
																(Lsyl smMem (iand ,(at 12 1) ,(at 12 4))))
															(sylc xElL ,(pair (pair (sym (at 12 7)) (sym (at 12 9))) (pair (sym (at 12 12)) (sym (at 12 11))))
																(Lsyl smMem (iand ,(at 12 2) ,(at 12 5)))))
														,(to (at 12 3)
															(pair (pair (pair refl (pair (at 12 6) (at 12 7))) (to (pair (at 12 8) (at 12 9)) (fst (up 12))))
																(pair (at 12 10) (at 12 11))))))))))))))))

		# Runs: `y` is reached from the state S; a run from S goes on from its next state T; one from S without a step stays there
		(def F local sm_ends ((R S class) (y set) (dummy s set)) wff #"E. s (s = S /\ io_chain s R y)")
		(def F local smH ((s set) (R class) (dummy y t set)) class #"{y | y = s \/ E. t (iterEdge s t R /\ io_chain t R y)}")
		(theorem F smHAt ((s y set) (R class) (bound t set)) #"y ec. smH s R <-> y = s \/ E. t (iterEdge s t R /\ io_chain t R y)"
			'(!! mBeta u @ oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (!! exeqd t @ aneq2d ioRC)))
		(theorem F smHS ((G wff) (s v w set) (R class)) #"(G /\ v ec. smH s R) /\ iterEdge v w R -> w ec. smH s R"
			`(Lsyl (bi2i (!! smHAt t))
				(Lmpd (Lsyl (bi1i (!! smHAt t)) (Lsyl anr anl)) @ eord
					(exp @ orrd
						,(put-as 't 'w
							`(iand (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 4 2))) (mpbird (Lsyl edgeR ,(at 4 3)) ,(at 4 1)))
								(Lsyl ioR0 (opsSym ,(at 4 4))))))
					(exp @ orrd @ Lmpd anr @ Lsyl (!! eximd t @ exp @ iand ,(fst (at 2 2)) (Lsyl ioRS (iand ,(snd (at 2 2)) ,(at 2 1)))) anl))))
		(theorem F smHead ((s y set) (R class) (bound t set)) #"io_chain s R y -> y = s \/ E. t (iterEdge s t R /\ io_chain t R y)"
			'(Lsyl (bi1i (!! smHAt t)) @ Lsyl (!! ioInd v w smHS) @ iand (iand (La1i tru) (Lsyl (bi2i (!! smHAt t)) (La1i (orl mEqId)))) Lid))
		(def F local smC ((s set) (R class) (dummy y set)) class #"{y | io_chain s R y}")
		(theorem F smCAt ((s y set) (R class)) #"y ec. smC s R <-> io_chain s R y"
			'(!! mBeta u ioRC))
		(theorem F smCS ((G wff) (s v w set) (R class)) #"(G /\ v ec. smC s R) /\ iterEdge v w R -> w ec. smC s R"
			'(Lsyl (bi2i smCAt) @ Lsyl ioRS @ iand (Lsyl (bi1i smCAt) (Lsyl anr anl)) anr))
		(theorem F smCons ((s t y set) (R class)) #"iterEdge s t R /\ io_chain t R y -> io_chain s R y"
			'(Lsyl (bi1i smCAt) @ Lsyl (!! ioInd v w smCS) @
				iand (iand (La1i tru) (Lsyl (bi2i smCAt) (Lsyl ioRS (iand (Lsyl ioR0 (La1i mEqId)) anl)))) anr))
		(define (cases-ex names body) (list 'Lcom12 (el-ex names (leaf body))))
		(theorem F smNext ((G wff) (R S T class) (y set) (bound s t set) (hs #"xSet S") (ht #"xSet T") (h #"s = S -> (iterEdge s t R <-> t = T)")
				(e #"G /\ y = S -> sm_ends R T y"))
			#"G -> (sm_ends R S y <-> sm_ends R T y)"
			`(ibid
				(exp
					,(uses '(s) 'anr
						`(Lmpd (Lsyl (!! smHead t) ,(snd 'anr)) @ eord
							(exp @ Lsyl e @ iand ,(up 3) (mEqTrd anr ,(fst (at 3 2))))
							,(cases-ex '(t) `(Lsyl (!! iex t) (iand (mpbid (Lsyl h ,(fst (at 3 2))) ,(fst 'anr)) ,(snd 'anr)))))))
				(exp
					,(uses '(t) 'anr
						(wits '((s hs))
							`(Lsyl (!! iex s) @ iand anr @ Lsyl smCons @ iand (mpbird (Lsyl h anr) ,(fst (at 3 2))) ,(snd (at 3 2))))))))
		(theorem F smStuck ((R S class) (y set) (bound s t set) (hs #"xSet S") (h #"s = S -> ~ iterEdge s t R")) #"sm_ends R S y <-> y = S"
			`(ibii
				(!! eex s @ Lmpd (Lsyl (!! smHead t) anr) @ eord (exp @ mEqTrd anr ,(fst (up 1)))
					,(cases-ex '(t) `(sylc absurd (Lsyl h ,(fst (up 1))) ,(fst 'anr))))
				,(wits '((s hs)) '(Lsyl (!! iex s) @ iand anr (Lsyl ioR0 (mEqTrd anl (opsSym anr)))))))

		# The body 0 of a spine
		(theorem F smBodyAt ((bound j a b c set) (i y set))
			#"iterEdge i y sxm_nthRule <-> (E. a E. b (y = pr mz (pr (sxm_arg a b) a)) \/ E. j E. a E. b E. c (pr j (pr b a) e. i /\ y = pr (ms j) (pr (sxm_arg c b) a)))"
			(let ((y `(Lsyl Teqeq1 ,(eqs 'anr))))
				`(!! relationAt i1 y1 @ exp @ oreqd (!! exeqd a @ !! exeqd b ,y)
					(!! exeqd j @ !! exeqd a @ !! exeqd b @ !! exeqd c @ aneqd (Lsyl smElC ,(eqs 'anl)) ,y))))
		(define body-at '(!! smBodyAt j1 a1 b1 c1))
		(theorem F smBodyMono () #"sx_mono sxm_nthRule"
			`(!! ax_gen i @ !! ax_gen j @ !! iald y @ exp @ Lsyl (bi2i ,body-at) @ Lmpd (Lsyl (bi1i ,body-at) anr) @
				orimd (La1i Lid) (!! eximd j1 @ !! eximd a1 @ !! eximd b1 @ !! eximd c1 @ anim1d (Lsyl (!! smIn z) anl))))
		(theorem F smBodyInv ((bound y j z set) (X class))
			#"sx_ind sxm_nthRule X -> E. y (y = X /\ E. j (A. z (z es. j -> sx_ind sxm_nthRule z) /\ iterEdge j y sxm_nthRule))"
			'(ax_mp smBodyMono (!! sx_indInv y j z)))
		(theorem F smMsNe ((j set)) #"~ mz = ms j"
			'(ax_mp (sylc absurd (La1i mNoBits) (mpbird (Lsyl tagElt Lid) (La1i (ax_mp (orr (a1i eqid tru)) (bi2i mSuccBit))))) inot))
		(theorem F smMsSet ((j set)) #"xSet (ms j)"
			'(ax_mp tru @ !! opsUse b (La1i successorExists) @ Lsyl (!! iex b) (Lsyl mSuccBridge anr)))
		(theorem F smBody0 ((A B class) (a set) (ha #"xSet A") (hb #"xSet B")) #"sxm_nth mz (sxm_arg A B) a <-> a = A"
			`(ibii
					,(el '(!! smBodyInv y j z)
							(el-ex '(y)
								(el-and
									(el-ex '(j)
										(el-and
											(leaf
												(el `(Lsyl (bi1i ,body-at) anr)
													(el-or
														(list
															(el-ex '(a1 b1)
																(leaf
																	(lets ((s (sets (n 6) 'ha 'hb)) (s1 (sets (n 6) V V)) (i (snd (list 'xInjD (n 0) (list 'xSetP s V) (n 0) (list 'xSetP s1 V) (tr2 (at 4 1) 'anr))))
																			(l (list 'xInjD s V s1 V i)))
																		(to (snd l) (fst (list 'xInjD 'ha 'hb V V (snd (list 'xInjD (n 6) '(xSetP ha hb) (n 6) (sets V V) (fst l)))))))))
															(el-ex '(j1 a1 b1 c1)
																(leaf
																	(let ((s (sets (n 6) 'ha 'hb)))
																		`(sylc absurd (La1i smMsNe)
																			,(fst (list 'xInjD (n 0) (list 'xSetP s V) 'smMsSet (sets (sets (n 6) V V) V) (tr2 (at 4 1) (snd 'anr)))))))))))))))))
					(Lmpd (La1i ,(sets (n 0) (sets (n 6) 'ha 'hb) V))
						(!! sx_indI0c y @ exp @ !! iald i
							,(wits '((a1 ha) (b1 hb))
								`(Lsyl (bi2i ,body-at) @ orld ,(ex '(a1 b1) (to (at 3 1) (pair refl (pair (pair refl (pair (at 3 2) (at 3 3))) (to (at 3 2) (up 3))))))))))))

		(def F ex_ok () class #"sxm_con (Tb1 u2) (sxm_arg (sxm_var mz) sxm_nil)")
		(def F ex_main ((A class)) class #"bytes_one (pr (sxm_pArg (sxm_pVar mz) sxm_pNil) A)")
		(def F ex_copy () class #"ex_main ex_ok")
		(def F ex_match ((R B class)) class #"sxm_match (sxm_con u1 sxm_nil) R B")
		(def F ex_row0 () class #"bytes_one (pr (sxm_pCon u2 sxm_pNil) mz)")
		(def F ex_rows () class #"yb_set (bytes_one (pr (sxm_pCon u2 sxm_pNil) u1)) u1 (pr (sxm_pCon u1 sxm_pNil) mz)")
		(def F ex_none () class #"ex_main (ex_match ex_row0 (sxm_arg (sxm_var mz) sxm_nil))")
		(def F ex_second () class #"ex_main (ex_match ex_rows (sxm_arg ex_ok (sxm_arg (sxm_var mz) sxm_nil)))")
		# Function 0 of `ex_main A`, its call with the list of w, and the parameter there
		(theorem F smFun ((A class) (a b set) (ha #"xSet A"))
			#"pr mz (pr a b) e. ex_main A <-> a = sxm_pArg (sxm_pVar mz) sxm_pNil /\ b = A"
			(let ((q (sets (n 4) (sets (n 1) (n 0)) (n 3) (n 0))))
				`(ibii
					(Lsyl (xInjD xSetS xSetS ,q ha Lid) (Lsyl anr (xOneE ,(n 0) (xSetP xSetS xSetS))))
					(Lsyl (xOneI ,(n 0) (xSetP xSetS xSetS)) (iand ,refl (sylc xPairEq anl anr))))))
		(theorem F smEnv ((w a set)) #"pr mz a e. yb_set mz mz w <-> a = w"
			`(ibii
				,(el `(!! xRelE a1 v1 ,(n 0) xSetS)
						(el-ex '(a1 v1)
							(el-and
								(el-or
									(list (leaf `(mEqTrd ,(sym (snd (at 2 1))) ,(snd 'anr))) (leaf `(sylc absurd ,(fst 'anr) ,(fst (at 2 1)))))))))
				,(wits `((a1 ,(n 0)) (v1 xSetS))
						`(Lsyl (!! xRelI a1 v1 ,(n 0) xSetS)
							,(ex '(a1 v1) `(iand (iand ,(at 2 1) anr) (orld (iand ,(at 2 1) (mEqTrd anr ,(up 2))))))))))
		(theorem F smSetAtC ((A B C D V W G class))
			#"C = A /\ D = V -> ((C = B /\ D = W \/ ~ C = B /\ pr C D e. G) <-> (A = B /\ V = W \/ ~ A = B /\ pr A V e. G))"
			`(oreqd (aneqd (Lsyl Teqeq1 anl) (Lsyl Teqeq1 anr))
				(aneqd (noteqd (Lsyl Teqeq1 anl))
					(ibid (exp (sylc xElL ,(pair (fst 'anl) (snd 'anl)) anr)) (exp (sylc xElL ,(pair (sym (fst 'anl)) (sym (snd 'anl))) anr))))))
		(theorem F smSetAt ((A B V W G class) (ha #"xSet A") (hv #"xSet V"))
			#"pr A V e. yb_set G B W <-> (A = B /\ V = W \/ ~ A = B /\ pr A V e. G)"
			`(ibii
				(Lsyl (!! eex a @ !! eex v @ mpbid (Lsyl smSetAtC anl) anr) (!! xRelE a v ha hv))
				,(wits '((a ha) (v hv))
					`(Lsyl (!! xRelI a v ha hv)
						,(ex '(a v) `(iand (iand ,(at 2 1) anr) (mpbird (Lsyl smSetAtC (iand ,(at 2 1) anr)) ,(up 2))))))))
		(theorem F smParams ((w h set)) #"sxm_binds (sxm_pArg (sxm_pVar mz) sxm_pNil) (pr w mz) mz h <-> h = yb_set mz mz w"
			(let ((arg (list '!! 'smBindArg 'v 'w1 'k (sets (n 1) (n 0)) (sets (n 3) (n 0)) (sets V (n 0)) (n 0))) (var (list 'smBindVar (n 0) V (n 0))) (nil (list 'smBindNil V V)))
				`(ibii
					(Lsyl
						(!! eex v @ !! eex w1 @ !! eex k
							,(let ((i (list 'xInjD V (n 0) V V 'anl)))
								`(mEqTrd (Lsyl anr (Lsyl (bi1i ,nil) (Lsyl anr anr)))
									(mEqTrd (Lsyl (bi1i ,var) (Lsyl anl anr)) (Lsyl smSetC (iand (iand ,refl ,refl) ,(sym (fst i))))))))
						(bi1i ,arg))
					,(wits `((v ,V) (w1 ,(n 0)) (k ,V))
						`(Lsyl (bi2i ,arg)
							,(ex '(v w1 k)
								`(iand ,(pair (sym (at 3 1)) (sym (at 3 2)))
									(iand (Lsyl (bi2i ,var) (mEqTrd ,(at 3 3) (mEqTrd ,(up 3) (Lsyl smSetC (iand (iand ,refl ,refl) ,(sym (at 3 1)))))))
										(Lsyl (bi2i ,nil) (iand ,(at 3 2) ,(sym (at 3 3))))))))))))

		# The pattern of constructor 2 has no match with that of constructor 1, the one of 1 has 1
		(define (no-fields k) (sets (n k) (n 0)))
		(define (pattern k) (sets (n 2) (n k) (n 3) (n 0)))
		(define (con-at k) (list '!! 'smBindCon 'v (n k) (no-fields 3) (no-fields 1) 'hg))
		(theorem F smOther ((G class) (h set) (Q wff) (hg #"xSet G")) #"sxm_binds (sxm_pCon u2 sxm_pNil) (pr u1 mz) G h -> Q"
			`(Lsyl (!! eex v ,(clash= 1 2 'anl)) (bi1i ,(con-at 2))))
		(theorem F smNoOther ((p set) (G class) (bound h set) (hg #"xSet G")) #"p = sxm_pCon u2 sxm_pNil -> ~ E. h sxm_binds p (pr u1 mz) G h"
			`(mpbird (noteqd (!! exeqd h (Lsyl smBindC (iand (iand Lid ,refl) (iand ,refl ,refl))))) (La1i (mt (!! eex h (smOther hg)) ,(ne 0 1)))))
		(theorem F smSame ((G class) (h set) (hg #"xSet G")) #"sxm_binds (sxm_pCon u1 sxm_pNil) (pr u1 mz) G h <-> h = G"
			`(ibii
				(Lsyl (!! eex v ,(list 'Lsyl 'anr (list 'Lsyl (list 'bi1i '(smBindNil xSetS hg)) 'anr))) (bi1i ,(con-at 1)))
				,(wits `((v ,(n 0)))
					`(Lsyl (bi2i ,(con-at 1))
						,(ex '(v) `(iand ,(pair refl (sym 'anr)) (Lsyl (bi2i (smBindNil xSetS hg)) (iand anr anl))))))))
		# the 2 rows: from the numbers m and p, k of one, its pattern and body
		(define (row k j) (list 'xSetP (pattern k) (n j)))
		(theorem F smRow0 ((m p k set) (J class) (hj #"xSet J")) #"pr m (pr p k) e. bytes_one (pr (sxm_pCon u2 sxm_pNil) J) -> m = mz /\ (p = sxm_pCon u2 sxm_pNil /\ k = J)"
			`(iand (Lsyl anl (xOneE xSetS (xSetP xSetS xSetS)))
				(xInjD xSetS xSetS ,(pattern 2) hj (Lsyl anr (xOneE xSetS (xSetP xSetS xSetS))))))
		(theorem F smNoRow ((G class) (j h set) (hg #"xSet G")) #"~ sxm_first ex_row0 (pr u1 mz) G j h"
			(with-dummies (d1 d2 d3 d4)
				`(mt
					(!! eex n @ !! eex q
						(Lsyl (smOther hg) (mpbid (Lsyl smBindC (iand (iand ,(fst (snd `(Lsyl (smRow0 ,(n 0)) anl))) ,refl) (iand ,refl ,refl))) (Lsyl anl anr))))
					,(ne 0 1))))
		(define rows-at `(smSetAt xSetS (xSetP xSetS xSetS)))
		(theorem F smRow ((G class) (j h set) (hg #"xSet G")) #"sxm_first ex_rows (pr u1 mz) G j h <-> j = mz /\ h = G"
			(with-dummies (d1 d2 d3 d4) `(ibii
				(!! eex n @ !! eex q
					,(split `(Lsyl (bi1i ,rows-at) anl)
						(let ((i (list 'xInjD V V (pattern 1) (n 0) (snd 'anr))))
							`(iand ,(snd i) (Lsyl (bi1i (smSame hg)) (mpbid (Lsyl smBindC (iand (iand ,(fst i) ,refl) (iand ,refl ,refl))) ,(fst (snd (up 1)))))))
						`(Lsyl (smOther hg)
							(mpbid (Lsyl smBindC (iand (iand ,(fst (snd `(Lsyl (smRow0 ,(n 1)) ,(snd 'anr)))) ,refl) (iand ,refl ,refl))) ,(fst (snd (up 1)))))))
				,(wits `((n ,(n 1)) (q ,(pattern 1)))
					(ex '(n q)
						`(iand (Lsyl (bi2i ,rows-at) (orld (iand ,(at 2 1) ,(pair 'anr (fst (up 2))))))
							(iand (mpbird (Lsyl smBindC (iand (iand anr ,refl) (iand ,refl ,refl))) (Lsyl (bi2i (smSame hg)) ,(snd (up 2))))
								(!! iald m @ !! iald p @ !! iald k @ exp @ exp
									,(split `(Lsyl (bi1i ,rows-at) anr)
										`(sylc absurd (La1i (ordIrrefl ,(nat 1)))
											(mpbid (Lsyl ordLtCongR ,(at 5 1)) (mpbid (Lsyl word_ltCongL ,(fst 'anr)) ,(at 5 3))))
										`(Lsyl (!! smNoOther h1 hg) ,(fst (snd `(Lsyl (smRow0 ,(n 1)) ,(snd 'anr))))))))))))))

		# A value with nothing that waits is the end
		(theorem F smEnd ((P V class) (s t set) (hv #"xSet V")) #"s = sxm_rt V mz -> ~ iterEdge s t (sxm_step P)"
				`(Lsyl inot (exp
						,(el '(Lsyl (!! xRelE p q xSetS xSetS) (Lsyl (bi1i xEdge) anr))
								(el-ex '(p q)
									(el-and
										(el-or
											(list
												(el-ex '(g k)
													(el-or
														(map
															(λ (r)
																(el-ex (cadr r)
																	(if (eq? (car r) 'var)
																		(el-and (el-ex '(a) (leaf (clash= 1 0 (tr2 `(mEqTrd ,(fst (at 4 2)) ,(up 4)) (at 4 3))))))
																		(leaf (clash= 1 0 (tr2 `(mEqTrd ,(fst (at 3 2)) ,(up 3)) (fst 'anr)))))))
															evs)))
												(el-ex '(v k)
													(el-or
														(map
															(λ (r)
																(el-ex (cadr r)
																	(leaf
																		(lets ((e (tr2 `(mEqTrd ,(fst (at 3 2)) ,(up 3)) (if (eq? (car r) 'call) (fst (fst 'anr)) (fst 'anr)))) (c (tset (caddr r) var))
																				(i (snd (list 'xInjD (n 1) (sets 'hv (n 0)) (n 1) (sets V (list 'xSetP c V)) e))))
																			`(sylc absurd (La1i (xPairNe ,c))
																				(opsSym ,(snd (list 'xInjD 'hv (n 0) V (list 'xSetP c V) i))))))))
															rts)))))))))))
		# In a state, a tuple, w is the input, E the environment of the parameter, and R1 and R2 are the rows of the 2 programs
		(define env (list 'smSetSet (n 0) (sets (n 0) V)))
		(define (st t)
			(tset t
				(λ (x)
					(cdr
						(assq x
							(list (cons 'w V) (cons 'E env) (cons 'R1 (list 'xOneSet (row 2 0)))
								(cons 'R2 (list 'smSetSet (list 'xOneSet (row 2 1)) (list 'xSetP (n 1) (row 1 0))))))))))
		# the step from S in the program of the body MAIN: its theorem and the next state
		(define (next s main)
			(let ((a (cadr s)) (k (cddr s)) (by (λ (name . ts) (cons name (map st ts)))))
				(if (= (car s) 0)
					(lets ((g (car k)) (k (cdr k)) (x (if (pair? (cdr a)) (cadr a) 0)) (y (if (pair? (cdr a)) (cddr a) 0)))
						(case (car a)
							((0) (list (append '(!! smVar a1) (map st (list 0 g k 'w)) '(smEnv)) `(1 w . ,k)))
							((2) (list (by 'smCon x y g k) `(0 ,y ,g (1 . ,x) . ,k)))
							((3) (list (by 'smCall x y g k) `(0 ,y ,g (2 . ,x) . ,k)))
							((4) (list (by 'smMatch x (car y) (cdr y) g k) `(0 ,x ,g (3 ,(car y) ,(cdr y) . ,g) . ,k)))
							((5) (list (by 'smNil g k) `(1 0 . ,k)))
							(else (list (by 'smArg x y g k) `(0 ,x ,g (4 ,y . ,g) . ,k)))))
					(lets ((c (car k)) (k (cdr k)) (x (cdr c)))
						(case (car c)
							((1) (list (by 'smGiveCon x a k) `(1 (,x . ,a) . ,k)))
							((2) (list (append '(!! smGiveCall a1 b1 h1) (map st (list x a k '(4 (1 . 0) 3 . 0) main 'E)) (list (list 'smFun (st main)) 'smParams)) `(0 ,main E . ,k)))
							((3)
								(let ((b (cadr x)) (g (cddr x)))
									(list (append '(!! smGiveMatch a1 j1 h1) (map st (list (car x) b g a k 0 g (cadr b))) (list (list 'smRow (st g)) (by 'smBody0 (cadr b) (cddr b))))
										`(0 ,(cadr b) ,g . ,k))))
							((4) (list (by 'smGiveArg a (car x) (cdr x) k) `(0 ,(car x) ,(cdr x) (5 . ,a) . ,k)))
							(else (list (by 'smGiveRest x a k) `(1 (,x . ,a) . ,k))))))))
		# anything, from y = <1, v, 0> and y = S, S a state that has a step
		(define (not-end s)
			(if (= (car s) 0) (clash 1 0 'anl 'anr)
				(let ((i (snd (list 'xInjD (n 1) (sets V (n 0)) (n 1) (st (cdr s)) (tr2 'anl 'anr)))))
					`(sylc absurd (La1i (xPairNe ,(st (caddr s)))) (opsSym ,(snd (list 'xInjD V (n 0) (st (cadr s)) (st (cddr s)) i)))))))
		(define start '(0 (3 0 6 (0 . 0) 5 . 0) E . 0))
		# the end of the run from S, where nothing waits or the only row of R1 fails
		(define (run s main done)
			(cond
				((and (= (car s) 1) (equal? (cddr s) 0)) (done s (list 'smEnd (st (cadr s)))))
				((and (= (car s) 1) (equal? (car (caddr s)) 3) (eq? (cadr (caddr s)) 'R1))
					(done s
						(list '!! 'smGiveNone 'j1 'h1 (st 'R1) (st (caddr (caddr s))) (st (cdddr (caddr s))) (st (cadr s)) (st (cdddr s)) (list 'smNoRow (st (cdddr (caddr s)))))))
				(else
					(let ((r (next s main)))
						`(bitrd (!! smNext s1 t1 ,(st s) ,(st (cadr r)) ,(car r) ,(not-end s)) ,(run (cadr r) main done))))))
		(theorem F smGives ((bound s t set) (P class) (w v set) (Q wff)
				(h #"t = sxm_rt v mz -> (sm_ends (sxm_step P) (sxm_ev (sxm_call mz (sxm_arg (sxm_var mz) sxm_nil)) (yb_set mz mz w) mz) t <-> Q)"))
			#"sxm_gives P w v <-> Q"
			`(ibii
				(!! eex s @ !! eex t @ mpbid (Lsyl h (Lsyl anr anl)) (Lsyl (!! iex s) (iand (Lsyl anl anl) anr)))
				,(wits `((t ,(sets (n 1) V (n 0))))
					(uses '(s) '(mpbird (Lsyl h anr) anl) (ex '(s t) `(iand (iand ,(fst 'anr) ,(at 2 1)) ,(snd 'anr)))))))
		(define (gives main x)
			`(!! smGives s t
				,(run start main
						(λ (s stuck)
							`(bitrd (La1i (!! smStuck s1 t1 ,(st s) ,stuck))
								(ibid
									(exp ,(fst (list 'xInjD V (n 0) (st x) (n 0) (snd (list 'xInjD (n 1) (sets V (n 0)) (n 1) (sets (st x) (n 0)) (tr2 'anl 'anr))))))
									(exp (mEqTrd anl ,(pair refl (pair 'anr refl))))))))))
		(define ok '(2 5 6 (0 . 0) 5 . 0))
		(theorem F pub ex_copyGives ((w v set)) #"sxm_gives ex_copy w v <-> v = sxm_ok w"
			(gives ok '(5 w . 0)))
		(theorem F pub ex_secondGives ((w v set)) #"sxm_gives ex_second w v <-> v = sxm_ok w"
			(gives '(4 (2 1 5 . 0) R2 6 (2 5 6 (0 . 0) 5 . 0) 6 (0 . 0) 5 . 0) '(5 w . 0)))
		# the run ends in S with a value and something that waits, so not in <1, v, 0>
		(theorem F pub ex_noneGives ((w v set)) #"~ sxm_gives ex_none w v"
			`(mt
				(bi1i (!! smGives s t
						,(run start '(4 (2 1 5 . 0) R1 6 (0 . 0) 5 . 0)
								(λ (s stuck)
									`(bitrd (La1i (!! smStuck s1 t1 ,(st s) ,stuck))
										(ibid (exp ,(not-end s)) (exp (sylc absurd (La1i ,(ne 0 1)) anr))))))))
				,(ne 0 1)))
		# So `sxm_run` is no result: all sets are in it, but mz is in no pair
		(theorem F smAll ((x i set)) #"x ec. sxm_run ex_none i"
			`(ax_mp
				(!! ax_gen w1 @ !! ax_gen v1 @ !! ax_gen f1 (La1i @ absurd ex_noneGives))
				(bi2i (!! mBeta u @ !! aleqd w1 @ !! aleqd v1 @ !! aleqd f1 @ imeq2d @ imeq2d @ imeq2d elemEq))))
		(theorem F smNoBit ((s set) (A B class) (Q wff) (bound y set) (ha #"xSet A")) #"s = mz /\ s ec. pr A B -> Q"
			(wits '((y ha))
				(let ((none (λ (p) `(sylc absurd (La1i mNoBits) (mpbid (Lsyl tagElt ,(up 3)) (Lsyl (bi2i mMember) ,p))))) (all '(Lsyl (!! eal y) anr)))
					(split `(Lsyl (bi1i (!! xMemC y)) ,(at 2 1)) (none `(mpbird ,all ,(at 3 2))) (none `(mpbird ,all (orld ,(at 3 2))))))))
		(theorem F smNoSet ((i set) (A B class) (Q wff) (ha #"xSet A")) #"sxm_run ex_none i = pr A B -> Q"
			(wits `((s1 ,(n 0)))
				`(Lsyl (!! smNoBit y ha) (iand anr (mpbid (Lsyl tagElt anl) (La1i smAll))))))
		(theorem F pub ex_noneTraces ((h set)) #"h ec. sxm_traces ex_none -> ~ io_exits h mz /\ ~ io_exits h u1"
			(let ((logs '(!! io_inOut j i b)) (say `(Lmpd ,(fst 'anr) (Lmpd ,(fst (at 2 1)) (Lsyl (! io_tracesSay i o _ h b h),(up 2))))))
				(uses '(i) (fst logs)
					(uses '(b) `(Lsyl ,(snd logs) anl)
						`(iand (Lsyl inot (exp (Lsyl (!! eex o (Lsyl (smNoSet (xSetN pZeroNat)) anl)) ,(snd `(Lmpd anr (Lsyl ,(snd 'anl) ,(list 'Lsyl say 'anl)))))))
							(Lsyl inot (exp (Lsyl (smNoSet ,(n 1)) ,(fst (snd `(Lmpd anr (Lsyl ,(fst 'anr) ,(list 'Lsyl say 'anl)))))))))))))
	))
