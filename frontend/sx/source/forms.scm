# What a state of each form steps to, and what a match with a pattern of each form says: the rules of machine.mm0 read backwards
(define-library (frontend sx source forms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(frontend sx source tac)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:))
	(export F)
	(begin
		(define F (unit "frontend/sx/source/forms"))
		(import-unit F frontend/sx/source/example:F)

		# -- Steps. The rules by their constructor: bound names, and what the state holds there
		(define evs
			'((var (x1) (0 . x1)) (let (x1 a1 b1) (1 x1 a1 . b1)) (con (x1 a1) (2 x1 . a1)) (call (x1 a1) (3 x1 . a1))
				(match (a1 r1 b1) (4 a1 r1 . b1)) (nil () (5 . 0)) (arg (a1 b1) (6 a1 . b1))))
		(define rts
			'((let (x1 b1 g1) (0 x1 b1 . g1)) (con (x1) (1 . x1)) (call (x1 a1 b1 h1) (2 . x1)) (match (r1 b1 g1 j1 h1 a1) (3 r1 b1 . g1))
				(arg (b1 g1) (4 b1 . g1)) (rest (x1) (5 . x1))))
		(define (state ev? r) (if ev? `(0 ,(caddr r) g1 . k1) `(1 v1 ,(caddr r) . k1)))
		# G -> Q from EDGE: G -> iterEdge s t (sxm_step P), by CASE of each rule, of the proofs that s is its state and t the q1 of
		# its equation. Behind G are those of s and t, and the case; of `var` the latter in 2 parts
		(define (by-rules edge case)
			(define (one ev? r)
				(let ((var? (eq? (car r) 'var)))
					(el-ex (cadr r)
						((if var? (λ (b) `(xAnd ,(el-ex '(a1) (leaf b)))) leaf)
							(let ((d (if var? 3 2)))
								(case ev? r
									(tr (sym (fst (at d 1))) (cond (var? (at 3 2)) ((and (not ev?) (eq? (car r) 'call)) (fst (fst 'anr))) (else (fst 'anr))))
									(sym (snd (at d 1)))))))))
			(define (all ev? names rs) (el-ex names (el-or (map (λ (r) (one ev? r)) rs))))
			(el `(Lsyl (!! xRelE p1 q1 xSetS xSetS) (Lsyl (bi1i xEdge) ,edge))
				(el-ex '(p1 q1) `(xAnd ,(el-or (list (all #true '(g1 k1) evs) (all #false '(v1 k1) rts)))))))
		# G -> Q from G -> s = STATE /\ iterEdge s t (sxm_step P), by REAL for the rule KEY, of the equations of the names of STATE,
		# and that of t. Any other rule has another state
		(define (step ev? key state* real)
			(by-rules 'anr
				(λ (e? r s= t=)
					(let ((l (meet state* (state e? r) (tr2 (down (if (eq? (car r) 'var) (fst (up 2)) 'anll)) s=))))
						(or (clashed l) (real (at-of l) t=))))))
		(define (state-of ev? key) (own* (state ev? (assq key (if ev? evs rts)))))
		# to the tuple T, for a rule that is only an equation
		(define (plain ev? key t)
			(step ev? key (state-of ev? key) (λ (f t=) (to (tr t= (snd 'anr)) (tcong t f)))))
		# E. NAMES P for the names N1 of the case: BODY of the number of facts it adds and of the equations of the names, F the others
		(define (put names f body)
			(let ((d (length names)))
				(foldr (λ (x b) `(!! xPut ,x (! xSetS ,(string->symbol (str x "1"))) ,b))
					(body (λ (p) (downs d p)) (λ (x) (let loop ((l names) (i 1)) (cond ((null? l) (downs d (f x))) ((eq? (car l) x) (at d i)) (else (loop (cdr l) (+ i 1)))))))
					names)))
		(define (in-map g= t= p) `(sylc xElR ,(sym g=) (sylc xElL ,(sym t=) ,p)))

		(theorem F srdElL ((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(ibid xElL (Lsyl xElL (opsSym Lid))))
		(theorem F srdFirstC ((R S V W G H J K I L class))
			#"((R = S /\ V = W) /\ G = H) /\ (J = K /\ I = L) -> (sxm_first R V G J I <-> sxm_first S W H K L)"
			(lets ((e (λ (l) (list 'Lsyl l 'anl))) (in '(Lsyl smElC (Lsyl anl anll)))
					(match (λ (h) `(Lsyl smBindC (iand (iand ,refl (Lsyl anr anll)) (iand anlr ,h))))))
				`(!! exeqd n @ !! exeqd q @ aneqd (bitrd (Lsyl srdElL (sylc xPairEq ,refl (sylc xPairEq ,refl anrl))) ,in) @
					aneqd ,(match 'anrr) @ !! aleqd m @ !! aleqd p @ !! aleqd k @ imeq2d @
					imeqd ,in (noteqd (!! exeqd i ,(match refl))))))

		(theorem F srdEvVar ((P class) (x g k s t set) (bound a set))
			#"s = sxm_ev (sxm_var x) g k /\ iterEdge s t (sxm_step P) -> E. a (pr x a e. g /\ t = sxm_rt a k)"
			(step #true 'var (state-of #true 'var)
				(λ (f t=)
					(put '(a) f
						(λ (d f)
							`(iand ,(in-map (f 'g) (tcong '(x . a) f) (d (fst 'anr))) ,(to (d (tr t= (snd 'anr))) (tcong '(1 a . k) f))))))))
		(theorem F srdEvLet ((P class) (x a b g k s t set))
			#"s = sxm_ev (sxm_let x a b) g k /\ iterEdge s t (sxm_step P) -> t = sxm_ev a g (pr (sxm_kLet x b g) k)"
			(plain #true 'let '(0 a g (0 x b . g) . k)))
		(theorem F srdEvCon ((P class) (x a g k s t set))
			#"s = sxm_ev (sxm_con x a) g k /\ iterEdge s t (sxm_step P) -> t = sxm_ev a g (pr (sxm_kCon x) k)"
			(plain #true 'con '(0 a g (1 . x) . k)))
		(theorem F srdEvCall ((P class) (x a g k s t set))
			#"s = sxm_ev (sxm_call x a) g k /\ iterEdge s t (sxm_step P) -> t = sxm_ev a g (pr (sxm_kCall x) k)"
			(plain #true 'call '(0 a g (2 . x) . k)))
		(theorem F srdEvMatch ((P class) (a r b g k s t set))
			#"s = sxm_ev (sxm_match a r b) g k /\ iterEdge s t (sxm_step P) -> t = sxm_ev a g (pr (sxm_kMatch r b g) k)"
			(plain #true 'match '(0 a g (3 r b . g) . k)))
		(theorem F srdEvNil ((P class) (g k s t set))
			#"s = sxm_ev sxm_nil g k /\ iterEdge s t (sxm_step P) -> t = sxm_rt mz k"
			(plain #true 'nil '(1 0 . k)))
		(theorem F srdEvArg ((P class) (a b g k s t set))
			#"s = sxm_ev (sxm_arg a b) g k /\ iterEdge s t (sxm_step P) -> t = sxm_ev a g (pr (sxm_kArg b g) k)"
			(plain #true 'arg '(0 a g (4 b . g) . k)))
		(define set-set '(smSetSet xSetS (xSetP xSetS xSetS)))
		(theorem F srdRtLet ((P class) (x b g v k s t set))
			#"s = sxm_rt v (pr (sxm_kLet x b g) k) /\ iterEdge s t (sxm_step P) -> t = sxm_ev b (yb_set g x v) k"
			(step #false 'let (state-of #false 'let)
				(λ (f t=)
					(to (tr t= (snd 'anr))
						(tcong `(0 b ,(the 'e set-set) . k)
							(λ (x) (if (eq? x 'e) `(Lsyl smSetC (iand (iand ,(f 'g) ,(f 'x)) ,(f 'v))) (f x))))))))
		(theorem F srdRtCon ((P class) (x v k s t set))
			#"s = sxm_rt v (pr (sxm_kCon x) k) /\ iterEdge s t (sxm_step P) -> t = sxm_rt (pr x v) k"
			(plain #false 'con '(1 (x . v) . k)))
		(theorem F srdRtCall ((P class) (x v k s t set) (bound a b h set))
			#"s = sxm_rt v (pr (sxm_kCall x) k) /\ iterEdge s t (sxm_step P) -> E. a E. b E. h ((pr x (pr a b) e. P /\ sxm_binds a v mz h) /\ t = sxm_ev b h k)"
			(step #false 'call (state-of #false 'call)
				(λ (f t=)
					(put '(a b h) f
						(λ (d f)
							`(iand (iand ,(in-map refl (tcong '(x a . b) f) (d (snd (fst 'anr))))
									(mpbird (Lsyl smBindC (iand (iand ,(f 'a) ,(f 'v)) (iand ,refl ,(f 'h)))) ,(d (fst (snd 'anr)))))
								,(to (d (tr t= (snd (snd 'anr)))) (tcong '(0 b h . k) f))))))))
		(theorem F srdRtMatch ((P class) (r b g v k s t set) (bound j h a set))
			#"s = sxm_rt v (pr (sxm_kMatch r b g) k) /\ iterEdge s t (sxm_step P) -> E. j E. h E. a ((sxm_first r v g j h /\ sxm_nth j b a) /\ t = sxm_ev a h k)"
			(step #false 'match (state-of #false 'match)
				(λ (f t=)
					(put '(j h a) f
						(λ (d f)
							`(iand (iand (mpbird (Lsyl srdFirstC (iand (iand (iand ,(f 'r) ,(f 'v)) ,(f 'g)) (iand ,(f 'j) ,(f 'h)))) ,(d (fst (fst (snd 'anr)))))
									(mpbird (Lsyl smNthC (iand (iand ,(f 'j) ,(f 'b)) ,(f 'a))) ,(d (snd (fst (snd 'anr))))))
								,(to (d (tr t= (snd (snd 'anr)))) (tcong '(0 a h . k) f))))))))
		(theorem F srdRtArg ((P class) (b g v k s t set))
			#"s = sxm_rt v (pr (sxm_kArg b g) k) /\ iterEdge s t (sxm_step P) -> t = sxm_ev b g (pr (sxm_kRest v) k)"
			(plain #false 'arg '(0 b g (5 . v) . k)))
		(theorem F srdRtRest ((P class) (x v k s t set))
			#"s = sxm_rt v (pr (sxm_kRest x) k) /\ iterEdge s t (sxm_step P) -> t = sxm_rt (pr x v) k"
			(plain #false 'rest '(1 (x . v) . k)))
		(theorem F srdRtEnd ((P class) (Q wff) (v s t set)) #"s = sxm_rt v mz /\ iterEdge s t (sxm_step P) -> Q"
			(step #false 'end '(1 v . 0) #false))
		# a state with a step has one of these forms
		(theorem F srdForm ((P class) (G Q wff) (s t set) (bound a1 b1 g1 k1 r1 v1 x1 set)
				(var #"G /\ s = sxm_ev (sxm_var x1) g1 k1 -> Q")
				(let #"G /\ s = sxm_ev (sxm_let x1 a1 b1) g1 k1 -> Q")
				(con #"G /\ s = sxm_ev (sxm_con x1 a1) g1 k1 -> Q")
				(call #"G /\ s = sxm_ev (sxm_call x1 a1) g1 k1 -> Q")
				(match #"G /\ s = sxm_ev (sxm_match a1 r1 b1) g1 k1 -> Q")
				(nil #"G /\ s = sxm_ev sxm_nil g1 k1 -> Q")
				(arg #"G /\ s = sxm_ev (sxm_arg a1 b1) g1 k1 -> Q")
				(klet #"G /\ s = sxm_rt v1 (pr (sxm_kLet x1 b1 g1) k1) -> Q")
				(kcon #"G /\ s = sxm_rt v1 (pr (sxm_kCon x1) k1) -> Q")
				(kcall #"G /\ s = sxm_rt v1 (pr (sxm_kCall x1) k1) -> Q")
				(kmatch #"G /\ s = sxm_rt v1 (pr (sxm_kMatch r1 b1 g1) k1) -> Q")
				(karg #"G /\ s = sxm_rt v1 (pr (sxm_kArg b1 g1) k1) -> Q")
				(krest #"G /\ s = sxm_rt v1 (pr (sxm_kRest x1) k1) -> Q")
				(edge #"G -> iterEdge s t (sxm_step P)"))
			#"G -> Q"
			(by-rules 'edge
				(λ (ev? r s= t=) `(Lsyl ,(if ev? (car r) (string->symbol (str "k" (car r)))) (iand ,(up (if (eq? (car r) 'var) 3 2)) ,s=)))))

		# -- Edges of a rule from a set of derived elements: that X is derived gives Q, if an edge to X from a set of them does
		(theorem F srdInv ((R X class) (Q wff) (bound x j z set) (m #"sx_mono R") (h #"(A. z (z es. j -> sx_ind R z) /\ iterEdge j x R) /\ x = X -> Q"))
			#"sx_ind R X -> Q"
			`(Lsyl
				(!! eex x (sylc (!! eex j (exp h)) anr anl))
				(ax_mp m (!! sx_indInv x j z))))

		# -- Patterns
		(define binds
			`((() (v1 g1) (((0 . 0) . v1) g1 . g1)) (() (x1 v1 g1) (((1 . x1) . v1) g1 . ,(the 'e set-set)))
				(#true (t1 q1 v1 g1 h1) (((2 t1 . q1) . (t1 . v1)) g1 . h1)) (() (g1) (((3 . 0) . 0) g1 . g1))
				(#true (q1 r1 v1 w1 g1 h1 k1) (((4 q1 . r1) . (v1 . w1)) g1 . h1))))
		(theorem F srdBindAny ((v g h set)) #"sxm_binds sxm_pAny v g h -> h = g"
			`(!! srdInv y j z smMono
				,(apply open
					(cons '(Lsyl (bi1i (!! smRuleAt q1 r1 v1 w1 g1 h1 k1 t1 x1)) (Lsyl anr anl))
						(map (λ (c)
								(let ((l (meet '(((0 . 0) . v) g . h) (caddr c) (tr2 (snd (up 1)) (if (eq? (car c) #true) (snd 'anr) 'anr)))))
									(list (cadr c) (or (clashed l) (to (cdr (assq 'h l)) (cdr (assq 'g l)))))))
							binds)))))

		# -- The bodies of a spine
		(theorem F srdMsInj ((i j set)) #"ms i = ms j -> i = j"
			`(!! opsUse u (La1i successorExists) @ !! opsUse v (La1i successorExists) @ mpbid (opsInj ,refl ,refl anlr anr) (Lsyl anl anl)))
		(define (nths body)
			(open '(Lsyl (bi1i (!! smBodyAt j1 a1 b1 c1)) (Lsyl anr anl)) (list '(a1 b1) (body #false)) (list '(j1 a1 b1 c1) (body #true))))
		(define (nth-meet t more?)
			(meet t (if more? `(,(the 'i 'smMsSet) (6 c1 . b1) . a1) '(0 (6 a1 . b1) . a1)) (tr2 (snd (up 1)) (if more? (snd 'anr) 'anr))))
		(theorem F srdNthS ((j b c a set)) #"sxm_nth (ms j) (sxm_arg c b) a -> sxm_nth j b a"
			`(!! srdInv y i z smBodyMono
				,(nths
						(λ (more?)
							(let ((l (at-of (nth-meet `(,(the 'n 'smMsSet) (6 c . b) . a) more?))))
								(if more?
									`(mpbird (Lsyl smNthC (iand (iand (Lsyl srdMsInj ,(l 'n)) ,(l 'b)) ,(l 'a)))
										(Lsyl (!! smAllIn z) (iand ,(fst (fst (up 1))) ,(fst 'anr))))
									`(sylc absurd (La1i smMsNe) ,(sym (l 'n)))))))))
		(theorem F srdNth0 ((a b u set)) #"sxm_nth mz (sxm_arg a b) u -> u = a" '(bi1i (smBody0 xSetS xSetS)))))
