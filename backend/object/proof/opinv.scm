# What an op of the machine with objects asks for and gives: the case of its form, as the others have another tag
(define-library (backend object proof opinv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof ops) F) backend/object/proof/ops:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/opinv"))
		(import-unit F backend/object/proof/ops:F)
		# Eliminations prove X -> G -> Q, so that no context has X, whose bound names are then in use: `el` is for a proof of X
		# in G, `el-and` adds the 1st part of a conjunction to G, `el-and2` the 2nd, `leaf` adds X
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (el-and k) (list 'xAnd k))
		(theorem F obp_and2 ((A B G Q wff) (h #"A -> G /\ B -> Q")) #"A /\ B -> G -> Q"
			'(exp @ sylc h (Lsyl anl anl) (iand anr (Lsyl anr anl))))
		(define (el-and2 k) (list 'obp_and2 k))
		(define (el-or . ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) (list 'Lcom12 (list 'exp body)))
		(define V 'xSetS)
		(define (inj a b c d e) (list 'xInjD a b c d e))
		(define (clash a b e f) (list 'xTag (num a) (num b) (ne a b) e f))

		# The forms with objects: their second tag and number of operands
		(define forms
			'((toAny 0 1) (cast 1 2) (getKind 2 1) (eq 3 2) (numSlots 4 1) (numOctets 5 1) (readSlot 6 2) (writeSlot 7 3)
				(readOctets 8 3) (writeOctets 9 4)))
		(define (parts form) (apply pS (cons (num (cadr form)) (map (λ (_) V) (iota 0 1 (caddr form))))))
		# the goal from `yo_op P F ..` for F of the form NAME, by REAL, given the leaf's depth, in the case of the form
		(define (op-inv name real)
			(let* ((form (assq name forms))
					# F is of an op of tag T
					(no (λ (t) (leaf (clash 10 t same (fst 'anr)))))
					(at-form (λ (other d)
						(if (eq? other name) (leaf (real d))
							(let ((o (assq other forms)))
								(leaf (clash (cadr form) (cadr o) same (snd (inj (num 10) (parts form) (num 10) (parts o) (fst 'anr)))))))))
					(value
						(el-or (el-ex '(b1 s1 k1) (no 0)) (no 11)
							(el-ex '(a1 x1)
								(el-and
									(el-or (at-form 'toAny 3) (el-ex '(k1) (at-form 'getKind 3)) (el-ex '(s1 b1) (at-form 'cast 3))
										(el-ex '(c1 y1 z1) (at-form 'eq 3)))))
							(el-ex '(a1 s1 b1) (at-form 'toAny 2))))
					(int
						(el-ex '(n1 z1)
							(el-and
								(el-or (el-ex '(a1 b1 w1 x1 y1) (el-and (el-or (no 1) (no 1) (no 1) (no 1))))
									(el-ex '(a1 k1 w1 x1) (el-and (el-or (no 1) (no 1) (no 1) (no 1))))))))
					(object
						(el-ex '(a1 o1 k1 r1 b1 s1 d1)
							(el-and
								(el-or
									(el-and
										(el-or (at-form 'numSlots 4) (at-form 'numOctets 4)
											(el-ex '(i1 p1 x1) (el-and (el-or (at-form 'readSlot 5) (el-ex '(n1) (at-form 'readOctets 5)))))))
									(el-and
										(el-ex '(i1 p1 c1 x1)
											(el-and (el-or (at-form 'writeSlot 5) (el-ex '(n1 e1) (at-form 'writeOctets 5))))))))))
					(mem (el-ex '(a1 p1 k1 b1 x1) (el-and (el-or (no 2) (no 2) (no 2)))))
					(sys
						(el-ex '(n1 c1 r1)
							(el-and (el-or (el-ex '(f1 a1 x1 p1) (el-and (el-or (no 4) (no 4)))) (no 4))))))
				(el 'Lid
					(el-or (el-and2 (el-or value (el-ex '(n1 x1) (no 0)) int)) (el-and2 object)
						(el-and2 (el-or (el-and2 mem) sys))))))
		# the names XS, each for its name in a case
		(define (cased . xs) (map (λ (x) (list x `(! xSetS ,(string->symbol (string-append (symbol->string x) "1"))))) xs))
		(define (operands name)
			(let* ((form (assq name forms)) (q (parts form)) (vs (apply pS (map (λ (_) V) (iota 0 1 (caddr form))))))
				(snd (inj (num (cadr form)) vs (num (cadr form)) vs (snd (inj (num 10) q (num 10) q (fst 'anr)))))))
		(theorem F pub obp_opReadSlotE ((P H M G V H2 M2 E class) (a i set) (bound o k r b s d p x set))
			#"yo_op P (yo_readSlot a i) H M G V H2 M2 E -> E. o E. k E. r E. b E. s E. d E. p E. x ((yb_at G a yo_any (yo_ofObj o) /\ yo_has H o k r b s d) /\ (yb_at G i (yb_bv u40) p /\ ((paLT p r /\ pr p x e. s) /\ V = pr yo_any x)))"
			(named
				(op-inv 'readSlot
					(λ (d)
						(let ((ai (inj V V V V (operands 'readSlot))))
							(put-names `((a . ,(fst ai)) (i . ,(snd ai))) (cased 'o 'k 'r 'b 's 'd 'p 'x)
								(λ (lf eq)
									`(iand ,(lf '(and (yb_at G a yo_any (yo_ofObj o)) (yo_has H o k r b s d)) (at d 2))
										(iand ,(lf '(yb_at G i (yb_bv u40) p) (at d 4))
											,(lf '(and (and (paLT p r) (wcel (pr p x) s)) (= V (pr yo_any x))) (snd 'anr)))))))))))

		# The step from a let: the cases of the other bodies have another tag
		(define ST (pS V V V V))
		(theorem F pub obp_letE ((P class) (h m g x f j t set) (bound v n i e set))
			#"pr (yo_state h m g (yb_let x f j)) t e. yo_step P -> E. v E. n E. i E. e yo_op P f h m g v i n e"
			(let* ((KS (pS (num 5) V V V)) (SS (pS V V V KS))
					# in a leaf at depth D the state and the body by their parts
					(state (λ (d) (inj V (pS V V KS) V (pS V V V) `(mEqTrd (opsSym ,(fst (at d 1))) ,(fst (at d 2))))))
					(rest (λ (d) (inj V (pS V KS) V (pS V V) (snd (state d)))))
					(last (λ (d) (inj V KS V V (snd (rest d)))))
					# the body is of tag T, by K1 = pr T .. at P
					(not-tag (λ (d t p) `(xTag ,(num 5) ,(num t) ,(ne 5 t) (opsSym ,(snd (last d))) ,p)))
					(no (λ (d t) (leaf (not-tag d t (fst 'anr)))))
					(tail (λ (p) (snd (inj (num 5) (pS V V V) (num 5) (pS V V V) p))))
					(f-is (fst (inj V V V V (snd (inj V (pS V V) V (pS V V) (tail `(mEqTrd ,(snd (last 4)) ,(fst 'anr)))))))))
				(named
					(el `(!! xRelE s1 t1 ,SS xSetS)
						(el-ex '(s1 t1)
							(el-and
								(el-ex '(h1 m1 g1 k1 e1 r1)
									(el-and
										(el-or
											(el-ex '(x1 f1 j1 v1 n1 i1)
												(el-and
													(el-or
														(leaf
															(put-names
																`((h . ,(fst (state 4))) (m . ,(fst (rest 4))) (g . ,(fst (last 4))) (f . ,f-is))
																(cased 'v 'n 'i 'e)
																(λ (lf eq) (lf '(yo_op P f h m g v i n e) (at 4 3)))))
														(no 4 6))))
											(el-ex '(c1 w1) (no 3 4))
											(el-and
												(el-or (el-ex '(c1 i1 j1) (no 4 7))
													(el-ex '(a1 j1) (el-and (el-or (el-ex '(b1) (no 5 8)) (el-ex '(c1 b1) (no 5 9)))))
													(el-ex '(r2 b2 j2 a2 c2 d2 x2 y2 k2 l2) (leaf (not-tag 4 12 (fst (fst (fst (fst 'anr))))))))))))))))))))
