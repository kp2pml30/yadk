# What an op of the machine with objects asks for and gives: the case of its form, as the others have another tag
(define-library (backend object proof opinv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof ops) F) backend/object/proof/ops:))
	(export F el el-ex el-and el-or leaf inj V)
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

		# The forms with their tags and number of operands
		(define forms
			'((const 0 0 2) (addr 0 1 1) (toAny 10 0 1) (ofCode 10 0 1) (cast 10 1 2) (getKind 10 2 1) (eq 10 3 2) (numSlots 10 4 1)
				(numOctets 10 5 1) (readSlot 10 6 2) (writeSlot 10 7 3) (readOctets 10 8 3) (writeOctets 10 9 4)))
		(define (vs n) (apply pS (map (λ (_) V) (iota 0 1 n))))
		(define (tail-set f) (list 'xSetP (num (caddr f)) (vs (cadddr f))))
		# from F = G of the tags T and U, the rest of both sides of the sets A and B
		(define (strip t u a b p) (snd (inj (num t) a (num u) b p)))
		# from an equality of 2 tuples of N names, those of the names
		(define (splits n p)
			(if (= n 1) (list p)
				(let ((q (inj V (vs (- n 1)) V (vs (- n 1)) p))) (cons (fst q) (splits (- n 1) (snd q))))))
		# The goal from `yo_op P F ..`, proved by OP, for the case WANT: the name of a form, `empty`, or `int`, `mem`, `sys` or `fd`
		# with any F of it. IS at depth D is that F has the tag TAG. REAL, given the leaf's depth, proves the goal in the case
		(define (op-inv want tag is op real)
			(let* ((no (λ (t d) (if (= t tag) (error "op-inv: the tag" t) (leaf (list 'xTag (num tag) (num t) (ne tag t) (is d) (fst 'anr))))))
					(form
						(λ (name d)
							(let ((f (assq want forms)) (o (assq name forms)))
								(cond
									((or (eq? name want) (and (eq? want 'toAny) (eq? name 'ofCode))) (leaf (real d)))
									((and f (= (cadr o) tag))
										(leaf
											(list 'xTag (num (caddr f)) (num (caddr o)) (ne (caddr f) (caddr o)) same
												(strip tag tag (tail-set f) (tail-set o) (fst 'anr)))))
									(else (no (cadr o) d))))))
					(value
						(el-or (el-ex '(b1 s1 k1) (form 'addr 2)) (if (eq? want 'empty) (leaf (real 2)) (no 11 2))
							(el-ex '(a1 x1)
								(el-and
									(el-or (form 'toAny 3) (el-ex '(k1) (form 'getKind 3)) (el-ex '(s1 b1) (form 'cast 3))
										(el-ex '(c1 y1 z1) (form 'eq 3)))))
							(el-ex '(a1 s1 b1) (form 'ofCode 2))))
					(int
						(if (eq? want 'int) (leaf (real 2))
							(el-ex '(n1 z1)
								(el-and
									(el-or (el-ex '(a1 b1 w1 x1 y1) (el-and (apply el-or (map (λ (_) (no 1 4)) (iota 0 1 7)))))
										(el-ex '(a1 k1 w1 x1) (el-and (el-or (no 1 4) (no 1 4) (no 1 4) (no 1 4))))
									(el-ex '(a1 b1 w1 x1 y1) (el-and (apply el-or (map (λ (_) (no 1 4)) (iota 0 1 9)))))
									(el-ex '(a1 k1 w1 x1) (el-and (el-or (no 1 4) (no 1 4)))))))))
					(object
						(el-ex '(a1 o1 k1 r1 b1 s1 d1)
							(el-and
								(el-or
									(el-and
										(el-or (form 'numSlots 4) (form 'numOctets 4)
											(el-ex '(i1 p1 x1) (el-and (el-or (form 'readSlot 5) (el-ex '(n1) (form 'readOctets 5)))))))
									(el-and
										(el-ex '(i1 p1 c1 x1)
											(el-and (el-or (form 'writeSlot 5) (el-ex '(n1 e1) (form 'writeOctets 5))))))))))
					(mem
						(if (eq? want 'mem) (leaf (real 3))
							(el-ex '(a1 p1 k1 b1 x1) (el-and (el-or (no 2 4) (no 2 4) (no 2 4))))))
					(sys
						(if (eq? want 'sys) (leaf (real 2))
							(el-ex '(n1 c1 r1)
								(el-and (el-or (el-ex '(f1 a1 x1 p1) (el-and (el-or (el-or (no 4 4) (no 4 4)) (el-or (no 4 4) (el-ex '(k1 j1 y1) (el-and (no 4 5)))))))
									(no 4 3))))))
					(fd (if (eq? want 'fd) (leaf (real 2)) (el-ex '(f1 a1 n1 x1 p1 c1 r1) (el-and (el-or (no 16 3) (no 16 3)))))))
				(el op
					(el-or (el-and2 (el-or value (el-ex '(n1 x1) (form 'const 2)) int)) (el-and2 object)
						(el-and2 (el-or (el-and2 mem) (el-or sys fd)))))))
		(define (form-inv name real)
			(let ((f (assq name forms))) (op-inv name (if f (cadr f) 11) (λ (_) same) 'Lid real)))
		# the names XS, each for its name in a case
		(define (cased xs) (map (λ (x) (list x `(! xSetS ,(string->symbol (string-append (symbol->string x) "1"))))) xs))
		# in the case of the form NAME, with the operands XS: the goal by BODY, with the bound names YS
		(define (of-form name xs ys body)
			(let* ((f (assq name forms))
					(rest (λ () (strip (caddr f) (caddr f) (vs (cadddr f)) (vs (cadddr f)) (strip (cadr f) (cadr f) (tail-set f) (tail-set f) (fst 'anr))))))
				(put-names (zip cons xs (splits (cadddr f) (rest))) (cased ys) body)))
		(define has '(and (yb_at G a yo_any (yo_ofObj o)) (yo_has H o k r b s d)))
		(define at-i '(yb_at G i (yb_bv u40) p))

		(theorem F pub obp_opConstE ((P H M G V H2 M2 E class) (n x set))
			#"yo_op P (yb_const n x) H M G V H2 M2 E -> (yb_bits n x /\ V = pr (yb_bv n) x) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(named (form-inv 'const (λ (d)
				`(iand ,(of-form 'const '(n x) '() (λ (lf eq) (lf '(and (yb_bits n x) (= V (pr (yb_bv n) x))) (snd 'anr)))) ,(at d 1))))))
		(theorem F pub obp_opAddrE ((P H M G V H2 M2 E class) (b set) (bound s k set))
			#"yo_op P (yb_addr b) H M G V H2 M2 E -> E. s E. k (pr b (pr s k) e. P /\ V = pr (yb_code s) b) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(named (form-inv 'addr (λ (d)
				`(iand ,(of-form 'addr '(b) '(s k) (λ (lf eq) (lf '(and (wcel (pr b (pr s k)) P) (= V (pr (yb_code s) b))) (snd 'anr)))) ,(at d 1))))))
		(theorem F pub obp_opEmptyE ((P H M G V H2 M2 E class))
			#"yo_op P yo_refEmpty H M G V H2 M2 E -> V = pr yo_any (yo_ofObj mz) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(named (form-inv 'empty (λ (d) `(iand ,(snd 'anr) ,(at d 1))))))
		(theorem F pub obp_opToAnyE ((P H M G V H2 M2 E class) (a set) (bound x s b set))
			#"yo_op P (yo_toAny a) H M G V H2 M2 E -> (E. x (yb_at G a yo_any x /\ V = pr yo_any x) \/ E. s E. b (yb_at G a (yb_code s) b /\ V = pr yo_any (yo_ofCode s b))) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(named (form-inv 'toAny (λ (d)
				`(iand
					,(if (= d 3)
						`(orld ,(of-form 'toAny '(a) '(x) (λ (lf eq) `(iand ,(lf '(yb_at G a yo_any x) (at d 2)) ,(lf '(= V (pr yo_any x)) (snd 'anr))))))
						`(orrd ,(of-form 'toAny '(a) '(s b)
							(λ (lf eq) (lf '(and (yb_at G a (yb_code s) b) (= V (pr yo_any (yo_ofCode s b)))) (snd 'anr))))))
					,(at d 1))))))
		(theorem F pub obp_opCastE ((P H M G V H2 M2 E class) (s a set) (bound b set))
			#"yo_op P (yo_cast s a) H M G V H2 M2 E -> E. b (yb_at G a yo_any (yo_ofCode s b) /\ V = pr (yb_code s) b) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(named (form-inv 'cast (λ (d)
				`(iand
					,(of-form 'cast '(s a) '(b)
						(λ (lf eq)
							`(iand
								,(lf '(yb_at G a yo_any (yo_ofCode s b)) `(mpbid (Lsyl congr_yb_at (iand ,same (iand ,same (iand ,same ,(pth 'anr 'anr 'anl))))) ,(at d 2)))
								,(lf '(= V (pr (yb_code s) b)) (pth 'anr 'anr 'anr)))))
					,(at d 1))))))
		(theorem F pub obp_opEqE ((P H M G V H2 M2 E class) (a c set) (bound x y z set))
			#"yo_op P (yo_eq a c) H M G V H2 M2 E -> E. x E. y E. z ((yb_at G a yo_any x /\ yb_at G c yo_any y) /\ ((yo_comparable H x /\ yo_comparable H y) /\ (V = pr (yb_bv u1) z /\ (x = y /\ z = u1 \/ ~ x = y /\ z = mz)))) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(named (form-inv 'eq (λ (d)
				`(iand
					,(of-form 'eq '(a c) '(x y z)
						(λ (lf eq)
							`(iand (iand ,(lf '(yb_at G a yo_any x) (at d 2)) ,(lf '(yb_at G c yo_any y) (pth 'anr 'anr 'anl)))
								,(lf
									'(and (and (yo_comparable H x) (yo_comparable H y))
										(and (= V (pr (yb_bv u1) z)) (or (and (= x y) (= z u1)) (and (not (= x y)) (= z mz)))))
									(pth 'anr 'anr 'anr)))))
					,(at d 1))))))
		(theorem F pub obp_opReadSlotE ((P H M G V H2 M2 E class) (a i set) (bound o k r b s d p x set))
			#"yo_op P (yo_readSlot a i) H M G V H2 M2 E -> E. o E. k E. r E. b E. s E. d E. p E. x ((yb_at G a yo_any (yo_ofObj o) /\ yo_has H o k r b s d) /\ (yb_at G i (yb_bv u40) p /\ ((paLT p r /\ pr p x e. s) /\ V = pr yo_any x))) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(named (form-inv 'readSlot (λ (d)
				`(iand
					,(of-form 'readSlot '(a i) '(o k r b s d p x)
						(λ (lf eq)
							`(iand ,(lf has (at d 2))
								(iand ,(lf at-i (at d 4)) ,(lf '(and (and (paLT p r) (wcel (pr p x) s)) (= V (pr yo_any x))) (snd 'anr))))))
					(iand ,(snd (at d 3)) ,(at d 1)))))))
		(theorem F pub obp_opReadOctetsE ((P H M G V H2 M2 E class) (n a i set) (bound o k r b s d p x set))
			#"yo_op P (yo_readOctets n a i) H M G V H2 M2 E -> E. o E. k E. r E. b E. s E. d E. p E. x ((yb_at G a yo_any (yo_ofObj o) /\ yo_has H o k r b s d) /\ (yb_at G i (yb_bv u40) p /\ (mem_raw_loadRel d p n x /\ V = pr (yb_bv (pMul u8 n)) x))) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(named (form-inv 'readOctets (λ (d)
				`(iand
					,(of-form 'readOctets '(n a i) '(o k r b s d p x)
						(λ (lf eq)
							`(iand ,(lf has (at d 2))
								(iand ,(lf at-i (at d 4)) ,(lf '(and (mem_raw_loadRel d p n x) (= V (pr (yb_bv (pMul u8 n)) x))) (snd 'anr))))))
					(iand ,(snd (at d 3)) ,(at d 1)))))))
		(theorem F pub obp_opWriteSlotE ((P H M G V H2 M2 E class) (a i c set) (bound o k r b s d p x set))
			#"yo_op P (yo_writeSlot a i c) H M G V H2 M2 E -> E. o E. k E. r E. b E. s E. d E. p E. x ((yb_at G a yo_any (yo_ofObj o) /\ yo_has H o k r b s d) /\ (yb_at G i (yb_bv u40) p /\ ((paLT p r /\ yb_at G c yo_any x) /\ H2 = yb_set H o (yo_object k r b (yb_set s p x) d)))) /\ (V = mz /\ (M2 = M /\ E = mz))"
			(named (form-inv 'writeSlot (λ (d)
				`(iand
					,(of-form 'writeSlot '(a i c) '(o k r b s d p x)
						(λ (lf eq)
							`(iand ,(lf has (at d 2))
								(iand ,(lf at-i (at d 4))
									,(lf '(and (and (paLT p r) (yb_at G c yo_any x)) (= H2 (yb_set H o (yo_object k r b (yb_set s p x) d)))) (snd 'anr))))))
					(iand ,(snd (at d 3)) ,(at d 1)))))))
		(theorem F pub obp_opWriteOctetsE ((P H M G V H2 M2 E class) (n a i c set) (bound o k r b s d p x e set))
			#"yo_op P (yo_writeOctets n a i c) H M G V H2 M2 E -> E. o E. k E. r E. b E. s E. d E. p E. x E. e ((yb_at G a yo_any (yo_ofObj o) /\ yo_has H o k r b s d) /\ (yb_at G i (yb_bv u40) p /\ ((yb_at G c (yb_bv (pMul u8 n)) x /\ mem_raw_storeRel d p n x e) /\ H2 = yb_set H o (yo_object k r b s e)))) /\ (V = mz /\ (M2 = M /\ E = mz))"
			(named (form-inv 'writeOctets (λ (d)
				`(iand
					,(of-form 'writeOctets '(n a i c) '(o k r b s d p x e)
						(λ (lf eq)
							`(iand ,(lf has (at d 2))
								(iand ,(lf at-i (at d 4))
									,(lf '(and (and (yb_at G c (yb_bv (pMul u8 n)) x) (mem_raw_storeRel d p n x e)) (= H2 (yb_set H o (yo_object k r b s e))))
										(snd 'anr))))))
					(iand ,(snd (at d 3)) ,(at d 1)))))))
		# F of the tag T in the context, and the op
		(define (class-inv want tag real) (named (list 'exp (op-inv want tag (λ (d) (list 'Lsyl 'anl (up d))) 'anr real))))
		(theorem F pub obp_opIntE ((P F H M G V H2 M2 E X class))
			#"F = pr u1 X -> yo_op P F H M G V H2 M2 E -> yb_int F G V /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(class-inv 'int 1 (λ (d) `(iand anr ,(at d 1)))))
		(theorem F pub obp_opMemE ((P F H M G V H2 M2 E X class))
			#"F = pr u2 X -> yo_op P F H M G V H2 M2 E -> mem_raw_op F G M V M2 /\ (H2 = H /\ E = mz)"
			(class-inv 'mem 2 (λ (d) `(iand anr (iand ,(at d 1) ,(at d 2))))))
		(theorem F pub obp_opSysE ((P F H M G V H2 M2 E X class))
			#"F = pr u4 X -> yo_op P F H M G V H2 M2 E -> linux_amd64_op F G M V M2 E /\ H2 = H"
			(class-inv 'sys 4 (λ (d) `(iand anr ,(at d 1)))))
		(theorem F pub obp_opFdE ((P F H M G V H2 M2 E X class))
			#"F = pr u10 X -> yo_op P F H M G V H2 M2 E -> wasip1_op F G M V M2 E /\ H2 = H"
			(class-inv 'fd 16 (λ (d) `(iand anr ,(at d 1)))))))
