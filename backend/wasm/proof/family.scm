# Which rule of the machine makes a step, by the family of the instruction that the state fetches
(define-library (backend wasm proof family)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) pth pS ne named)
		(prefix (only (backend wasm proof fetch) F) backend/wasm/proof/fetch:)
		(prefix (only (model wasm wasm32 effects) F) model/wasm/wasm32/effects:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/family"))
		(import-unit F backend/wasm/proof/fetch:F)
		(import-unit F model/wasm/wasm32/effects:F)
		(define F (congr-lemmas F '((w32_fetch 8 #t))))
		(define V 'xSetS)
		(define Z '(xSetN pZeroNat))
		(define N1 '(xSetN tu1))
		(define N2 '(xSetN tu2))
		(define N4 '(xSetN tu4))
		(define (s n) `(xSetN (pSuccNat ,n)))
		(define (n0 n) `(xSetN (gd0 ,n)))
		(define (n1 n) `(xSetN (gd1 ,n)))
		(define three '(pSuccNat tu2))
		(define same '(La1i mEqId))
		# The goal A /\ P -> Q keeps the fact A and only the part of P in use, as the parts of a definition share their names
		(define (with fact) `(Lmpd anr (Lsyl ,fact anl)))
		(define (ex xs k) (with `(Lcom12 ,(foldr (λ (x k) `(!! eex ,x ,k)) `(Lcom12 (exp ,k)) xs))))
		(define (alts . ks) (with (fold (λ (a b) `(eord ,a (exp ,b))) `(exp ,(car ks)) (cdr ks))))
		(define (into p k) `(Lsyl ,k (iand anl ,p)))
		# part I of the K parts of P
		(define (item p i k) (cond ((= k 1) p) ((= i (- k 1)) `(Lsyl anr ,p)) (else (item `(Lsyl anl ,p) i (- k 1)))))
		(define rest (pth 'anr 'anr))
		(define first (pth 'anr 'anl))

		(def F bwd_at ((S O K G C V L B R class)) wff #"S = w32_run G C V L B R /\ (C = seq_cons O K /\ (ws_isSet O /\ w32_vec K))")
		(theorem F pub bwd_atOp ((S O K class) (g c v l b r i h k w m a q set)) #"bwd_at S O K g c v l b r -> w32_fetch S i h k w m a q -> i = O"
			`(exp (Lsyl anl (Lsyl anl (sylc bwd_fetchIs (Lsyl (iand anl (iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anr))) anl) anr)))))
		(theorem F bwd_notEndBy ((S O K A class) (g c v l b r h w m q set) (Q wff) (ha #"xSet A"))
			#"bwd_at S O K g c v l b r -> S = w32_run h mz w m A q -> Q"
			(lets ((vs (λ (k) (apply pS (map (λ (_) V) (iota 0 1 k))))) (end (pS V V 'ha V)) (rs (pS Z end))
					(e `(mEqTrd (opsSym ,(pth 'anl 'anl)) anr))
					(e1 `(Lsyl anr (xInjD ,Z ,(vs 6) ,Z ,(pS V rs) ,e)))
					(e2 `(Lsyl anr (xInjD ,V ,(vs 5) ,V ,rs ,e1))))
				`(exp (sylc absurd (Lsyl ws_consNe ,(pth 'anl 'anr 'anr 'anl))
					(mEqTrd (opsSym ,(pth 'anl 'anr 'anl)) (Lsyl anl (xInjD ,V ,(vs 4) ,Z ,end ,e2)))))))
		(theorem F pub bwd_notEnd ((S O K class) (g c v l b r h w m a q set) (Q wff)) #"bwd_at S O K g c v l b r -> S = w32_run h mz w m a q -> Q"
			`(bwd_notEndBy ,V))

		(def F bwd_fam ((N O class) (dummy y set)) wff #"E. y O = pr N y")
		(theorem F bwd_famI ((N O I Y class) (h #"xSet Y")) #"I = O /\ I = pr N Y -> bwd_fam N O"
			`(!! xPut y h (mEqTrd (Lsyl (mEqTrd (opsSym anl) anr) anl) (sylc xPairEq ,same (opsSym anr)))))
		(theorem F bwd_famV ((O I Y class) (h #"xSet Y")) #"I = O /\ I = pr (ms u2) Y -> bwd_fam (Tb1 u1) O"
			`(Lsyl (bwd_famI h) (iand anl (mEqTrd anr (La1i (ax_mp mEqId (ax_mp (Tsucb0 tu1) xPairEq)))))))
		# the instruction is the tuple with the parts Y behind its family, by the part P
		(define (leaf p . y) `(Lsyl (bwd_famI ,(apply pS y)) (iand anl ,p)))
		(define (leafV p . y) `(Lsyl (bwd_famV ,(apply pS y)) (iand anl ,p)))
		# from the state and a step with the fetch FETCH to the fact that the instruction is `O`, and the part P
		(define (fetched fetch p k) `(Lsyl ,k (iand (sylc bwd_atOp anl ,fetch) ,p)))

		(theorem F pub bwd_famNumeric ((M S O K E T class) (g c v l b r set)) #"bwd_at S O K g c v l b r -> w32_numericStep M S E T -> bwd_fam mz O"
			(named `(exp ,(ex '(i1 g1 k1 v1 l1 b1 r1) (fetched first rest (alts
				(ex '(c2 n2 z2) (into (pth 'anr 'anl 'anl 'anr) (alts
					(leaf first Z V V)
					(into rest (ex '(n3 x3) (into rest (alts
						(ex '(o3) (leaf first N1 V V))
						(alts
							(leaf first N4 Z)
							(into rest (alts (leaf first (s 'tu4) Z) (leaf first (s 'tu4) N1)))
							(into rest (ex '(m5) (leaf (pth 'anr 'anl 'anl) (n0 three) V V))))))))
					(into rest (ex '(n3 x3 y3 o3) (into rest (alts (leaf first N2 V V) (leaf first (s 'tu2) V V))))))))
				(ex '(o2 n2 x2 y2) (leaf (item 'anr 0 5) N2 V V))))))))
		(theorem F pub bwd_famMemory ((M S O K E T class) (g c v l b r set)) #"bwd_at S O K g c v l b r -> w32_memoryStep M S E T -> bwd_fam u1 O"
			(named `(exp ,(ex '(i1 g1 k1 v1 l1 b1 r1 m1 a1 h1 j1 t1 c1 w1) (fetched (item 'anr 0 7) (item 'anr 5 7) (alts
				(into rest (ex '(n2 k2 s2 o2 a2 x2 d2) (leaf (item 'anr 0 6) Z V V V V V)))
				(ex '(n2 k2 o2 a2 x2 y2 d2) (leaf (item 'anr 0 7) N1 V V V V))
				(leaf first N4 Z)
				(leaf first (s 'tu4) Z)
				(leaf first N2 Z)
				(leaf (item 'anr 0 3) (s 'tu2) Z)))))))
		(theorem F pub bwd_famVariable ((M S O K E T class) (g c v l b r set)) #"bwd_at S O K g c v l b r -> w32_variableStep M S E T -> bwd_fam (Tb1 u1) O"
			(named `(exp ,(ex '(i1 g1 k1 v1 l1 b1 r1 w1 d1 h1) (fetched (item 'anr 0 4) (item 'anr 2 4) (alts
				(into rest (alts (leafV first Z Z) (ex '(a2) (leafV first N1 V))))
				(into rest (ex '(j2 n2 x2) (into rest (alts
					(leafV (item 'anr 0 3) N2 V)
					(ex '(y2) (into rest (alts (leafV first (s 'tu2) V) (leafV first N4 V))))))))
				(into rest (ex '(m2 j2 t2 z2) (into (item 'anr 1 3) (ex '(j3 m3 n3 x3) (into rest (alts
					(leafV (item 'anr 0 3) (s 'tu4) V)
					(leafV (item 'anr 0 3) (n0 three) V)))))))))))))
		(theorem F pub bwd_famControl ((M S O K E T class) (g c v l b r set)) #"bwd_at S O K g c v l b r -> w32_controlStep M S E T -> bwd_fam u2 O"
			(named `(exp ,(ex '(g1 v1 l1 b1 r1) (alts
				`(sylc bwd_notEnd anl ,(item 'anr 0 3))
				(ex '(i1 k1) (fetched first rest (alts
					(leaf first Z Z)
					(into rest (alts
						(leaf first N1 Z)
						(ex '(y1 c1) (alts
							(leaf first N2 V V)
							(leaf first (s 'tu2) V V)
							(ex '(d1 x1) (leaf (item 'anr 0 3) N4 V V V))))
						(ex '(d1) (alts
							(leaf first (s 'tu4) V)
							(ex '(x1) (into rest (alts
								(leaf first (n0 three) V)
								(ex '(j1 y1) (leaf (item 'anr 0 3) (n1 three) V V)))))))))))))))))
		(theorem F pub bwd_famCall ((M S O K E T class) (g c v l b r set)) #"bwd_at S O K g c v l b r -> w32_callStep M S E T -> bwd_fam u4 O"
			(named `(exp ,(ex '(o1 g1 k1 v1 l1 b1 r1 h1) (fetched first rest (alts
				(ex '(i1) (into (item 'anr 0 3) (alts (leaf first Z V) (leaf first N2 V))))
				(ex '(j1 x1 z1) (into (item 'anr 0 4) (alts (leaf first N1 V) (leaf first (s 'tu2) V))))))))))
		(theorem F pub bwd_famReturn ((M S O K E T class) (g c v l b r set)) #"bwd_at S O K g c v l b r -> w32_returnStep M S E T -> O = w32_return"
			(named `(exp ,(into rest (ex '(a1 g1 r1) (into first (ex '(v2 l2 b2 w2) (alts
				`(sylc (bwd_notEndBy (xOneSet (xSetP ,N1 ,V))) anl ,(item 'anr 0 4))
				(ex '(i2 k2) `(!! opsUse i3 (La1i (xSetP ,N2 (xSetP (xSetN tu8) ,Z))) (mEqTrd
					(opsSym (sylc bwd_atOp ,(pth 'anl 'anl) (mpbird
						(Lsyl congr_w32_fetch (iand ,same (iand anr ,(foldr (λ (_ p) `(iand ,same ,p)) same (iota 0 1 5)))))
						(Lsyl ,(item 'anr 0 5) anl)))) anr)))))))))))

		(theorem F bwd_famNe ((M N O class) (Q wff) (m #"xSet M") (n #"xSet N") (ne #"~ M = N")) #"bwd_fam M O -> bwd_fam N O -> Q"
			`(exp ,(ex '(z1) `(Lsyl ,(ex '(y1) `(xTag m n ne anr anl)) (iand anr anl)))))
		# a state of another kind
		(theorem F bwd_notHost ((M H S E T class) (g c v l b r set) (Q wff)) #"S = w32_run g c v l b r -> w32_hostStep M H S E T -> Q"
			(named `(exp ,(ex '(i1 p1 w1 a1 o1 b1 d1 g1 r1 c1 x1) `(xTag ,Z ,N1 ,(ne 0 1) anl ,(item 'anr 0 5))))))
		(theorem F bwd_notBoot ((M S E T class) (g c v l b r set) (Q wff)) #"S = w32_run g c v l b r -> w32_bootStep M S E T -> Q"
			(let ((lf (λ (p) `(xTag ,Z ,N2 ,(ne 0 2) anl ,p))))
				(named `(exp ,(ex '(p1 g1) (alts (lf (item 'anr 0 4)) (ex '(l1 d1) (lf first)) (ex '(d1) (lf first))))))))
		(theorem F bwd_notDone ((S E T class) (g c v l b r set) (Q wff)) #"S = w32_run g c v l b r -> w32_doneStep S E T -> Q"
			`(exp ,(ex '(a1) `(xTag ,Z ,(n1 'tu1) ,(ne 0 3) anl (mEqTrd ,(item 'anr 0 3) (La1i (ax_mp mEqId (ax_mp (Tsucb0 tu1) xPairEq))))))))

		(define families `((bwd_famNumeric 0 ,Z) (bwd_famMemory 1 ,N1) (bwd_famVariable 3 ,(n1 'tu1)) (bwd_famControl 2 ,N2) (bwd_famCall 4 ,N4)))
		(define (set-of n) (caddr (car (keep (λ (f) (= (cadr f) n)) families))))
		# a step by family N, where AT and FAM lead to the facts of the state and RET refutes a return
		(define (step-of n at fam ret)
			(let ((run `(Lsyl anl ,at)))
				`(exp ,(into rest (apply alts (append
					(map (λ (f)
						(if (= (cadr f) n) 'anr `(sylc (bwd_famNe ,(set-of n) ,(caddr f) ,(ne n (cadr f))) ,fam (sylc ,(car f) ,at anr)))) families)
					(list ret `(sylc bwd_notHost ,run anr) `(sylc bwd_notBoot ,run anr) `(sylc bwd_notDone ,run anr))))))))
		(define (step-by n)
			(let ((at (pth 'anl 'anl)) (fam (pth 'anl 'anr)))
				(step-of n at fam `(sylc (bwd_famNe ,(set-of n) ,N2 ,(ne n 2)) ,fam
					(Lsyl (bwd_famI (xSetP (xSetN tu8) ,Z)) (iand (opsSym (sylc bwd_famReturn ,at anr)) ,same))))))
		(theorem F pub bwd_stepNumeric ((M H S O K E T class) (g c v l b r set))
			#"bwd_at S O K g c v l b r /\ bwd_fam mz O -> w32_step M H S E T -> w32_numericStep M S E T" (step-by 0))
		(theorem F pub bwd_stepMemory ((M H S O K E T class) (g c v l b r set))
			#"bwd_at S O K g c v l b r /\ bwd_fam u1 O -> w32_step M H S E T -> w32_memoryStep M S E T" (step-by 1))
		(theorem F pub bwd_stepVariable ((M H S O K E T class) (g c v l b r set))
			#"bwd_at S O K g c v l b r /\ bwd_fam (Tb1 u1) O -> w32_step M H S E T -> w32_variableStep M S E T" (step-by 3))
		(theorem F pub bwd_stepControl ((M H S O K E T class) (g c v l b r set))
			#"(bwd_at S O K g c v l b r /\ bwd_fam u2 O) /\ ~ O = w32_return -> w32_step M H S E T -> w32_controlStep M S E T"
			(let ((at (pth 'anl 'anl 'anl)))
				(step-of 2 at (pth 'anl 'anl 'anr) `(sylc absurd ,(pth 'anl 'anr) (sylc bwd_famReturn ,at anr)))))
		(theorem F pub bwd_stepCall ((M H S O K E T class) (g c v l b r set))
			#"bwd_at S O K g c v l b r /\ bwd_fam u4 O -> w32_step M H S E T -> w32_callStep M S E T" (step-by 4))))
