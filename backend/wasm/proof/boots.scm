# A state of the boot has only the steps of its phase
(define-library (backend wasm proof boots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth pS ne named)
		(only (backend wasm proof valtac) puts)
		(except (backend wasm proof tac) alone)
		(prefix (only (backend wasm proof facts) F) backend/wasm/proof/facts:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/boots"))
		(import-unit F backend/wasm/proof/facts:F)
		(define N1 (set-of 'u1))
		(define N2 (set-of 'u2))
		(define N3 (set-of '(Tb1 u1)))
		(define (alone k) `(ax_mp tru (exp ,k)))

		# -- The kinds of states

		(theorem F bwd_runKind ((S C B class) (g v l r set) (hc "xSet C") (hb "xSet B")) "S = w32_run g C v l B r -> bwd_fam mz S"
			`(!! xPut y ,(pS V 'hc V V 'hb V) (mEqTrd anl (sylc xPairEq ,same (opsSym anr)))))
		(theorem F bwd_fetchKind ((S O class) (g k v l b r set) (bound c set)) "w32_fetch S O g k v l b r -> bwd_fam mz S"
			`(!! eex c (Lsyl (bwd_runKind ,V ,V) ,(item 'Lid 0 3))))
		(theorem F bwd_bootKind ((S class) (q b set)) "S = w32_boot q b -> bwd_fam u2 S"
			`(!! xPut y ,(pS V V) (mEqTrd anl (sylc xPairEq ,same (opsSym anr)))))
		(define (fetch p) `(Lsyl bwd_fetchKind ,p))
		(define (run c b p) `(Lsyl (bwd_runKind ,c ,b) ,p))
		(theorem F bwd_kindNumeric ((M S E T class)) "w32_numericStep M S E T -> bwd_fam mz S"
			(named (alone (ex '(i1 g1 k1 v1 l1 b1 r1) (fetch first)))))
		(theorem F bwd_kindMemory ((M S E T class)) "w32_memoryStep M S E T -> bwd_fam mz S"
			(named (alone (ex '(i1 g1 k1 v1 l1 b1 r1 m1 a1 h1 j1 t1 c1 w1) (fetch (item 'anr 0 7))))))
		(theorem F bwd_kindVariable ((M S E T class)) "w32_variableStep M S E T -> bwd_fam mz S"
			(named (alone (ex '(i1 g1 k1 v1 l1 b1 r1 w1 d1 h1) (fetch (item 'anr 0 4))))))
		(theorem F bwd_kindControl ((M S E T class)) "w32_controlStep M S E T -> bwd_fam mz S"
			(named (alone (ex '(g1 v1 l1 b1 r1) (alts (run Z V (item 'anr 0 3)) (ex '(i1 k1) (fetch first)))))))
		(theorem F bwd_kindCall ((M S E T class)) "w32_callStep M S E T -> bwd_fam mz S"
			(named (alone (ex '(o1 g1 k1 v1 l1 b1 r1 h1) (fetch first)))))
		(theorem F bwd_anyLabel ((w set)) "xSet (bytes_one (w32_funcLabel w))" `(xOneSet (xSetP ,N1 ,V)))
		(theorem F bwd_kindReturn ((M S E T class)) "w32_returnStep M S E T -> bwd_fam mz S"
			(named (alone (into rest (ex '(a1 g1 r1) (into first (ex '(v2 l2 b2 w2) (alts (run Z 'bwd_anyLabel (item 'anr 0 4)) (ex '(i2 k2) (fetch (item 'anr 0 5)))))))))))
		(theorem F bwd_kindHost ((M H S E T class)) "w32_hostStep M H S E T -> bwd_fam u1 S"
			(named (alone (ex '(i1 p1 w1 a1 o1 b1 d1 g1 r1 c1 x1) `(!! xPut y ,(pS V (pS V V) V V (pS V V V) V) (mEqTrd (Lsyl ,(item 'anr 0 5) anl) (sylc xPairEq ,same (opsSym anr))))))))
		(theorem F bwd_kindDone ((S E T class)) "w32_doneStep S E T -> bwd_fam (Tb1 u1) S"
			(named (alone (ex '(a1) `(Lsyl (bwd_famV ,V) (iand ,same ,(item 'anr 0 3)))))))
		(theorem F bwd_stepBoot ((M H S E T class) (q b set)) "S = w32_boot q b -> w32_step M H S E T -> w32_bootStep M S E T"
			(let ((other (λ (n set kind) `(sylc (bwd_famNe ,N2 ,set ,(ne 2 n)) (Lsyl bwd_bootKind anl) (Lsyl ,kind anr)))))
				`(exp ,(into rest (alts
					(other 0 Z 'bwd_kindNumeric) (other 0 Z 'bwd_kindMemory) (other 0 Z 'bwd_kindVariable) (other 0 Z 'bwd_kindControl) (other 0 Z 'bwd_kindCall)
					(other 0 Z 'bwd_kindReturn) (other 1 N1 'bwd_kindHost) 'anr (other 3 N3 'bwd_kindDone))))))

		# -- The phases

		# from the fact P of the shape boot q b = boot p c to those of the parts
		(define (same-boot p b c) (parts-eq p (list N2 V b) (list N2 V c)))
		(define elems (pS Z V V V))
		(define data (pS N1 V V))
		(theorem F bwd_elemsX ((Q P G H L D class)) #"Q = P /\ G = H -> w32_boot P (w32_bootElems H L D) = w32_boot Q (w32_bootElems G L D)" (proof (by congr)))
		(define F (congr-lemmas F '((w32_bootElemStep 7 #t))))
		# the phase in S is not that in the step
		(define (no-phase p b c n) `(sylc absurd (La1i (xPairNe ,n)) ,(let ((e (nth (same-boot p b c) 2))) (if (eq? b Z) `(opsSym ,e) e))))
		(define (clash p b c m n x y) `(xTag ,m ,n ,(tag-ne (car x) (car y)) ,same ,(nth (same-boot p b c) 2)))
		(define nine (list V V V V V V V V V))
		(define module "M = w32_module y f t m v l d x a")
		(define flat-elems (list N2 V Z V V V))
		(define flat-data (list N2 V N1 V V))
		(define (old p) `(Lsyl ,p anl))
		(theorem F bwd_bootsX ((Q P G H L K D C class)) #"(Q = P /\ G = H) /\ (L = K /\ D = C) -> w32_boot Q (w32_bootElems G L D) = w32_boot P (w32_bootElems H K C)" (proof (by congr)))
		(theorem F bwd_elemsOf ((M T class) (p g y f t m v l d x a set) (bound y2 f2 t2 m2 v2 l2 d2 x2 a2 set))
			(string-append module #" /\ E. y2 E. f2 E. t2 E. m2 E. v2 E. l2 E. d2 E. x2 E. a2 (M = w32_module y2 f2 t2 m2 v2 l2 d2 x2 a2 /\ "
				"T = w32_boot p (w32_bootElems g l2 d2)) -> T = w32_boot p (w32_bootElems g l d)")
			(ex '(y2 f2 t2 m2 v2 l2 d2 x2 a2) (let ((parts (parts-eq `(mEqTrd (opsSym ,first) anl) nine nine)))
				`(mEqTrd ,rest (Lsyl bwd_bootsX (iand (iand ,same ,same) (iand ,(nth parts 5) ,(nth parts 6))))))))
		(theorem F bwd_bootAlloc ((M E T class) (q y f t m v l d x a set) (bound g set))
			(string-append module #" /\ w32_bootStep M (w32_boot q mz) E T -> E = mz /\ E. g (w32_allocStore M g /\ T = w32_boot q (w32_bootElems g l d))")
			(named (ex '(p1 g1) (alts
				`(iand ,(item 'anr 1 4)
					(!! xPut g ,V (iand (mpbird (Lsyl congr_w32_allocStore (iand ,same anr)) (Lsyl ,(item 'anr 2 4) anl))
						(mEqTrd ,(old `(Lsyl (!! bwd_elemsOf y2 f2 t2 m2 v2 l2 d2 x2 a2) (iand anl ,(item 'anr 3 4))))
							(Lsyl bwd_bootsX (iand (iand (opsSym ,(old (nth (same-boot (item 'anr 0 4) Z Z) 1))) (opsSym anr)) (iand ,same ,same)))))))
				(ex '(l2 d2) (no-phase first Z elems Z))
				(ex '(d2) (no-phase first Z data N1))))))
		(theorem F bwd_bootElemsE ((M E T class) (q g l d set))
			"w32_bootStep M (w32_boot q (w32_bootElems g l d)) E T -> w32_bootElemStep M q g l d E T"
			(named (alone (ex '(p1 g1) (alts
				(no-phase (item 'anr 0 4) elems Z Z)
				(ex '(l1 d1) (let ((es (parts-eq first flat-elems flat-elems)))
					`(mpbird (Lsyl congr_w32_bootElemStep ,(eqs same (nth es 1) (nth es 3) (nth es 4) (nth es 5) same same)) ,rest)))
				(ex '(d1) `(xTag ,Z ,N1 ,(ne 0 1) ,same ,(nth (same-boot first elems data) 2))))))))
		(theorem F bwd_bootDataE ((M E T class) (q g d set))
			"w32_bootStep M (w32_boot q (w32_bootData g d)) E T -> w32_bootDataStep M q g d E T"
			(named (alone (ex '(p1 g1) (alts
				(no-phase (item 'anr 0 4) data Z N1)
				(ex '(l1 d1) `(xTag ,N1 ,Z ,(ne 1 0) ,same ,(nth (same-boot first data elems) 2)))
				(ex '(d1) (let ((es (parts-eq first flat-data flat-data)))
					`(mpbird (Lsyl congr_w32_bootDataStep ,(eqs same (nth es 1) (nth es 3) (nth es 4) same same)) ,rest))))))))

		(define (putting names k) (foldr (λ (x k) `(!! xPut ,x ,V ,k)) k names))
		(theorem F bwd_bootAllocI ((M class) (q g y f t m v l d x a set))
			(string-append module #" /\ w32_allocStore M g -> w32_bootStep M (w32_boot q mz) mz (w32_boot q (w32_bootElems g l d))")
			(named (putting '(p1 g1) `(orld (orld(iand (iand (iand (opsSym ,(tuple-eq same 'anlr same)) ,same)
				(mpbird (Lsyl congr_w32_allocStore (iand ,same anr)) (Lsyl anr ,(up 2))))
				,(putting '(y1 f1 t1 m1 v1 l1 d1 x1 a1) `(iand (mEqTrd (Lsyl anl ,(up 11)) (opsSym ,(apply tuple-eq (map (λ (i) (at 11 i)) (iota 3 1 12)))))
					(Lsyl bwd_bootsX (iand (iand (opsSym ,(at 11 1)) (opsSym ,(at 11 2))) (iand (opsSym ,(at 11 8)) (opsSym ,(at 11 9)))))))))))))
		(theorem F bwd_bootElemsI ((M E T class) (q g l d set))
			"w32_bootElemStep M q g l d E T -> w32_bootStep M (w32_boot q (w32_bootElems g l d)) E T"
			(named (putting '(p1 g1) `(orld (orrd ,(putting '(l1 d1) `(iand (opsSym ,(tuple-eq same (at 4 1) same (at 4 2) (at 4 3) (at 4 4)))
				(mpbird (Lsyl congr_w32_bootElemStep ,(eqs same (at 4 1) (at 4 2) (at 4 3) (at 4 4) same same)) ,(up 4)))))))))
		(theorem F bwd_bootDataI ((M E T class) (q g d set))
			"w32_bootDataStep M q g d E T -> w32_bootStep M (w32_boot q (w32_bootData g d)) E T"
			(named (putting '(p1 g1) `(orrd,(putting '(d1) `(iand (opsSym ,(tuple-eq same (at 3 1) same (at 3 2) (at 3 3)))
				(mpbird (Lsyl congr_w32_bootDataStep ,(eqs same (at 3 1) (at 3 2) (at 3 3) same same)) ,(up 3))))))))
		(theorem F bwd_stepBootI ((M H S E T class) (q b set)) #"S = w32_boot q b /\ w32_bootStep M S E T -> w32_step M H S E T"
			`(iand (mtbird (Lsyl Teqeq1 anl) (La1i (xPairNe ,N2))) (orld (orrd anr))))

		# -- The store at first

		(define sized "M = w32_module y f (w32_some n) (w32_limits l h) v e d x a")
		(define sized-sets (list V V (pS Z V) (pS V V) V V V V V))
		(define (rep n) (string-append "seq_rep mz " n))
		(theorem F bwd_repX ((N K class)) "N = K -> seq_rep mz (pMul N u10000) = seq_rep mz (pMul K u10000)" (proof (by congr)))
		(theorem F bwd_repN ((N K class)) "N = K -> seq_rep mz N = seq_rep mz K" (proof (by congr)))
		(theorem F bwd_memoryIs ((m b l h set) (bound i j set))
			#"m = w32_limits l h /\ (m = mz /\ b = mz \/ E. i E. j (m = w32_limits i j /\ w32_limitsOk i j /\ b = seq_rep mz (pMul i u10000))) -> b = seq_rep mz (pMul l u10000)"
			(alts
				`(sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym anl) ,(pth 'anr 'anl)))
				(ex '(i j) `(mEqTrd ,(item 'anr 2 3) (Lsyl bwd_repX ,(nth (parts-eq `(mEqTrd (opsSym ,(item 'anr 0 3)) anl) (list V V) (list V V)) 0))))))
		(theorem F bwd_cellsAre ((t r n set) (bound i set))
			#"t = w32_some n /\ (t = mz /\ r = mz \/ E. i (t = w32_some i /\ yb_bits u20 i /\ r = seq_rep mz i)) -> r = seq_rep mz n"
			(alts
				`(sylc absurd (La1i (xPairNe ,Z)) (mEqTrd (opsSym anl) ,(pth 'anr 'anl)))
				(ex '(i) `(mEqTrd ,(item 'anr 2 3) (Lsyl bwd_repN ,(nth (parts-eq `(mEqTrd (opsSym ,(item 'anr 0 3)) anl) (list Z V) (list Z V)) 1))))))
		(theorem F bwd_allocIs ((M G class) (y f n l h v e d x a set))
			(string-append sized " /\\ w32_allocStore M G -> G = w32_store (seq_rep mz (pMul l u10000)) (seq_rep mz n) v")
			(named (ex '(y2 f2 t2 m2 v2 e2 d2 x2 a2 b2 r2)
				(let ((parts (parts-eq `(mEqTrd (opsSym ,(item 'anr 0 4)) anl) nine sized-sets)))
					`(mEqTrd ,(item 'anr 1 4) ,(tuple-eq
						`(Lsyl bwd_memoryIs (iand ,(nth parts 3) ,(item 'anr 2 4)))
						`(Lsyl bwd_cellsAre (iand ,(nth parts 2) ,(item 'anr 3 4)))
						(nth parts 4)))))))
		(theorem F bwd_allocI ((M class) (y f n l h v e d x a g b r set))
			(string-append "((" sized #" /\ g = w32_store b r v) /\ (w32_limitsOk l h /\ yb_bits u20 n)) /\ (b = seq_rep mz (pMul l u10000) /\ r = seq_rep mz n) -> w32_allocStore M g")
			(named (puts `((y1 (La1i ,V)) (f1 (La1i ,V)) (t1 (La1i ,(pS Z V))) (m1 (La1i ,(pS V V))) (v1 (La1i ,V)) (e1 (La1i ,V)) (d1 (La1i ,V)) (x1 (La1i ,V)) (a1 (La1i ,V))
					(b1 (La1i ,V)) (r1 (La1i ,V)))
				(λ (lf _) `(iand (iand (iand
					,(lf '(= V (w32_module y1 f1 t1 m1 v1 e1 d1 x1 a1)) (pth 'anl 'anl 'anl)) ,(lf '(= V (w32_store b1 r1 v1)) (pth 'anl 'anl 'anr)))
					(orrd (!! xPut l1 ,V (!! xPut h1 ,V (iand (iand
						(mEqTrd ,(at 13 4) (opsSym ,(tuple-eq 'anlr 'anr))) (mpbird (Lsyl congr_w32_limitsOk (iand anlr anr)) ,(pth (up 13) 'anl 'anr 'anl)))
						(mEqTrd ,(at 13 10) (mEqTrd ,(pth (up 13) 'anr 'anl) (Lsyl bwd_repX (opsSym anlr)))))))))
					(orrd (!! xPut k1 ,V (iand (iand
						(mEqTrd ,(at 12 3) (opsSym ,(tuple-eq same 'anr))) (mpbird (Lsyl xBits (iand ,same anr)) ,(pth (up 12) 'anl 'anr 'anr)))
						(mEqTrd ,(at 12 11) (mEqTrd ,(pth (up 12) 'anr 'anr) (Lsyl bwd_repN (opsSym anr))))))))))))
	))
