# The body at work as records: what `lra_plug` fills is what is not written yet
(define-library (frontend lisp reader proof works)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp reader proof rounds) ruled with-class in-class)
		(prefix (only (frontend lisp reader proof carried) F) frontend/lisp/reader/proof/carried:)
		(prefix (only (frontend lisp reader proof ways) F) frontend/lisp/reader/proof/ways:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/works"))
		(import-unit F frontend/lisp/reader/proof/carried:F)
		(import-unit F frontend/lisp/reader/proof/ways:F)
		(define branches "blv_record M v (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x mz mz mz) mz w")
		(define rows
			(str "y = pr mz (pr W (pr N mz)) \\/ "
				#"E. o E. f E. v E. w E. n E. k ((pr o (pr v (pr n k)) e. i /\ blv_lispOp M C L n v f w) /\ y = pr (lra_let n f o) (pr w (pr (ms n) k))) \/ "
				#"E. o E. x E. v E. w E. n E. k ((pr o (pr v (pr n k)) e. i /\ " branches #") /\ y = pr (lra_one x o) (pr w (pr n (pr n k)))) \/ "
				#"E. o E. x E. v E. w E. n E. k E. j E. e (((pr o (pr v (pr n k)) e. i /\ " branches #") /\ blv_code M C L w n j e) /\ y = pr (lra_two x j o) (pr e (pr n k)))"))
		(def F lrl_workRule ((M C L W N class) (dummy i y o f v w n k x j e set)) class (str "relationClass i y (" rows ")"))
		(def F lrl_work ((M C L W N O V H K class)) wff "sx_ind (lrl_workRule M C L W N) (pr O (pr V (pr H K)))")
		(def F local lrlWorkEdge ((M C L W N class) (i y set) (dummy o f v w n k x j e set)) wff rows)
		(define opaque '(blv_lispOp blv_record blv_code))
		(define same '(same lrlOpC lrlRecordAllC lrlCodeC))
		(define (decided . more) `(:steps (by decide ,@opaque ,@more ,same)))
		(define F (ruled F "lrlWork" '((M C L W N class)) "lrlWorkEdge" "lrl_workRule" opaque (cdr same) 'd1 'd2 'd3 'd4 'd5 'd6 'd7 'd8 'd9))

		# -- The 4 rows
		(define (step facts out) (str "((((" facts #" /\ r = pr o (pr v (pr h k))) /\ z = pr o (pr v (pr h k))) /\ y = " out #") /\ r es. i) /\ z es. i -> lrlWorkEdge M C L w n i y"))
		(define (row facts out) (str facts #" /\ lrl_work M C L w n o v h k -> lrl_work M C L w n " out))
		(theorem F lrlWorkNoneStep ((M C L class) (w n y i set)) "y = pr mz (pr w (pr n mz)) -> lrlWorkEdge M C L w n i y" (decided))
		(theorem F lrlWorkNone ((M C L class) (w n set)) "T. -> lrl_work M C L w n mz w n mz"
			`(Lsyl (!! lpiLeaf y1 i1 (Lsyl (bi2i lrlWorkAt) (Lsyl lrlWorkNoneStep anr))) (iand Lid (La1i ,(tset '(0 w n . 0))))))
		(define ops #"(blv_lispOp M C L h v f e /\ m = ms h)")
		(theorem F lrlWorkLetStep ((M C L class) (w n o f v e h k m r z y i set)) (step ops "pr (lra_let h f o) (pr e (pr m k))") (decided))
		(theorem F lrlWorkLet ((M C L class) (w n o f v e h k m set)) (row ops "(lra_let h f o) e m k")
			(close-1 'lrlWorkAt 'lrlWorkLetStep '((1 (h . f) . o) e m . k) 'anl 'anr))
		(define ones "blv_record M v (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x mz mz mz) mz e")
		(theorem F lrlWorkOneStep ((M C L class) (w n o x v e h k r z y i set)) (step ones "pr (lra_one x o) (pr e (pr h (pr h k)))") (decided))
		(theorem F lrlWorkOne ((M C L class) (w n o x v e h k set)) (row ones "(lra_one x o) e h (pr h k)")
			(close-1 'lrlWorkAt 'lrlWorkOneStep '((2 x . o) e h h . k) 'anl 'anr))
		(define twos (str "(" ones #" /\ blv_code M C L e h j b)"))
		(theorem F lrlWorkTwoStep ((M C L class) (w n o x j v e b h k r z y i set)) (step twos "pr (lra_two x j o) (pr b (pr h k))") (decided))
		(theorem F lrlWorkTwo ((M C L class) (w n o x j v e b h k set)) (row twos "(lra_two x j o) b h k")
			(close-1 'lrlWorkAt 'lrlWorkTwoStep '((3 x j . o) b h . k) 'anl 'anr))

		# -- A body in the hole gives the whole body, or the next hole
		(def F lrl_worked ((M C L W N K P E class) (dummy q x j o h k set)) wff
			(flat #"E. q (P = lra_got q /\ (K = mz /\ blv_code M C L W N q E)) \/
				E. x E. j E. o E. h E. k (P = lra_two x j o /\ (K = pr h k /\ lrl_work M C L W N (lra_two x j o) E h k))"))
		(theorem F lrlWorkC ((M C L W N O V H K A B D E class)) #"O = A /\ (V = B /\ (H = D /\ K = E)) -> (lrl_work M C L W N O V H K <-> lrl_work M C L W N A B D E)" (proof (by congr)))
		(theorem F lrlWorkedGot ((M C L class) (w n j e p set)) #"p = lra_got j /\ blv_code M C L w n j e -> lrl_worked M C L w n mz p e"
			'(:steps (by decide lrl_worked lrl_work blv_code (same lrlWorkC lrlCodeC))))
		(theorem F lrlWorkedTwo ((M C L class) (w n x j o h k l e p set))
			#"(p = lra_two x j o /\ l = pr h k) /\ lrl_work M C L w n (lra_two x j o) e h k -> lrl_worked M C L w n l p e"
			'(:steps (by decide lrl_worked lrl_work blv_code (same lrlWorkC lrlCodeC))))
		(theorem F lrlWorkedC ((M C L W N K P E A class)) "K = A -> (lrl_worked M C L W N K P E <-> lrl_worked M C L W N A P E)" (proof (by congr)))
		(def F local lrlFills ((M C L W N O V H K J E P class)) wff #"blv_code M C L V H J E /\ lra_plug O J P -> lrl_worked M C L W N K P E")
		(def F local lrlFillsEach ((M C L W N O V H K class) (dummy j2 e2 p2 set)) wff "A. j2 A. e2 A. p2 lrlFills M C L W N O V H K j2 e2 p2")
		(def F local lrlHolds ((M C L W N O V H K class)) wff #"lrl_work M C L W N O V H K /\ lrlFillsEach M C L W N O V H K")
		(theorem F lrlFillsC ((M C L W N O V H K J E P A B D class)) #"J = A /\ (E = B /\ P = D) -> (lrlFills M C L W N O V H K J E P <-> lrlFills M C L W N O V H K A B D)" (proof (by congr)))
		(theorem F lrlHoldsC ((M C L W N O V H K A B D E class)) #"O = A /\ (V = B /\ (H = D /\ K = E)) -> (lrlHolds M C L W N O V H K <-> lrlHolds M C L W N A B D E)" (proof (by congr)))
		(theorem F lrlFillsAll ((M C L W N O V H K class) (j e p set)) "lrlFillsEach M C L W N O V H K -> lrlFills M C L W N O V H K j e p"
			(use-all '(j1 e1 p1) '(j e p) 'lrlFillsC))
		(theorem F lrlHoldsUse ((M C L W N class) (o v h k j e p set))
			#"lrlHolds M C L W N o v h k /\ (blv_code M C L v h j e /\ lra_plug o j p) -> lrl_worked M C L W N k p e"
			`(Lmpd anr (Lsyl lrlFillsAll ,(snd 'anl))))
		(define F ((over-classes '(M C L W N)) F '(lrlHoldsUse (O V H K J E P)
			"lrlHolds M C L W N O V H K /\\ (blv_code M C L V H J E /\\ lra_plug O J P) -> lrl_worked M C L W N K P E")))
		(define (holds facts out) (str facts #" /\ lrlHolds M C L w n o v h k -> lrlHolds M C L w n " out))
		(define (each-fill p) `(!! iald j2 (!! iald e2 (!! iald p2 (exp ,p)))))
		(define (use tree) `(lrlHoldsUseAt ,@(map tset (list 'o 'v 'h 'k tree 'e2 'p2))))
		(theorem F lrlHoldsNone ((M C L class) (w n set)) "T. -> lrlHolds M C L w n mz w n mz"
			`(iand lrlWorkNone ,(each-fill `(Lsyl lrlWorkedGot (iand (Lsyl (lraPlugHoleAt xSetS xSetS) ,(snd 'anr)) ,(fst 'anr))))))
		(theorem F lrlHoldsLet ((M C L class) (w n o f v e h k m set)) (holds ops "(lra_let h f o) e m k")
			`(iand (Lsyl lrlWorkLet (iand anl ,(fst 'anr)))
				,(each-fill `(Lsyl ,(use '(5 h f . j2)) (iand ,(snd 'anl) (iand
					(Lsyl lrlCodeLetOf (iand ,(fst 'anl) ,(fst 'anr))) (Lsyl (lraPlugLetAt ,@(map tset '(h f o j2 p2))) ,(snd 'anr))))))))
		(theorem F lrlHoldsOne ((M C L class) (w n o x v e h k set)) (holds ones "(lra_one x o) e h (pr h k)")
			`(iand (Lsyl lrlWorkOne (iand anl ,(fst 'anr)))
				,(each-fill `(!! opsUse l (La1i ,(tset '(h . k))) (mpbid (Lsyl lrlWorkedC anr) (Lsyl lrlWorkedTwo (iand
					(iand (Lsyl (lraPlugOneAt ,@(map tset '(x o j2 p2))) ,(down (snd 'anr))) anr)
					(Lsyl lrlWorkTwo (iand (iand ,(down (fst 'anl)) ,(down (fst 'anr))) ,(down (fst (snd 'anl))))))))))))
		(theorem F lrlHoldsTwo ((M C L class) (w n o x j v e b h k set)) (holds twos "(lra_two x j o) b h k")
			`(iand (Lsyl lrlWorkTwo (iand anl ,(fst 'anr)))
				,(each-fill `(Lsyl ,(use '(7 x j . j2)) (iand ,(snd 'anl) (iand
					(Lsyl lrlCodeBranch (iand ,(fst (fst 'anl)) (iand ,(snd (fst 'anl)) ,(fst 'anr))))
					(Lsyl (lraPlugTwoAt ,@(map tset '(x j o j2 p2))) ,(snd 'anr))))))))

		(define groups '((M C L class) (w n set)))
		(define tuple (λ (vs) (str "pr " (car vs) " (pr " (cadr vs) " (pr " (caddr vs) " " (car (cdddr vs)) "))")))
		(define claim (λ (vs) (fold (λ (s v) (str s " " v)) "lrlHolds M C L w n" vs)))
		(define F (with-class F "lrlWorks" groups '(o v h k) tuple '(o v h . k) claim))
		(theorem F lrlWorksKept ((M C L class) (w n i o v h k set) (bound z set))
			#"A. z (z es. i -> z ec. lrlWorksAll M C L w n) /\ pr o (pr v (pr h k)) e. i -> pr o (pr v (pr h k)) e. lrlWorksAll M C L w n" '(:steps (by decide lrlWorksAll)))
		# from the member (o v h k) = (a b c d), with trees A to D
		(define (same-parts is a b c d)
			(let ((all `(xInjD xSetS ,(tset '(v h . k)) ,(tset a) ,(tset (cons b (cons c d))) ,is)))
				(let ((behind `(xInjD xSetS ,(tset '(h . k)) ,(tset b) ,(tset (cons c d)) ,(snd all))))
					`(Lsyl lrlHoldsC (iand ,(fst all) (iand ,(fst behind) (xInjD xSetS xSetS ,(tset c) ,(tset d) ,(snd behind))))))))
		(theorem F lrlWorksStep ((M C L class) (w n i y o v h k set) (bound z set))
			#"(A. z (z es. i -> z ec. lrlWorksAll M C L w n) /\ lrlWorkEdge M C L w n i y) /\ y = pr o (pr v (pr h k)) -> lrlHolds M C L w n o v h k"
			(let* ((same (λ (is . trees) (apply same-parts (cons (tr (sym (snd 'anl)) is) trees))))
					(before (λ (member) `(Lsyl lrlWorksUse (Lsyl (!! lrlWorksKept z) (iand ,(fst (fst 'anl)) ,member)))))
					(facts (fst 'anr)))
				(open (snd 'anl)
					(list '() `(mpbird ,(same 'anr 0 'w 'n 0) (La1i (ax_mp tru lrlHoldsNone))))
					(list '(o1 f1 v1 w1 n1 k1) `(!! opsUse m (La1i smMsSet) (mpbird
						,(down (same (snd 'anr) '(1 (n1 . f1) . o1) 'w1 (the '(ms n1) 'smMsSet) 'k1))
						(mpbid (Lsyl lrlHoldsC (iand ,refl (iand ,refl (iand anr ,refl))))
							(Lsyl lrlHoldsLet (iand (iand ,(down (snd facts)) anr) ,(down (before (fst facts)))))))))
					(list '(o1 x1 v1 w1 n1 k1) `(mpbird ,(same (snd 'anr) '(2 x1 . o1) 'w1 'n1 '(n1 . k1)) (Lsyl lrlHoldsOne (iand ,(snd facts) ,(before (fst facts))))))
					(list '(o1 x1 v1 w1 n1 k1 j1 e1) `(mpbird ,(same (snd 'anr) '(3 x1 j1 . o1) 'e1 'n1 'k1)
						(Lsyl lrlHoldsTwo (iand (iand ,(snd (fst facts)) ,(snd facts)) ,(before (fst (fst facts))))))))))
		(define F (in-class F "lrlWorks" groups '(o v h k) tuple claim "lrl_workRule M C L w n" 'lrlWorkAt))
		(theorem F pub lrl_workFilled ((M C L class) (w n o v h k j e p set))
			#"lrl_work M C L w n o v h k /\ (blv_code M C L v h j e /\ lra_plug o j p) -> lrl_worked M C L w n k p e"
			'(Lsyl lrlHoldsUse (anim1 lrlWorksEach)))
))
