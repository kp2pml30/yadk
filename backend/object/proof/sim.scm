# A simulation where 1 step of the input is several of the output, all but the last with no other step than the silent one
(define-library (backend object proof sim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend amd64-bootstrap proof sim refines) F) backend/amd64-bootstrap/proof/sim/refines:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/sim"))
		(import-unit F backend/amd64-bootstrap/proof/sim/refines:F)
		(define sets '(Lsyl (bi2i mSetEq)))
		(define (eq-of p) (append sets (list p)))
		# BODY in the context with P added, whose E. take NAMES
		(define (uses names p body)
			(list 'Lmpd p (list 'Lcom12 (foldr (λ (x k) (list '!! 'eex x k)) (list 'Lcom12 (list 'exp body)) names))))

		# a case of a disjunction whose E. takes X, so that the context does not have it
		(define (case-ex x body) (list 'Lcom12 (list '!! 'eex x (list 'Lcom12 (list 'exp body)))))

		(theorem F obl_elL((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(ibid xElL (Lsyl xElL (opsSym Lid))))
		(def F obl_det ((S class) (dummy x y t set)) class
			#"relationClass x y (pr x (pr mz y) e. S /\ A. t (pr x t e. S -> t = pr mz y))")
		(def F obl_runs ((S class) (a b set) (dummy n set)) wff #"E. n foldVal a (obl_det S) n b")
		(theorem F obl_detAt ((S class) (a b set) (bound t set))
			#"iterEdge a b (obl_det S) <-> pr a (pr mz b) e. S /\ A. t (pr a t e. S -> t = pr mz b)"
			(let ((x (eq-of 'anl)) (y (eq-of 'anr)))
				`(!! relationAt x y @ exp @ aneqd (Lsyl obl_elL (sylc xPairEq ,x (Lsyl xEq2 ,y)))
					(!! aleqd t @ imeqd (Lsyl obl_elL (Lsyl xEq1 ,x)) (Lsyl Teqeq2 (Lsyl xEq2 ,y))))))
		(theorem F pub obl_runs0 ((S class) (a b set)) #"b = a -> obl_runs S a b"
			'(!! opsUse e (La1i emptySet) @ Lsyl (!! iex e) @ mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) anl)) (Lsyl foldZero anr)))
		(theorem F obl_snocB ((S class) (a set) (bound b c set)) #"obl_runs S a b /\ iterEdge b c (obl_det S) -> obl_runs S a c"
			`(!! opsUse n anl @ !! opsUse m (La1i successorExists) @ Lsyl (!! iex m)
				(Lmpd ,(snd (up 2)) (sylc foldSucc ,(at 2 1) ,(at 2 2)))))
		(theorem F obl_snoc ((S class) (a b c set)) #"obl_runs S a b /\ iterEdge b c (obl_det S) -> obl_runs S a c"
			(let ((v '(Lsyl (bi1i mSetEq) anlr)) (w '(Lsyl (bi1i mSetEq) anr)))
				`(!! opsUse v (La1i xSetS) @ !! opsUse w (La1i xSetS) @ mpbid (Lsyl (!! exeqd n foldR) ,w)
					(Lsyl (!! obl_snocB v w) @ iand (mpbird (Lsyl (!! exeqd n foldR) ,v) ,(fst (up 2)))
						(mpbird (Lsyl edgeL ,v) (mpbird (Lsyl edgeR ,w) ,(snd (up 2))))))))

		# The states that `a` goes to
		(def F local obl_from ((S class) (a set) (dummy v set)) class #"{v | obl_runs S a v}")
		(theorem F obl_fromAt ((S class) (a b set)) #"b ec. obl_from S a <-> obl_runs S a b" '(!! mBeta x (!! exeqd n foldR)))
		(theorem F obl_fromStep ((G wff) (S class) (a v w set))
			#"(G /\ v ec. obl_from S a) /\ iterEdge v w (obl_det S) -> w ec. obl_from S a"
			'(Lsyl (bi2i obl_fromAt) (Lsyl obl_snoc (iand (Lsyl (bi1i obl_fromAt) anlr) anr))))
		(theorem F pub obl_runsTrans ((S class) (a b c set)) #"obl_runs S a b -> obl_runs S b c -> obl_runs S a c"
			'(exp @ !! opsUse n anr @ Lsyl (bi1i obl_fromAt) @ Lsyl (!! xReach v w obl_fromStep)
				(iand (iand (La1i tru) (Lsyl (bi2i obl_fromAt) anll)) anr)))
		(theorem F pub obl_runsStep ((S class) (a b c set) (bound t set))
			#"pr a (pr mz b) e. S /\ A. t (pr a t e. S -> t = pr mz b) -> obl_runs S b c -> obl_runs S a c"
			'(Lsyl obl_runsTrans @ Lsyl obl_snoc @ iand (Lsyl obl_runs0 (La1i mEqId)) (bi2i (!! obl_detAt t))))

		# The 1st step of a run
		(def F local obl_heads ((S class) (a set) (dummy v d set)) class #"{v | a = v \/ E. d (iterEdge a d (obl_det S) /\ obl_runs S d v)}")
		(theorem F obl_headsAt ((S class) (a b set) (bound d set))
			#"b ec. obl_heads S a <-> a = b \/ E. d (iterEdge a d (obl_det S) /\ obl_runs S d b)"
			'(!! mBeta x (oreqd (Lsyl Teqeq2 (bi2i mSetEq)) (!! exeqd d (aneq2d (!! exeqd n foldR))))))
		(theorem F obl_headsGo ((S class) (a v w set) (bound d set))
			#"iterEdge v w (obl_det S) -> E. d (iterEdge a d (obl_det S) /\ obl_runs S d v) -> E. d (iterEdge a d (obl_det S) /\ obl_runs S d w)"
			'(!! eximd d @ anim2d @ exp @ Lsyl obl_snoc (iand anr anl)))
		(theorem F obl_headsStep ((G wff) (S class) (a v w set))
			#"(G /\ v ec. obl_heads S a) /\ iterEdge v w (obl_det S) -> w ec. obl_heads S a"
			`(Lsyl (bi2i (!! obl_headsAt d)) @ Lmpd (Lsyl (bi1i (!! obl_headsAt d)) anlr) @ eord
				(exp @ orrd @ !! xPut d xSetS @ iand
					(mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) anlr)) ,(pth 'anl 'anl 'anr)))
					(Lsyl obl_runs0 (opsSym anr)))
				(syl6 orr (Lsyl (!! obl_headsGo d) anr))))
		(theorem F obl_runsHead ((S class) (a b set) (bound d set))
			#"obl_runs S a b -> a = b \/ E. d (iterEdge a d (obl_det S) /\ obl_runs S d b)"
			'(!! opsUse n Lid @ Lsyl (bi1i (!! obl_headsAt d)) @ Lsyl (!! xReach v w obl_headsStep)
				(iand (iand (La1i tru) (Lsyl (bi2i (!! obl_headsAt d)) (orld (La1i mEqId)))) anr)))

		# In such a state the only step is the silent one
		(theorem F obl_detOnly ((S class) (a b c e set)) #"iterEdge a b (obl_det S) /\ pr a (pr e c) e. S -> e = mz /\ c = b"
			`(!! opsUse t (La1i (xSetP xSetS xSetS)) @ xInjD xSetS xSetS (xSetN pZeroNat) xSetS
				(mEqTrd (opsSym anr)
					(Lmpd (sylc xElL (Lsyl xEq2 (opsSym anr)) anlr)
						(Lsyl (!! eal t) (Lsyl anr (Lsyl (bi1i (!! obl_detAt t)) anll)))))))
		(theorem F obl_canStep ((S class) (a set) (bound p set)) #"E. p pr a p e. S -> ~ run_ub S a"
			'(Lsyl (ax_mp anr con3) notnot1))
		(theorem F obl_detNoUb ((S class) (a b set)) #"iterEdge a b (obl_det S) -> ~ run_ub S a"
			'(Lsyl (!! obl_canStep p) (!! xPut p (xSetP (xSetN pZeroNat) xSetS)
				(Lmpd (Lsyl anl (Lsyl (bi1i (!! obl_detAt t)) anl)) (Lsyl xElL (Lsyl xEq2 (opsSym anr)))))))

		(def F obl_expand ((S R class) (dummy c b a set)) class #"relationClass c b (E. a (obl_runs S c a /\ pr a b e. R))")
		(theorem F obl_expandAt ((S R class) (c b set) (bound a set)) #"pr c b e. obl_expand S R <-> E. a (obl_runs S c a /\ pr a b e. R)"
			`(bitr (bicom xEdge) (!! relationAt x y @ exp @ !! exeqd a @ aneqd
				(Lsyl (!! exeqd n foldInit) anl) (Lsyl obl_elL (Lsyl xEq2 ,(eq-of 'anr))))))
		(theorem F obl_expandUb ((G wff) (S1 S2 R class) (bound a b c set) (hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b"))
			#"G -> pr c b e. obl_expand S1 R -> run_ub S1 c -> run_ub S2 b"
			`(exp @ exp
				,(uses '(a) '(Lsyl (bi1i (!! obl_expandAt a)) anlr)
					`(Lmpd (Lsyl (!! obl_runsHead d) anrl) @ eord
						(exp (Lmpd (mpbid (Lsyl abpS_ubCong anr) ,(pth 'anl 'anl 'anr)) (sylc hu ,(fst (fst (up 2))) ,(pth 'anl 'anr 'anr))))
						,(case-ex 'd `(sylc absurd (Lsyl obl_detNoUb anrl) ,(pth 'anl 'anl 'anr)))))))
		(theorem F obl_expandStep ((G wff) (S1 S2 R class) (bound a b c d e m set)
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> e = mz /\ pr c b e. obl_expand S1 R \/ E. d (pr b (pr e d) e. S2 /\ pr c d e. obl_expand S1 R) \/ run_ub S2 b"))
			#"G -> pr m b e. obl_expand S1 R -> pr m (pr e c) e. S1 -> e = mz /\ pr c b e. obl_expand S1 R \/ E. d (pr b (pr e d) e. S2 /\ pr c d e. obl_expand S1 R) \/ run_ub S2 b"
			`(exp @ exp
				,(uses '(a) '(Lsyl (bi1i (!! obl_expandAt a)) anlr)
					`(Lmpd (Lsyl (!! obl_runsHead q) anrl) @ eord
						(exp (Lmpd (sylc xElL (Lsyl xEq1 anr) ,(pth 'anl 'anl 'anr)) (sylc hs ,(fst (fst (up 2))) ,(pth 'anl 'anr 'anr))))
						,(case-ex 'q
							(let ((only `(Lsyl obl_detOnly (iand anrl ,(snd (up 2))))))
								`(orld @ orld @ iand ,(fst only)
									(Lsyl (bi2i (!! obl_expandAt a)) (Lsyl (!! iex a) (iand
										(mpbird (Lsyl (!! exeqd n foldInit) (Lsyl (bi1i mSetEq) ,(snd only))) anrr) ,(pth 'anl 'anr 'anr)))))))))))
		(theorem F pub obl_simRefines ((G wff) (I1 S1 I2 S2 R class) (bound a b c d e m set)
				(st #"G -> E. b b ec. I2 -> E. a a ec. I1")
				(hi #"G -> a ec. I1 -> E. b (b ec. I2 /\ pr a b e. obl_expand S1 R)")
				(hu #"G -> pr m b e. R -> run_ub S1 m -> run_ub S2 b")
				(hs #"G -> pr m b e. R -> pr m (pr e c) e. S1 -> e = mz /\ pr c b e. obl_expand S1 R \/ E. d (pr b (pr e d) e. S2 /\ pr c d e. obl_expand S1 R) \/ run_ub S2 b"))
			#"G -> refines (traces I1 S1) (traces I2 S2)"
			'(abp_simRefines st hi (!! obl_expandUb m b a hu) (!! obl_expandStep m b c d e a hs)))))
