# What steps of 1 premise reach from a start
(define-library (frontend lisp reader proof trails)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(prefix (only (frontend lisp reader proof works) F) frontend/lisp/reader/proof/works:)
		(prefix (only (frontend sx source forms) F) frontend/sx/source/forms:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/trails"))
		(import-unit F frontend/lisp/reader/proof/works:F)
		(import-unit F frontend/sx/source/forms:F)
		(define rows #"y = O \/ E. t (t e. i /\ iterEdge t y R)")
		(def F lrl_trailRule ((O R class) (dummy i y t set)) class (str "relationClass i y (" rows ")"))
		(def F local lrlTrailEdge ((O R class) (i y set) (dummy t set)) wff rows)
		(def F lrl_trail ((O R X class)) wff "sx_ind (lrl_trailRule O R) X")
		(theorem F lrlTrailStepC ((R class) (t s y x set)) #"t = s /\ y = x -> (iterEdge t y R <-> iterEdge s x R)"
			'(sylc coordEq (Lsyl (bi1i mSetEq) anl) (Lsyl (bi1i mSetEq) anr)))
		(theorem F lrlTrailIsC ((O class) (y x set)) "y = x -> (y = O <-> x = O)" (proof (by congr)))
		(theorem F lrlTrailInC ((t i j set)) "i = j -> (t e. i <-> t e. j)" (proof (by congr)))
		(theorem F lrlTrailEdgeC ((O R class) (i y j x set)) #"i = j /\ y = x -> (lrlTrailEdge O R i y <-> lrlTrailEdge O R j x)"
			'(oreqd (Lsyl lrlTrailIsC anr) (!! exeqd t (aneqd (Lsyl lrlTrailInC anl) (Lsyl lrlTrailStepC (iand (La1i mEqId) anr))))))
		(theorem F lrlTrailAt ((O R class) (i y set)) "iterEdge i y (lrl_trailRule O R) <-> lrlTrailEdge O R i y"
			(with-dummies (d1) `(!! relationAt i1 y1 (exp (Lsyl lrlTrailEdgeC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define decided '(:steps (by decide iterEdge (same lrlTrailStepC))))
		(theorem F lrlTrailGrows ((O R class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lrlTrailEdge O R r y -> lrlTrailEdge O R s y" decided)
		(theorem F lrlTrailMono ((O R class)) "sx_mono (lrl_trailRule O R)" (grows 'lrlTrailAt 'lrlTrailGrows))
		(theorem F lrlTrailNoneStep ((O R class) (y i set)) "y = O -> lrlTrailEdge O R i y" decided)
		(theorem F lrlTrailStart ((O R class) (x set)) "x = O -> lrl_trail O R x"
			'(Lsyl (!! lpiLeaf y1 i1 (Lsyl (bi2i lrlTrailAt) (Lsyl lrlTrailNoneStep (mEqTrd anr anl)))) (iand Lid (La1i xSetS))))
		(theorem F pub lrl_trailNone ((O R class) (hO "xSet O")) "T. -> lrl_trail O R O"
			'(Lsyl (!! lpiLeaf y1 i1 (Lsyl (bi2i lrlTrailAt) (Lsyl lrlTrailNoneStep anr))) (iand Lid (La1i hO))))
		(theorem F lrlTrailMemC ((t s i set)) "t = s -> (t e. i <-> s e. i)" (proof (by congr)))
		(theorem F lrlTrailOne ((O R class) (t y i set)) #"t e. i /\ iterEdge t y R -> lrlTrailEdge O R i y"
			`(!! opsUse t1 (La1i xSetS) (orrd ,(ex '(t1) `(iand (mpbird (Lsyl lrlTrailMemC anr) ,(fst 'anl)) (mpbird (Lsyl lrlTrailStepC (iand anr (La1i mEqId))) ,(snd 'anl)))))))
		(theorem F lrlTrailMoreStep ((O R class) (t y x z v i set))
			#"((((iterEdge t y R /\ x = t) /\ z = t) /\ v = y) /\ x es. i) /\ z es. i -> lrlTrailEdge O R i v"
			`(Lsyl lrlTrailOne (iand (Lsyl sx_elOf (Lsyl (bi2i mMember) anr)) (mpbird (Lsyl lrlTrailStepC (iand ,(snd (down (down 'anl))) ,(snd (down 'anl)))) ,(fst (fst (down (down 'anl))))))))
		(theorem F pub lrl_trailMore ((O R class) (t y set)) #"lrl_trail O R t /\ iterEdge t y R -> lrl_trail O R y"
			'(Lsyl (!! lpiClose x1 z1 y1 i1 (Lsyl (bi2i lrlTrailAt) lrlTrailMoreStep)) (iand (iand anr (iand anl anl)) (La1i xSetS))))
		(theorem F lrlTrailC ((O R X Y class)) "X = Y -> (lrl_trail O R X <-> lrl_trail O R Y)" (proof (by congr)))
		(theorem F lrlTrailIn ((t i set)) "t e. i -> t es. i" '(Lsyl (bi1i mMember) sx_elAt))
		(def F local lrlTrailBack ((O R class) (y set) (dummy t set)) wff #"y = O \/ E. t (lrl_trail O R t /\ iterEdge t y R)")
		(theorem F lrlTrailBackNone ((O R class) (y set)) "y = O -> lrlTrailBack O R y" '(:steps (by decide lrl_trail iterEdge (same lrlTrailStepC))))
		(theorem F lrlTrailOut ((O R class) (y set)) "lrl_trail O R y -> lrlTrailBack O R y"
			`(!! srdInv x j z lrlTrailMono ,(open `(Lsyl (bi1i lrlTrailAt) ,(snd (quote anl)))
				(list (quote ()) `(Lsyl lrlTrailBackNone (mpbid (Lsyl lrlTrailIsC ,(down (quote anr))) anr)))
				(list (quote (t1)) `(orrd ,(ex (quote (t1)) `(iand (sylc (!! sx_allAt z) ,(fst (fst (quote anl))) (Lsyl lrlTrailIn ,(fst (quote anr))))
					(mpbid (Lsyl lrlTrailStepC (iand (La1i mEqId) ,(down (quote anr)))) ,(snd (quote anr))))))))))
		(theorem F pub lrl_trailBack ((O R class) (y set) (bound t set)) #"lrl_trail O R y -> y = O \/ E. t (lrl_trail O R t /\ iterEdge t y R)"
			(quote lrlTrailOut))

		(def F local lrlTrailOf ((G wff) (O R P X class)) wff #"G -> (lrl_trail O R X /\ X e. P)")
		(def F local lrlTrailAll ((G wff) (O R P class) (dummy x set)) class "{x | lrlTrailOf G O R P x}")
		(theorem F lrlTrailOfC ((G wff) (O R P X Y class)) "X = Y -> (lrlTrailOf G O R P X <-> lrlTrailOf G O R P Y)" (proof (by congr)))
		(theorem F lrlTrailAllAt ((G wff) (O R P class) (y set)) "y ec. lrlTrailAll G O R P <-> lrlTrailOf G O R P y"
			'(!! mBeta y1 (Lsyl lrlTrailOfC (bi2i mSetEq))))
		(theorem F pub lrl_trailInd ((G wff) (O R P class) (y set) (bound t x set) (h0 #"G /\ x = O -> x e. P")
				(h #"G /\ ((lrl_trail O R t /\ t e. P) /\ iterEdge t x R) -> x e. P"))
			#"G /\ lrl_trail O R y -> y e. P"
			`(Lsyl anr (Lmpd anl (Lsyl (Lsyl (bi1i lrlTrailAllAt) (Lsyl sx_elAt (!! sx_indInd2 i x z (exp (Lsyl (bi2i lrlTrailAllAt) (exp
				,(let ((hyp `(Lsyl (bi1i lrlTrailAt) ,(snd 'anl))))
					(open hyp
						(list '() `(iand (Lsyl lrlTrailStart anr) (Lsyl h0 (iand ,(snd 'anl) anr))))
						(list '(t) (let ((of `(Lmpd ,(snd 'anl) (Lsyl (bi1i lrlTrailAllAt) (Lmpd (Lsyl lrlTrailIn ,(fst 'anr)) (Lsyl (!! sx_hypAt z) ,(fst (fst 'anl))))))))
							`(iand (Lsyl lrl_trailMore (iand ,(fst of) ,(snd 'anr))) (Lsyl h (iand ,(snd 'anl) (iand ,of ,(snd 'anr))))))))))))))) anr))))
		(def F local lrlTrailTo ((O S class) (dummy x set)) class "{x | lrl_trail O S x}")
		(theorem F lrlTrailToAt ((O S class) (y set)) "y ec. lrlTrailTo O S <-> lrl_trail O S y" '(!! mBeta y1 (Lsyl lrlTrailC (bi2i mSetEq))))
		(theorem F pub lrl_trailKept ((G wff) (O R S class) (y set) (bound t x set)
				(h #"G /\ (lrl_trail O R t /\ iterEdge t x R) -> iterEdge t x S"))
			#"G /\ lrl_trail O R y -> lrl_trail O S y"
			(let ((in (λ (p) `(Lsyl sx_elOf (Lsyl (bi2i lrlTrailToAt) ,p)))) (out (λ (p) `(Lsyl (bi1i lrlTrailToAt) (Lsyl sx_elAt ,p)))))
				(out `(!! lrl_trailInd t x ,(in '(Lsyl lrlTrailStart anr)) ,(in `(Lsyl lrl_trailMore (iand ,(out (snd (fst 'anr))) (Lsyl h (iand anl (iand ,(fst (fst 'anr)) ,(snd 'anr)))))))))))
))
