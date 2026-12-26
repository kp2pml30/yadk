# From the arms of a conditional to two lighter items
(define-library (frontend lisp reader proof armweights)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof splitnodes) F) frontend/lisp/reader/proof/splitnodes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/armweights"))
		(import-unit F frontend/lisp/reader/proof/splitnodes:F)

		(theorem F lrlDoesChoice ((M B V E P G K F X Y I W class)) "lrl_does M B V E u2 P G K F X Y I W -> lrl_doesArms M B V E P G K F X I W"
			(let ((no (λ (k) `(sylc absurd (La1i ,(ne 2 k)) ,(fst 'anr)))))
				(cases* 'Lid
					(cases* 'anr (cases* 'anr (no 0) (no 3)) (cases* 'anr (no 5) (cases* 'anr (no 1) (snd 'anr))))
					(cases* 'anr (no 4) (no 6)))))
		(theorem F lrlArmRoom ((I Y class))
			#"(pNat I /\ paLT mz I) /\ pNat Y -> ~ paLT (pAdd (pMul u10 I) (pAdd mz Y)) (Tb0 (Tb0 (Tb1 u1)))" (proof (by lia :cert ((0 16)))))
		(theorem F lrlArmSum ((I Y A class))
			(flat #"((pNat I /\ pNat Y) /\ pNat A) /\ pAdd (Tb0 (Tb0 (Tb1 u1))) A = pAdd (pMul u10 I) (pAdd mz Y) ->
				pAdd A (Tb0 (Tb0 (Tb1 u1))) = pAdd (pMul u10 I) (pAdd mz Y)") (proof (by lia :cert ((0 1)))))
		(define cut '(La1i (ax_mp tru lrlCut)))
		(def F local lrlArmWeight ((F I class) (dummy a set)) wff "E. a lrl_weighs F I mz a")
		(theorem F lrlArmWeighs ((F I class)) #"pNat I /\ paLT mz I -> lrlArmWeight F I"
			(let* ((y (fst cut)) (total `(sylc pAddNat (sylc pMulNat (La1i ,(nat 16)) anl) (sylc pAddNat (La1i ,(nat 0)) ,y))))
				(open `(Lmpd (Lsyl lrlArmRoom (iand Lid ,y)) (Lsyl (!! cgc_left a1) (iand (La1i ,(nat 12)) ,total))) (list '(a1)
					(let ((a `(Lsyl indNatCv ,(fst 'anr))))
						(ex '(a1) `(iand ,a (Lsyl lrlArmSum (iand (iand (iand ,(down 'anl) ,(down y)) ,a) ,(snd 'anr))))))))))
		(theorem F lrlArmsFit ((Z I J T H class))
			#"(((pNat Z /\ pNat I) /\ pNat J) /\ (pNat T /\ pNat H)) /\ (~ paLT Z (pAdd I T) /\ ~ paLT T (pAdd J H)) -> ~ paLT Z (pAdd I J)"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrlArmsLess ((Z I J W A B X Y class))
			(flat #"((((pNat Z /\ pNat I) /\ pNat J) /\ ((pNat W /\ pNat A) /\ pNat B)) /\ (pNat X /\ (pNat Y /\ ~ paLT u4 Y))) /\
				((~ paLT Z (pAdd I J) /\ pAdd W (Tb0 (Tb0 (Tb1 u1))) = pAdd (pMul u10 Z) (pAdd (Tb0 (Tb0 (Tb1 u1))) X)) /\
				(pAdd A (Tb0 (Tb0 (Tb1 u1))) = pAdd (pMul u10 I) (pAdd mz Y) /\ pAdd B (Tb0 (Tb0 (Tb1 u1))) = pAdd (pMul u10 J) (pAdd mz Y))) -> paLT (pAdd A B) W")
			(proof (by lia :cert ((0 -1) (1 1) (2 1) (3 2) (4 16)))))
		(define (node p) (fst (snd (fst p))))
		(define (tail p) (snd (snd (fst p))))
		(define (positive p) `(iand (Lsyl lrlNodeNat ,(node p)) ,(fst (snd p))))
		(theorem F lrlChoiceDoC ((G K F C D class))
			"C = D -> lra_do (lra_ex C) G K F = lra_do (lra_ex D) G K F" (proof (by congr)))
		(define (item span p weight)
			`(orld (orld (orld (iand ,refl (!! opsUse d2 (La1i xSetS) ,(ex (list span 'd2)
				`(iand (Lsyl lrlChoiceDoC (opsSym anr)) (iand
					(mpbird (Lsyl lrlMeansNodeC (iand ,refl (iand ,refl anr))) ,(down (node p))) ,(down weight))))))))))
		(define (lighter arms first second a b)
			(let* ((old (snd (snd arms))) (sizes `(iand (iand (Lsyl lrlNodesNat ,(fst (snd arms))) (Lsyl lrlNodeNat ,(node first))) (Lsyl lrlNodeNat ,(node second))))
					(fit `(Lsyl lrlArmsFit (iand (iand ,sizes (iand (Lsyl lrlNodesNat ,(tail first)) (Lsyl lrlNodesNat ,(tail second)))) (iand ,(snd (snd first)) ,(snd (snd second)))))))
				`(Lsyl lrlArmsLess (iand (iand (iand ,sizes (iand (iand ,(fst old) ,(fst a)) ,(fst b))) (iand ,(fst cut) ,cut))
					(iand (iand ,fit ,(snd old)) (iand ,(snd a) ,(snd b)))))))
		(define result (flat #"E. c E. e E. r E. a E. b ((I = lra_arms c e G K F X /\ lrl_next M B E p r) /\
			((lrl_does M B V E mz p G K (ms F) mz mz (lra_do (lra_ex c) G K (ms F)) a /\
			lrl_does M B V E mz r G K (ms F) mz mz (lra_do (lra_ex e) G K (ms F)) b) /\ paLT (pAdd a b) W))"))
		(define given #"(pNat B /\ pNat E) /\ lrl_does M B V E u2 p G K F X Y I W -> ")
		(def F local lrlChoiceItems ((M B V E G K F X Y I W class) (p set) (dummy c e r a b set)) wff result)
		(theorem F lrlChoiceOf ((M B V E G K F X Y I W class) (p set)) (string-append given "lrlChoiceItems M B V E G K F X Y I W p")
			(open '(Lsyl lrlDoesChoice anr) (list '(z1 c1 e1)
				(open `(Lsyl (!! lrl_takePair r1 i1 t1 ,(tset '(2 e1 0 . 0))) (iand ,(down 'anl) ,(fst (snd 'anr)))) (list '(r1 i1 t1)
					(open `(Lsyl (!! lrl_takePair s1 j1 h1 ,(tset '(0 . 0))) (iand ,(downs 2 'anl) ,(tail 'anr))) (list '(s1 j1 h1)
						(open `(Lsyl lrlArmWeighs ,(positive (down 'anr))) (list '(a1)
							(open `(Lsyl lrlArmWeighs ,(positive (down 'anr))) (list '(b1)
								(let ((arms (at 5 1)) (first (at 5 2)) (second (at 5 3)) (a (at 5 4)))
									(ex '(c1 e1 r1 a1 b1) `(iand (iand ,(fst arms) ,(fst (fst first))) (iand
										(iand ,(item 'i1 first a) ,(item 'j1 second 'anr)) ,(lighter arms first second a 'anr))))))))))))))))
		(theorem F pub lrl_choiceItems ((M B V E G K F X Y I W class) (p set) (bound c e r a b set)) (string-append given result) 'lrlChoiceOf)
))
