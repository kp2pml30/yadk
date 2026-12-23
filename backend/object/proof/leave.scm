# An environment that leaves a name to the output, and the arguments of ref_new in it
(define-library (backend object proof leave)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof jumpty) F) backend/object/proof/jumpty:)
		(prefix (only (backend object proof envs) F) backend/object/proof/envs:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/leave"))
		(import-unit F backend/object/proof/jumpty:F)
		(import-unit F backend/object/proof/envs:F)
		(define V 'xSetS)
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define args-at `(!! obl_argsAt x ,V ,V))
		(define one '(La1i (ax_mp tru obl_one)))

		(def F obl_but ((G K class) (dummy x v set)) class #"relationClass x v (~ x = K /\ pr x v e. G)")
		(theorem F obl_butC ((X V X2 V2 G K class)) #"X = X2 /\ V = V2 -> (~ X = K /\ pr X V e. G <-> ~ X2 = K /\ pr X2 V2 e. G)" (proof (by congr)))
		(theorem F pub obl_butAt ((G K X V class) (hX #"xSet X") (hV #"xSet V")) #"pr X V e. obl_but G K <-> ~ X = K /\ pr X V e. G"
			'(ibii
				(Lsyl (!! eex a1 @ !! eex w1 @ mpbid (Lsyl obl_butC anl) anr) (!! xRelE a1 w1 hX hV))
				(Lsyl (!! xRelI a1 w1 hX hV) @ !! xPut a1 hX @ !! xPut w1 hV @
					iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl obl_butC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))))
		(theorem F pub obl_butNames ((L A G K N class)) #"obl_names L A G N -> obl_names L A (obl_but G K) N"
			(named `(!! iald x @ !! iald v @ exp @ Lmpd (Lsyl (Lsyl anr (bi1i (obl_butAt ,V ,V))) anr) (Lsyl (!! eal v) (Lsyl (!! eal x) anl)))))
		(theorem F pub obl_butOwn ((G class) (k set)) #"obl_own (obl_but G k) (ms (ms k))"
			`(!! ax_gen x @ !! ax_gen v @ Lsyl (mtd anl (La1i obl_ms2)) (bi1i (obl_butAt ,V ,V))))

		(def F obl_avoid ((A K class) (dummy i x set)) wff #"A. i A. x (pr i x e. A -> ~ x = K)")
		(theorem F obl_avoidAt ((A K class) (bound i x set)) #"obl_avoid A K -> pr i x e. A -> ~ x = K" '(Lsyl (!! eal x) (!! eal i)))
		(theorem F pub obl_avoidFrom ((M K class)) #"obl_avoid M K -> obl_avoid (sxd_from1 M) K"
			(all '(i x) `(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (sylc (!! obl_avoidAt j x) anll anrr)))))))
		(theorem F pub obl_butArgs ((G K A class)) #"obl_avoid A K -> yb_args (obl_but G K) A = yb_args G A"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i w) `(bitrd (La1i ,args-at) (bitrd (!! exeqd x (ibid
				(exp (iand anrl (Lsyl (Lsyl anr (bi1i (obl_butAt ,V ,V))) anrr)))
				(exp (iand anrl (mpbird (La1i (obl_butAt ,V ,V)) (iand (sylc (!! obl_avoidAt i x) anl anrl) anrr))))))
				(bicomd (La1i ,args-at))))))))
		(theorem F pub obl_butOk ((G K A class)) #"obl_avoid A K /\ yb_argsOk G A -> yb_argsOk (obl_but G K) A"
			(named `(iand
				,(all '(i x) `(exp (Lmpd (sylc (!! obl_okHas i x v) anlr anr) (!! eximd v (exp
					(mpbird (La1i (obl_butAt ,V ,V)) (iand (sylc (!! obl_avoidAt i x) (Lsyl anl anll) anlr) anr)))))))
				(Lsyl obl_okMap anr))))

		# Position 1 has the name K, the others are those of ref_new
		(theorem F obl_newPos ((K M class) (i x set))
			#"pr i x e. sxd_from1 (sxd_cons K M) <-> (i = u1 /\ x = K) \/ (~ i = u1 /\ pr i x e. sxd_from1 (sxd_from1 M))"
			`(ibii
				(Lmpd (bi1i (!! sxd_from1At j)) (!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt l)) anrr) (eord
					(exp (orld (iand (mEqTrd (Lsyl anrl anl) (mEqTrd (Lsyl Tsuceq anrl) ,one)) anrr)))
					(!! opsElim l (exp (orrd (iand
						(mtd (La1i (! obl_msNe l)) (exp (mEqTrd (opsSym (Lsyl anrl anl)) (Lsyl (obl_msInjC ,V ,(num 0))
							(mEqTrd (opsSym (Lsyl anrl anll)) (mEqTrd anr (opsSym ,one)))))))
						(mpbird (Lsyl obl_fromUp (Lsyl anrl anl)) (mpbird (Lsyl obl_fromUp anrl) anrr)))))))))))
				(eor
					(!! opsUse k (La1i ,(num 0)) (mpbird (Lsyl obl_fromUp (mEqTrd anll (mEqTrd (opsSym ,one) (Lsyl Tsuceq (opsSym anr)))))
						(mpbird (Lsyl obl_consZero anr) anlr)))
					(Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! sxd_from1At l)) anrr) (!! opsElim l (exp
						(mpbird (Lsyl obl_fromUp (Lsyl anrl anl)) (mpbird (Lsyl obl_consUp anrl) anrr)))))))))))
		(define (pos p) `(Lsyl (bi1i obl_newPos) ,p))
		(define new-at `(obl_setAt ,V ,V))
		(theorem F obl_newGet ((G M V class) (k w set) (bound i x set) (hV #"xSet V"))
			#"obl_avoid M k -> pr i x e. sxd_from1 (sxd_from1 M) -> (pr x w e. yb_set (obl_but G k) k V <-> pr x w e. G)"
			(let ((not-k '(sylc (!! obl_avoidAt i x) (Lsyl obl_avoidFrom (Lsyl obl_avoidFrom anl)) anr)))
				`(exp (bitrd (La1i (obl_setAt ,V ,V)) (ibid
					(eord (exp (sylc absurd (Lsyl ,not-k anl) anrl)) (exp (Lsyl (Lsyl anr (bi1i (obl_butAt ,V ,V))) anrr)))
					(exp (orrd (iand (Lsyl ,not-k anl) (mpbird (La1i (obl_butAt ,V ,V)) (iand (Lsyl ,not-k anl) anr))))))))))
		(theorem F obl_newHere ((G V class) (k x w set)) #"x = k -> (pr x w e. yb_set G k V <-> w = V)"
			`(bitrd (La1i (obl_setAt ,V ,V)) (ibid
				(eord (La1i anr) (exp (sylc absurd anrl anl)))
				(exp (orld Lid)))))
		(theorem F pub obl_newArgs ((G M V class) (k set) (hV #"xSet V"))
			#"obl_avoid M k -> yb_args (yb_set (obl_but G k) k V) (sxd_from1 (sxd_cons k M)) = yb_set (yb_args G (sxd_from1 (sxd_from1 M))) u1 V"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i w) `(bitrd (La1i ,args-at) (bitrd (ibid
				(!! opsElim x (exp (Lmpd ,(pos 'anrl) (eord
					(exp (orld (iand anrl (mpbid (Lsyl obl_newHere anrr) (Lsyl anrr anl)))))
					(exp (orrd (iand anrl (mpbird (La1i ,args-at) (Lsyl (!! iex x) (iand anrr
						(mpbid (sylc (!! obl_newGet i x hV) anll anrr) (Lsyl anrr anl))))))))))))
				(eord
					(exp (!! xPut x ,V (iand (Lsyl (bi2i obl_newPos) (orld (iand (Lsyl anrl anl) anr))) (mpbird (Lsyl obl_newHere anr) (Lsyl anrr anl)))))
					(exp (Lmpd (Lsyl (bi1i (!! obl_argsAt x ,V ,V)) anrr) (!! eximd x (exp
						(iand (Lsyl (bi2i obl_newPos) (orrd (iand (Lsyl anrl anl) anrl)))
							(mpbird (sylc (!! obl_newGet i x hV) anll anrl) anrr))))))))
				(bicomd (La1i ,new-at))))))))
		(theorem F pub obl_newOk ((G M V class) (k set) (hV #"xSet V"))
			#"obl_avoid M k /\ yb_argsOk G (sxd_from1 (sxd_from1 M)) -> yb_argsOk (yb_set (obl_but G k) k V) (sxd_from1 (sxd_cons k M))"
			(named `(iand
				,(all '(i x) `(exp (Lmpd ,(pos 'anr) (eord
					(exp (!! xPut v hV (mpbird (Lsyl obl_newHere (Lsyl anrr anl)) anr)))
					(exp (Lmpd (sylc (!! obl_okHas i x v) (Lsyl anlr anl) anrr) (!! eximd v (exp
						(mpbird (sylc (!! obl_newGet i x hV) (Lsyl anll anll) (Lsyl anrr anl)) anr)))))))))
				(Lsyl obl_mapFrom1 (Lsyl obl_mapCons (Lsyl obl_mapOf1 (Lsyl obl_mapOf1 (Lsyl obl_okMap anr))))))))
		))
