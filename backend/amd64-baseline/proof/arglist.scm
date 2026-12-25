# The arguments of a jump that the machine can do have a cell and a word each
(define-library (backend amd64-baseline proof arglist)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof argsdo) F) backend/amd64-baseline/proof/argsdo:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/arglist"))
		(import-unit F backend/amd64-baseline/proof/argsdo:F)
		(define same '(La1i mEqId))
		(define new '(bi2i mSetEq))
		(define (s . xs) (string-concatenate xs))

		# -- A list of numbers is one of B if each of its numbers is in B

		(define (one i z) (s "((pNat " i " /\\ sx_isNat " z ") /\\ pr " i " (natv " z ") e. sxd_nats X -> " z " e. B)"))
		(def F local abj_each ((B X class) (dummy i z set)) wff (s "A. i A. z " (one "i" "z")))
		(theorem F abj_eachCg ((B X I J Z Y class)) (s "I = J /\\ Z = Y -> (" (one "I" "Z") " <-> " (one "J" "Y") ")") '(:steps (by congr)))
		(theorem F abj_eachAt ((B X I class) (z set)) (s "abj_each B X /\\ xSet I -> " (one "I" "z"))
			(let ((cg (λ (i z) `(Lsyl abj_eachCg (iand ,i ,z)))))
				`(!! opsUse j anr (mpbid ,(cg 'anr same) (Lsyl (Lsyl (!! get a (bi1d ,(cg same new))) (!! get i (bi1d (!! aleqd a ,(cg new same))))) ,(pth 'anl 'anl))))))
		(def F local abj_eachList ((B X class)) wff "abj_each B X -> sx_isList B X")
		(theorem F abj_eachListCg ((B X Y class)) "X = Y -> (abj_eachList B X <-> abj_eachList B Y)" '(:steps (by congr)))
		(theorem F abj_eachIs ((B X class)) "T. -> sx_isList sxt_Nat X -> abj_eachList B X"
			(let* ((typed (λ (k) `(iand (Lsyl sx_isNat_elE (Lsyl sx_elOf ,(at k 1))) ,(at k 2)))) (nZ (typed 4)))
				(by-list 'abj_eachListCg
					'(La1i (La1i sx_isList_Nil))
					`(exp (sylc sx_isList_Cons
						(Lmpd (iand (iand (La1i pZeroNat) (Lsyl anl ,nZ)) (Lsyl abj_natsHead ,nZ)) (Lsyl abj_eachAt (iand anr (La1i (xSetN pZeroNat)))))
						(Lmpd (!! iald i (!! ialda z (Lmpd
								(iand (iand (Lsyl pSuccNat ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr))
									(Lsyl abj_natsNext (iand (iand (Lsyl ,nZ anl) (iand ,(pth 'anr 'anl 'anl) (La1i sxd_natvSet))) (Lsyl anr anr))))
								(Lsyl abj_eachAt (iand ,(at 2 1) (Lsyl abl_natSet (Lsyl pSuccNat ,(pth 'anr 'anl 'anl))))))))
							,(ih 'abj_eachListCg 4)))))))

		# -- An argument that has a value

		(define (has i x) (s "(pr " i " " x " e. A -> E. b pr " x " b e. G)"))
		(theorem F abj_argsOkIs ((G A class) (bound i x y b set)) (s "yb_argsOk G A <-> A. i A. x " (has "i" "x") #" /\ A. i A. x A. y (pr i x e. A -> pr i y e. A -> x = y)") 'biid)
		(theorem F abj_argsOkCg ((G A I J X Y class) (bound b set)) (s "I = J /\\ X = Y -> (" (has "I" "X") " <-> " (has "J" "Y") ")") '(:steps (by congr)))
		(theorem F abj_argHas ((G A I X class) (bound b set)) (s "yb_argsOk G A /\\ (xSet I /\\ xSet X) -> " (has "I" "X"))
			`(!! opsUse i (Lsyl anl anr) (!! opsUse x ,(pth 'anl 'anr 'anr) (mpbid (Lsyl (!! abj_argsOkCg b) (iand (Lsyl anr anl) anr))
				(Lsyl (!! eal x) (Lsyl (!! eal i) (Lsyl anl (Lsyl (bi1i (!! abj_argsOkIs i x y b)) ,(pth (up 2) 'anl)))))))))
		(theorem F abj_argTyped ((G X class) (bound b t v set)) #"abl_typed G /\ (xSet X /\ pr X b e. G) -> E. t E. v b = pr t v"
			`(!! opsUse y (Lsyl anl anr) (Lsyl anl (Lsyl (!! abj_typedAt y b t v) (iand (Lsyl anl anl) (mpbird (Lsyl abj_edge (iand anr ,same)) ,(pth 'anl 'anr 'anr)))))))
		(theorem F abj_argOne ((Ls Q R K G A I class) (z set) (bound b t v set))
			#"((abl_known Ls Q R K G /\ abl_typed G) /\ yb_argsOk G A) /\ (sx_isNat z /\ (xSet I /\ pr I (natv z) e. A)) -> z e. abj_arg Ls Q R K"
			(let* ((known `(Lsyl abl_knownAt (iand ,(pth (up 2) 'anl 'anl 'anl) (iand (iand ,(pth (up 2) 'anr 'anl) (La1i (iani xSetS xSetS)))
					(mpbid (Lsyl abj_edge (iand ,same anr)) (Lsyl anr anl)))))))
				`(Lmpd (Lmpd ,(pth 'anr 'anr 'anr) (Lsyl (!! abj_argHas b) (iand (Lsyl anr anl) (iand ,(pth 'anr 'anr 'anl) (La1i sxd_natvSet))))) (!! opsElim b (exp
					(Lmpd (Lsyl (!! abj_argTyped b t v) (iand ,(pth 'anl 'anl 'anl 'anr) (iand (La1i sxd_natvSet) anr))) (!! opsElim t (!! opsElim v (exp
						(sylc (!! abj_argI v) (La1i xSetS) (iand (iand ,(pth (up 2) 'anr 'anl) ,(fst known)) (Lsyl (!! iex v) ,(snd known)))))))))))))

		# -- All of them

		(theorem F abj_fromNext ((M I W class)) #"(pNat I /\ xSet W) /\ pr I W e. M -> pr (ms I) W e. sxd_from1 M"
			(let ((nI (pth 'anl 'anl)))
				`(!! opsUse k (Lsyl abl_natSet (Lsyl pSuccNat ,nI)) (!! opsUse w ,(pth 'anl 'anl 'anr) (!! opsUse j (Lsyl abl_natSet (Lsyl ,nI ,(up 2)))
					(mpbid (Lsyl abj_edge (iand ,(at 3 1) ,(at 3 2))) (Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand
						,(tr (at 3 1) '(Lsyl Tsuceq (opsSym anr))) (mpbird (Lsyl abj_edge (iand anr ,(at 3 2))) ,(pth (up 3) 'anr)))))))))))
		(theorem F pub abj_argList ((Ls Q R K G X class))
			#"(abl_known Ls Q R K G /\ abl_typed G) /\ (sx_isList sxt_Nat X /\ yb_argsOk G (sxd_from1 (sxd_nats X))) -> sx_isList (abj_arg Ls Q R K) X"
			`(Lmpd (!! iald i (!! ialda z (Lsyl (!! abj_argOne b t v) (iand (iand (Lsyl anl anl) ,(pth 'anl 'anr 'anr)) (iand ,(pth 'anr 'anl 'anr)
					(iand (Lsyl abl_natSet (Lsyl pSuccNat ,(pth 'anr 'anl 'anl))) (Lsyl abj_fromNext (iand (iand ,(pth 'anr 'anl 'anl) (La1i sxd_natvSet)) (Lsyl anr anr)))))))))
				(Lsyl (ax_mp tru abj_eachIs) (Lsyl anl anr))))
))
