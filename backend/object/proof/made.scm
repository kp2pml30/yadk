# The targets of ref_new in the output
(define-library (backend object proof made)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof jumps) F) backend/object/proof/jumps:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/made"))
		(import-unit F backend/object/proof/jumps:F)
		(define F (congr-lemmas F '((obl_enters 10 #t))))
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		# obl_enters for the environment that EQ says is the one of the goal
		(define (entered eq p) `(mpbid ,(congr 'congr_obl_enters same same same eq same same same same same same) ,p))

		(theorem F pub obl_entersFail ((R L A G M M2 S P Q K J class) (g k set) (hB #"xSet M2") (hP #"xSet P") (hQ #"xSet Q"))
			#"(obl_env L A (obl_but G k) g P Q /\ (obl_avoid M k /\ obl_up M M2)) /\ yb_argsOk G (sxd_from1 M) -> (sx_isList__OTy S /\ yb_types (yb_args G (sxd_from1 M)) = sxd_from1 (yod_ty S)) /\ pr K (pr (sxd_from1 (sxd_ty (obl_sig S))) J) e. R -> obl_enters R L A (yb_args G (sxd_from1 M)) P Q K J g (obl_front u1 u2 M2)"
			(let* ((given (λ path (apply pth (cons 'anl path)))) (env (λ path (apply given (append '(anl anl) path)))) (not-k `(Lsyl obl_avoidFrom ,(given 'anl 'anr 'anl)))
					(same-args `(Lsyl obl_butArgs ,not-k)))
				`(exp ,(entered same-args
					(mps `(obl_entersOf hB ,(num 1) ,(num 2) hP hQ)
						`(iand
							(iand (iand ,(env 'anl 'anr) ,(given 'anl 'anr 'anr)) (iand (Lsyl obl_butOk (iand ,not-k ,(given 'anr))) ,(env 'anl 'anl)))
							(iand ,(env 'anr) (iand (Lsyl anl anrl) (mEqTrd (Lsyl abp_sjTyC ,same-args) (Lsyl anr anrl)))))
						'anrr)))))

		(theorem F obl_namesHere1 ((L A G N class) (k v w set))
			#"obl_names L A G N /\ (obl_val L A v w /\ pr (ms (ms k)) w e. N) -> obl_names L A (yb_set G k v) N"
			(all '(x u) `(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anr) (eord
				(exp ,(put-names '() `((w1 ,V)) (λ (lf eq)
					(lf '(and (obl_val L A u w1) (wcel (pr (ms (ms x)) w1) N))
						`(iand
							(mpbird ,(congr 'congr_obl_val same same 'anrr same) ,(pth (up 2) 'anr 'anl))
							(sylc xElL (Lsyl xEq1 (opsSym (Lsyl Tsuceq (Lsyl Tsuceq anrl)))) ,(pth (up 2) 'anr 'anr)))))))
				(exp ,(mps `(!! obl_namesAt w1 ,V ,V) (pth (up 2) 'anl) 'anrr)))))))
		(theorem F obl_namesHere ((L A G N X W class) (k set) (hX #"xSet X") (hW #"xSet W"))
			#"obl_names L A G N /\ (obl_val L A X W /\ pr (ms (ms k)) W e. N) -> obl_names L A (yb_set G k X) N"
			(of-names '((v hX) (w hW)) '(imp (and (obl_names L A G N) (and (obl_val L A v w) (wcel (pr (ms (ms k)) w) N))) (obl_names L A (yb_set G k v) N)) 'obl_namesHere1))
		(theorem F obl_upConsMs ((M N class) (k set)) #"obl_up M N -> obl_up (sxd_cons k M) (sxd_cons (ms (ms k)) N)"
			`(!! opsUse w (La1i obl_ms2Set) (mpbid ,(congr 'congr_obl_up same '(sylc sxd_consEq anr (La1i mEqId))) (Lsyl obl_upCons (iand anr anl)))))
		(theorem F pub obl_entersMade ((R L A G M M2 S P Q K J X V W class) (g k set) (hB #"xSet M2") (hP #"xSet P") (hQ #"xSet Q") (hX #"xSet X") (hV #"xSet V") (hW #"xSet W"))
			#"((obl_names L A (obl_but G k) g /\ abp_ybEnv g) /\ ((yb_at g X (yb_bv u40) P /\ yb_at g u2 (yb_bv u40) Q) /\ (obl_val L A V W /\ pr (ms (ms k)) W e. g))) /\ ((obl_avoid M k /\ obl_up M M2) /\ yb_argsOk G (sxd_from1 (sxd_from1 M))) -> (sx_isList__OTy S /\ yb_types (yb_set (yb_args G (sxd_from1 (sxd_from1 M))) u1 V) = sxd_from1 (yod_ty S)) /\ pr K (pr (sxd_from1 (sxd_ty (obl_sig S))) J) e. R -> obl_enters R L A (yb_set (yb_args G (sxd_from1 (sxd_from1 M))) u1 V) P Q K J g (obl_front X u2 (sxd_cons (ms (ms k)) M2))"
			(let* ((env (λ path (apply pth (append '(anl anl) path)))) (args (λ path (apply pth (append '(anl anr) path))))
					(same-args `(Lsyl (obl_newArgs hV) ,(args 'anl 'anl))))
				`(exp ,(entered same-args
					(mps `(obl_entersOf (ax_mp hB (ax_mp obl_ms2Set sxd_consSet)) hX ,(num 2) hP hQ)
						`(iand
							(iand
								(iand (Lsyl (obl_namesHere hV hW) (iand ,(env 'anl 'anl) ,(env 'anr 'anr))) (Lsyl obl_upConsMs ,(args 'anl 'anr)))
								(iand (Lsyl (obl_newOk hV) (iand ,(args 'anl 'anl) ,(args 'anr))) ,(env 'anl 'anr)))
							(iand ,(env 'anr 'anl) (iand (Lsyl anl anrl) (mEqTrd (Lsyl abp_sjTyC ,same-args) (Lsyl anr anrl)))))
						'anrr)))))

		(theorem F obl_newTypesTo ((G T X Y class) (i t set) (hT #"xSet T") (hX #"xSet X") (hY #"xSet Y"))
			#"pr i t e. yb_types (yb_set G u1 (pr T X)) -> pr i t e. yb_types (yb_set G u1 (pr T Y))"
			`(Lmpd (bi1i (!! obl_typesAt x)) (!! opsElim x (exp (Lsyl (bi2i (!! obl_typesAt y)) (Lmpd (Lsyl (bi1i (obl_setAt ,V ,(pS V V))) anr) (eord
				(exp (!! xPut y hY (mpbird (La1i (obl_setAt ,V ,(pS V V))) (orld (iand (Lsyl anrl anl)
					(Lsyl congr_pr (iand (Lsyl (Lsyl anl (xInjD ,V ,V hT hX anrr)) anl) anr)))))))
				(exp (!! xPut y ,V (mpbird (La1i (obl_setAt ,V ,(pS V V))) (orrd (iand (Lsyl anrl anl)
					(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) (Lsyl anrr anl))))))))))))))
		(theorem F pub obl_newTypes ((G T X Y class) (hT #"xSet T") (hX #"xSet X") (hY #"xSet Y"))
			#"yb_types (yb_set G u1 (pr T X)) = yb_types (yb_set G u1 (pr T Y))"
			(named `(ax_mp tru (Lsyl (!! obl_relEq a b c d) ,(all '(i w) '(La1i (ibii (obl_newTypesTo hT hX hY) (obl_newTypesTo hT hY hX))))))))
		))
