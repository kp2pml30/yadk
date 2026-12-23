# The decoder of dec.mm0 on the programs of example.mm0. A proof term of a value here is the pair of those of its type and of
# its decoding, both of G -> .., for any G
(define-library (frontend sx source dec-example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) fst snd tr to refl suc ne)
		(prefix (only (frontend sx text literal) F num) frontend/sx/text/literal:)
		(prefix (only (frontend sx source dec) F) frontend/sx/source/dec:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:))
	(export F)
	(begin
		(define F (unit "frontend/sx/source/dec-example"))
		(import-unit F frontend/sx/text/literal:F)
		(import-unit F frontend/sx/source/dec:F)
		(import-unit F frontend/sx/source/example:F)

		# -- The maps of 1 and 2 values, as example.mm0 writes them
		(theorem F srxOneAt ((A class) (i w set)) #"pr i w e. sxd_cons A mz <-> i = mz /\ w = A"
			`(ibii (Lsyl (eori Lid (!! eex j (Lsyl xNone (iand ,refl anr)))) (bi1i (!! sxd_consAt j))) (Lsyl (bi2i (!! sxd_consAt j)) orl)))
		(theorem F srxOne ((A class)) #"sxd_cons A mz = bytes_one A"
			`(ax_mp tru @ !! mAbsCond p @ !! exeqd i @ !! exeqd w @ aneq2d @ La1i @ ibii (eori Lid (!! eex j (Lsyl xNone (iand ,refl anr)))) orl))
		(theorem F srxAt ((A class) (i w set)) #"pr i w e. bytes_one A <-> i = mz /\ w = A" '(ax_mp bytes_oneAt (ax_mp (ax_mp xEdge bicom) bitr)))
		(theorem F srxTwo ((A B class)) #"sxd_cons A (sxd_cons B mz) = yb_set (bytes_one A) u1 B"
			(lets ((q '(Lsyl (bi1i srxOneAt) anr)) (one (λ (z) `(mEqTrd (Lsyl Tsuceq ,z) (La1i ,(suc 0)))))
					(c0 `(Lsyl orr (iand (mtbird (Lsyl Teqeq1 anl) (La1i ,(ne 0 1))) (bi2i srxAt))))
					(c1 `(Lsyl orl (iand ,(tr 'anl (one (fst q))) ,(snd q))))
					(d1 `(Lsyl orr (!! sxrPut j (La1i (xSetN pZeroNat)) (iand ,(to (fst 'anl) (one 'anr)) (Lsyl (bi2i srxOneAt) (iand anr ,(snd 'anl)))))))
					(d0 '(Lsyl orl (Lsyl (bi1i srxAt) anr))))
				`(ax_mp tru @ !! mAbsCond p @ !! exeqd i @ !! exeqd w @ aneq2d @ La1i @ ibii (eori ,c0 (!! eex j ,c1)) (eori ,d1 ,d0))))

		# -- Values
		(define (app f ps)
			(case (length ps) ((0) `(La1i ,f)) ((1) `(Lsyl ,f ,(car ps))) ((2) `(sylc ,f ,@ps)) (else `(sxn_syl3 ,f ,@ps))))
		(define (tuple ps) (if (null? (cdr ps)) (car ps) `(sylc xPairEq ,(car ps) ,(tuple (cdr ps)))))
		(define (nat k) (cons `(La1i (ax_mp ,(frontend/sx/text/literal:num k) anl)) `(La1i (ax_mp ,(frontend/sx/text/literal:num k) anr))))
		# a constructor by its typing and its equation, or that of a type without recursion, which asks for no types
		(define (node type eq . xs)
			(let ((ts (map car xs)))
				(cons (app type ts) (if (null? xs) `(La1i ,eq) (tr (app eq ts) (tuple (cons refl (map cdr xs))))))))
		(define (pair type eq . xs) (cons (app type (map car xs)) (tr `(La1i ,eq) (tuple (map cdr xs)))))
		# a list of 1 or 2, by the equations of its decoder and what makes an element of a value of the type
		(define (many el nil cons-eq xs)
			(define (list-type xs) (foldr (λ (x r) `(sylc sx_isList_Cons (Lsyl ,el ,(car x)) ,r)) '(La1i sx_isList_Nil) xs))
			(define (map-eq xs)
				(if (null? xs) `(La1i ,nil)
					(tr `(sylc ,cons-eq ,(caar xs) ,(list-type (cdr xs))) `(sylc sxd_consEq ,(cdar xs) ,(map-eq (cdr xs))))))
			(cons (list-type xs) (tr (map-eq xs) (if (null? (cdr xs)) '(La1i srxOne) '(La1i srxTwo)))))
		(define (row t j)
			(pair 'sx_isSRow_row 'srd_rowRow (node 'sx_isSPat_pCon 'srd_patCon (nat t) (node 'sx_isSPat_pNil 'srd_patNil)) (nat j)))
		(define (args . xs) (foldr (λ (x r) (node 'sx_isSExp_eArg 'srd_expArg x r)) (node 'sx_isSExp_eNil 'srd_expNil) xs))
		(define (con t a) (node 'sx_isSExp_eCon 'srd_expCon (nat t) a))
		(define w (node 'sx_isSExp_eVar 'srd_expVar (nat 0)))
		(define ok (con 5 (args w)))
		(define (match rows b)
			(node 'sx_isSExp_eMatch 'srd_expMatch (con 1 (args)) (many 'sx_isSRow_el 'srd_rowsNil 'srd_rowsCons rows) b))
		(define (main a)
			(let ((q (node 'sx_isSPat_pArg 'srd_patArg (node 'sx_isSPat_pVar 'srd_patVar (nat 0)) (node 'sx_isSPat_pNil 'srd_patNil))))
				(let ((p (many 'sx_isSFun_el 'srd_progNil 'srd_progCons (list (pair 'sx_isSFun_fun 'srd_funFun q a)))))
					`(ax_mp tru (iand ,(car p) ,(cdr p))))))

		(def F srx_ok () class #"sx_eCon (sx_B1 (sx_B0 (sx_B1 sx_Z))) (sx_eArg (sx_eVar sx_Z) sx_eNil)")
		(def F srx_match ((R B class)) class #"sx_eMatch (sx_eCon (sx_B1 sx_Z) sx_eNil) R B")
		(def F srx_row ((T J class)) class #"sx_row (sx_pCon T sx_pNil) J")
		(def F srx_main ((A class)) class #"sx_Cons (sx_fun (sx_pArg (sx_pVar sx_Z) sx_pNil) A) sx_Nil")
		(def F srx_copy () class #"srx_main srx_ok")
		(def F srx_none () class #"srx_main (srx_match (sx_Cons (srx_row (sx_B0 (sx_B1 sx_Z)) sx_Z) sx_Nil) (sx_eArg (sx_eVar sx_Z) sx_eNil))")
		(def F srx_second () class
			#"srx_main (srx_match (sx_Cons (srx_row (sx_B0 (sx_B1 sx_Z)) (sx_B1 sx_Z)) (sx_Cons (srx_row (sx_B1 sx_Z) sx_Z) sx_Nil)) (sx_eArg srx_ok (sx_eArg (sx_eVar sx_Z) sx_eNil)))")
		(theorem F pub srx_copyDec () #"sx_isList sxt_SFun srx_copy /\ srd_prog srx_copy = ex_copy" (main ok))
		(theorem F pub srx_noneDec () #"sx_isList sxt_SFun srx_none /\ srd_prog srx_none = ex_none" (main (match (list (row 2 0)) (args w))))
		(theorem F pub srx_secondDec () #"sx_isList sxt_SFun srx_second /\ srd_prog srx_second = ex_second"
			(main (match (list (row 2 1) (row 1 0)) (args ok w))))))
