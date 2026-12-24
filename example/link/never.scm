(define-library (example link never)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof tac) uses with-sets up at fst snd ex same pS num ne named note split wits put-as cong2 to tr2 all-of)
		(only (model yair link tac) el el-ex el-or leaf)
		(only (model yair link step) V vars inj iands state-eq)
		(prefix (only (example link linked) F) example/link/linked:))
	(export F)
	(begin
		(define F (unit "example/link/never"))
		(import-unit F example/link/linked:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))
		(define AT (pS (pS V V) V))
		(define NO `(skxFromSet ,Z))
		(define is-it '(Lsyl Teqeq1 (bi2i mSetEq)))
		(def F nv_N ((B C class) (dummy w set)) class #"{w | w = pr B (pr (sxd_from1 mz) C)}")
		(def F nv_X ((C class) (dummy w set)) class #"{w | w = C}")
		(def F nv_Q ((C class) (dummy w h m g set)) class #"{w | E. h E. m E. g w = pr C (pr (yl_at h m g) C)}")
		(def F nv_C ((C E class) (dummy w set)) class #"{w | w = pr C E}")
		(theorem F nvNAt ((B C class) (w set)) #"w ec. nv_N B C <-> w = pr B (pr (sxd_from1 mz) C)" (named `(!! mBeta x ,is-it)))
		(theorem F nvXAt ((C class) (w set)) #"w ec. nv_X C <-> w = C" (named `(!! mBeta x ,is-it)))
		(theorem F nvCAt ((C E class) (w set)) #"w ec. nv_C C E <-> w = pr C E" (named `(!! mBeta x ,is-it)))
		(theorem F nvQAt ((C class) (w set) (bound h m g set)) #"w ec. nv_Q C <-> E. h E. m E. g w = pr C (pr (yl_at h m g) C)"
			(named `(!! mBeta x (!! exeqd h (!! exeqd m (!! exeqd g ,is-it))))))
		(define (in-it set p) (named `(ax_mp tru (!! opsUse w1 (La1i ,set) (Lsyl (!! ylMemR w1) (iand anr ,p))))))
		(theorem F nvNI ((B C class) (hB #"xSet B") (hC #"xSet C")) #"pr B (pr (sxd_from1 mz) C) e. nv_N B C" (in-it (pS 'hB NO 'hC) '(Lsyl (bi2i nvNAt) anr)))
		(theorem F nvCI ((C E class) (hC #"xSet C") (hE #"xSet E")) #"pr C E e. nv_C C E" (in-it (pS 'hC 'hE) '(Lsyl (bi2i nvCAt) anr)))
		(theorem F nvQI ((C class) (h m g set) (hC #"xSet C")) #"pr C (pr (yl_at h m g) C) e. nv_Q C"
			(in-it (pS 'hC AT 'hC) `(Lsyl (bi2i (!! nvQAt h1 m1 g1)) ,(foldr (λ (x p) (put-as x V p))
				`(mEqTrd ,(at 5 2) (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(cong2 (cong2 (at 5 3) (at 5 4)) (at 5 5)))))) '(h1 m1 g1)))))
		(theorem F nvNOut ((B C class) (b s c set) (hB #"xSet B") (hC #"xSet C")) #"pr b (pr s c) e. nv_N B C -> (b = B /\ s = sxd_from1 mz) /\ c = C"
			(named (wits `((w1 ,(vars 3)))
				(let* ((p (inj V (vars 2) 'hB (pS NO 'hC) (tr2 (at 1 1) '(Lsyl (bi1i nvNAt) (Lsyl ylMem (iand anr anl)))))) (q (inj V V NO 'hC (snd p)))) `(iand (iand ,(fst p) ,(fst q)) ,(snd q))))))
		(theorem F nvCOut ((C E class) (f e set) (hC #"xSet C") (hE #"xSet E")) #"pr f e e. nv_C C E -> f = C /\ e = E"
			(named (wits `((w1 ,(vars 2))) (inj V V 'hC 'hE (tr2 (at 1 1) '(Lsyl (bi1i nvCAt) (Lsyl ylMem (iand anr anl))))))))
		(theorem F nvQC ((C class) (c x set) (hC #"xSet C")) #"pr c x e. nv_Q C -> c = C"
			(named (wits `((w1 ,(vars 2)))
				(uses '(h1 m1 g1) '(Lsyl (bi1i (!! nvQAt h1 m1 g1)) (Lsyl ylMem (iand anr anl)))
					(fst (inj V V 'hC (pS AT 'hC) (tr2 (at 2 1) 'anr)))))))
		(theorem F nvQOut ((C X class) (c e set) (hC #"xSet C") (hX #"xSet X")) #"pr c (pr X e) e. nv_Q C -> c = C /\ e = C"
			(named (wits `((w1 (xSetP ,V (xSetP hX ,V))))
				(uses '(h1 m1 g1) '(Lsyl (bi1i (!! nvQAt h1 m1 g1)) (Lsyl ylMem (iand anr anl)))
					(let* ((p (inj V (list 'xSetP 'hX V) 'hC (pS AT 'hC) (tr2 (at 2 1) 'anr))) (q (inj 'hX V AT 'hC (snd p)))) `(iand ,(fst p) ,(snd q)))))))
		(theorem F nvEvent ((C class) (e set) (bound c x v set) (hC #"xSet C")) #"yl_eventOf (nv_Q C) mz e -> e = C"
			(named (el 'Lid (el-ex '(c x) (el-or (leaf (snd `(Lsyl (nvQOut hC ,V) anr))) (el-ex '(v) (leaf '(Lsyl ylInNone anr))))))))
		(theorem F nvNone ((c set) (Q wff)) #"yl_has mz c -> Q" 'maHasNone)
		(theorem F nvHas ((B C class) (b set) (hB #"xSet B") (hC #"xSet C")) #"yl_has (nv_N B C) b -> b = B"
			(named (uses '(x) '(Lsyl (!! ylHasE x) Lid) (wits `((w1 ,(vars 2)))
				(fst (inj V V 'hB (pS NO 'hC) (tr2 'anr '(Lsyl (bi1i nvNAt) (Lsyl ylMem (iand anr (Lsyl anr anl)))))))))))

		# The call
		(define T "(yl_step P (nv_N B C) (nv_X C) (nv_Q C) mz)")
		(theorem F pub nv_call ((P K Z V B C class) (h m g l x set) (hB #"xSet B") (hC #"xSet C") (no #"~ C = mz"))
			(str "(yb_types g = sxd_from1 mz /\\ (pr V l e. K /\\ pr V (pr C l) e. K)) /\\ x = pr (yo_state h m g (yl_out B)) l -> yl_until " T " K Z V x")
			(named (wits `((b hB) (c hC) (k (xSetP ,(num 13) hB)) (s ,(vars 4)) (z ,Z))
				`(!! lk_step p e r k2
					,(put-as 'p (vars 2)
						`(sylc xElL ,(cong2 `(opsSym ,(at 6 4)) '(opsSym anr))
							(Lsyl lkStepO ,(put-as 'b1 'hB (put-as 'c1 'hC
								`(iand
									(iand (mEqTrd ,(at 8 3) (Lsyl xEq2 (opsSym ,(at 8 7))))
										(sylc xElL ,(cong2 `(opsSym ,(at 8 7)) (cong2 `(opsSym ,(fst (fst (up 8)))) `(opsSym ,(at 8 8)))) (La1i (nvNI hB hC))))
									(iand (sylc xElL ,(cong2 `(opsSym ,(at 8 8)) `(Lsyl xEq2 (opsSym ,(at 8 2)))) (La1i (nvQI hC)))
										(orld (iand (Lsyl (bi2i nvXAt) ,(at 8 8)) ,(at 8 5))))))))))
					(iand ,(fst (snd (fst (up 5)))) (mEqTrd ,(snd (up 5)) (Lsyl xEq1 (opsSym (mEqTrd ,(at 5 4) ,(state-eq same same same (at 5 3)))))))
					,(el `(Lsyl ylStepOut (iand (mEqTrd ,(at 7 3) (Lsyl xEq2 (opsSym ,(at 7 1)))) (sylc xElL (Lsyl xEq1 ,(at 7 4)) ,(at 7 6))))
						(el-ex '(b1 d) (leaf (let ((q `(Lsyl (nvQOut hC ,AT) ,(fst (snd 'anr)))))
							(split (snd (snd 'anr))
								(wits `((y3 ,(vars 2)))
									`(mpbird (Lsyl congr_yl_until ,(iands same same same same '(opsSym anr)))
										(Lsyl lkEnd (iand
											,(split (at 10 7)
												`(sylc absurd (La1i no) (mEqTrd (opsSym ,(snd (list 'Lsyl q (up 3)))) ,(fst 'anr)))
												`(sylc xElL (Lsyl xEq2 (opsSym (mEqTrd ,(snd 'anr) (Lsyl xEq1 ,(snd (list 'Lsyl q (up 3))))))) ,(snd (snd (fst (up 11))))))
											(mEqTrd anr (Lsyl xEq1 ,(snd (at 10 9))))))))
								`(sylc absurd ,(fst 'anr) (Lsyl (bi2i nvXAt) ,(fst (list 'Lsyl q 'anl)))))))))))))
		(theorem F pub nv_block ((P B C class) (hB #"xSet B") (hC #"xSet C") (no #"~ yl_has P B")) #"skv_is (yl_open P (nv_N B C)) B (pr (sxd_from1 mz) (yl_out B))"
			(named `(ax_mp tru (!! lkIsI w1 hB ,(pS NO (num 13) 'hB)
				,(wits `((b1 hB) (c1 hC))
					`(sylc xElL ,(cong2 (at 2 1) (cong2 same `(Lsyl xEq2 ,(at 2 1))))
						(Lsyl (ylOpenR ,NO) (sylc xElL ,(cong2 `(opsSym ,(at 2 1)) (cong2 same `(opsSym ,(at 2 2)))) (La1i (nvNI hB hC))))))
				,(wits `((b1 hB))
					(el `(Lsyl (ylOpenE ,V) (sylc xElL (Lsyl xEq1 (opsSym anr)) (Lsyl anr anl))) (el-or
						(leaf `(sylc absurd (La1i no) (Lsyl (yoHasI ,V) (sylc xElL (Lsyl xEq1 ,(at 2 1)) anr))))
						(el-ex '(s c) (leaf `(mEqTrd ,(fst 'anr) ,(cong2 (snd (fst `(Lsyl (nvNOut hB hC) ,(snd 'anr)))) `(Lsyl xEq2 ,(at 2 1))))))))))))) 
		(theorem F pub nv_own ((B C class) (hB #"xSet B") (hC #"xSet C")) #"yl_own (nv_N B C) (nv_X C) (nv_Q C) mz"
			(let ((row (put-as 'b 'hB (put-as 's NO `(sylc xElL ,(cong2 `(opsSym ,(at 3 2)) (cong2 '(opsSym anr) `(opsSym ,(at 3 1)))) (La1i (nvNI hB hC)))))))
				(named `(!! ax_gen c (iani
					(Lsyl (Lsyl ,row (iand (La1i tru) Lid))
						(eori (eori (bi1i nvXAt) ,(uses '(x) '(Lsyl (!! ylHasE x) Lid) '(Lsyl (nvQC hC) anr))) nvNone))
					(ax_mp (Lsyl nvNone anr) inot))))))
))
