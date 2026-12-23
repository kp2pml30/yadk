# From a row to its pattern: the block for the rows left goes on within the 1st one
(define-library (frontend sx baseline proof sim-rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-calls) calls)
		(only (frontend sx baseline proof queue-loop) clash-nodes facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) closed spec val-set)
		(only (frontend sx baseline proof sim-state) state-of)
		(only (frontend sx baseline proof sim-left) left-is)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-body) F) frontend/sx/baseline/proof/sim-body:)
		(prefix (only (frontend sx baseline proof sim-pats) F) frontend/sx/baseline/proof/sim-pats:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-rows"))
		(import-unit F frontend/sx/baseline/proof/sim-body:F)
		(import-unit F frontend/sx/baseline/proof/sim-pats:F)
		(define V 'xSetS)
		(define any `(La1i ,V))

		# -- The 1st of the rows left, and those after it

		(define (row-at x y) (string-append "(pNat " x " -> (pr (pAdd P " x ") " y " e. M <-> pr " x " " y " e. R))"))
		(theorem F sksFromAtC ((M P R X Y U W class)) (string-append "X = U /\\ Y = W -> (" (row-at "X" "Y") " <-> " (row-at "U" "W") ")") (proof (by congr)))
		(theorem F sksFromE ((M P R X Y class) (bound x2 y2 set) (hx #"xSet X") (hy #"xSet Y")) (string-append "sks_from M P R -> " (row-at "X" "Y"))
			(spec '(x2 y2) 'sksFromAtC '((La1i hx) (La1i hy)) 'Lid))
		(theorem F sksFromI ((M P R class) (bound x y set)) (string-append "A. x A. y " (row-at "x" "y") " -> sks_from M P R") 'Lid)
		(theorem F sksFromFirst ((M V R class) (p set) (hv #"xSet V")) #"pNat p /\ sks_from M p (sxd_cons V R) -> skv_is M p V"
			`(!! skvI n1 w1 ,any (La1i hv) (bitrd
				(Lsyl skqPosC (mEqTrd anr (opsSym (Lsyl pAdd0 (Lsyl anl anl)))))
				(bitrd (Lmpd (La1i pZeroNat) (Lsyl (!! sksFromE x2 y2 ,(num 0) ,V) (Lsyl anr anl)))
					(!! opsUse y1 (La1i ,(num 0)) (bitrd (Lsyl skqPosC (opsSym anr)) (Lsyl skvConsZero anr)))))))
		(theorem F sksFromRest ((M V R class) (p set)) #"pNat p /\ sks_from M p (sxd_cons V R) -> sks_from M (ms p) R"
			`(Lsyl (!! sksFromI x1 w1) (!! iald x1 (!! iald w1 (exp
				(bitrd (Lsyl skqPosC (opsSym (sylc skqAddM (Lsyl anl anl) anr)))
					(bitrd (Lmpd (Lsyl pSuccNat anr) (Lsyl (!! sksFromE x2 y2 smMsSet ,V) (Lsyl anr anl)))
						(!! opsUse y1 (La1i smMsSet) (bitrd (Lsyl skqPosC (opsSym anr)) (Lsyl skvConsUp anr))))))))))
		(theorem F sksPastNat ((M P U G class)) #"sks_past M P U G -> pNat P" (with-dummies (x q j h) 'anl))
		(define row-types"((sx_isSPat q /\\ sx_isNat j) /\\ sx_isList sxt_SRow r)")
		(theorem F sksRowAt ((M class) (p q j r set))
			(string-append row-types " /\\ (pNat p /\\ sks_from M p (srd_rows (sx_Cons (sx_row q j) r))) -> skv_is M p (pr (srd_pat q) (natv j)) /\\ sks_from M (ms p) (srd_rows r)")
			`(Lsyl (iand (sksFromFirst (xSetP srd_patSet sxd_natvSet)) sksFromRest) (iand (Lsyl anl anr)
				(mpbid (Lsyl congr_sks_from (iand ,refl (iand ,refl
						(mEqTrd (sylc srd_rowsCons (Lsyl (sylc sx_isSRow_row anl anr) (Lsyl anl anl)) (Lsyl anr anl)) (sylc sxd_consEq (La1i srd_rowRow) ,refl)))))
					(Lsyl anr anr)))))

		# -- The start of a row

		# the pattern O alone matches as the spine of it does
		(define nil `(smBindNil ,(num 0) ,V))
		(define nil-set (pS (num 3) (num 0)))
		(theorem F sksSameOneAt ((O class) (u g y set) (bound k set) (ho #"xSet O"))
			#"sxm_binds O u g y <-> sxm_binds (sxm_pArg O sxm_pNil) (pr u mz) g y"
			`(ibii (Lsyl (sksBindArg ho ,nil-set ,V ,(num 0) ,V) (iand Lid (La1i (ax_mp (iani mEqId mEqId) (bi2i ,nil)))))
				(Lsyl (!! eex k (mpbid (Lsyl smBindC (iand (iand ,refl ,refl) (iand ,refl (opsSym (Lsyl anr (Lsyl (bi1i ,nil) anr)))))) anl))
					(bi1i (!! sksArgAt k ho ,nil-set ,V ,(num 0))))))
		(theorem F sksSameI ((O U G S W H class) (bound y set)) #"A. y (sxm_binds O U G y <-> sxm_binds S W H y) -> sksSame O U G S W H" 'Lid)
		(theorem F sksSameOne ((O class) (u g set) (ho #"xSet O")) #"sksSame O u g (sxm_pArg O sxm_pNil) (pr u mz) g"
			'(ax_mp (!! ax_gen y1 (!! sksSameOneAt k1 ho)) (!! sksSameI y1)))

		(define (failing d y) (string-append "(skq_placed Q A (natv F) " d " " y " /\\ sks_row Q A " d " X M (ms P) B U G C)"))
		(theorem F sksFailC ((Q A F X M P B U G C D E Y Z class)) (string-append "D = E /\\ Y = Z -> (" (failing "D" "Y") " <-> " (failing "E" "Z") ")") (proof (by congr)))
		(theorem F sksFail15 ((Q A F X M P B U G C class)) #"natv F = Tb1 (Tb1 (Tb1 u1)) -> sksOnFail Q A F X M P B U G C" (with-dummies (d y) '(orld Lid)))
		(theorem F sksFailAt ((Q A F X M P B U G C class) (bound d y set)) (string-append "E. d E. y " (failing "d" "y") " -> sksOnFail Q A F X M P B U G C") '(orrd Lid))
		(theorem F sksFailI ((Q A F X M P B U G C D Y class) (bound d y set) (hd #"xSet D") (hy #"xSet Y")) (string-append (failing "D" "Y") " -> sksOnFail Q A F X M P B U G C")
			`(Lsyl (!! sksFailAt d y) ,(exists '(d y) 'sksFailC '((La1i hd) (La1i hy)) 'Lid)))
		(theorem F sksFailRest ((Q A F X M P B U G C D class) (bound k set) (hd #"xSet D"))
			#"E. k skq_placed Q A (natv F) D k /\ sks_row Q A D X M (ms P) B U G C -> sksOnFail Q A F X M P B U G C"
			`(imp (!! eex k (exp (!! sksFailI d5 y5 hd ,V)))))
		(theorem F sksAnonTy((v set)) #"sx_isSEnv (sx_vAnon v) -> sx_isSEnv v"
			(open '(!! sksSEnv a b m1 m2) (list '() (clash-nodes 'vAnon 'vNone 'anr)) (list '(a b) (clash-nodes 'vAnon 'vHas (snd 'anr)))
				(list '(a) `(mpbird (Lsyl congr_sx_isSEnv (Lsyl sx_vAnon_inj1 ,(snd 'anr))) ,(fst 'anr)))))

		# the block for a failure is 15, or the one of the rows after it
		(define after "(sx_dRows r2 e w n)")
		(define first-types (string-append "(((sx_isSPat q /\\ sx_isNat j) /\\ sx_isList sxt_SRow r2) /\\ (sx_isSExp e /\\ sx_isSEnv w))"))
		(theorem F sksRowsFirst ((Q A F class) (r q j r2 e w n e2 z s set) (bound d0 set) (hf #"xSet F"))
			(string-append "(" first-types " /\\ (r = sx_Cons (sx_row q j) r2 /\\ sk_body e j = sx_Some e2)) /\\ "
				"(sks_sim Q A (sx_dRows r e w n) z s /\\ (natv F = Tb1 (Tb1 (Tb1 u1)) \\/ E. d0 skq_placed Q A (natv F) " after " d0)) -> "
				"sks_sim Q A (sx_dPats (sx_Cons (sx_at q) sx_Nil) w n sx_Z F e2) z s")
			(uses '(m p b u g c) '(Lsyl (!! sks_rowsE m p b u g c) (Lsyl sks_rows_only (Lsyl anl anr)))
				(uses '(v y) `(Lsyl (!! sks_rowE v y) ,(pth 'anr 'anr 'anr))
					(let*
						((old (λ (p) `(Lsyl ,p ,(up 2)))) (rows '(Lsyl anr anl)) (types (old (pth 'anl 'anl))) (given (old (pth 'anl 'anr))) (fail (old (pth 'anr 'anr)))
							(w-is (fst 'anr)) (row (snd 'anr)) (b-is (pth row 'anl 'anl)) (z-is (pth row 'anl 'anr 'anl)) (env (pth row 'anl 'anr 'anr))
							(from (pth row 'anr 'anl)) (kont (pth row 'anr 'anr)) (past (pth rows 'anr 'anl))
							(v-ty `(Lsyl sksAnonTy (mpbid (Lsyl congr_sx_isSEnv ,w-is) ,(pth types 'anr 'anr)))))
						(note `(Lsyl sksRowAt (iand ,(fst types) (iand (Lsyl sksPastNat ,past)
								(mpbid (Lsyl congr_sks_from (iand ,refl (iand ,refl (Lsyl congr_srd_rows ,(fst given))))) ,from))))
							(let ((up3 (λ (p) `(Lsyl ,p ,(up 3)))) (up4 (λ (p) `(Lsyl ,p ,(up 4)))))
								`(!! opsUse q3 (La1i srd_patSet) (!! opsUse j3 (La1i sxd_natvSet)
									(Lsyl (sksPatsIn ,(closed 'sx_Cons_set (closed 'sx_at_set V) 'sx_Nil_set) ,V ,V sx_Z_set hf ,V)
										(iand ,(up3 (fst rows)) (iand
											(iand (iand ,(up3 past) (mpbird (Lsyl congr_skv_is (iand ,refl (iand ,refl (sylc xPairEq ,(at 2 1) ,(at 2 2))))) ,(fst (at 3 1))))
												(mpbird (Lsyl congr_sxm_nth (iand ,(at 2 2) (iand ,(up3 b-is) ,refl)))
													(Lsyl (sksBodyOf ,V ,V) (iand (iand ,(up3 (pth types 'anr 'anl)) ,(up3 (pth types 'anl 'anl 'anr))) ,(up3 (snd given))))))
											(iand
												(Lsyl ,(left-is V (pS (num 4) 'srd_patSet nil-set) `(xSetP ,V ,(num 0))) (iand
													(iand (mpbird (Lsyl congr_sks_env (iand ,(up3 w-is) (iand ,refl ,(up3 z-is)))) (Lsyl (sksEnvAnonI ,(val-set V)) ,(up3 env)))
														(mpbird (Lsyl congr_sks_kont (iand ,refl (iand ,refl (iand ,refl (iand ,(up3 w-is) (iand ,(up3 z-is) ,refl))))))
															(Lsyl (sksKontPush ,(val-set V)) (iand ,(up3 v-ty) ,(up3 kont)))))
													(iand (mpbird (Lsyl congr_sks_asks (iand ,refl (iand ,(up3 z-is) (iand ,refl (iand ,refl ,refl)))))
															(La1i (ax_mp sksFields0I (sksAsksAtI sx_Nil_set ,nil-set ,(num 0)))))
														(mpbird (Lsyl congr_sksSame (iand ,(at 2 1) (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,refl)))))) (La1i (sksSameOne srd_patSet))))))
												(iand (mpbird (Lsyl congr_skd_drop (iand (La1i natv_Z) (iand ,refl ,refl))) (La1i (sksDrop0I ,V)))
													,(open (up3 fail)
														(list '() '(Lsyl sksFail15 anr))
														(list '()
															`(Lsyl (!! sksFailRest d0,(closed 'sx_dRows_set V V V V)) (iand anr
																(mpbird (Lsyl congr_sks_row (iand ,refl (iand ,refl (iand
																		(Lsyl congr_sx_dRows (iand ,refl (iand ,refl (iand ,(up4 w-is) ,refl))))
																		(iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,refl))))))))))
																	(Lsyl ,(state-of 'sks_row V V V V V)
																		(iand (iand ,(up4 b-is) (iand ,(up4 z-is) ,(up4 env))) (iand ,(snd (at 4 1)) ,(up4 kont))))))))))))))))))))))

		# -- The step at the rows left

		(define rows-left '(wceq R (sx_Cons (sx_row Q J) S)))
		(define (body-is v) (list 'wceq '(sk_body E J) v))
		(define rows-step '(sk_step (sx_dRows R E W N) L A))
		(generate F (λ (env mutation)
			(calls env '(sk_rows sk_rows__1)
				`((sksStepNoRow (R E W N L A) ((wceq R (sx_Nil))) ,rows-step)
					(sksStepNoBody (R E W N L A Q J S) (,rows-left ,(body-is '(sx_None))) ,rows-step)
					(sksStepLastRow (R E W N L A Q J S B) (,rows-left ,(body-is '(sx_Some B)) (wceq S (sx_Nil))) ,rows-step)
					(sksStepRow (R E W N L A Q J S B) (,rows-left ,(body-is '(sx_Some B)) (wceq (sx_head S) (sym_Cons))) ,rows-step)))))))
