# What a program does with its input, from the value that its function 0 gives
(define-library (frontend sx link run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(frontend sx source tac)
		(prefix (only (frontend sx link octets) F) frontend/sx/link/octets:))
	(export F)
	(begin
		(define F (unit "frontend/sx/link/run"))
		(import-unit F frontend/sx/link/octets:F)

		# -- The results of main
		(def F pub slk_res ((M class) (dummy o set)) wff #"E. o (M = sx_ok o /\ sx_isList sxt_Nat o) \/ slk_ok M /\ ~ sx_head M = sym_ok")
		(theorem F slkResIs ((M class) (bound o set)) #"slk_res M <-> E. o (M = sx_ok o /\ sx_isList sxt_Nat o) \/ slk_ok M /\ ~ sx_head M = sym_ok"
			'(ibii Lid Lid))
		(theorem F pub slk_resC ((M N class)) #"M = N -> (slk_res M <-> slk_res N)"
			'(oreqd (!! exeqd o1 (aneq1d Teqeq1)) (aneqd slk_okC (noteqd (Lsyl Teqeq1 sx_headEq)))))
		(theorem F pub slk_resOk ((O class)) #"sx_isList sxt_Nat O -> slk_res (sx_ok O)"
			`(!! opsUse o1 sx_indSet (Lsyl (bi2i (!! slkResIs o1)) (orld ,(ex '(o1)
				`(iand (Lsyl sx_ok_eq ,(sym 'anr)) (mpbird (Lsyl sx_indCong anr) anl)))))))
		(theorem F pub slk_resNode ((S L class) (h #"ws_isSet S") (n #"~ S = sym_ok")) #"slk_oks L -> slk_res (sx_node S L)"
			`(Lsyl (bi2i (!! slkResIs o1)) (orrd (iand (slk_okNode h) (La1i (mtbir (ax_mp sx_headNode Teqeq1) n))))))

		(define names '(ax_mp h anl))
		(define ok= '(ax_mp h (Lsyl anr (Lsyl anr anr))))
		(define (b-eq p) `(sylc xPairEq ,refl (sylc xPairEq ,p ,refl)))
		(define (nats= i w) `(Lsyl sx_indCong (sylc xPairEq ,i ,w)))

		(theorem F slkRun ((C P X V F class) (h #"slk_io C") (v #"xSet V") (f #"xSet F"))
			#"(sx_isList sxt_SFun P /\ sx_isList sxt_Nat X) /\ (sxm_gives (srd_prog P) (slk_val C X) V /\ sxm_out V F) -> sxm_run (srd_prog P) (sxd_bytes X) = F"
			(let ((all (up 4)))
				(gets 0 '((i1 (La1i sxd_spSet)) (w1 (La1i slk_valSet)) (v1 (La1i v)) (f1 (La1i f)))
					(tr `(Lsyl srdRunC ,(sym (at 4 1)))
						(tr `(Lmpd (mpbird (Lsyl srdOutC (iand ,(at 4 3) ,(at 4 4))) ,(snd (snd all)))
								(sxn_syl3 srd_runIs ,(fst (fst all))
									(mpbird ,(nats= (at 4 1) (at 4 2)) (Lsyl (slk_listVal h) ,(snd (fst all))))
									(mpbird (Lsyl srdGivesC (iand ,(at 4 2) ,(at 4 3))) ,(fst (snd all)))))
							(at 4 4))))))
		(define (run-of out) `(exp (exp (exp (exp (Lsyl (slkRun h slk_valSet ,(car out)) (iand (Lsyl anl anl) (iand (Lsyl anr anl) ,(cadr out)))))))))

		(theorem F slkOutAt ((V F class) (bound s w t set))
			#"sxm_out V F <-> E. s E. w ((V = sxm_ok w /\ sxm_nats s w) /\ F = io_ok s) \/ E. t E. w ((V = pr t w /\ ~ t = Tb1 u2) /\ F = io_err)"
			'(ibii Lid Lid))
		(define (out p) `(Lsyl (bi2i (!! slkOutAt s1 w1 t1)) ,p))
		(theorem F slkOutOk ((C O class) (h #"slk_io C")) #"sx_isList sxt_Nat O -> sxm_out (slk_val C (sx_ok O)) (io_ok (sxd_bytes O))"
			(gets 0 '((s1 (La1i sxd_spSet)) (w1 (La1i slk_valSet)))
				(out `(orld ,(ex '(s1 w1)
					`(iand (iand ,(to `(Lsyl (slk_valOk h) (Lsyl slk_okList ,(up 2))) (b-eq (at 2 2)))
							(mpbird ,(nats= (at 2 1) (at 2 2)) (Lsyl (slk_listVal h) ,(up 2))))
						(sylc xPairEq ,refl ,(sym (at 2 1)))))))))
		(theorem F pub slk_runOk ((C P X O class) (h #"slk_io C"))
			#"sx_isList sxt_SFun P -> sx_isList sxt_Nat X -> sxm_gives (srd_prog P) (slk_val C X) (slk_val C (sx_ok O)) -> sx_isList sxt_Nat O -> sxm_run (srd_prog P) (sxd_bytes X) = io_ok (sxd_bytes O)"
			`(exp (exp (exp (Lsyl (slkRun h slk_valSet (xSetP ,(num-set 0) sxd_spSet))
				(iand (Lsyl anl anl) (iand (Lsyl anr anl) (Lsyl (slkOutOk h) anr))))))))

		# -- Another constructor
		(theorem F slkNotOk ((C class) (bound s t set) (h #"slk_io C")) #"sxb_ap C s = Tb1 u2 -> s = sym_ok"
			`(!! opsUse t (La1i (ax_mp sym_ok_nat ws_natSet))
				,(tr `(Lsyl (!! slkNamesInj s t ,names) ,(tr 'anl (sym (tr `(sylc sxb_apEq ,refl anr) `(La1i ,ok=))))) 'anr)))
		(theorem F slkNodeOf ((X class)) #"slk_ok X -> slk_node X" '(Lsyl (ax_mp (! slkParts X mz) anl) anr))
		(theorem F slkOutErr ((C R class) (h #"slk_io C")) #"slk_ok R /\ ~ sx_head R = sym_ok -> sxm_out (slk_val C R) io_err"
			(open '(Lsyl (bi1i (!! slkNodeIs s2 l2)) (Lsyl slkNodeOf anl))
				(list '(s2 l2)
					(gets 0 `((t1 (La1i (ax_mp (iani ,names ws_setSet) slkNamesSet))) (w1 (La1i slk_valsSet)))
						(let ((r= (fst (down (down 'anr)))))
							(out `(orrd ,(ex '(t1 w1)
								`(iand (iand
										,(to (tr `(Lsyl slk_valEq ,r=) `(Lsyl (slk_valNode ,names ws_setSet) ,(snd (down (down 'anr))))) `(sylc xPairEq ,(at 2 1) ,(at 2 2)))
										(mtd ,(downs 2 '(Lsyl anr anl))
											(exp ,(tr `(Lsyl (mEqTrd sx_headEq (La1i sx_headNode)) ,(down r=)) `(Lsyl (!! slkNotOk s2 t2 h) ,(tr (sym (down (at 2 1))) 'anr))))))
									,refl)))))))))
		(theorem F pub slk_runErr ((C P X R class) (h #"slk_io C"))
			#"sx_isList sxt_SFun P -> sx_isList sxt_Nat X -> sxm_gives (srd_prog P) (slk_val C X) (slk_val C R) -> slk_ok R /\ ~ sx_head R = sym_ok -> sxm_run (srd_prog P) (sxd_bytes X) = io_err"
			`(exp (exp (exp (Lsyl (slkRun h slk_valSet (xSetP ,(num-set 1) ,(num-set 0)))
				(iand (Lsyl anl anl) (iand (Lsyl anr anl) (Lsyl (slkOutErr h) anr))))))))

		# -- No result
		(theorem F slkRunMz ((G wff) (P I class) (bound w v f set)
				(n #"G -> ~ E. w E. v E. f (sxm_nats I w /\ (sxm_gives P w v /\ sxm_out v f))"))
			#"G -> sxm_run P I = mz"
			`(Lsyl (bi2i (!! df_cleq x1)) (!! iald x1 (binthd
				(mtbird (La1i (!! mBeta u1 @ !! exeqd w @ !! exeqd v @ !! exeqd f @ aneq2d elemEq))
					(mtd n (La1i (!! eximi w @ !! eximi v @ !! eximi f anl))))
				(La1i mNoBits)))))
		(theorem F pub slk_runBad ((C P class) (i set) (bound x set) (h #"slk_io C"))
			#"~ E. x (sx_isList sxt_Nat x /\ i = sxd_bytes x) -> sxm_run P i = mz"
			`(!! slkRunMz w1 v1 f1 (ax_mp ,(el-ex '(w1 v1 f1) '(Lsyl (Lsyl (!! eximi x (iand anl (Lsyl anl anr))) (!! slk_listOf x h)) anl)) con3)))
		(theorem F slkOutNone ((C Y class) (f set) (h #"slk_io C")) #"slk_ok Y /\ sxm_out (slk_val C (sx_ok Y)) f -> sx_isList sxt_Nat Y"
			(let ((y= '(Lsyl (slk_valOk h) (Lsyl anl anl))) (v= (fst (fst 'anr))))
				(open 'anr
					(list '(s1 w1)
						(open `(Lsyl (!! slk_listOf x1 h) ,(snd (fst 'anr)))
							(list '(x1)
								`(mpbird
									(Lsyl sx_indCong (sxn_syl3 (slk_valInj ,names) ,(downs 2 'anl) (Lsyl slk_okList ,(fst 'anr))
										,(tr (sym ((at-of (meet '(5 (the y slk_valSet) . 0) '(5 w1 . 0) (tr2 (down y=) (down v=)))) 'w1)) (snd (snd 'anr)))))
									,(fst 'anr)))))
					(list '(t1 w1)
						`(sylc absurd ,(snd (fst 'anr)) ,((at-of (meet '(t1 . w1) '(5 (the y slk_valSet) . 0) (tr2 v= y=))) 't1))))))
		(theorem F pub slk_runNone ((C P X Y class) (h #"slk_io C"))
			#"sx_isList sxt_SFun P -> sx_isList sxt_Nat X -> sxm_gives (srd_prog P) (slk_val C X) (slk_val C (sx_ok Y)) -> slk_ok Y /\ ~ sx_isList sxt_Nat Y -> sxm_run (srd_prog P) (sxd_bytes X) = mz"
			(lets ((given (fst (up 3))) (run (snd (up 3))) (typed (fst (fst given)))
					(w= `(sylc srd_natsFun (mpbird ,(nats= (at 3 1) refl) ,(fst run))
							(mpbird ,(nats= (at 3 1) (at 3 2)) (Lsyl (slk_listVal h) ,(snd typed)))))
					(v= `(sxn_syl3 srd_givesFun ,(fst typed) ,(fst (snd run))
							(mpbird (Lsyl srdGivesC (iand ,(tr w= (at 3 2)) ,(at 3 3))) ,(snd (fst given))))))
				`(exp (exp (exp (!! slkRunMz w1 v1 f1 (mtd (Lsyl anr anr)
					(Lcom12 ,(el-ex '(w1 v1 f1) (leaf
						(gets 0 '((i1 (La1i sxd_spSet)) (w2 (La1i slk_valSet)) (u1 (La1i slk_valSet)))
							`(Lsyl (slkOutNone h) (iand ,(fst (snd given))
								(mpbird (Lsyl srdOutC (iand ,(sym (tr v= (at 3 3))) ,refl)) ,(snd (snd run))))))))))))))))))
