# A read of a slot, from its lowering
(define-library (backend object proof get)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(backend object proof text)
		(only (backend object proof eval) equation)
		(prefix (only (backend object proof args) F) backend/object/proof/args:)
		(prefix (only (backend object proof rel) F) backend/object/proof/rel:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/get"))
		(import-unit F backend/object/proof/args:F)
		(import-unit F backend/object/proof/rel:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define any-ty (pS (num 2) (num 0)))
		(define word (pS (num 0) (num 64)))

		(theorem F congr_sx_isOKnown ((A1 B1 class)) #"A1 = B1 -> (sx_isOKnown A1 <-> sx_isOKnown B1)" 'sx_indCong)
		(def F local obl_numCase ((K class) (dummy c set)) wff #"sx_head K = sym_kNum -> E. c (sx_isNat c /\ K = sx_kNum c)")
		(define F (congr-lemmas F '((obl_numCase 1 #t))))
		(theorem F obl_numNot ((K class) (h #"~ sx_head K = sym_kNum")) #"obl_numCase K" (named '(ax_mp h absurd)))
		(theorem F obl_numIs ((a set)) #"sx_isNat a -> obl_numCase (sx_kNum a)"
			`(exp ,(put-names '() `((c1 ,V)) (λ (lf eq) (lf '(and (sx_isNat c1) (= (sx_kNum a) (sx_kNum c1))) `(iand anl ,same))))))
		(define (head-not a) `(mt (mEqTrd (La1i (ax_mp sx_headNode Teqcom)) Lid) ,(sx-sym-ne a 'kNum)))
		(theorem F obl_headAny () #"~ sx_head sx_kAny = sym_kNum" (head-not 'kAny))
		(theorem F obl_headOther () #"~ sx_head sx_kOther = sym_kNum" (head-not 'kOther))
		(theorem F obl_numAll ((K class) (bound a u v set)) #"sx_isOKnown K -> obl_numCase K"
			(let ((in (λ (set p) `(sylc (!! sx_abI u v congr_obl_numCase) ,set ,p))))
				`(Lsyl (!! sx_abE u v congr_obl_numCase) (!! sx_isOKnownInd a
					(ax_mp tru ,(in '(La1i sx_kAny_set) '(La1i (obl_numNot obl_headAny))))
					(ax_mp tru ,(in '(La1i sx_kOther_set) '(La1i (obl_numNot obl_headOther))))
					,(in '(Lsyl sx_kNum_set sx_indSet) 'obl_numIs)))))
		(theorem F pub obl_numForm ((K class) (bound c set)) #"sx_isOKnown K /\ sx_head K = sym_kNum -> E. c (sx_isNat c /\ K = sx_kNum c)"
			'(Lmpd anr (Lsyl (!! obl_numAll a u v) anl)))

		(theorem F pub obl_inNext ((E T W f class) (g x k set) (hT #"xSet T") (hV #"xSet W"))
			#"obl_inBody (sx_oLet x f k) E g /\ (obl_knownAt (ol_result f) T W /\ obl_fitsVal (pr T W)) -> obl_inBody k (sx_Cons (sx_kBind x (ol_result f)) E) (yb_set g (natv x) (pr T W))"
			(let ((form (λ path (apply pth (cons `(Lsyl obl_formLet ,(pth 'anl 'anl 'anl)) path)))))
				`(iand (iand ,(form 'anr 'anr) (Lsyl anr (Lsyl obl_fitsLet ,(pth 'anl 'anl))))
					(Lsyl (obl_sourceSet hT hV) (iand ,(pth 'anl 'anr) (iand (iand ,(form 'anl) (Lsyl ol_resultTy ,(form 'anr 'anl))) anr))))))
		(theorem F obl_anyNum ((K C class)) #"K = sx_kAny -> ~ K = sx_kNum C"
			'(mtd (La1i obl_headAny) (exp (mEqTrd (Lsyl sx_headEq (mEqTrd (opsSym anl) anr)) (La1i sx_headNode)))))
		(theorem F pub obl_knownAny ((K W class)) #"K = sx_kAny -> obl_knownAt K yo_any W"
			`(iand (ibid (La1i ,same) (exp (mEqTrd (Lsyl sx_headEq anl) (La1i sx_headNode))))
				(!! iald c1 (exp (sylc absurd (Lsyl obl_anyNum anl) anr)))))
		(theorem F obl_anyWord ((n set)) #"~ yo_any = yb_bv n" `(obl_tagNe ,(num 2) ,(num 0) ,(num 0) ,V ,(ne 2 0)))
		(theorem F obl_fitsAny1 ((W class) (hV #"xSet W")) #"T. -> obl_fitsVal (pr yo_any W)"
			`(!! iald n1 (!! iald x1 (exp (sylc absurd (La1i obl_anyWord) ,(fst `(xInjD ,any-ty hV ,(pS (num 0) V) ,V anr)))))))
		(theorem F pub obl_fitsAny ((W class) (hV #"xSet W")) #"obl_fitsVal (pr yo_any W)" '(ax_mp tru (obl_fitsAny1 hV)))
		(generate F (λ (env mutation) (list (equation env '(obq_resultGet (Y I) () (ol_result (sx_oGet Y I)))))))

		# The bodies of the output
		(define n64 (numeral 64))
		(define (tmp f k) `(sx_bLet (sx_Z) ,f ,k))
		(define eights '(nat_dbl (nat_dbl (nat_dbl (ol_x c)))))
		(define sub-load (tmp `(sx_bSub ,n64 (ol_x y) (sx_Z)) `(sx_bLet (ol_x x) (sx_bLoad (sx_Z) ,(numeral 8)) J)))
		(define known-body (tmp `(sx_bConst ,n64 ,eights) sub-load))
		(define any-body
			(tmp `(sx_bConst ,n64 ,(numeral 2)) (tmp `(sx_bAdd ,n64 (ol_x i) (sx_Z)) (tmp `(sx_bShl ,n64 ,(numeral 3) (sx_Z)) sub-load))))
		# in the context (sx_isOTerm (sx_oLet x (sx_oGet y i) k) /\ sx_isBTerm J) /\ G, by SLOT, the equation of `ol_slot`
		(define let-form `(Lsyl obl_formLet ,(pth 'anl 'anl)))
		(define get-form `(Lsyl obl_formGet ,(pth let-form 'anr 'anl)))
		(define (text body extra slot)
			`(mEqTrd (Lsyl congr_sxd_term (mEqTrd (La1i obq_letGet) ,slot))
				,(cdr ((decoder (append extra `((x . ,(pth let-form 'anl)) (y . ,(pth get-form 'anl)) (i . ,(pth get-form 'anr)) (J . ,(pth 'anl 'anr))))) body))))
		(theorem F obl_textGetK ((e x y i k c set) (J class))
			#"(sx_isOTerm (sx_oLet x (sx_oGet y i) k) /\ sx_isBTerm J) /\ (sx_isNat c /\ ol_known i e = sx_kNum c) -> sxd_term (ol_let (ol_x x) (sx_oGet y i) e J) = yb_let mz (yb_const u40 (natv (nat_dbl (nat_dbl (nat_dbl (ol_x c)))))) (yb_let mz (yb_sub (ms (ms (natv y))) mz) (yb_let (ms (ms (natv x))) (mem_raw_load mz u8) (sxd_term J)))"
			(text known-body '((c . (Lsyl anl anr))) '(Lsyl obq_slotKnown anrr)))
		(theorem F obl_textGet ((e x y i k set) (J class))
			#"(sx_isOTerm (sx_oLet x (sx_oGet y i) k) /\ sx_isBTerm J) /\ ~ sx_head (ol_known i e) = sym_kNum -> sxd_term (ol_let (ol_x x) (sx_oGet y i) e J) = yb_let mz (yb_const u40 u2) (yb_let mz (yb_add (ms (ms (natv i))) mz) (yb_let mz (yb_shl (Tb1 u1) mz) (yb_let mz (yb_sub (ms (ms (natv y))) mz) (yb_let (ms (ms (natv x))) (mem_raw_load mz u8) (sxd_term J)))))"
			(text any-body '() '(Lsyl obq_slot anr)))
		(theorem F obl_eights1 ((C class)) #"pNat C -> Tb0 (Tb0 (Tb0 (ms (ms C)))) = pAdd (pMul u8 C) u10" (proof (by lia)))
		(theorem F obl_eights ((c set)) #"sx_isNat c -> natv (nat_dbl (nat_dbl (nat_dbl (ol_x c)))) = pAdd (pMul u8 (natv c)) u10"
			(let* ((t0 '(Lsyl ol_xTy Lid)) (t1 `(Lsyl nat_dblTy ,t0)) (t2 `(Lsyl nat_dblTy ,t1)))
				`(mEqTrd (Lsyl sxa_dblV ,t2) (mEqTrd (Lsyl Tb0eq (mEqTrd (Lsyl sxa_dblV ,t1) (Lsyl Tb0eq (mEqTrd (Lsyl sxa_dblV ,t0) (Lsyl Tb0eq obl_xVal)))))
					(Lsyl obl_eights1 natvNat)))))

		# A step of the program from a let whose op decodes to O
		(theorem F obl_letStep1 ((Q O X J class) (h n g r set) (bound x1 f1 j1 k1 v2 n2 i2 e2 set) (hO #"xSet O") (hX #"xSet X") (hJ #"xSet J"))
			#"T. -> pr (yo_state h n g (yb_let X O J)) r e. yo_step Q -> E. v2 E. n2 E. i2 E. e2 (yo_op Q O h n g v2 i2 n2 e2 /\ (~ v2 = mz /\ r = pr e2 (yo_state i2 n2 (yb_set g X v2) J)))"
			`(La1i (ax_mp mEqId ,(of-names `((x1 hX) (f1 hO) (j1 hJ) (k1 ,(pS (num 5) 'hX 'hO 'hJ)))
				'(imp (= k1 (yb_let x1 f1 j1)) (imp (wcel (pr (yo_state h n g k1) r) (yo_step Q))
					(ex v2 (ex n2 (ex i2 (ex e2 (and (yo_op Q f1 h n g v2 i2 n2 e2) (and (not (= v2 mz)) (= r (pr e2 (yo_state i2 n2 (yb_set g x1 v2) j1)))))))))))
				'(!! obp_letE v2 n2 i2 e2)))))
		(theorem F pub obl_letStep ((Q O f class) (h n g x k r set) (bound v2 n2 i2 e2 set) (hO #"xSet O"))
			#"sx_isOTerm (sx_oLet x f k) /\ yod_op f = O -> pr (yo_state h n g (yod_term (sx_oLet x f k))) r e. yo_step Q -> E. v2 E. n2 E. i2 E. e2 (yo_op Q O h n g v2 i2 n2 e2 /\ (~ v2 = mz /\ r = pr e2 (yo_state i2 n2 (yb_set g (natv x) v2) (yod_term k))))"
			(let ((form '(Lsyl obl_formLet anll)))
				`(exp ,(mps '(!! obl_letStep1 x1 f1 j1 k1 v2 n2 i2 e2 hO sxd_natvSet sxd_trSet) '(La1i tru)
					`(sylc xElL (Lsyl xEq1 (Lsyl congr_yo_state (iand ,same (iand ,same (iand ,same
						(mEqTrd ,(mps 'yod_termLet (pth form 'anl) (pth form 'anr 'anl) (pth form 'anr 'anr)) (sylc xPairEq ,same (sylc xPairEq ,same (sylc xPairEq anlr ,same)))))))))
						anr)))))

		(define reads "(((yb_at g (natv y) yo_any (yo_ofObj o1) /\\ yo_has h o1 h1 r1 b1 s1 d1) /\\ (yb_at g (natv i) (yb_bv u40) p1 /\\ (paLT p1 r1 /\\ pr p1 c1 e. s1)))")
		(theorem F obl_opGet ((Q A I H M G W H2 M2 E class) (bound a1 i1 o1 h1 r1 b1 s1 d1 p1 c1 set) (hA #"xSet A") (hI #"xSet I"))
			#"yo_op Q (yo_readSlot A I) H M G W H2 M2 E -> E. o1 E. h1 E. r1 E. b1 E. s1 E. d1 E. p1 E. c1 ((yb_at G A yo_any (yo_ofObj o1) /\ yo_has H o1 h1 r1 b1 s1 d1) /\ (yb_at G I (yb_bv u40) p1 /\ ((paLT p1 r1 /\ pr p1 c1 e. s1) /\ W = pr yo_any c1))) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(of-names '((a1 hA) (i1 hI))
				'(imp (yo_op Q (yo_readSlot a1 i1) H M G W H2 M2 E)
					(and (ex o1 (ex h1 (ex r1 (ex b1 (ex s1 (ex d1 (ex p1 (ex c1 (and (and (yb_at G a1 T O) HAS) (and (yb_at G i1 N P) REST)))))))))) END))
				'(!! obp_opReadSlotE o1 h1 r1 b1 s1 d1 p1 c1)))
		(theorem F obl_stepGet ((Q class) (h n g x y i k r set) (bound o1 h1 r1 b1 s1 d1 p1 c1 set))
			(string-append "sx_isOTerm (sx_oLet x (sx_oGet y i) k) -> pr (yo_state h n g (yod_term (sx_oLet x (sx_oGet y i) k))) r e. yo_step Q -> E. o1 E. h1 E. r1 E. b1 E. s1 E. d1 E. p1 E. c1 "
				reads " /\\ r = pr mz (yo_state h n (yb_set g (natv x) (pr yo_any c1)) (yod_term k)))")
			(let* ((op-set (pS (num 10) (num 6) 'sxd_natvSet 'sxd_natvSet)) (inv `(Lsyl (!! obl_opGet a1 i1 o1 h1 r1 b1 s1 d1 p1 c1 sxd_natvSet sxd_natvSet) anrl))
					(end (λ path (apply pth (cons `(Lsyl ,(snd inv) anl) path)))) (fact (λ path (apply pth (cons 'anr path)))))
				`(exp (Lmpd ,(mps `(!! obl_letStep v2 n2 i2 e2 ,op-set) '(iand anl (La1i yod_opGet)) 'anr) ,(elim '(v2 n2 i2 e2)
					`(Lmpd ,(fst inv) ,(foldr (λ (x p) `(!! eximd ,x ,p))
						`(exp (iand (iand ,(fact 'anl) (iand ,(fact 'anr 'anl) ,(fact 'anr 'anr 'anl)))
							(mEqTrd ,(pth 'anlr 'anr 'anr) (sylc xPairEq ,(end 'anr 'anr) (Lsyl congr_yo_state (iand ,(end 'anl)
								(iand ,(end 'anr 'anl) (iand (Lsyl congr_yb_set (iand ,same (iand ,same ,(fact 'anr 'anr 'anr)))) ,same))))))))
						'(o1 h1 r1 b1 s1 d1 p1 c1))))))))

		# The output reads the slot, and both go on with the value under the name, the output at any text J
		(define (set-env name) `(abp_setSet ,V ,(pS name any-ty V)))
		(theorem F obl_goesOnGet ((P D L Q J class) (a e m t h n g v p q x y i k r set) (bound d set))
			#"yb_layout P D /\ (obl_inBody (sx_oLet x (sx_oGet y i) k) e g /\ (obl_store m n h L v p q /\ obl_env L v g t p q)) -> a = yb_state m t (sxd_term (ol_let (ol_x x) (sx_oGet y i) e J)) /\ sx_isBTerm J -> pr (yo_state h n g (yod_term (sx_oLet x (sx_oGet y i) k))) r e. yo_step Q -> E. d (r = pr mz d /\ obl_goes (yb_step P D) (obl_after L v p q (sx_Cons (sx_kBind x (ol_result (sx_oGet y i))) e) J k) a d)"
			(let* ((body (λ (dep) (pth (up dep) 'anl 'anr 'anl))) (typed (λ (dep) (pth (body dep) 'anl 'anl))) (state (λ (dep) (pth (up dep) 'anl 'anr 'anr)))
					(layout (λ (dep) (pth (up dep) 'anl 'anl))) (source (λ (dep) (pth (body dep) 'anr))) (facts (λ (dep) (at dep 2)))
					(get-ty (λ (dep) `(Lsyl obl_formGet ,(pth `(Lsyl obl_formLet ,(typed dep)) 'anr 'anl))))
					(texted (λ (dep fact) `(iand (iand ,(typed dep) ,(pth (up dep) 'anr 'anr)) ,fact)))
					# the step at depth DEP, by LEMMA, with the text of the body by TEXT-IS,which is CODE, and what else it takes, of the form ALSO
					(goes (λ (dep lemma code text-is also-form also)
						(with-names '((x1 sxd_natvSet) (y1 sxd_natvSet) (i1 sxd_natvSet)) (λ (lf eq)
							(let ((fact (facts dep)))
								(mps lemma (lf `(= a (yb_state m t ,code)) `(mEqTrd ,(pth (up dep) 'anr 'anl) (Lsyl congr_yb_state (iand ,same (iand ,same ,text-is)))))
									(lf '(and LAYOUT (and STATE (not (= x1 mz))))
										`(iand ,(layout dep) (iand ,(state dep) (Lsyl anl (Lsyl obl_fitsLet ,(pth (body dep) 'anl))))))
									(lf (also-form '(and (and (yb_at g y1 T O) HAS) (and (yb_at g i1 N p1) SLOT))) (also (fst fact)))
									`(Lsyl (obl_afterGood ,V ,V ,(set-env V)) (iand
										,(lf '(obl_source E1 (yb_set g x1 W)) `(Lsyl anr (Lsyl (obl_inNext ,any-ty ,V)
											(iand ,(body dep) (iand (La1i (ax_mp obq_resultGet obl_knownAny)) (La1i (obl_fitsAny ,V)))))))
										,(lf '(= d (yo_state h n (yb_set g x1 W) K1)) (at dep 3))))))))))
					(sub-load '(yb_let mz (yb_sub (ms (ms y1)) mz) (yb_let (ms (ms x1)) LOAD K1)))
					(bounds '(o1 h1 r1 b1 s1 d1 p1 c1)))
				(define (known dep)
					(let ((num (at dep 5)))
						`(mEqTrd (Lsyl obl_eights ,(fst num)) (Lsyl congr_pAdd (iand (Lsyl congr_pMul (iand ,same (opsSym
							,(mps 'obl_knownNum (mps `(obl_knownIs ,word ,V) `(iand ,(pth (source dep) 'anr 'anl) ,(snd (get-ty dep))) (pth (facts dep) 'anl 'anr 'anl)) num)))) ,same)))))
				`(exp (exp (Lmpd ,(mps `(!! obl_stepGet ,@bounds) (typed 1) 'anr) ,(elim bounds
					`(!! xPut d ,(pS V V (set-env 'sxd_natvSet) 'sxd_trSet) (iand (mEqTrd ,(snd (at 3 2)) (sylc xPairEq ,same (opsSym anr)))
						(casesd
							(exp (Lmpd (Lsyl (!! obl_numForm c2) (iand (sylc ol_knownTy ,(snd (get-ty 4)) ,(pth (source 4) 'anl)) anr)) (!! opsElim c2 (exp
								,(goes 5 `(!! obl_goesGetK ,@bounds sxd_trSet ,V ,V sxd_natvSet) `(yb_let mz C1 ,sub-load)
									`(Lsyl obl_textGetK ,(texted 5 'anr)) (λ (f) `(and ,f CEQ)) (λ (p) `(iand ,p ,(known 5))))))))
							(exp ,(goes 4 `(!! obl_goesGet ,@bounds sxd_trSet ,V ,V) `(yb_let mz TWO (yb_let mz (yb_add (ms (ms i1)) mz) (yb_let mz SHL ,sub-load)))
								`(Lsyl obl_textGet ,(texted 4 'anr)) (λ (f) f) (λ (p) p))))))))))))
		(theorem F pub obl_simGet ((P D L Q class) (a e m t h n g v p q x y i k r set) (bound d set))
			#"yb_layout P D /\ (obl_inBody (sx_oLet x (sx_oGet y i) k) e g /\ (obl_store m n h L v p q /\ obl_env L v g t p q)) -> a = yb_state m t (sxd_term (ol_term (sx_oLet x (sx_oGet y i) k) e)) -> pr (yo_state h n g (yod_term (sx_oLet x (sx_oGet y i) k))) r e. yo_step Q -> E. d (r = pr mz d /\ obl_goes (yb_step P D) (obl_rel L) a d)"
			(let* ((body (pth 'anll 'anr 'anl)) (typed (pth body 'anl 'anl)) (text `(Lsyl obl_termText (iand ,typed ,(pth body 'anr 'anl)))))
				`(exp (exp (Lmpd ,(mps '(!! obl_goesOnGet d) 'anll `(iand (mEqTrd anlr (Lsyl congr_yb_state (iand ,same (iand ,same ,(fst text))))) ,(snd text)) 'anr)
					(!! eximd d (exp (iand anrl (Lmpd anrr (Lsyl (!! obl_goesMore a1 (obl_afterRel ,V ,V ,V))
						(iand ,(pth `(Lsyl obl_formLet (Lsyl ,typed anl)) 'anr 'anr) (Lsyl anr (Lsyl obl_fitsLet (Lsyl ,(pth body 'anl) anl))))))))))))))
		))
