# `list_append` on decoded lists: typing, sizedness and the slot lookup split at the left part's length
(define-library (bootstrap sx-compiler bridge lapp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode nat eqs) sxn-case)
		(prefix (only (bootstrap sx-compiler bridge slots) F) bootstrap/sx-compiler/bridge/slots:)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/lapp"))
		(import-unit F bootstrap/sx-compiler/bridge/slots:F)
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(define (c . xs) (λ (env) (apply sxn-case (append (cons env xs) (list '() #t)))))
		(define (is X s) (list 'wceq (list 'sx_head X) (list s)))
		(define (isnt X s) (list 'wn (is X s)))
		(generate F
			(λ (env m)
				(map (λ (c) (c env))
					(list
						(c 'sxbl_appNil 'list_append '(X Y) (list '(ws_isSet X) '(ws_isSet Y) '(sx_sized X) (is 'X 'sym_Nil)) 'Y)
						(c 'sxbl_appCons 'list_append '(X Y) (list '(ws_isSet X) '(ws_isSet Y) '(sx_sized X) (isnt 'X 'sym_Nil))
							'(sx_Cons (sx_arg1 X) (list_append (sx_arg2 X) Y)))))))
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (app thm . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,thm) ps))
		# conjunct K (1-based) of N left-nested ones
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(define (exps n x) (if (<= n 1) x `(exp ,(exps (- n 1) x))))
		(define cons-set '(La1i (ax_mp sym_Cons_nat ws_natSet)))
		(theorem F pub sxbl_sizedCons ((H L class))
			#"ws_isSet H -> ws_isSet L -> sx_sized H -> sx_sized L -> sx_sized (sx_Cons H L)"
			(lets ((sH (h 1 4)) (sL (h 2 4)) (zH (h 3 4)) (zL (h 4 4))
					(s1 `(sylc ws_prSet ,sL (La1i sx_nilSet)))
					(l1 `(Lsyl anl ,(app 'sx_lsizedCons sL '(La1i sx_nilSet) zL '(La1i sx_lsizedZ))))
					(l2 `(Lsyl anl ,(app 'sx_lsizedCons sH s1 zH l1))))
				(exps 4 `(Lsyl anl ,(app 'sx_sizedNode cons-set `(sylc ws_prSet ,sH ,s1) l2)))))
		(theorem F pub sxbl_sizedNil () #"sx_sized sx_Nil"
			'(ax_mp (ax_mp sx_lsizedZ (ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sx_sizedNode))) anl))
		(theorem F pub sxbl_szT ((T H class) (bound a set) (hS #"a ec. T -> sx_sized a")) #"H e. T -> sx_sized H"
			'(Lsyl (!! eex a @ mpbid (Lsyl sx_sizedEq anl) (Lsyl hS anr)) (bi1i (!! df_clel a))))
		(theorem F pub sxbl_sized ((T X class) (bound x l w v a set) (hS #"a ec. T -> sx_sized a"))
			#"sx_isList T X -> sx_sized X"
			(lets ((zx '(Lsyl (!! sxbl_szT a hS) (Lsyl sx_elOf anll)))
					(okc (app 'sxbl_sizedCons '(Lsyl sx_elSet (Lsyl sx_elOf anll)) '(Lsyl sx_indSet anlr) zx
						'(Lsyl (!! sx_abE w v sx_sizedEq) (Lsyl sx_elOf anr))))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))))
				`(Lsyl (!! sx_abE w v sx_sizedEq) @ !! sx_isListInd x l
					(ax_mp sxbl_sizedNil (ax_mp sx_Nil_set (!! sx_abI w v sx_sizedEq)))
					(exp @ exp @ sylc (!! sx_abI w v sx_sizedEq) ,set ,okc))))
		(theorem F pub sxbl_appN ((Y class)) #"ws_isSet Y -> list_append sx_Nil Y = Y"
			(app 'sxbl_appNil '(La1i sx_Nil_set) 'Lid '(La1i sxbl_sizedNil) '(La1i sx_headNode)))
		(define cons-nn '(La1i (mtbir (ax_mp sx_headNode Teqeq1) sym_Cons_ne_Nil)))
		(theorem F pub sxbl_appC ((H L Y class))
			#"ws_isSet H -> ws_isSet L -> ws_isSet Y -> sx_sized H -> sx_sized L -> list_append (sx_Cons H L) Y = sx_Cons H (list_append L Y)"
			(lets ((sH (h 1 5)) (sL (h 2 5)) (sY (h 3 5)) (zH (h 4 5)) (zL (h 5 5)))
				(exps 5 (tr (app 'sxbl_appCons `(sylc sx_Cons_set ,sH ,sL) sY (app 'sxbl_sizedCons sH sL zH zL) cons-nn)
					`(sylc sx_Cons_eq (La1i sx_arg1Node) (sylc list_appendEq (La1i sx_arg2Node) ,refl))))))
		(theorem F pub sxbl_appCT ((T H L Y class) (bound x l w v a set) (hS #"a ec. T -> sx_sized a"))
			#"H e. T -> sx_isList T L -> ws_isSet Y -> list_append (sx_Cons H L) Y = sx_Cons H (list_append L Y)"
			(exps 3 (app 'sxbl_appC `(Lsyl sx_elSet ,(h 1 3)) `(Lsyl sx_indSet ,(h 2 3)) (h 3 3)
				`(Lsyl (!! sxbl_szT a hS) ,(h 1 3)) `(Lsyl (!! sxbl_sized x l w v a hS) ,(h 2 3)))))
		(def F local sxbl_aT ((T Y X class)) wff #"sx_isList T Y -> sx_isList T (list_append X Y)")
		(theorem F sxbl_aTCg ((T Y X Z class)) #"X = Z -> (sxbl_aT T Y X <-> sxbl_aT T Y Z)"
			'(imeq2d @ Lsyl sx_indCong @ sylc list_appendEq Lid (La1i mEqId)))
		(theorem F pub sxbl_appT ((T X Y class) (bound x l w v a x2 l2 w2 v2 set) (hS #"a ec. T -> sx_sized a"))
			#"sx_isList T X -> sx_isList T Y -> sx_isList T (list_append X Y)"
			(lets ((nil '(mpbird (Lsyl sx_indCong (Lsyl sxbl_appN sx_indSet)) Lid))
					(xT '(Lsyl sx_elOf (Lsyl anll anl)))
					(ih '(Lsyl (!! sx_abE w v sxbl_aTCg) (Lsyl sx_elOf (Lsyl anr anl))))
					(eq `(sxn_syl3 (!! sxbl_appCT x2 l2 w2 v2 a hS) ,xT (Lsyl anlr anl) (Lsyl sx_indSet anr)))
					(step `(exp @ mpbird (Lsyl sx_indCong ,eq) (sylc sx_isList_Cons ,xT (Lmpd anr ,ih))))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr)))
					(ind `(Lsyl (!! sx_abE w v sxbl_aTCg) @ !! sx_isListInd x l
						(ax_mp ,nil (ax_mp sx_Nil_set (!! sx_abI w v sxbl_aTCg)))
						(exp @ exp @ sylc (!! sx_abI w v sxbl_aTCg) ,set ,step))))
				`(exp @ Lmpd anr (Lsyl ,ind anl))))
		# lengths of cons chains
		(theorem F pub sxbl_irlEq ((Ed X Z class)) #"X = Z -> sxb_irl Ed X = sxb_irl Ed Z" 'sxb_spEq)
		(theorem F pub sxbl_listCongL ((L K N class)) #"L = K -> (bk_list L N <-> bk_list K N)"
			'(aneq2d @ !! exeqd l @ aneq1d bkS_LdropCongL))
		(theorem F pub sxbl_listCongN ((L N K class)) #"N = K -> (bk_list L N <-> bk_list L K)"
			'(aneqd bNatCong @ !! exeqd l @ aneq1d bkS_LdropCongJ))
		(theorem F pub sxbl_list0 () #"bk_list cz mz"
			(mm1-proof
				(let* ((X '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl (bi1i ir_emptyCz) anr))))
					(refine
						`(iani pZeroNat
							(ax_mp emptySet
								(!! eex e (!! put l (exp (iand (mpbird (La1i bkS_dropZero) ,X) (Lsyl (bi2i ir_emptyCz) ,X)))))))))))
		(theorem F sxbl_listS ((x r l set) (Y class)) #"zOp x r l -> bk_list r Y -> bk_list l (ms Y)"
			(with-dummies (aux1 aux2)
				'(exp @ iand (Lsyl pSuccNat (Lsyl anl anr)) @ Lmpd (Lsyl anr anr) @ !! eximd a @ anim1d @ bi2d
					@ Lsyl bkS_LshGet (sylc bkS_LshInd anl (Lsyl anl anr)))))
		(theorem F sxbl_consS ((a v set) (Y class)) #"bk_list v Y -> bk_list (ir_pair a v) (ms Y)"
			'(!! opsUse p (La1i ir_catPS) @ mpbid (Lsyl sxbl_listCongL anr)
				(sylc sxbl_listS (Lsyl (bi2i ir_pairOp) anr) anl)))
		(theorem F sxbl_cons ((A V Y class))
			#"ir_isSet A -> ir_isSet V -> bk_list V Y -> bk_list (ir_pair A V) (ms Y)"
			'(!! eex a @ Lcom12 @ !! eex v @ exp @ exp @ mpbid
				(Lsyl sxbl_listCongL (Lsyl (sylc ir_pairEq anr anl) anl))
				(Lsyl sxbl_consS (mpbird (Lsyl sxbl_listCongL (Lsyl anl anl)) anr))))
		(theorem F pub sxbl_lenP ((A R class))
			#"ir_isSet A -> ir_isSet R -> bk_list R (bk_len R) -> bk_list (ir_pair A R) (bk_len (ir_pair A R)) /\ bk_len (ir_pair A R) = ms (bk_len R)"
			(lets ((c `(sxn_syl3 sxbl_cons ,(h 1 3) ,(h 2 3) ,(h 3 3))) (le `(Lsyl bkS_listLen ,c)))
				(exps 3 `(iand (mpbird (Lsyl sxbl_listCongN ,le) ,c) ,le))))
		(theorem F pub sxbl_lenNil ((Ed class)) #"bk_len (sxb_irl Ed sx_Nil) = mz"
			'(mEqTr (ax_mp sxb_irlNil bkL_lenCong) (ax_mp sxbl_list0 bkS_listLen)))
		(def F local sxbl_lP ((Ed X class)) wff #"bk_list (sxb_irl Ed X) (bk_len (sxb_irl Ed X))")
		(theorem F sxbl_lPCg ((Ed X Z class)) #"X = Z -> (sxbl_lP Ed X <-> sxbl_lP Ed Z)"
			'(bitrd (Lsyl sxbl_listCongL sxbl_irlEq) (Lsyl sxbl_listCongN (Lsyl bkL_lenCong sxbl_irlEq))))
		(define irlc '(!! sxb_irlCons i y z b a c d hE))
		(define irls '(!! sxb_irlSet i y z b a c d hE))
		(theorem F pub sxbl_len ((T Ed X class) (bound i y z b a c d x l w v set) (hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			#"sx_isList T X -> bk_list (sxb_irl Ed X) (bk_len (sxb_irl Ed X))"
			(lets ((nil '(mpbir (ax_mp sxb_irlNil sxbl_listCongL) (mpbir (ax_mp (sxbl_lenNil) sxbl_listCongN) sxbl_list0)))
					(ih '(Lsyl (!! sx_abE w v sxbl_lPCg) (Lsyl sx_elOf anr)))
					(xT '(Lsyl sx_elOf anll))
					(e2 `(sylc ,irlc ,xT anlr))
					(lp `(Lsyl anl (sxn_syl3 sxbl_lenP (Lsyl (sxb_apSet1T hE) ,xT) (Lsyl ,irls anlr) ,ih)))
					(step `(mpbird (bitrd (Lsyl sxbl_listCongL ,e2) (Lsyl sxbl_listCongN (Lsyl bkL_lenCong ,e2))) ,lp))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))))
				`(Lsyl (!! sx_abE w v sxbl_lPCg) @ !! sx_isListInd x l
					(ax_mp ,nil (ax_mp sx_Nil_set (!! sx_abI w v sxbl_lPCg)))
					(exp @ exp @ sylc (!! sx_abI w v sxbl_lPCg) ,set ,step))))
		(theorem F pub sxbl_lenC ((T Ed H L class) (bound i y z b a c d x l w v set) (hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			#"H e. T -> sx_isList T L -> bk_len (sxb_irl Ed (sx_Cons H L)) = ms (bk_len (sxb_irl Ed L))"
			`(exp @ mEqTrd (Lsyl bkL_lenCong (sylc ,irlc anl anr))
				(Lsyl anr (sxn_syl3 sxbl_lenP (Lsyl (sxb_apSet1T hE) anl) (Lsyl ,irls anr)
					(Lsyl (!! sxbl_len i y z b a c d x l w v hE) anr)))))
		# the split: `q` in the left part or past its length in the right one
		(def F local sxbl_ps ((Ed X Y E class) (q set) (dummy k set)) wff
			#"bk_nth (sxb_irl Ed (list_append X Y)) q E <-> bk_nth (sxb_irl Ed X) q E \/ E. k (finiteNat k /\ (q = pAdd (bk_len (sxb_irl Ed X)) k /\ bk_nth (sxb_irl Ed Y) k E))")
		(def F local sxbl_sp ((T Ed Y E X class) (dummy q set)) wff #"sx_isList T Y -> A. q sxbl_ps Ed X Y E q")
		(theorem F sxbl_psCg ((Ed X Z Y E class) (q set)) #"X = Z -> (sxbl_ps Ed X Y E q <-> sxbl_ps Ed Z Y E q)"
			'(bieqd (Lsyl sxb_nthEq (Lsyl sxbl_irlEq (sylc list_appendEq Lid (La1i mEqId))))
				(oreqd (Lsyl sxb_nthEq sxbl_irlEq) (!! exeqd k @ aneq2d @ aneq1d @ Lsyl Teqeq2 @ Lsyl Taddeq1 @ Lsyl bkL_lenCong sxbl_irlEq))))
		(theorem F sxbl_psIx ((Ed X Y E class) (q j set)) #"q =s j -> (sxbl_ps Ed X Y E q <-> sxbl_ps Ed X Y E j)"
			'(bieqd (Lsyl sxb_nthEqJ (bi2i mSetEq))
				(oreqd (Lsyl sxb_nthEqJ (bi2i mSetEq)) (!! exeqd k @ aneq2d @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))))
		(theorem F sxbl_spCg ((T Ed Y E X Z class)) #"X = Z -> (sxbl_sp T Ed Y E X <-> sxbl_sp T Ed Y E Z)"
			'(imeq2d @ !! aleqd q sxbl_psCg))
		(theorem F sxbl_exand ((bound j set) (p r s t (wff j)))
			#"E. j (p /\ (r /\ (s \/ t))) <-> E. j (p /\ (r /\ s)) \/ E. j (p /\ (r /\ t))"
			'(ax_mp (!! exor j) (ax_mp (!! exeqi j (ax_mp andi (ax_mp (aneq2i andi) bitr))) bitr)))
		(theorem F sxbl_exsh ((A Y E class) (q set) (bound j k m n set))
			#"pNat A -> (E. j (finiteNat j /\ (q = ms j /\ E. m (finiteNat m /\ (j = pAdd A m /\ bk_nth Y m E)))) <-> E. k (finiteNat k /\ (q = pAdd (ms A) k /\ bk_nth Y k E)))"
			(lets ((km '(Lsyl (bi2i mSetEq) anl))
					(fk '(mpbird (Lsyl bFin anl) (Lsyl anl (Lsyl anr anr))))
					(qk (tr '(Lsyl anr (Lsyl anl anr)) '(Tsuceqd (Lsyl anrl (Lsyl anr anr)))
						'(opsSym (DaddS1 (Lsyl anl (Lsyl anl anr)) (Lsyl indNatCv (Lsyl anl (Lsyl anr anr)))))
						`(Taddeq2d (opsSym ,km))))
					(nk `(mpbird (Lsyl sxb_nthEqJ ,km) (Lsyl anrr (Lsyl anr anr))))
					(fwd `(!! opsElim j @ exp @ Lmpd (Lsyl anrr anr) @
						Lsyl (!! opsElim m @ exp @ !! put k @ exp @ iand ,fk @ iand ,qk ,nk) (iand anl (Lsyl anrl anr))))
					(fj '(mpbird (Lsyl bFin anl) (Lsyl anl (Lsyl anr anr))))
					(qj (tr '(Lsyl anrl (Lsyl anr (Lsyl anl anr)))
						'(DaddS1 (Lsyl anl (Lsyl anl anr)) (Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl anr)))))
						'(Tsuceqd (opsSym (Lsyl anr (Lsyl anr anr)))) '(Tsuceqd (opsSym (Lsyl (bi2i mSetEq) anl)))))
					(mk '(Lsyl (bi2i mSetEq) anl))
					(fm '(mpbird (Lsyl bFin anl) (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anr anr))))))
					(jm (tr '(Lsyl (bi2i mSetEq) (Lsyl anl anr)) '(Lsyl anr (Lsyl anr (Lsyl anr anr))) `(Taddeq2d (opsSym ,mk))))
					(nm `(mpbird (Lsyl sxb_nthEqJ ,mk) (Lsyl anrr (Lsyl anr (Lsyl anl (Lsyl anr anr))))))
					(bwd `(!! opsElim k @ exp @ !! opsUseNat n (sylc pAddNat anl (Lsyl indNatCv (Lsyl anl anr))) @
						!! put j @ exp @ iand ,fj @ iand ,qj @ !! put m @ exp @ iand ,fm @ iand ,jm ,nm)))
				`(ibid ,fwd ,bwd)))
		(theorem F sxbl_spNil ((T Ed Y E class) (bound q k set)) #"sxbl_sp T Ed Y E sx_Nil"
			(lets ((b1 '(Lsyl sxb_nthEq (Lsyl sxbl_irlEq (Lsyl sxbl_appN sx_indSet))))
					(kq '(Lsyl (bi2i mSetEq) anl)) (nq '(Lsyl anr anr))
					(fink `(mpbird (Lsyl bFin anl) (Lsyl bkS_Tfin (Lsyl bkS_snthNat ,nq))))
					(qe `(opsSym ,(tr '(Lsyl Taddeq1 (La1i sxbl_lenNil)) `(Dadd01 (Lsyl indNatCv ,fink)) kq)))
					(fwd `(exp @ Lsyl orr @ !! put k @ exp @ iand ,fink @ iand ,qe (mpbird (Lsyl sxb_nthEqJ ,kq) ,nq)))
					(qk (tr '(Lsyl anrl anr) '(Lsyl Taddeq1 (La1i sxbl_lenNil)) '(Dadd01 (Lsyl indNatCv (Lsyl anl anr)))))
					(bwd `(eord (exp @ sylc absurd (La1i (mtbir (ax_mp sxb_irlNil sxb_nthEq) sxb_nthNil)) anr)
						(!! opsElim k @ exp @ mpbid (Lsyl sxb_nthEqJ (opsSym ,qk)) (Lsyl anrr anr)))))
				`(!! iald q @ bitrd ,b1 (ibid ,fwd ,bwd))))
		(theorem F sxbl_spCons ((T Ed Y E H L class) (bound i y z b a c d x l w v q j k m n set)
				(hE #"a ec. T -> ws_isSet (sxb_ap Ed a)") (hS #"a ec. T -> sx_sized a"))
			#"H e. T -> sx_isList T L -> sxbl_sp T Ed Y E L -> sxbl_sp T Ed Y E (sx_Cons H L)"
			(lets ((h1 (h 1 4)) (h2 (h 2 4)) (h3 (h 3 4)) (yL (h 4 4))
					(ihj `(Lsyl (!! eal j) (Lmpd ,yL ,h3)))
					(sH `(Lsyl (sxb_apSet1T hE) ,h1)) (sR `(Lsyl ,irls ,h2))
					(ly `(sylc (!! sxbl_appT x l w v a i y z b hS) ,h2 ,yL)) (sRY `(Lsyl ,irls ,ly))
					(apc `(sxn_syl3 (!! sxbl_appCT x l w v a hS) ,h1 ,h2 (Lsyl sx_indSet ,yL)))
					(e1 (tr `(Lsyl sxbl_irlEq ,apc) `(sylc ,irlc ,h1 ,ly))) (e2 `(sylc ,irlc ,h1 ,h2))
					(len `(sylc (!! sxbl_lenC i y z b a c d x l w v hE) ,h1 ,h2))
					(lhs `(syl6bbr orass (bitrd (Lsyl sxb_nthEq ,e1) (bitrd (sylc (!! sxb_slot j) ,sH ,sRY)
						(bitrd (oreq2d @ !! exeqd j @ aneq2d @ aneq2d ,ihj)
							(bitrd (La1i (oreq2i (!! sxbl_exand j)))
								(La1i (oreq2i (oreq2i (ax_mp bkL_lenNat (!! sxbl_exsh j k m n)))))))))))
					(rhs `(bitrd (oreqd (Lsyl sxb_nthEq ,e2) (!! exeqd k @ aneq2d @ aneq1d @ Lsyl Teqeq2 @ Lsyl Taddeq1 ,len))
						(oreq1d (sylc (!! sxb_slot j) ,sH ,sR)))))
				(exps 4 `(!! iald q (bitr4d ,lhs ,rhs)))))
		(theorem F pub sxbl_app ((T Ed X Y E class) (q set) (bound i y z b a c d x l w v x2 l2 w2 v2 q2 j k m n set)
				(hE #"a ec. T -> ws_isSet (sxb_ap Ed a)") (hS #"a ec. T -> sx_sized a"))
			#"sx_isList T X -> sx_isList T Y -> (bk_nth (sxb_irl Ed (list_append X Y)) q E <-> bk_nth (sxb_irl Ed X) q E \/ E. k (finiteNat k /\ (q = pAdd (bk_len (sxb_irl Ed X)) k /\ bk_nth (sxb_irl Ed Y) k E)))"
			(lets ((step '(sxn_syl3 (!! sxbl_spCons i y z b a c d x2 l2 w2 v2 q2 j k m n hE hS) (Lsyl sx_elOf anll) anlr
						(Lsyl (!! sx_abE w v sxbl_spCg) (Lsyl sx_elOf anr))))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr)))
					(ind `(Lsyl (!! sx_abE w v sxbl_spCg) @ !! sx_isListInd x l
						(ax_mp (!! sxbl_spNil q2 k) (ax_mp sx_Nil_set (!! sx_abI w v sxbl_spCg)))
						(exp @ exp @ sylc (!! sx_abI w v sxbl_spCg) ,set ,step))))
				`(exp @ Lsyl (!! get q2 (exp @ mpbid (Lsyl sxbl_psIx anl) anr)) @ Lmpd anr (Lsyl ,ind anl))))))
