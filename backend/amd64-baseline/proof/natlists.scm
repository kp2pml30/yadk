# Positions in lists of numbers
(define-library (backend amd64-baseline proof natlists)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend amd64-baseline proof tac)
		(prefix (only (backend amd64-baseline proof enterat) F) backend/amd64-baseline/proof/enterat:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/natlists"))
		(import-unit F backend/amd64-baseline/proof/enterat:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))

		(define cg '(!! exeqd n (aneq2d Teqeq2)))
		(theorem F abl_natRe ((A class) (bound n m set)) #"E. n (sx_isNat n /\ natv n = A) -> E. m (sx_isNat m /\ natv m = A)"
			`(!! eex n (!! xPut m xSetS (iand (mpbird (Lsyl sx_indCong anr) (Lsyl anl anl)) ,(tr '(Lsyl natvEq anr) '(Lsyl anr anl))))))
		(theorem F abl_natNext ((A class) (bound n m set)) #"E. n (sx_isNat n /\ natv n = A) -> E. m (sx_isNat m /\ natv m = ms A)"
			`(!! eex n (!! opsUse k (Lsyl sx_indSet (Lsyl nat_incTy anl)) (!! xPut m xSetS ,(let ((is (tr 'anr '(Lsyl anr anl))) (n (up 2)))
				`(iand (mpbird (Lsyl sx_indCong ,is) (Lsyl nat_incTy ,(fst n))) ,(tr `(Lsyl natvEq ,is) `(Lsyl sxa_incV ,(fst n)) `(Lsyl Tsuceq ,(snd n)))))))))
		(theorem F pub abl_natOf ((A class) (bound n set)) #"pNat A -> E. n (sx_isNat n /\ natv n = A)"
			`(!! interpInd x y ,cg ,cg ,cg ,cg (ax_mp tru (!! xPut n (ax_mp sx_isNat_Z sx_indSet) (iand (mpbird (Lsyl sx_indCong anr) (La1i sx_isNat_Z)) ,(tr '(Lsyl natvEq anr) '(La1i natv_Z)))))
				(exp (Lsyl (!! abl_natRe m n) (Lsyl (!! abl_natNext n m) anr)))))

		# -- What is at a position

		(theorem F abl_ltCg ((A B C D class)) #"A = B /\ C = D -> (paLT A C <-> paLT B D)" '(:steps (by congr)))
		(theorem F abl_ltFirst ((N class)) "pNat N -> paLT mz (ms N)" (proof (by lia)))
		(theorem F abl_ltNext ((I N class)) #"(pNat I /\ pNat N) /\ paLT I N -> paLT (ms I) (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F abl_inCg ((M N C class)) "M = N -> (C e. M <-> C e. N)" '(:steps (by congr)))
		(define len-ty '(sylc list_lenTy anr (La1i sxt_NatSized)))
		(theorem F abl_lenNext ((X R class)) #"sx_isNat X /\ sx_isList sxt_Nat R -> pNat (natv (list_len R)) /\ natv (list_len (sx_Cons X R)) = ms (natv (list_len R))"
			`(iand (Lsyl natvNat ,len-ty) ,(tr '(Lsyl natvEq (Lsyl abj_lenCons (sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr))) `(Lsyl sxa_incV ,len-ty))))
		(define (body x j) (s "xSet W /\\ pr " j " W e. sxd_nats " x " -> (pNat " j " /\\ paLT " j " (natv (list_len " x "))) /\\ E. z (sx_isNat z /\\ W = natv z)"))
		(def F local abl_natsOn ((X W class) (dummy j z set)) wff (s "A. j (" (body "X" "j") ")"))
		(theorem F abl_natsIs ((X W class) (bound j z set)) (s "abl_natsOn X W <-> A. j (" (body "X" "j") ")") 'biid)
		(theorem F abl_natsCg ((X Y W class)) "X = Y -> (abl_natsOn X W <-> abl_natsOn Y W)" '(:steps (by congr)))
		(theorem F abl_natsBody ((X W I J class) (bound z set)) (s "I = J -> ((" (body "X" "I") ") <-> (" (body "X" "J") "))") '(:steps (by congr)))
		(theorem F abl_someNat ((N class) (bound z set)) "sx_isNat N -> E. z (sx_isNat z /\\ natv N = natv z)"
			`(!! opsUse n (Lsyl sx_indSet Lid) (!! xPut z xSetS ,(let ((is (tr 'anr '(Lsyl anr anl)))) `(iand (mpbird (Lsyl sx_indCong ,is) ,(up 2)) ,(sym `(Lsyl natvEq ,is)))))))
		(theorem F abl_valCg ((W V class) (bound z set)) "W = V -> (E. z (sx_isNat z /\\ W = natv z) <-> E. z (sx_isNat z /\\ V = natv z))" '(:steps (by congr)))
		(theorem F abl_natsNextAt ((X R W class) (j set) (bound z set)) (s "(sx_isNat X /\\ sx_isList sxt_Nat R) /\\ abl_natsOn R W -> (" (body "(sx_Cons X R)" "j") ")")
			(let* ((g (up 2)) (len `(Lsyl abl_lenNext ,(pth g 'anl))))
				`(exp (Lmpd (Lsyl (!! abj_natsInv i) (iand (iand ,(pth 'anl 'anl) (iand (La1i xSetS) ,(pth 'anr 'anl))) ,(pth 'anr 'anr))) (eord
					(exp (iand (iand (mpbird (Lsyl abj_natCg ,(pth 'anr 'anl)) (La1i pZeroNat))
							(mpbird (Lsyl abl_ltCg (iand ,(pth 'anr 'anl) ,(snd len))) (Lsyl abl_ltFirst ,(fst len))))
						(mpbird (Lsyl (!! abl_valCg z) ,(pth 'anr 'anr)) (Lsyl (!! abl_someNat z) ,(pth g 'anl 'anl)))))
					(!! opsElim i (exp ,(let* ((it `(Lmpd (iand ,(pth 'anl 'anr 'anl) (Lsyl anr anr)) (Lsyl (!! eal i) (Lsyl (bi1i (!! abl_natsIs i z)) ,(pth g 'anr))))) (nI (pth it 'anl 'anl)))
						`(iand (iand (mpbird (Lsyl abj_natCg (Lsyl anl anr)) (Lsyl pSuccNat ,nI))
								(mpbird (Lsyl abl_ltCg (iand (Lsyl anl anr) ,(snd len))) (Lsyl abl_ltNext (iand (iand ,nI ,(fst len)) ,(pth it 'anl 'anr)))))
							,(snd it))))))))))
		(theorem F abl_natsAll ((X W class)) "T. -> sx_isList sxt_Nat X -> abl_natsOn X W"
			(by-list 'abl_natsCg
				'(Lsyl (bi2i (!! abl_natsIs j z)) (!! iald j (exp (Lsyl xNone (iand (La1i sxd_natsNil) (Lsyl anr anr))))))
				`(Lsyl (bi2i (!! abl_natsIs j z)) (!! iald j (Lsyl abl_natsNextAt (iand (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf ,(at 3 1))) ,(at 3 2)) ,(ih 'abl_natsCg 3)))))))
		(theorem F pub abl_natsAt ((X W class) (i set) (bound z set)) (s "sx_isList sxt_Nat X /\\ (xSet W /\\ pr i W e. sxd_nats X) -> "
				"(pNat i /\\ paLT i (natv (list_len X))) /\\ E. z (sx_isNat z /\\ W = natv z)")
			`(Lmpd anr (!! opsUse j (La1i xSetS) (mpbid (Lsyl (!! abl_natsBody z) anr) (Lsyl (!! eal j) (Lsyl (bi1i (!! abl_natsIs j z))
				(sylc abl_natsAll (La1i tru) ,(pth 'anl 'anl))))))))

		# -- What `bl_past` leaves

		(theorem F abl_sumNil ((J class)) "pNat J -> J = pAdd mz J" (proof (by lia)))
		(theorem F abl_sumNext ((N K class)) #"pNat N /\ pNat K -> ms (pAdd N K) = pAdd (ms N) K" (proof (by lia)))
		(define (left d x j k) (s "(pNat " k " /\\ " j " = pAdd (natv (list_len " d ")) " k ") /\\ pr " k " W e. sxd_nats (bl_past " x " " d ")"))
		(define (past d x j) (s "(sx_isList sxt_Nat " x " /\\ pNat " j ") /\\ (pr " j " W e. sxd_nats " x " /\\ ~ abl_pos (sxd_nats " d ") " j ") -> E. k (" (left d x j "k") ")"))
		(def F local abl_pastOn ((D W class) (dummy x j k set)) wff (s "A. x A. j (" (past "D" "x" "j") ")"))
		(theorem F abl_pastIs ((D W class) (bound x j k set)) (s "abl_pastOn D W <-> A. x A. j (" (past "D" "x" "j") ")") 'biid)
		(theorem F abl_pastCg ((D E W class)) "D = E -> (abl_pastOn D W <-> abl_pastOn E W)" '(:steps (by congr)))
		(theorem F abl_pastBody ((D W X Y I J class) (bound k set)) (s "X = Y /\\ I = J -> ((" (past "D" "X" "I") ") <-> (" (past "D" "Y" "J") "))") '(:steps (by congr)))
		(theorem F abl_leftCg ((D X J W K L class)) (s "K = L -> (" (left "D" "X" "J" "K") " <-> " (left "D" "X" "J" "L") ")") '(:steps (by congr)))
		(theorem F abl_pastI ((D X J W K class) (bound k set)) (s (left "D" "X" "J" "K") " -> E. k (" (left "D" "X" "J" "k") ")")
			`(!! opsUse m (Lsyl abl_natSet ,(pth 'anl 'anl)) (!! xPut k xSetS (mpbird (Lsyl abl_leftCg ,(tr 'anr '(Lsyl anr anl))) ,(up 2)))))
		(theorem F abl_pastAt ((D X J W class) (bound k set)) (s "abl_pastOn D W /\\ (ws_isSet X /\\ xSet J) -> (" (past "D" "X" "J") ")")
			`(!! opsUse x (Lsyl anl anr) (!! opsUse j (Lsyl (Lsyl anr anr) anl)
				(mpbid (Lsyl (!! abl_pastBody k) (iand anlr anr)) (Lsyl (!! eal j) (Lsyl (!! eal x) (Lsyl (bi1i (!! abl_pastIs x j k)) ,(pth (up 2) 'anl))))))))
		(theorem F abl_pastNil ((X J W class) (bound k set)) (past "sx_Nil" "X" "J")
			(let ((nJ (pth 'anl 'anr)))
				`(Lsyl (!! abl_pastI k) (iand (iand ,nJ ,(tr `(Lsyl abl_sumNil ,nJ) `(sylc pAddEq ,(sym (tr '(La1i (ax_mp (ax_mp sx_isList_Nil abl_lenNil) natvEq)) '(La1i natv_Z))) ,same)))
					(mpbird (Lsyl abl_inCg (Lsyl sxb_spEq ,(tr `(Lsyl abj_pastAll (Lsyl sx_indSet ,(pth 'anl 'anl))) `(Lsyl ws_ifT (sylc sx_isListSized (La1i sxt_NatSized) ,(pth 'anl 'anl)))))) ,(pth 'anr 'anl))))))
		(theorem F abl_pastNone ((D J W class) (bound k set)) (past "D" "sx_Nil" "J") `(Lsyl xNone (iand (La1i sxd_natsNil) ,(pth 'anr 'anl))))
		(theorem F abl_pastNext ((A R D L J W class) (bound k set))
			(s "((sx_isNat A /\\ sx_isList sxt_Nat R) /\\ (sx_isNat D /\\ sx_isList sxt_Nat L)) /\\ (xSet W /\\ abl_pastOn L W) -> (" (past "(sx_Cons D L)" "(sx_Cons A R)" "J") ")")
			(let* ((g (up 2)) (ta (pth g 'anl 'anl)) (td (pth g 'anl 'anr)) (no (pth 'anl 'anr 'anr 'anr)) (nI `(Lsyl (!! abp_msNat i n m) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) ,(pth 'anl 'anr 'anl 'anr))))
					(regs `(sylc sxd_natsCons ,(fst td) ,(snd td))) (full (λ (t) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(fst t)) ,(snd t)))) (g1 (λ (p) `(Lsyl ,p anl)))
					# where the rest of the list has it, in the context of that
					(rest (let ((len (g1 `(Lsyl abl_lenNext ,td))) (nK (pth 'anr 'anl 'anl)))
						`(iand
							(iand ,nK ,(tr (g1 '(Lsyl anl anr)) `(Lsyl Tsuceq ,(pth 'anr 'anl 'anr)) `(Lsyl abl_sumNext (iand ,(fst len) ,nK)) `(sylc pAddEq ,(sym (snd len)) ,same)))
							(mpbird (Lsyl abl_inCg (Lsyl sxb_spEq ,(mp* 'abj_pastCons (g1 (full ta)) (g1 (full td))))) (Lsyl anr anr))))))
				`(exp (Lmpd (Lsyl (!! abj_natsInv i) (iand (iand ,(pth 'anl 'anl 'anl) (iand (Lsyl abl_natSet ,(pth 'anr 'anl 'anr)) ,(pth 'anl 'anr 'anl))) ,(pth 'anr 'anr 'anl))) (eord
					(exp (sylc absurd ,no (mpbird (Lsyl abl_posOf (iand ,regs (Lsyl anl anr))) (La1i (ax_mp sxd_natvSet abl_posHead)))))
					(!! opsElim i (exp (Lmpd
						(Lmpd (iand (iand ,(snd ta) ,nI) (iand (Lsyl anr anr)
								(mtd ,no (exp (mpbird (Lsyl abl_posOf (iand ,(g1 regs) ,(g1 '(Lsyl anl anr)))) (Lsyl abl_posNext (iand ,(g1 nI) anr)))))))
							(Lsyl (!! abl_pastAt k) (iand ,(pth g 'anr 'anr) (iand (Lsyl sx_indSet ,(snd ta)) (La1i xSetS)))))
						(!! eximd k (exp ,rest))))))))))
		(theorem F abl_pastAll ((D W class)) "xSet W -> sx_isList sxt_Nat D -> abl_pastOn D W"
			(let ((all (λ (p) `(Lsyl (bi2i (!! abl_pastIs x1 j k)) (!! iald x1 (!! iald j ,p))))) (on (λ (eq p) `(mpbird (Lsyl (!! abl_pastBody k) (iand ,eq ,same)) ,p))))
				(by-list 'abl_pastCg (all '(La1i (!! abl_pastNil k)))
					(all `(exp (Lmpd anr (Lmpd (Lsyl (!! abl_listCase a b) ,(pth 'anr 'anl 'anl)) (eord
						(exp ,(on 'anr '(La1i (!! abl_pastNone k))))
						(!! opsElim a (!! opsElim b (exp ,(on '(Lsyl anr anr) `(Lsyl (!! abl_pastNext k) (iand
							(iand (iand (Lsyl sx_isNat_elE ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)) (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf ,(at 5 1))) ,(at 5 2)))
							(iand ,(up 5) ,(ih 'abl_pastCg 5))))))))))))))))
		(define order '(3 5 13 14 15 6 7 2 8 9 10 11))
		(define (nats-ty l) (if (null? l) 'sx_isList_Nil `(ax_mp ,(nats-ty (cdr l)) (ax_mp (ax_mp ,(sxb-isnat (car l)) sx_isNat_el) sx_isList_Cons))))
		(define (len-of l) (if (null? l) '(mEqTr (ax_mp (ax_mp sx_isList_Nil abl_lenNil) natvEq) natv_Z)
			`(mEqTr (ax_mp (ax_mp (iani ,(sxb-isnat (car l)) ,(nats-ty (cdr l))) abl_lenNext) anr) (ax_mp ,(len-of (cdr l)) Tsuceq))))
		(define twelve (fold (λ (n _) (s "(ms " n ")")) "mz" order))
		(theorem F abl_lenOrder () (s "natv (list_len bl_order) = " twelve) (len-of order))
		(theorem F abl_orderSum ((K class)) (s "pNat K -> ms (pAdd " twelve " K) = pAdd (Tb1 (Tb0 (Tb1 (Tb1 mz)))) K") (proof (by lia)))
		(theorem F pub abl_pastOrder ((X J W class) (bound k set))
			(s #"((sx_isList sxt_Nat X /\ pNat J) /\ xSet W) /\ (pr J W e. sxd_nats X /\ ~ abl_pos (sxd_nats bl_order) J) -> "
				#"E. k ((pNat k /\ ms J = pAdd (natv (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) k) /\ pr k W e. sxd_nats (bl_past X bl_order))")
			`(Lmpd (Lmpd (iand ,(pth 'anl 'anl) anr) (Lsyl (!! abl_pastAt k) (iand (sylc abl_pastAll ,(pth 'anl 'anr) (La1i bl_orderTy))
					(iand (Lsyl sx_indSet ,(pth 'anl 'anl 'anl)) (Lsyl abl_natSet ,(pth 'anl 'anl 'anr))))))
				(!! eximd k (exp (iand (iand ,(pth 'anr 'anl 'anl)
						,(tr `(Lsyl Tsuceq ,(tr (pth 'anr 'anl 'anr) `(sylc pAddEq (La1i abl_lenOrder) ,same)))
							`(Lsyl abl_orderSum ,(pth 'anr 'anl 'anl)) `(sylc pAddEq ,(sym (sxb-natv 13)) ,same)))
					(Lsyl anr anr))))))
))
