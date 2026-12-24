# The arguments behind those for registers: `bl_past`, and how many of them there are
(define-library (backend amd64-baseline proof argpast)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (backend amd64-bootstrap proof sx lits) num nat suc)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-baseline proof argload) F) backend/amd64-baseline/proof/argload:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/argpast"))
		(import-unit F backend/amd64-baseline/proof/argload:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define arg "(abj_arg L Q R K)")

		# -- A number in a list of arguments is one

		(def F local abj_amid ((A D T class) (dummy j set)) wff #"A. j (pr j (natv D) e. sxd_nats T -> D e. A)")
		(theorem F abj_amidCg ((A D T Q class)) #"T = Q -> (abj_amid A D T <-> abj_amid A D Q)" '(:steps (by congr)))
		(theorem F abj_amidAt ((A D T class) (i set)) #"abj_amid A D T -> pr i (natv D) e. sxd_nats T -> D e. A"
			'(!! get j (bi1d (imeqd (Lsyl abj_posCg (bi2i mSetEq)) (La1i Lbiid)))))
		(theorem F abj_isIn ((A D H class)) #"D = H -> (D e. A <-> H e. A)" '(:steps (by congr)))
		(theorem F abj_amidAll ((L Q R K D T class)) (s "sx_isNat D -> sx_isList " arg " T -> abj_amid " arg " D T")
			(let ((nH (λ (k) (fst (fst `(Lsyl (!! abj_argIs u) (Lsyl sx_elOf ,(at k 1))))))))
				(by-list 'abj_amidCg
					'(!! iald j (exp (Lsyl xNone (iand (La1i sxd_natsNil) anr))))
					`(!! iald j (exp (Lmpd (Lsyl (!! abj_natsInv i) (iand (iand (iand ,(nH 4) (Lsyl abj_argsTy ,(at 4 2))) (La1i (iani xSetS sxd_natvSet))) anr)) (eord
						(exp (mpbird (Lsyl abj_isIn ,(mp* 'natvInj (up 5) (nH 5) '(Lsyl anr anr))) (Lsyl sx_elOf ,(at 5 1))))
						(!! opsElim i (exp (Lmpd (Lsyl anr anr) (Lsyl abj_amidAt ,(ih 'abj_amidCg 5))))))))))))
		(theorem F pub abj_argIn ((L Q R K D T I class)) (s "(sx_isNat D /\\ sx_isList " arg #" T) /\ (pNat I /\ pr I (natv D) e. sxd_nats T) -> D e. " arg)
			`(Lmpd (Lsyl anr anr) (!! opsUse i (Lsyl abl_natSet (Lsyl anl anr)) (mpbid (imeqd (Lsyl abj_posCg anr) (La1i Lbiid))
				(Lsyl abj_amidAt (Lsyl (sylc abj_amidAll anl anr) (Lsyl anl anl)))))))

		# -- What is left of the arguments X behind the registers D

		(define (rest-of p x d) (s "(sx_isList " arg " " p #" /\ (" p #" = sx_Nil \/ pAdd (natv (list_len " d ")) (natv (list_len " p ")) = natv (list_len " x ")))"))
		(define (rest x d) (rest-of (s "(bl_past " x " " d ")") x d))
		(define full "(sx_Cons x l) (sx_Cons d t)")
		(theorem F abj_restTo ((A P Q N M class))
			#"P = Q -> (sx_isList A P /\ (P = sx_Nil \/ pAdd N (natv (list_len P)) = M) <-> sx_isList A Q /\ (Q = sx_Nil \/ pAdd N (natv (list_len Q)) = M))" '(:steps (by congr)))
		(theorem F abj_restOn ((L Q R K X D E class)) (s "D = E -> (" (rest "X" "D") " <-> " (rest "X" "E") ")") '(:steps (by congr)))
		(theorem F abj_natsOf ((D E class)) #"D = E -> (sx_isList sxt_Nat D <-> sx_isList sxt_Nat E)" '(:steps (by congr)))
		(define (len-nat p) `(Lsyl natvNat (sylc list_lenTy ,p (La1i sxt_NatSized))))
		(define len0 '(mEqTr (ax_mp (ax_mp sx_isList_Nil abl_lenNil) natvEq) natv_Z))
		(theorem F abj_restAll ((L Q R K X class)) (s "sx_isList " arg " X -> " (rest "X" "sx_Nil"))
			`(mpbird (Lsyl abj_restTo ,(tr '(Lsyl abj_pastAll (Lsyl sx_indSet Lid)) '(Lsyl ws_ifT (sylc sx_isListSized (La1i sxt_NatSized) (Lsyl abj_argsTy Lid))))) (iand Lid (orrd ,(tr `(sylc pAddEq (La1i ,len0) ,same) `(Dadd01 ,(len-nat '(Lsyl abj_argsTy Lid))))))))
		(theorem F abj_restNone ((L Q R K class) (d t set)) (s "sx_isList sxt_Nat (sx_Cons d t) -> " (rest "sx_Nil" "(sx_Cons d t)"))
			`(mpbird (Lsyl abj_restTo ,(mp* 'abj_pastNil 'Lid '(La1i sx_isList_Nil))) (iand (La1i sx_isList_Nil) (orld ,same))))
		(define (cons-len p) `(Lsyl abj_lenMs (iand (Lsyl sx_isNat_elE (Lsyl anl (Lsyl abl_listCons ,p))) (Lsyl anr (Lsyl abl_listCons ,p)))))
		(theorem F abj_restCons ((L Q R K class) (x l d t set))
			(s "((x ec. " arg #" /\ sx_isList " arg #" l) /\ sx_isList sxt_Nat (sx_Cons d t)) /\ " (rest "l" "t") " -> " (rest "(sx_Cons x l)" "(sx_Cons d t)"))
			(let* ((xs `(Lsyl abj_argsTy (sylc sx_isList_Cons (Lsyl sx_elOf ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)))) (ds (pth 'anl 'anr)) (len (cons-len ds)))
				`(mpbird (Lsyl abj_restTo (sylc abj_pastCons ,xs ,ds)) (iand (Lsyl anl anr) (Lmpd (Lsyl anr anr) (eord (exp (orld anr))
					(exp (orrd ,(tr `(sylc pAddEq (Lsyl ,(snd len) anl) ,same) `(DaddS1 (Lsyl ,(fst len) anl) ,(len-nat '(Lsyl abj_argsTy (Lsyl (Lsyl anl anr) anl)))) '(Lsyl Tsuceq anr)
						(sym `(Lsyl ,(snd (cons-len xs)) anl)))))))))))
		(def F local abj_rested ((L Q R K X class) (dummy d set)) wff (s "A. d (sx_isList sxt_Nat d -> " (rest "X" "d") ")"))
		(theorem F abj_restedCg ((L Q R K X Y class)) #"X = Y -> (abj_rested L Q R K X <-> abj_rested L Q R K Y)" '(:steps (by congr)))
		(theorem F abj_restedAt ((L Q R K X D class)) (s #"abj_rested L Q R K X /\ sx_isList sxt_Nat D -> " (rest "X" "D"))
			`(Lmpd anr (!! opsUse a (Lsyl sx_indSet anr) (mpbid (imeqd (Lsyl abj_natsOf anr) (Lsyl abj_restOn anr))
				(Lsyl (!! get d (bi1d (imeqd (Lsyl abj_natsOf (bi2i mSetEq)) (Lsyl abj_restOn (bi2i mSetEq))))) ,(pth 'anl 'anl))))))
		(theorem F abj_restedIs ((L Q R K X class)) (s "T. -> sx_isList " arg " X -> abj_rested L Q R K X")
			(let ((all (λ (none some) `(!! iald d (exp (Lmpd (Lsyl (!! abl_listCase a t) anr) (eord
						(exp (mpbird (Lsyl abj_restOn anr) ,none))
						(!! opsElim a (!! opsElim t (exp (mpbird (Lsyl abj_restOn (Lsyl anr anr)) ,some)))))))))) (free '(mpbid (Lsyl abj_natsOf (Lsyl anr anr)) (Lsyl anr anl))))
				(by-list 'abj_restedCg
					(all '(La1i (ax_mp sx_isList_Nil abj_restAll)) `(Lsyl abj_restNone ,free))
					(all `(Lsyl abj_restAll (sylc sx_isList_Cons (Lsyl sx_elOf ,(at 5 1)) ,(at 5 2)))
						`(Lsyl abj_restCons (iand (iand (iand ,(at 5 1) ,(at 5 2)) ,free) (Lsyl abj_restedAt (iand ,(ih 'abj_restedCg 5) (Lsyl anr (Lsyl abl_listCons ,free))))))))))

		# -- The 12 registers for names

		(theorem F abj_lenNext ((X L N class)) #"(sx_isNat X /\ sx_isList sxt_Nat L) /\ natv (list_len L) = N -> natv (list_len (sx_Cons X L)) = ms N"
			(tr '(Lsyl anr (Lsyl abj_lenMs anl)) '(Lsyl Tsuceq anr)))
		(define order '(3 5 13 14 15 6 7 2 8 9 10 11))
		(define (list-t ns) (foldr (λ (n l) `(ax_mp ,l (ax_mp (ax_mp ,(sxb-isnat n) sx_isNat_el) sx_isList_Cons))) 'sx_isList_Nil ns))
		(define (order-len ns)
			(if (null? ns) len0
				`(mEqTr (ax_mp (iani (iani ,(sxb-isnat (car ns)) ,(list-t (cdr ns))) ,(order-len (cdr ns))) abj_lenNext) ,(suc (length (cdr ns))))))
		(theorem F pub abj_orderLen () #"natv (list_len bl_order) = Tb0 (Tb0 (Tb1 u1))" (order-len order))

		# -- They fit behind the cells of the parallel move

		(define seats "(sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))")
		(theorem F abj_roomNone ((A B class)) #"A = Tb1 (Tb0 (Tb1 u1)) /\ B = mz -> ~ paLT u1000 (pAdd A B)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F abj_roomSome ((A B D X class)) #"((A = Tb1 (Tb0 (Tb1 u1)) /\ D = Tb0 (Tb0 (Tb1 u1))) /\ (pNat B /\ pNat X)) /\ (pAdd D B = X /\ paLT X u1000) -> ~ paLT u1000 (pAdd A B)" (proof (by lia :cert ((2 1) (0 1) (3 1) (1 -1)))))
		(theorem F pub abj_pastArgs ((L Q R K X class)) (s "sx_isList " arg " X -> sx_isList " arg " (bl_past X bl_order)") '(Lsyl anl (Lsyl abj_restedAt (iand (ax_mp tru abj_restedIs) (La1i bl_orderTy)))))
		(theorem F pub abj_pastRoom ((L Q R K X class)) (s "sx_isList " arg #" X /\ paLT (natv (list_len X)) u1000 -> abj_room " seats " (bl_past X bl_order)")
			`(iand (La1i ,(sxb-isnat 13)) (Lmpd (Lsyl anr (Lsyl abj_restedAt (iand (Lsyl (ax_mp tru abj_restedIs) anl) (La1i bl_orderTy)))) (eord
				(exp (Lsyl abj_roomNone (iand ,(sxb-natv 13) ,(tr '(Lsyl natvEq (Lsyl list_lenEq anr)) `(La1i ,len0)))))
				(exp (Lsyl abj_roomSome (iand (iand (iand ,(sxb-natv 13) (La1i abj_orderLen))
						(iand ,(len-nat '(Lsyl abj_argsTy (Lsyl abj_pastArgs (Lsyl anl anl)))) ,(len-nat '(Lsyl abj_argsTy (Lsyl anl anl)))))
					(iand anr (Lsyl anr anl)))))))))
))
