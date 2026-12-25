# Lists with 1 element for each number below a bound, as `shows` asks for them of the words of a record
(define-library (backend baseline proof listed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(mm0 env)
		(only (bootstrap sx lib context) tr)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof tac)
		(prefix (only (backend baseline proof layout) F) backend/baseline/proof/layout:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/listed"))
		(import-unit F backend/baseline/proof/layout:F)
		(define str string-append)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define (with x e body) `(Lmpd ,e (Lcom12 (!! eex ,x (Lcom12 (exp ,body))))))

		# --What a list with something behind it is, whatever is before that
		(theorem F ble_appendStep ((B X class)) #"sx_sized B /\ (ws_isSet B /\ ws_isSet X) -> list_append B X = ws_if (sx_head B = sym_Nil) X (sx_Cons (sx_arg1 B) (list_append (sx_arg2 B) X))"
			(let ((fst-is '(La1i ws_fstPr)) (snd-is '(La1i ws_sndPr)))
				(tr '(sylc list_append_eq (Lsyl anl anr) (Lsyl anr anr)) '(Lsyl ws_ifT (mpbird (La1i (ax_mp ws_fstPr sx_sizedEq)) anl))
					`(sxn_syl3 ws_ifEq (Lsyl Teqeq1 (Lsyl sx_headEq ,fst-is)) ,snd-is
						(sylc sx_nodeEq ,same (sylc ws_prEq (Lsyl ws_fstEq (Lsyl ws_sndEq ,fst-is)) (sylc ws_prEq
							,(tr '(La1i list_append__rc_app) `(sylc list_appendEq (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq ,fst-is))) ,snd-is)) ,same)))))))
		(theorem F ble_lenStep ((B class)) #"sx_sized B /\ ws_isSet B -> list_len B = ws_if (sx_head B = sym_Nil) sx_Z (nat_inc (list_len (sx_arg2 B)))"
			(tr '(Lsyl list_len_eq anr) '(Lsyl ws_ifT anl) `(sxn_syl3 ws_ifEq (La1i Lbiid) ,same (Lsyl nat_incEq (La1i list_len__rc_app)))))
		(define behind "(sx_Cons x c)")
		(define tail-set '(ax_mp (ax_mp (ax_mp ws_setSet sxx_sndSet) sxx_sndSet) sxx_fstSet))
		(define cons-set '(ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
		(define first #"sx_sized b /\ sx_head b = sym_Nil")
		(define later #"sx_sized b /\ ~ sx_head b = sym_Nil")
		(theorem F ble_sizedC ((A B class)) "A = B -> (sx_sized A <-> sx_sized B)" (proof (by congr)))
		(theorem F ble_appendBad ((b x c set)) (str "~ sx_sized b -> list_append b " behind " = mz")
			(tr `(La1i (ax_mp ,cons-set (ax_mp ws_setSet list_append_eq))) '(Lsyl ws_ifF (mtbird (La1i (ax_mp ws_fstPr ble_sizedC)) Lid))))
		(theorem F ble_appendCases ((S class) (b x c set))
			(str "S = list_append b " behind #" /\ ~ S = mz -> (" first #") /\ S = " behind #" \/ (" later #") /\ S = sx_Cons (sx_arg1 b) (list_append (sx_arg2 b) " behind ")")
			(let ((is (tr (from 2 'anl) `(Lsyl ble_appendStep (iand anlr (La1i (iani ws_setSet ,cons-set)))))))
				`(casesd
					(exp (casesd
						(exp (orld (iand (iand anlr anr) ,(tr is '(Lsyl ws_ifT anr)))))
						(exp (orrd (iand (iand anlr anr) ,(tr is '(Lsyl ws_ifF anr)))))))
					(exp (sylc absurd ,(from 1 'anr) ,(tr (from 1 'anl) '(Lsyl ble_appendBad anr)))))))
		(define len-is '(Lsyl ble_lenStep (iand anl (La1i ws_setSet))))
		(theorem F ble_lenFirst ((b set)) (str first " -> list_len b = sx_Z") (tr len-is '(Lsyl ws_ifT anr)))
		(theorem F ble_lenLater ((b set)) (str later " -> list_len b = nat_inc (list_len (sx_arg2 b))") (tr len-is '(Lsyl ws_ifF anr)))

		# --The list S has K elements, for the numbers from J on
		(define (each b) (str #"sx_isNat (list_len " b #") /\ pr (pAdd J (natv (list_len " b "))) x e. Rl"))
		(define (at-each b) (str "(S = list_append " b " " behind " -> " (each b) ")"))
		(def F local ble_good ((T Rl J K S class) (dummy b x c set)) wff (str #"(sx_isList T S /\ natv (list_len S) = K) /\ A. b A. x A. c " (at-each "b")))
		(def F local ble_from ((T Rl E K class) (dummy j s set)) wff #"A. j (pNat j /\ pAdd j K = E -> E. s ble_good T Rl j K s)")
		(theorem F ble_eachC ((Rl J S B class) (b x c set)) (str "b = B -> (" (at-each "b") " <-> " (at-each "B") ")") (proof (by congr)))
		(theorem F ble_goodAt ((T Rl J K S B class) (bound x c set) (hB "xSet B")) (str #"ble_good T Rl J K S /\ S = list_append B " behind " -> " (each "B"))
			(named `(!! opsUse b2 (La1i hB) (Lmpd (Lsyl anr anl) (mpbid (Lsyl ble_eachC anr) (Lsyl (!! eal c) (Lsyl (!! eal x) (Lsyl (!! eal b2) ,(from 1 'anl 'anr)))))))))
		(theorem F ble_goodNone ((T Rl J class)) "T. -> ble_good T Rl J mz sx_Nil"
			(let ((not-cons `(sylc absurd (La1i ,(sx-sym-ne 'Nil 'Cons)) ,(tr '(La1i (Teqcom sx_headNode)) '(Lsyl sx_headEq (Lsyl anr anr)) '(La1i sx_headNode)))))
				(named `(iand (La1i (iani sx_isList_Nil blg_lenNone)) (!! iald b (!! iald x (!! ialda c (Lmpd (Lsyl ble_appendCases (iand anr (La1i sx_nodeNe))) (eord (exp ,not-cons) (exp ,not-cons))))))))))
		(theorem F ble_elC ((Rl J K X Y class)) #"J = K /\ X = Y -> (pr J X e. Rl <-> pr K Y e. Rl)" (proof (by congr)))
		(theorem F ble_succLia ((J N class)) #"pNat J /\ pNat N -> pAdd J (ms N) = pAdd (ms J) N" (proof (by lia)))
		(theorem F ble_goodMore ((T Rl J K class) (y s set))
			#"((ble_good T Rl (ms J) K s /\ sxx_allSized T) /\ (y e. T /\ pr J y e. Rl)) /\ pNat J -> ble_good T Rl J (ms K) (sx_Cons y s)"
			(let* ((good (from 0 'anl 'anl 'anl)) (list `(sylc sx_isList_Cons ,(from 0 'anl 'anr 'anl) (Lsyl anl (Lsyl anl ,good))))
					(size (λ (l) `(sylc list_lenTy ,l ,(from 0 'anl 'anl 'anr))))
					(len (tr `(Lsyl natvEq (Lsyl (ax_mp ws_setSet (ax_mp ws_setSet sxa_lenC)) (sylc sx_isListSized ,(from 0 'anl 'anl 'anr) ,list)))
						`(Lsyl sxa_incV ,(size `(Lsyl anl (Lsyl anl ,good)))) `(Lsyl Tsuceq (Lsyl anr (Lsyl anl ,good)))))
					(zero `(Lsyl ble_lenFirst (Lsyl anl anr))) (next `(Lsyl ble_lenLater (Lsyl anl anr)))
					(rest `(Lsyl (ble_goodAt ,tail-set) (iand (Lsyl ,good ,(up 2)) (Lsyl sx_Cons_inj2 (Lsyl anr anr))))))
				(named `(iand (iand ,list ,len) (!! iald b (!! iald x (!! ialda c (Lmpd (Lsyl ble_appendCases (iand anr (La1i sx_nodeNe))) (eord
					(exp (iand (mpbird (Lsyl sx_indCong ,zero) (La1i sx_isNat_Z))
						(mpbird (Lsyl ble_elC (iand ,(tr `(sylc pAddEq ,same ,(tr `(Lsyl natvEq ,zero) '(La1i natv_Z))) `(Dadd02 ,(from 2 'anr))) ,(sym '(Lsyl sx_Cons_inj1 (Lsyl anr anr)))))
							,(from 2 'anl 'anr 'anr))))
					(exp (iand (mpbird (Lsyl sx_indCong ,next) (Lsyl nat_incTy ,(fst rest)))
						(mpbird (Lsyl ble_elC (iand ,(tr `(sylc pAddEq ,same ,(tr `(Lsyl natvEq ,next) `(Lsyl sxa_incV ,(fst rest)))) `(Lsyl ble_succLia (iand ,(from 2 'anr) (Lsyl natvNat ,(fst rest))))) ,same))
							,(snd rest)))))))))))))

		# --One element for each number below E
		(def F local ble_each ((T Rl E class) (dummy j y set)) wff #"A. j ((pNat j /\ paLT j E) -> E. y (y e. T /\ pr j y e. Rl))")
		(define given #"((sxx_allSized T /\ pNat E) /\ ble_each T Rl E)")
		(theorem F ble_fromC ((T Rl E K L class)) "K = L -> (ble_from T Rl E K <-> ble_from T Rl E L)" (proof (by congr)))
		(theorem F ble_fromInC ((T Rl E K J class) (j set) (bound s set)) #"j = J -> ((pNat j /\ pAdd j K = E -> E. s ble_good T Rl j K s) <-> (pNat J /\ pAdd J K = E -> E. s ble_good T Rl J K s))" (proof (by congr)))
		(theorem F ble_fromAt ((T Rl E K J class) (bound s set) (hJ "xSet J")) #"ble_from T Rl E K /\ (pNat J /\ pAdd J K = E) -> E. s ble_good T Rl J K s"
			(named `(!! opsUse j (La1i hJ) (Lmpd (Lsyl anr anl) (mpbid (Lsyl (!! ble_fromInC s) anr) (Lsyl (!! eal j) ,(from 1 'anl)))))))
		(theorem F ble_goodS ((T Rl J K S R class)) "S = R -> (ble_good T Rl J K S <-> ble_good T Rl J K R)" (proof (by congr)))
		(theorem F ble_belowLia ((j k E class)) #"((pNat j /\ pNat k) /\ pNat E) /\ pAdd j (ms k) = E -> paLT j E /\ (pNat (ms j) /\ pAdd (ms j) k = E)"
			(proof (by lia :cert (((0 1)) (#false ((0 1)))))))
		(theorem F ble_fromNone ((T Rl E class)) "T. -> ble_from T Rl E mz"
			(named '(!! ialda j (!! xPut s sx_Nil_set (mpbird (Lsyl ble_goodS anr) (Lsyl ble_goodNone (La1i tru)))))))
		(theorem F ble_fromMore ((T Rl E class) (k set) (bound j y s r set)) (str "(" given #" /\ pNat k) -> ble_from T Rl E k -> ble_from T Rl E (ms k)")
			(let ((lia (λ (d) `(Lsyl ble_belowLia (iand (iand (iand ,(from d 'anr 'anl) ,(from d 'anl 'anl 'anr)) ,(from d 'anl 'anl 'anl 'anl 'anr)) ,(from d 'anr 'anr))))))
				`(exp (!! ialda j ,(with 'y `(Lmpd (iand ,(from 0 'anr 'anl) ,(fst (lia 0))) (Lsyl (!! eal j) ,(from 0 'anl 'anl 'anl 'anr)))
					(with 's `(Lsyl (ble_fromAt obl_msSet) (iand ,(from 1 'anl 'anr) ,(snd (lia 1))))
						`(!! xPut r (ax_mp xSetS (ax_mp xSetS sx_Cons_set)) (mpbird (Lsyl ble_goodS anr)
							(Lsyl ble_goodMore (iand (iand (iand ,(from 1 'anr) ,(from 3 'anl 'anl 'anl 'anl 'anl)) ,(from 2 'anr)) ,(from 3 'anr 'anl)))))))))))
		(theorem F ble_plainC ((Rl class) (b x set)) #"pNat (natv (list_len b)) -> (pr (pAdd mz (natv (list_len b))) x e. Rl <-> pr (natv (list_len b)) x e. Rl)"
			`(Lsyl ble_elC (iand (Dadd01 Lid) ,same)))
		(define listed #"E. s ((sx_isList T s /\ natv (list_len s) = E) /\ A. b A. x A. c (s = list_append b (sx_Cons x c) -> pr (natv (list_len b)) x e. Rl))")
		(theorem F ble_listAll ((T Rl E class) (bound s b x c set)) (str given " -> " listed)
			(named `(Lmpd (Lsyl (!! ble_fromAt s ,(num 0)) (iand (Lmpd ,(from 0 'anl 'anr) (!! interpIndD k1 k2 ble_fromC ble_fromC ble_fromC ble_fromC (Lsyl ble_fromNone (La1i tru)) ble_fromMore))
					(iand (La1i pZeroNat) (Dadd01 ,(from 0 'anl 'anr)))))
				(!! eximd s (anim2d (!! alimd b (!! alimd x (!! alimd c (imim2d (exp (mpbid (Lsyl ble_plainC (Lsyl natvNat (Lsyl anl anr))) (Lsyl anr anr))))))))))))
		(theorem F pub ble_listOf ((T Rl E class) (bound j y s b x c set))
			(str #"(sxx_allSized T /\ pNat E) /\ A. j ((pNat j /\ paLT j E) -> E. y (y e. T /\ pr j y e. Rl)) -> " listed) '(!! ble_listAll s b x c))
	))
