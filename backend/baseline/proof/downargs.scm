# What the lowering knows of the parameters of a block, by their types: of the names of objects that they are, and of no other name anything. So the rows have it, by the words
(define-library (backend baseline proof downargs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr mp*)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym with)
		(only (backend baseline proof terms) str V)
		(prefix (only (backend object proof params) F) backend/object/proof/params:)
		(prefix (only (backend baseline proof starts) F) backend/baseline/proof/starts:)
		(prefix (only (backend baseline proof downknown) F) backend/baseline/proof/downknown:)
		(prefix (only (backend baseline proof downtypes) F) backend/baseline/proof/downtypes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/downargs"))
		(import-unit F backend/object/proof/params:F)
		(import-unit F backend/baseline/proof/starts:F)
		(import-unit F backend/baseline/proof/downknown:F)
		(import-unit F backend/baseline/proof/downtypes:F)
		(define any-type (expt 2 63))

		# --By the words
		(define (arg-row j) (str "((pNat " j #" /\ paLT " j #" E) /\ (P = pAdd u1 " j #" /\ pr " j " blc_any_type e. X))"))
		(theorem F blq_isArgC ((E X P J class) (j set)) (str "j = J -> (" (arg-row "j") " <-> " (arg-row "J") ")") (proof (by congr)))
		(theorem F blq_isArgSet ((E X P J class) (hJ "xSet J")) (str (arg-row "J") " -> blr_isArg E X P")
			(named '(!! xPut j1 hJ (mpbird (Lsyl blq_isArgC anr) anl))))
		(theorem F blq_placeLia ((J K P class)) #"(pNat J /\ P = pAdd u1 J) /\ (pNat K /\ P = pAdd u1 K) -> J = K" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F blq_argWord ((E X P J class) (x set)) #"((blr_single X /\ pr J x e. X) /\ (pNat J /\ P = pAdd u1 J)) /\ blr_isArg E X P -> x = blc_any_type"
			(named (with 'j1 'anr `(Lsyl (blq_oneWord xSetS xSetS ,(num any-type)) (iand ,(from 1 'anl 'anl 'anl) (iand
				(mpbid (Lsyl ble_elC (iand (Lsyl blq_placeLia (iand ,(from 1 'anl 'anr) (iand ,(from 0 'anr 'anl 'anl) ,(from 0 'anr 'anr 'anl)))) ,same)) ,(from 1 'anl 'anl 'anr))
				,(from 0 'anr 'anr 'anr)))))))
		(theorem F blq_beyondLia ((E J P class)) #"pNat E /\ ((pNat J /\ paLT J E) /\ P = pAdd u1 J) -> paLT P (ms E)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blq_argBeyond ((E X P class)) #"pNat E /\ ~ paLT P (ms E) -> ~ blr_isArg E X P"
			(named `(mtd anr (exp ,(with 'j1 'anr `(Lsyl blq_beyondLia (iand ,(from 2 'anl) (iand (Lsyl anl anr),(from 0 'anr 'anr 'anl)))))))))
		(theorem F blq_narrowNot ((X class)) "~ paLT u40 X -> ~ X = blc_any_type" '(mtd Lid (exp (mpbird (Lsyl blq_wideC anr) (La1i blq_anyWide)))))

		# --By the list of the lowering
		(def F blq_asType ((E X Y K class)) wff #"blr_isArg E X Y /\ K = sx_kAny \/ ~ blr_isArg E X Y /\ K = sx_kOther")
		(theorem F blq_asTypeC ((E X Y K L class)) "K = L -> (blq_asType E X Y K <-> blq_asType E X Y L)" (proof (by congr)))
		(define entry "(ws_if (sx_head a = sym_oAny) sx_kAny sx_kOther)")
		(define (head-not a b) `(mt (mEqTrd (La1i (ax_mp sx_headNode Teqcom)) Lid) ,(sx-sym-ne a b)))
		(theorem F blq_byType ((E X Y J class) (a x set) (hJ "xSet J"))
			(str #"((blr_single X /\ pr J x e. X) /\ ((pNat J /\ paLT J E) /\ Y = pAdd u1 J)) /\ blz_kind a x -> blq_asType E X Y " entry)
			(let* ((other (λ (d a-is con narrow) `(mpbird (Lsyl blq_asTypeC (Lsyl ws_ifF (Lsyl blq_headIs (iand ,a-is (La1i ,(head-not con 'oAny))))))
						(orrd (iand (mtd (Lsyl blq_narrowNot ,narrow) (exp (Lsyl blq_argWord (iand (iand ,(from (+ d 1) 'anl 'anl) (iand ,(from (+ d 1) 'anl 'anr 'anl 'anl) ,(from (+ d 1) 'anl 'anr 'anr))) anr)))) ,same))))))
				(named `(Lmpd anr (eord
					(exp (mpbird (Lsyl blq_asTypeC (Lsyl ws_ifT (mEqTrd (Lsyl sx_headEq anrl) (La1i sx_headNode))))
						(orld (iand (Lsyl (blq_isArgSet hJ) (iand ,(from 1 'anl 'anr 'anl) (iand ,(from 1 'anl 'anr 'anr) (mpbid (Lsyl ble_elC (iand ,same anrr)) ,(from 1 'anl 'anl 'anr))))) ,same))))
					(eord
						(exp ,(with 'n1 'anr (other 2 '(Lsyl anr anr) 'oBv '(Lsyl anr (Lsyl anl (Lsyl anl anr))))))
						(exp ,(with 's1 'anr (other 2 '(Lsyl anr anr) 'oCodeOf '(Lsyl blq_zeroNarrow (Lsyl anr (Lsyl anl anr))))))))))))

		# --By the rest T of the types S, behind p, where the names from i on are
		(define (split p t) (str "((sx_isList sxt_OTy " p #" /\ S = list_append " p " " t #") /\ pAdd (natv (list_len " p ")) (natv (list_len " t ")) = E)"))
		(define (asked p i t) (str "(" (split p t) #" /\ ((sx_isNat " i #" /\ natv " i " = ms (natv (list_len " p #"))) /\ ~ paLT (natv y) (natv " i ")))"))
		(define (known i t) (str "blq_asType E X (natv y) (ol_known y (ol_params " t " " i "))"))
		(def F local blq_asks ((E X S T class) (y set) (dummy p i set)) wff (str "A. p A. i (" (asked "p" "i" "T") " -> " (known "i" "T") ")"))
		(def F local blq_askUps ((E X S T class) (y set)) wff #"(blz_kinds S E X /\ blr_single X) /\ sx_isNat y -> blq_asks E X S T y")
		(theorem F blq_askUpsC ((E X S A B class) (y set)) "A = B -> (blq_askUps E X S A y <-> blq_askUps E X S B y)" (proof (by congr)))
		(theorem F blq_askedC ((E X S T P I class) (y p i set)) (str #"p = P /\ i = I -> ((" (asked "p" "i" "T") " -> " (known "i" "T") ") <-> (" (asked "P" "I" "T") " -> " (known "I" "T") "))") (proof (by congr)))
		(theorem F blq_asksAt ((E X S T P I class) (y set) (hP "xSet P")) (str #"blq_asks E X S T y /\ " (asked "P" "I" "T") " -> " (known "I" "T"))
			(named `(!! opsUse p1 (La1i hP) (!! opsUse i1 (Lsyl sx_indSet ,(from 1 'anr 'anr 'anl 'anl)) (Lmpd ,(from 2 'anr) (mpbid (Lsyl blq_askedC (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! eal i1) (Lsyl (!! eal p1) ,(from 2 'anl)))))))))
		(define nil '(La1i sx_isList_Nil))
		(theorem F blq_endLia ((N M E Y I class)) #"((pNat N /\ M = mz) /\ pAdd N M = E) /\ ((I = ms N /\ ~ paLT Y I) /\ pNat Y) -> pNat E /\ ~ paLT Y (ms E)" (proof (by lia :cert (#false ((1 -1) (2 -1) (0 1) (3 1))))))
		(theorem F blq_askUpsNone ((E X S class) (y set)) "T. -> blq_askUps E X S sx_Nil y"
			(named `(exp (!! iald p1 (!! ialda i1 (mpbird (Lsyl blq_asTypeC (mEqTrd (sylc ol_knownEq ,same (sylc obq_paramsNil ,nil ,(from 0 'anr 'anr 'anl 'anl))) (sylc obq_knownNil ,nil ,(from 1 'anr 'anr))))
				(orrd (iand (Lsyl blq_argBeyond (Lsyl blq_endLia (iand (iand (iand (Lsyl natvNat (sylc list_lenTy ,(from 0 'anr 'anl 'anl 'anl) (La1i sxt_OTySized))) (La1i blg_lenNone)) ,(from 0 'anr 'anl 'anr))
					(iand (iand ,(from 0 'anr 'anr 'anl 'anr) ,(from 0 'anr 'anr 'anr)) (Lsyl natvNat ,(from 1 'anr 'anr)))))) ,same))))))))
		(theorem F blq_sameNumber ((Y I class)) #"(pNat Y /\ pNat I) /\ ms Y = ms I -> Y = I" (proof (by lia :cert ((0 1)))))
		(theorem F blq_overNext ((Y I class)) #"(pNat Y /\ pNat I) /\ ~ paLT Y I -> ~ paLT (ms Y) (ms I)" (proof (by lia :cert ((0 1)))))
		(theorem F blq_onNextLia ((Y I M class)) #"((pNat Y /\ pNat I) /\ (~ paLT Y I /\ ~ Y = I)) /\ M = ms I -> ~ paLT Y M"
			`(mtbird (Lsyl ordLtCongR anr) (mtd ,(from 0 'anl 'anr 'anr) (exp (Lmpd (sylc ordSuccBound ,(from 1 'anl 'anl 'anl) anr) (eord
				(exp (Lsyl blq_sameNumber (iand ,(from 2 'anl 'anl) anr))) (exp (sylc absurd (Lsyl blq_overNext (iand ,(from 2 'anl 'anl) ,(from 2 'anl 'anr 'anl))) anr))))))))
		(theorem F blq_placeUpLia ((Y I N class)) #"pNat N /\ (Y = I /\ I = ms N) -> Y = pAdd u1 N" (proof (by lia :cert ((1 1) (0 1)))))
		(define one-set '(ax_mp sx_Nil_set (ax_mp ws_setSet sx_Cons_set)))
		(define cons-set '(ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
		(theorem F blq_askUpsMore ((E X S class) (y a l set)) #"(sx_isOTy a /\ sx_isList sxt_OTy l) /\ blq_askUps E X S l y -> blq_askUps E X S (sx_Cons a l) y"
			(let* ((len-nat (λ (p) `(Lsyl natvNat (sylc list_lenTy ,p (La1i sxt_OTySized)))))
					(tys (from 4 'anl)) (given (from 3 'anr)) (y-ty (snd given)) (cut (λ (d) (from d 'anr 'anl))) (p-list (pth (cut 2) 'anl 'anl)) (is (λ (d) (pth (cut d) 'anl 'anr)))
					(i-ty (from 2 'anr 'anr 'anl 'anl)) (i-is (from 2 'anr 'anr 'anl 'anr)) (over (from 2 'anr 'anr 'anr))
					(al `(sylc sx_isList_Cons (Lsyl sx_isOTy_el ,(fst tys)) ,(snd tys))) (p-nat (len-nat p-list)) (l-nat (len-nat (snd tys))) (nat (λ (p) `(Lsyl natvNat ,p)))
					(sum (tr (sym `(sylc pAddEq ,same (Lsyl blq_typesLen ,tys))) (snd (cut 2))))
					(below `(Lsyl anl (Lsyl ble_belowLia (iand (iand (iand ,p-nat ,l-nat) (mpbird (Lsyl blq_isNatC ,(sym (snd (cut 2)))) (sylc pAddNat ,p-nat ,(len-nat al)))) ,sum))))
					(next `(Lsyl obl_paramsNext (iand ,al ,i-ty))) (binds `(mpbid (Lsyl obl_isBinds ,next) (sylc ol_paramsTy ,al ,i-ty)))
					(known-is (λ (p so) `(mpbird (Lsyl blq_asTypeC (mEqTrd (sylc ol_knownEq ,same ,next) ,p)) ,so)))
					(at-a `(Lmpd ,(is 0) (Lsyl (!! blq_kindsAt x1 xSetS xSetS xSetS) (Lsyl anl (Lsyl anl ,(from 1 'anr))))))
					(eq `(sylc sxa_eqV ,i-ty ,y-ty))
					(yes (known-is (mp* 'obq_knownYes binds y-ty `(mpbird ,eq ,(mp* 'natvInj i-ty y-ty (sym 'anr))))
						`(Lsyl (blq_byType sxd_natvSet) (iand (iand (iand (Lsyl anr (Lsyl anl ,given)) ,(from 1 'anr 'anl)) (iand (iand ,p-nat ,below) (Lsyl blq_placeUpLia (iand ,p-nat (iand anr ,i-is))))) ,(from 1 'anr 'anr)))))
					(ne-is `(Lsyl obl_isFalse (iand (sylc nat_eqTy ,i-ty ,y-ty) (mtbird ,eq (mtd anr (exp (Lsyl natvEq ,(sym 'anr))))))))
					(len-next `(Lsyl blq_oneMoreLen (iand ,p-list ,(fst tys))))
					(no (known-is (mp* 'obq_knownNo binds y-ty ne-is)
						`(Lsyl (blq_asksAt (ax_mp ,one-set (ax_mp ws_setSet list_appendSet))) (iand (Lmpd ,given ,(from 4 'anr)) (iand
							(iand (iand (Lsyl blq_oneMoreTy (iand ,p-list ,(fst tys))) ,(tr (is 2) (sym `(Lmpd ,tys (Lsyl blq_shiftsAll ,p-list)))))
								,(tr `(sylc pAddEq ,len-next ,same) (sym `(Lsyl ble_succLia (iand ,p-nat ,l-nat))) sum))
							(iand (iand (Lsyl nat_incTy ,i-ty) ,(tr `(Lsyl sxa_incV ,i-ty) `(Lsyl Tsuceq ,i-is) `(Lsyl Tsuceq ,(sym len-next))))
								(Lsyl blq_onNextLia (iand (iand (iand ,(nat y-ty) ,(nat i-ty)) (iand ,over anr)) (Lsyl sxa_incV ,i-ty))))))))))
				(named `(exp (!! iald p1 (!! ialda i1 ,(with 'x1 at-a `(casesd (exp ,yes) (exp ,no)))))))))
		(theorem F blq_askUpsAll ((E X S T class) (y set)) "sx_isList sxt_OTy T -> blq_askUps E X S T y"
			(named `(Lsyl (!! sx_abE w v blq_askUpsC) (!! sx_isListInd x l
				(ax_mp (ax_mp tru blq_askUpsNone) (ax_mp sx_Nil_set (!! sx_abI w v blq_askUpsC)))
				(exp (exp (sylc (!! sx_abI w v blq_askUpsC) (La1i ,cons-set)
					(Lsyl blq_askUpsMore (iand (iand (Lsyl sx_isOTy_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE w v blq_askUpsC) (Lsyl sx_elOf anr)))))))))))

		# --Of all names but 0
		(theorem F blq_overOne ((N class)) #"pNat N /\ paLT mz N -> ~ paLT N u1" (proof (by lia :cert ((0 1)))))
		(theorem F blq_fromOneLia((N class)) #"pNat N /\ ~ N = mz -> ~ paLT N u1" '(Lsyl blq_overOne (iand anl (sylc ordNonzero anl anr))))
		(theorem F pub blq_paramsKnown ((E X S class) (y set))
			#"(blz_kinds S E X /\ blr_single X) /\ (sx_isNat y /\ ~ natv y = mz) -> blq_asType E X (natv y) (ol_known y (ol_params S (sx_B1 sx_Z)))"
			(let* ((listed `(Lsyl blz_kindsList ,(from 0 'anl 'anl))) (types (fst listed)) (one-is (sxb-natv 1)) (len-nat `(Lsyl natvNat (sylc list_lenTy ,types (La1i sxt_OTySized)))))
				`(Lsyl (blq_asksAt sx_Nil_set) (iand (Lmpd (iand anl anrl) (Lsyl blq_askUpsAll ,types)) (iand
					(iand (iand ,nil ,(sym `(Lsyl abs_appNilT (Lsyl sx_indSet ,types)))) ,(tr `(sylc pAddEq (La1i blg_lenNone) ,same) `(Dadd01 ,len-nat) (snd listed)))
					(iand (iand (La1i ,(sxb-isnat 1)) ,(tr one-is '(La1i (ax_mp tru blz_oneIs)) (sym '(Lsyl Tsuceq (La1i blg_lenNone)))))
						(mtbird (Lsyl ordLtCongR ,one-is) (Lsyl blq_fromOneLia (iand (Lsyl natvNat anrl) anrr)))))))))
	))
