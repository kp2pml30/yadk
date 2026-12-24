# The blocks and the lambdas of a code that is made of 2 codes
(define-library (frontend lisp push joins)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push coded) F) frontend/lisp/push/coded:)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (backend amd64-bootstrap proof sx list) F) backend/amd64-bootstrap/proof/sx/list:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/joins"))
		(import-unit F frontend/lisp/push/coded:F)
		(import-unit F logic/word/lia:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/list:F)
		(define (mp* lemma . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,lemma) ps))

		# -- The blocks `B` are in the program `P`
		(def F local ljOneIn ((B P class) (b set)) wff #"b ec. lpd_prog B -> b ec. P")
		(def F local ljIn ((B P class) (dummy b set)) wff #"A. b ljOneIn B P b")
		(theorem F ljOneC ((B P class) (b c set)) #"b = c -> (ljOneIn B P b <-> ljOneIn B P c)" '(imeqd (Lsyl xClel (bi1i mSetEq)) (Lsyl xClel (bi1i mSetEq))))
		(theorem F ljBlocksC ((B C P class)) #"B = C -> (ljIn B P <-> ljIn C P)" (proof (by congr)))
		(theorem F ljInSet ((B P class) (b set)) #"ljIn B P -> ljOneIn B P b" (use-all '(b1) '(b) 'ljOneC))
		(theorem F ljInAt ((B P X class) (bound x set) (hx #"xSet X")) #"ljIn B P /\ X e. lpd_prog B -> X e. P"
			`(!! opsUse x (La1i hx)
				(sylc xElL anr (Lsyl sx_elOf (Lmpd (Lsyl sx_elAt (sylc xElL ,(sym 'anr) ,(snd 'anl))) (Lsyl ljInSet ,(fst 'anl)))))))
		(theorem F ljBlockSet ((X class)) #"ws_isSet (lpd_block X)" 'lpnBlockSet)
		(define added '(lnAddAt ljBlockSet))
		(theorem F ljInCons ((H L P class) (bound x b set))
			#"sx_isLBlock H /\ sx_isList sxt_LBlock L -> (ljIn (sx_Cons H L) P <-> ljIn L P /\ lpd_block H e. P)"
			(let* ((eq '(sylc lpd_progCons anl anr))
					(from (λ (d p) `(sylc xElR ,(sym (downs d eq)) (Lsyl (bi2i (lnAddAt xSetS)) ,p)))))
				`(ibida
					(iand (!! iald x (exp (Lmpd (Lsyl sx_elAt ,(from 2 '(orld (Lsyl sx_elOf anr)))) (Lsyl ljInSet ,(snd 'anl)))))
						(Lsyl (!! ljInAt x1 ljBlockSet) (iand anr (sylc xElR ,(sym (down eq)) (Lsyl (bi2i ,added) (orrd ,refl))))))
					(!! iald x (exp
						,(cases* `(Lsyl (bi1i (lnAddAt xSetS)) (sylc xElR ,(downs 2 eq) (Lsyl sx_elOf anr)))
							`(Lmpd (Lsyl sx_elAt anr) (Lsyl ljInSet ,(fst (snd (up 2)))))
							`(Lsyl sx_elAt (sylc xElL ,(sym 'anr) ,(snd (snd (up 2)))))))))))
		(theorem F ljInNil ((P class) (bound b set)) #"ljIn sx_Nil P"
			'(!! ax_gen b (Lsyl xNone (iand (La1i lpd_progNil) (Lsyl sx_elOf Lid)))))
		(def F local ljParts ((C P B class)) wff #"sx_isList sxt_LBlock C -> (ljIn (list_append B C) P -> ljIn B P /\ ljIn C P)")
		(theorem F ljPartsC ((C P A B class)) #"A = B -> (ljParts C P A <-> ljParts C P B)" (proof (by congr)))
		(define blocks-set '(Lsyl sx_indSet Lid))
		(theorem F ljNilParts ((C P class)) #"ljParts C P sx_Nil"
			`(exp (iand (La1i (!! ljInNil b1))(mpbid (Lsyl ljBlocksC (Lsyl abs_appNilT (Lsyl sx_indSet anl))) anr))))
		(theorem F ljConsParts ((C P H L class)) #"(sx_isLBlock H /\ sx_isList sxt_LBlock L) /\ ljParts C P L -> ljParts C P (sx_Cons H L)"
			(let* ((h '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (l '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (c '(Lsyl anr anl))
					(whole `(sylc list_appendTy ,l (iand ,c (La1i sxt_LBlockSized))))
					(eq `(Lsyl abs_appCons (iand (Lsyl (ax_mp sxt_LBlockSized sx_isListSized) ,(mp* 'sx_isList_Cons `(Lsyl sx_isLBlock_el ,h) l))
						(iand (Lsyl sx_indSet ,h) (iand (Lsyl sx_indSet ,l) (Lsyl sx_indSet ,c))))))
					(split `(mpbid (Lsyl (!! ljInCons x1 b1) (iand ,h ,(mp* 'list_appendTy l c '(La1i sxt_LBlockSized)))) (mpbid (Lsyl ljBlocksC ,eq) anr)))
					(rest `(Lmpd ,(fst split) (Lmpd ,c ,(snd (fst 'anl))))))
				`(exp (exp (iand (mpbird (Lsyl (!! ljInCons x1 b1) (iand ,h ,l)) (iand ,(fst rest) ,(snd split))) ,(snd rest))))))
		(theorem F ljInAppend ((B C P class) (bound u v x l set))
			#"(sx_isList sxt_LBlock B /\ sx_isList sxt_LBlock C) /\ ljIn (list_append B C) P -> ljIn B P /\ ljIn C P"
			`(Lmpd anr (Lmpd ,(snd 'anl) (Lsyl (Lsyl (!! sx_abE u v ljPartsC)
				(!! sx_isListInd x l (ax_mp ljNilParts (ax_mp sx_Nil_set (!! sx_abI u v ljPartsC)))
					(exp (exp (sylc (!! sx_abI u v ljPartsC) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
						(Lsyl ljConsParts (iand (iand (Lsyl sx_isLBlock_elE (Lsyl sx_elOf (Lsyl anl anl))) (Lsyl anr anl))
							(Lsyl (!! sx_abE u v ljPartsC) (Lsyl sx_elOf anr)))))))))
				,(fst 'anl)))))

		(theorem F ljHere ((P M U D N B S Z class)) #"lpc_here P M U D N B S Z -> (lpc_agrees M U D N /\ ljIn B P) /\ lpn_scope M S Z" 'Lid)
		(theorem F ljHereIn ((P M U D N B S Z class)) #"(lpc_agrees M U D N /\ ljIn B P) /\ lpn_scope M S Z -> lpc_here P M U D N B S Z" 'Lid)

		# -- The numbers of blocks: those of a part, from its first number and its size
		(theorem F ljNotZ ((X class)) #"~ sx_B1 X = sx_Z"
			`(ax_mp ,(sx-sym-ne 'B1 'Z) (ax_mp (Lsyl (bi1i (ax_mp tru (Teqeqd (La1i sx_headNode) (La1i sx_headNode)))) sx_headEq) con3)))
		(define b1 '(ax_mp sx_isNat_Z sx_isNat_B1))
		(define one '(mEqTr (ax_mp sx_isNat_Z natv_B1) (ax_mp natv_Z Tb1eq)))
		(define two `(mEqTr (ax_mp ljNotZ (ax_mp ,b1 natv_B0)) (ax_mp ,one Tb0eq)))
		(define two-nat `(ax_mp ljNotZ (ax_mp ,b1 sx_isNat_B0)))
		(define (by-shape d p) (tr `(Lsyl lps_size_eq (Lsyl sx_indSet ,d)) (tr `(Lsyl ws_ifT (Lsyl sx_isLDatumSized ,d)) p)))
		(theorem F ljPair ((A R class)) #"sx_isLDatum A /\ sx_isLDatum R -> natv (lps_size (sx_ldPair A R)) = pAdd u2 (pAdd (natv (lps_size A)) (natv (lps_size R)))"
			(let* ((d '(sylc sx_isLDatum_ldPair anl anr)) (ty (λ (p) `(Lsyl lps_sizeTy ,p)))
					(part (λ (at) (tr '(La1i lps_size__rc_app) `(Lsyl lps_size__rcEq (La1i ,at))))))
				(tr
					`(Lsyl natvEq ,(by-shape d (tr '(Lsyl ws_ifT (La1i sx_headNode)) (mp* 'nat_addEq refl (mp* 'nat_addEq (part 'sx_arg1Node) (part 'sx_arg2Node))))))
					(tr (mp* 'sxa_addV `(La1i ,two-nat) (mp* 'nat_addTy (ty 'anl) (ty 'anr)))
						`(Taddeqd (La1i ,two) ,(mp* 'sxa_addV (ty 'anl) (ty 'anr)))))))
		(theorem F ljNil () #"natv (lps_size sx_ldNil) = u1"
			`(mEqTr
				(ax_mp (ax_mp tru ,(by-shape '(La1i sx_isLDatum_ldNil) `(La1i (ax_mp (ax_mp ,(sx-sym-ne 'ldNil 'ldPair) (ax_mp ,(tr (sym '(La1i sx_headNode)) 'Lid) con3)) ws_ifF))))
					natvEq)
				,one))
		(def F local ljSub ((D N E O class) (dummy b set)) wff #"A. b (lpc_in D N b -> lpc_in E O b)")
		(def F local ljApart ((D N E O class) (dummy b set)) wff #"A. b (lpc_in D N b -> ~ lpc_in E O b)")
		(def F local ljSubOne ((D N E O class) (b set)) wff #"lpc_in D N b -> lpc_in E O b")
		(def F local ljApartOne ((D N E O class) (b set)) wff #"lpc_in D N b -> ~ lpc_in E O b")
		(theorem F ljSubC ((D N E O class) (b c set)) #"b = c -> (ljSubOne D N E O b <-> ljSubOne D N E O c)" (proof (by congr)))
		(theorem F ljApartC ((D N E O class) (b c set)) #"b = c -> (ljApartOne D N E O b <-> ljApartOne D N E O c)" (proof (by congr)))
		(theorem F ljSubAt ((D N E O class) (b set)) #"ljSub D N E O -> ljSubOne D N E O b" (use-all '(b1) '(b) 'ljSubC))
		(theorem F ljApartAt ((D N E O class) (b set)) #"ljApart D N E O -> ljApartOne D N E O b" (use-all '(b1) '(b) 'ljApartC))
		(theorem F ljSubNum ((B N X O Y class))
			#"((((pNat N /\ pNat X) /\ (pNat O /\ pNat Y)) /\ (~ paLT N O /\ ~ paLT (pAdd O Y) (pAdd N X))) /\ (pNat B /\ (~ paLT B N /\ paLT B (pAdd N X)))) -> ~ paLT B O /\ paLT B (pAdd O Y)"
			(proof (by lia :cert (((0 1) (2 1)) ((3 1) (1 1))))))
		(theorem F ljApartNum ((B N X O class)) #"((pNat N /\ pNat X) /\ pNat O) /\ (~ paLT O (pAdd N X) /\ (pNat B /\ paLT B (pAdd N X))) -> paLT B O"
			(proof (by lia :cert ((1 1) (0 1)))))
		(define (num n) `(Lsyl natvNat ,n))
		(define (size d) (num `(Lsyl lps_sizeTy ,d)))
		(def F local ljTypes ((D N E O class)) wff #"(sx_isLDatum D /\ sx_isNat N) /\ (sx_isLDatum E /\ sx_isNat O)")
		(define all-nat
			`(iand (iand ,(num (snd (fst (fst 'anl)))) ,(size (fst (fst (fst 'anl))))) (iand ,(num (snd (snd (fst 'anl)))) ,(size (fst (snd (fst 'anl)))))))
		(theorem F ljSubOf ((D N E O class) (bound b set))
			#"ljTypes D N E O /\ (~ paLT (natv N) (natv O) /\ ~ paLT (pAdd (natv O) (natv (lps_size E))) (pAdd (natv N) (natv (lps_size D)))) -> ljSub D N E O"
			`(!! iald b (exp (iand ,(fst 'anr) (Lsyl ljSubNum (iand (iand ,all-nat (Lsyl anr anl)) anr))))))
		(theorem F ljApartOf ((D N E O class) (bound b set))
			#"ljTypes D N E O /\ ~ paLT (natv O) (pAdd (natv N) (natv (lps_size D))) -> ljApart D N E O"
			`(!! iald b (exp (Lmpd (Lsyl ljApartNum (iand (iand ,(cadr all-nat) ,(cadr (caddr all-nat))) (iand (Lsyl anr anl) (iand ,(fst 'anr) ,(snd (snd 'anr))))))
				(La1i (ax_mp (Lsyl anl anr) con2))))))
		(theorem F ljApartSwap ((D N E O class) (bound b set)) #"ljApart D N E O -> ljApart E O D N"
			'(!! iald b (Lsyl con2 (Lsyl ljApartAt Lid))))

		# -- The lambdas of a part
		(def F local ljWithinOne ((U D N class) (b w set)) wff #"pr b w e. U -> lpc_in D N b")
		(def F local ljAgreesOne ((M U D N class) (b w set)) wff #"lpc_in D N b -> (pr b w e. M <-> pr b w e. U)")
		(theorem F ljWithinC ((U D N class) (b w c x set)) #"b = c /\ w = x -> (ljWithinOne U D N b w <-> ljWithinOne U D N c x)" (proof (by congr)))
		(theorem F ljAgreesC ((M U D N class) (b w c x set)) #"b = c /\ w = x -> (ljAgreesOne M U D N b w <-> ljAgreesOne M U D N c x)" (proof (by congr)))
		(theorem F ljWithinAt ((U D N class) (b w set)) #"lpc_within U D N -> ljWithinOne U D N b w" (use-all '(b1 w1) '(b w) 'ljWithinC))
		(theorem F ljAgreesAt ((M U D N class) (b w set)) #"lpc_agrees M U D N -> ljAgreesOne M U D N b w" (use-all '(b1 w1) '(b w) 'ljAgreesC))
		(theorem F ljAgreesSub ((M U D N E O class) (bound b w set)) #"lpc_agrees M U E O /\ ljSub D N E O -> lpc_agrees M U D N"
			`(!! iald b (!! iald w (exp (Lmpd (Lmpd anr (Lsyl ljSubAt ,(snd 'anl))) (Lsyl ljAgreesAt ,(fst 'anl)))))))
		(theorem F ljAgreesTrans ((M U V D N class) (bound b w set)) #"lpc_agrees M U D N /\ lpc_agrees U V D N -> lpc_agrees M V D N"
			`(!! iald b (!! iald w (exp (bitrd (Lmpd anr (Lsyl ljAgreesAt ,(fst 'anl))) (Lmpd anr (Lsyl ljAgreesAt ,(snd 'anl))))))))
		(define in-both '(La1i (lnBothAt (xSetP xSetS xSetS))))
		(define (not-in d) `(mtd (Lmpd anr (Lsyl ljApartAt ,(snd d))) (Lsyl ljWithinAt ,(fst d))))
		(theorem F ljAgreesLeft ((U V D N E O class) (bound b w set)) #"lpc_within V E O /\ ljApart D N E O -> lpc_agrees (lt_both U V) U D N"
			`(!! iald b (!! iald w (exp (bitrd ,in-both (ibid (eord idd (Lsyl absurd ,(not-in 'anl))) (La1i orl)))))))
		(theorem F ljAgreesRight ((U V D N E O class) (bound b w set)) #"lpc_within V E O /\ ljApart D N E O -> lpc_agrees (lt_both V U) U D N"
			`(!! iald b (!! iald w (exp (bitrd ,in-both (ibid (eord (Lsyl absurd ,(not-in 'anl)) idd) (La1i orr)))))))
		(theorem F ljWithinSub ((U D N E O class) (bound b w set)) #"lpc_within U D N /\ ljSub D N E O -> lpc_within U E O"
			`(!! iald b (!! iald w (exp (Lmpd (Lmpd anr (Lsyl ljWithinAt ,(fst 'anl))) (Lsyl ljSubAt ,(snd 'anl)))))))
		(theorem F ljWithinBoth ((U V D N class) (bound b w set)) #"lpc_within U D N /\ lpc_within V D N -> lpc_within (lt_both U V) D N"
			'(!! iald b (!! iald w (Lsyl (bi2i (imeq1i (lnBothAt (xSetP xSetS xSetS)))) (eord (Lsyl ljWithinAt anl) (Lsyl ljWithinAt anr))))))

		# a code of 2 parts, D from N on and E from O on
		(def F local ljSplit ((C J D N E O class)) wff #"(ljSub D N C J /\ ljSub E O C J) /\ ljApart D N E O")
		(theorem F ljTwoWithin ((U V C J D N E O class) (bound b w set))
			#"ljSplit C J D N E O /\ (lpc_within U D N /\ lpc_within V E O) -> lpc_within (lt_both U V) C J"
			`(Lsyl (!! ljWithinBoth b w)
				(iand (Lsyl (!! ljWithinSub b w) (iand ,(fst 'anr) ,(fst (fst 'anl)))) (Lsyl (!! ljWithinSub b w) (iand ,(snd 'anr) ,(snd (fst 'anl)))))))
		(theorem F ljTwoAgrees ((M U V C J D N E O class) (bound b w set))
			#"(ljSplit C J D N E O /\ (lpc_within U D N /\ lpc_within V E O)) /\ lpc_agrees M (lt_both U V) C J -> lpc_agrees M U D N /\ lpc_agrees M V E O"
			(let ((part (λ (sub other) `(Lsyl (!! ljAgreesTrans b w) (iand (Lsyl (!! ljAgreesSub b w) (iand anr ,(sub (fst 'anl)))) ,other)))))
				`(iand
					,(part (λ (p) (fst (fst p))) `(Lsyl (!! ljAgreesLeft b w) (iand ,(snd (snd 'anl)) ,(snd (fst 'anl)))))
					,(part (λ (p) (snd (fst p))) `(Lsyl (!! ljAgreesRight b w) (iand ,(fst (snd 'anl)) (Lsyl (!! ljApartSwap b) ,(snd (fst 'anl)))))))))

		# -- The body X of the block B, and 1 lambda more
		(def F local ljBody ((P M B X class) (dummy n q e s t j set)) wff
			#"E. n E. q E. e E. s E. t E. j ((X = lpr_lambda n q e s /\ lpg_takes q n t) /\ (lpg_block P B lpd_body j /\ lpg_expr P M e (lpr_args t s) mz u1 u2 j))")
		(theorem F ljBodyC ((P M B C X Y class)) #"B = C /\ X = Y -> (ljBody P M B X <-> ljBody P M C Y)" (proof (by congr)))
		(theorem F ljOnlyC ((M B C X Y class)) #"B = C /\ X = Y -> (lpr_only M B X <-> lpr_only M C Y)" (proof (by congr)))
		(def F local ljGood ((P M B X class)) wff #"lpr_only M B X /\ ljBody P M B X")
		(def F local ljGoodOne ((P M U class) (b u set)) wff #"pr b u e. U -> ljGood P M b u")
		(theorem F ljGoodC ((P M U class) (b u c v set)) #"b = c /\ u = v -> (ljGoodOne P M U b u <-> ljGoodOne P M U c v)" (proof (by congr)))
		(theorem F ljGoodAt ((P M U class) (b u set)) #"lpc_lambdas P M U -> ljGoodOne P M U b u" (use-all '(b1 u1) '(b u) 'ljGoodC))
		(def F local ljAll ((P M U class) (dummy b u set)) wff #"A. b A. u ljGoodOne P M U b u")
		(theorem F ljAllIs ((P M U class)) #"ljAll P M U -> lpc_lambdas P M U" 'Lid)
		(theorem F ljLambdasBoth ((P M U V class) (bound b u set)) #"lpc_lambdas P M U /\ lpc_lambdas P M V -> lpc_lambdas P M (lt_both U V)"
			'(Lsyl ljAllIs (!! iald b (!! iald u (Lsyl (bi2i (imeq1i (lnBothAt (xSetP xSetS xSetS)))) (eord (Lsyl ljGoodAt anl) (Lsyl ljGoodAt anr)))))))
		# <b, w> is the added one or not, by P
		(define (added-or old new)
			`(Lsyl (bi2i (imeq1i (lnAddAt (xSetP xSetS xSetS)))) (eord ,old (exp ,new))))
		(define same '(xInjD xSetS xSetS hb hx anr))
		(theorem F ljInC ((D N B C class)) #"B = C -> (lpc_in D N B <-> lpc_in D N C)" (proof (by congr)))
		(theorem F ljWithinAdd ((U D N B X class) (bound b w set) (hb #"xSet B") (hx #"xSet X"))
			#"lpc_within U D N /\ lpc_in D N B -> lpc_within (lt_add U (pr B X)) D N"
			`(!! iald b (!! iald w ,(added-or '(Lsyl ljWithinAt anl) `(mpbird (Lsyl ljInC ,(fst same)) ,(snd 'anl))))))
		(theorem F ljAgreesAdd ((U D N B X class) (bound b w set) (hb #"xSet B") (hx #"xSet X"))
			#"~ lpc_in D N B -> lpc_agrees (lt_add U (pr B X)) U D N"
			`(!! iald b (!! iald w (exp (bitrd (La1i (lnAddAt (xSetP xSetS xSetS)))
				(ibid (eord idd (exp (sylc absurd ,(fst 'anl) (mpbid (Lsyl ljInC ,(fst same)) ,(snd 'anl))))) (La1i orl)))))))
		(theorem F ljOnlyAdd ((M U D N E O B X class) (bound w set) (hb #"xSet B") (hx #"xSet X"))
			#"lpc_agrees M (lt_add U (pr B X)) D N /\ (lpc_in D N B /\ (lpc_within U E O /\ ~ lpc_in E O B)) -> lpr_only M B X"
			`(!! opsUse b1 (La1i hb) (!! iald w
				(bitrd (Lsyl lmInC (sylc xPairEq ,(sym 'anr) ,refl))
					(bitrd (Lmpd (mpbird (Lsyl ljInC anr) ,(fst (snd 'anl))) (Lsyl ljAgreesAt ,(fst 'anl)))
						(bitrd (La1i (lnAddAt (xSetP xSetS xSetS)))
							(ibid
								(eord
									(exp (sylc absurd ,(downs 2 (snd (snd (snd 'Lid))))
										(mpbid (Lsyl ljInC ,(down 'anr)) (Lmpd anr (Lsyl ljWithinAt ,(downs 2 (fst (snd (snd 'Lid)))))))))
									(exp ,(snd same)))
								(exp (orrd (sylc xPairEq ,(down 'anr) anr))))))))))
		(theorem F ljLambdasAdd ((P M U B X class) (bound b u set) (hb #"xSet B") (hx #"xSet X"))
			#"lpc_lambdas P M U /\ (lpr_only M B X /\ ljBody P M B X) -> lpc_lambdas P M (lt_add U (pr B X))"
			`(Lsyl ljAllIs (!! iald b (!! iald u ,(added-or '(Lsyl ljGoodAt anl)
				`(iand (mpbird (Lsyl ljOnlyC ,same) ,(fst (snd 'anl))) (mpbird (Lsyl ljBodyC ,same) ,(snd (snd 'anl)))))))))
		# the block B has the lambda X, and the part E from O on, without B, has the others
		(theorem F ljPartAdd ((M U D N E O B X class) (bound b w set) (hb #"xSet B") (hx #"xSet X"))
			#"(ljSub E O D N /\ (lpc_in D N B /\ ~ lpc_in E O B)) /\ (lpc_within U E O /\ lpc_agrees M (lt_add U (pr B X)) D N) -> lpc_agrees M U E O /\ lpr_only M B X"
			`(iand
				(Lsyl (!! ljAgreesTrans b w)
					(iand (Lsyl (!! ljAgreesSub b w) (iand ,(snd 'anr) ,(fst 'anl))) (Lsyl (!! ljAgreesAdd b w hb hx) ,(snd (snd 'anl)))))
				(Lsyl (!! ljOnlyAdd w hb hx) (iand ,(snd 'anr) (iand ,(fst (snd 'anl)) (iand ,(fst 'anr) ,(snd (snd 'anl))))))))
		(theorem F ljWithinPart ((U D N E O B X class) (bound b w set) (hb #"xSet B") (hx #"xSet X"))
			#"(ljSub E O D N /\ lpc_in D N B) /\ lpc_within U E O -> lpc_within (lt_add U (pr B X)) D N"
			`(Lsyl (!! ljWithinAdd b w hb hx) (iand (Lsyl (!! ljWithinSub b w) (iand anr ,(fst 'anl))) ,(snd 'anl))))
		(theorem F ljAgreesPast ((M U D N E O B X class) (bound b w set) (hb #"xSet B") (hx #"xSet X"))
			#"lpc_agrees M (lt_add U (pr B X)) D N /\ (ljSub E O D N /\ ~ lpc_in E O B) -> lpc_agrees M U E O"
			`(Lsyl (!! ljAgreesTrans b w)
				(iand (Lsyl (!! ljAgreesSub b w) (iand anl ,(fst 'anr))) (Lsyl (!! ljAgreesAdd b w hb hx) ,(snd 'anr)))))

		# -- The block B has no lambda in U, or only X
		(def F local ljMisses ((U B class) (dummy w set)) wff #"A. w ~ pr B w e. U")
		(theorem F ljMissesC ((U B class) (w x set)) #"w = x -> (~ pr B w e. U <-> ~ pr B x e. U)" (proof (by congr)))
		(theorem F ljMissesAt ((U B class) (w set)) #"ljMisses U B -> ~ pr B w e. U" (use-all '(w1) '(w) 'ljMissesC))
		(def F local ljOnlyOne ((M B X class) (w set)) wff #"pr B w e. M <-> w = X")
		(theorem F ljOnlyOneC ((M B X class) (w x set)) #"w = x -> (ljOnlyOne M B X w <-> ljOnlyOne M B X x)" (proof (by congr)))
		(theorem F ljOnlyAt ((M B X class) (w set)) #"lpr_only M B X -> ljOnlyOne M B X w" (use-all '(w1) '(w) 'ljOnlyOneC))
		(theorem F ljMissesIn ((U E O B class) (bound w set) (hb #"xSet B")) #"lpc_within U E O /\ ~ lpc_in E O B -> ljMisses U B"
			`(!! opsUse b1 (La1i hb) (!! iald w
				(mtd ,(snd 'anl)
					(exp (mpbid (Lsyl ljInC ,(down 'anr))
						(Lmpd (sylc xElL (sylc xPairEq ,(sym (down 'anr)) ,refl) anr) (Lsyl ljWithinAt ,(down (fst 'anl))))))))))
		(theorem F ljMissesBoth ((U V B class) (bound w set) (hb #"xSet B")) #"ljMisses U B /\ ljMisses V B -> ljMisses (lt_both U V) B"
			`(!! iald w (mtbird (La1i (lnBothAt (xSetP hb xSetS))) (Lsyl (bi2i notor) (iand (Lsyl ljMissesAt anl) (Lsyl ljMissesAt anr))))))
		(define other-block `(exp (sylc absurd ,(down 'anr) ,(fst '(xInjD hb xSetS hc hy anr)))))
		(theorem F ljMissesAdd ((U B C Y class) (bound w set) (hb #"xSet B") (hc #"xSet C") (hy #"xSet Y")) #"ljMisses U B /\ ~ B = C -> ljMisses (lt_add U (pr C Y)) B"
			`(!! iald w (mtbird (La1i (lnAddAt (xSetP hb xSetS))) (Lsyl (bi2i notor) (iand (Lsyl ljMissesAt anl) (mtd anr (exp ,(fst '(xInjD hb xSetS hc hy anr)))))))))
		(theorem F ljOnlyHere ((U B X class) (bound w set) (hb #"xSet B") (hx #"xSet X")) #"ljMisses U B -> lpr_only (lt_add U (pr B X)) B X"
			`(!! iald w (bitrd (La1i (lnAddAt (xSetP hb xSetS)))
				(ibid (eord (Lsyl absurd (Lsyl ljMissesAt Lid)) (exp ,(snd '(xInjD hb xSetS hb hx anr)))) (exp (orrd (sylc xPairEq ,refl anr)))))))
		(theorem F ljOnlyPast ((U B X C Y class) (bound w set) (hb #"xSet B") (hc #"xSet C") (hy #"xSet Y"))
			#"lpr_only U B X /\ ~ B = C -> lpr_only (lt_add U (pr C Y)) B X"
			`(!! iald w (bitrd (La1i (lnAddAt (xSetP hb xSetS)))
				(ibid (eord (bi1d (Lsyl ljOnlyAt anl)) ,other-block) (exp (orld (mpbird (Lsyl ljOnlyAt ,(fst 'anl)) anr)))))))
		(theorem F ljOnlyFrom ((M U D N B X class) (bound w set) (hb #"xSet B")) #"lpc_agrees M U D N /\ (lpc_in D N B /\ lpr_only U B X) -> lpr_only M B X"
			`(!! opsUse b1 (La1i hb) (!! iald w
				(bitrd (Lsyl lmInC (sylc xPairEq ,(sym 'anr) ,refl))
					(bitrd (Lmpd (mpbird (Lsyl ljInC anr) ,(fst (snd 'anl))) (Lsyl ljAgreesAt ,(fst 'anl)))
						(bitrd (Lsyl lmInC (sylc xPairEq anr ,refl)) (Lsyl ljOnlyAt ,(snd (snd 'anl)))))))))

		(def F local ljBodyOf ((P M B X N Q E S T J class)) wff
			#"(X = lpr_lambda N Q E S /\ lpg_takes Q N T) /\ (lpg_block P B lpd_body J /\ lpg_expr P M E (lpr_args T S) mz u1 u2 J)")
		(theorem F ljBodyOfC ((P M B X N Q E S T J A C G H I K class))
			#"N = A /\ (Q = C /\ (E = G /\ (S = H /\ (T = I /\ J = K)))) -> (ljBodyOf P M B X N Q E S T J <-> ljBodyOf P M B X A C G H I K)" (proof (by congr)))
		(theorem F ljBodyIn ((P M B X N Q E S T J class) (hn #"xSet N") (hq #"xSet Q") (he #"xSet E") (hs #"xSet S") (ht #"xSet T") (hj #"xSet J"))
			#"ljBodyOf P M B X N Q E S T J -> ljBody P M B X"
			(gets 0 '((n1 (La1i hn)) (q1 (La1i hq)) (e1 (La1i he)) (s1 (La1i hs)) (t1 (La1i ht)) (j1 (La1i hj)))
				(ex '(n1 q1 e1 s1 t1 j1)
					`(mpbird (Lsyl ljBodyOfC (iand ,(at 6 1) (iand ,(at 6 2) (iand ,(at 6 3) (iand ,(at 6 4) (iand ,(at 6 5) ,(at 6 6))))))) ,(up 6)))))
		(theorem F ljOne () #"natv (sx_B1 sx_Z) = u1" one)
		(theorem F ljTwo () #"natv (sx_B0 (sx_B1 sx_Z)) = u2" two)))
