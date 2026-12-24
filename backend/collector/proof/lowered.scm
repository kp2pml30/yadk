# The arguments of a target in the output: their values, their types, and how many there are
(define-library (backend collector proof lowered)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend collector proof kept) all any-set)
		(only (backend collector proof output) by-list tr sym)
		(only (backend collector proof walktac) bv64)
		(prefix (only (backend collector proof chained) F) backend/collector/proof/chained:)
		(prefix (only (backend object proof made) F) backend/object/proof/made:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/lowered"))
		(import-unit F backend/collector/proof/chained:F)
		(import-unit F backend/object/proof/made:F)
		(define str string-append)
		(define VV (pS V V))

		# -- The new object in front

		(define new-types "yb_types (yo_newArgs G (sxd_from1 (sxd_from1 M)) mz)")
		(theorem F cgx_setCg ((A B U class)) "A = B -> yb_types (yb_set A u1 U) = yb_types (yb_set B u1 U)" '(:steps (by congr)))
		(theorem F cgx_setFirst ((U W class)) "T. -> yb_set (sxd_from1 (sxd_from1 W)) u1 U = sxd_from1 (sxd_cons U W)"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) `(bitrd (La1i (obl_setAt ,V ,V)) (bicomd (La1i obl_newPos)))))))
		(theorem F cgx_newTypes ((G M class)) (str "T. -> " new-types " = sxd_from1 (sxd_cons yo_any (yb_types (yb_args G M)))")
			(tr `(Lsyl cgx_setCg ,(tr 'cgr_argsUp1 '(Lsyl sxd_from1Eq cgr_argsUp1))) `(Lsyl congr_yb_types cgx_setFirst)
				`(Lsyl cgr_typesFrom (Lsyl (cgr_typesCons ,any-set ,(pS (num 1) (num 0))) ,same))))
		(theorem F cgx_newSame ((G M S class)) (str new-types " = sxd_from1 (yod_ty S) -> obl_same (sxd_cons yo_any (yb_types (yb_args G M))) (yod_ty S)")
			`(Lsyl obl_sameFrom (Lsyl obl_sameEq (mEqTrd ,(sym '(La1i (ax_mp tru cgx_newTypes))) Lid))))
		(define form #"S = sx_Nil \/ E. g E. r ((sx_isOTy g /\ sx_isList sxt_OTy r) /\ S = sx_Cons g r)")
		(def F local cgx_formed ((S class) (dummy g r set)) wff form)
		(theorem F cgx_formedCg ((A B class)) "A = B -> (cgx_formed A <-> cgx_formed B)" '(:steps (by congr)))
		(theorem F cgx_formedOf ((S class) (bound g r set)) (str "cgx_formed S -> " form) 'Lid)
		(theorem F cgx_formedIf ((S class) (bound g r set)) (str form " -> cgx_formed S") 'Lid)
		(theorem F cgx_formedNil () "cgx_formed sx_Nil" (named '(ax_mp (orl mEqId) (!! cgx_formedIf g r))))
		(theorem F cgx_listForm ((S class) (bound g r h l u v set)) "sx_isList sxt_OTy S -> cgx_formed S"
			(by-list 'cgx_formedCg 'cgx_formedNil 'sx_isOTy_elE `(orrd (!! xPut g ,V (!! xPut r ,V (iand
				(iand (mpbird (Lsyl congr_sx_isOTy anlr) ,(pth (up 2) 'anl 'anl)) (mpbird (Lsyl sx_indCong anr) ,(pth (up 2) 'anl 'anr)))
				(sylc sx_Cons_eq ,(sym 'anlr) ,(sym 'anr))))))))
		(theorem F cgx_firstAny1 ((G M S class) (bound v h r a l u w set))
			(str #"sx_isList sxt_OTy S /\ " new-types #" = sxd_from1 (yod_ty S) -> E. v (sx_isList sxt_OTy v /\ S = sx_Cons sx_oAny v)")
			(let* ((found (λ (is) `(mpbid (Lsyl cgx_sameCg (iand ,same (mEqTrd (Lsyl congr_yod_ty ,(car is)) ,(cadr is)))) (Lsyl (Lsyl cgx_newSame anr) ,(caddr is)))))
					(first `(Lsyl anl (Lsyl (obl_sameCons ,any-set sxd_trSet)
						,(found (list 'anrr '(sylc yod_tyCons (Lsyl anl anrl) (Lsyl sx_isList__OTyMem (Lsyl anr anrl))) 'anl))))))
				`(Lmpd (Lsyl (!! cgx_formedOf h r) (Lsyl (!! cgx_listForm h r a l u w) anl)) (eord
					(exp (sylc absurd (La1i (obl_sameNil ,any-set)) ,(found '(anr (La1i yod_tyNil) anl))))
					(!! opsElim h (!! opsElim r (exp (!! xPut v ,V (iand
						(mpbird (Lsyl sx_indCong anr) (Lsyl (Lsyl anr anrl) anl))
						,(tr '(Lsyl anrr anl) `(sylc sx_Cons_eq
							(Lsyl ,(sym `(Lmpd (mEqTrd (La1i yod_tyAny) ,first) (Lmpd (Lsyl anl anrl) (Lsyl (!! eal h) (La1i (ax_mp tru obl_onlyAny)))))) anl)
							,(sym 'anr))))))))))))
		(theorem F pub cgx_firstAny ((G M S class) (bound v set))
			(str #"sx_isList sxt_OTy S /\ " new-types #" = sxd_from1 (yod_ty S) -> E. v (sx_isList sxt_OTy v /\ S = sx_Cons sx_oAny v)") (named '(!! cgx_firstAny1 v)))
		(theorem F cgx_fromTo ((M N class) (i w set) (bound j set)) "obl_same M N -> pr i w e. sxd_from1 M -> pr i w e. sxd_from1 N"
			`(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (mpbird (Lsyl obl_fromUp anrl) (mpbid (Lsyl (obl_sameAt ,V ,V) anll) anrr)))))))
		(theorem F cgx_fromSame ((M N class)) "obl_same M N -> sxd_from1 M = sxd_from1 N"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i w) '(ibid (!! cgx_fromTo j) (Lsyl (!! cgx_fromTo j) obl_sameSym))))))
		(theorem F pub cgx_firstTypes ((G M S class))
			(str #"sx_isList sxt_OTy S /\ " new-types " = sxd_from1 (yod_ty (sx_Cons sx_oAny S)) -> yb_types (yb_args G (sxd_from1 M)) = sxd_from1 (yod_ty S)")
			(tr '(Lsyl congr_yb_types (La1i (ax_mp tru cgr_argsUp1))) `(Lsyl cgr_typesFrom ,same)
				`(Lsyl cgx_fromSame (Lsyl anr (Lsyl (obl_sameCons ,any-set sxd_trSet) (mpbid
					(Lsyl cgx_sameCg (iand ,same (sylc yod_tyCons (La1i sx_isOTy_oAny) (Lsyl sx_isList__OTyMem anl)))) (Lsyl cgx_newSame anr)))))))

		# -- How many

		(define (long dec x) (str "(cgx_below (natv (list_len " x ")) (" dec " " x #") /\ cgx_full (natv (list_len " x ")) (" dec " " x "))"))
		(define (long-cg len eq) `(aneqd (Lsyl congr_cgx_below (iand ,len ,eq)) (Lsyl congr_cgx_full (iand ,len ,eq))))
		(theorem F cgx_yodLongCg ((A B class)) (str "A = B -> (" (long "yod_ty" "A") " <-> " (long "yod_ty" "B") ")") (long-cg '(Lsyl natvEq list_lenEq) 'congr_yod_ty))
		(theorem F cgx_yodLongNil () (long "yod_ty" "sx_Nil")
			`(ax_mp tru (mpbird ,(long-cg '(La1i cgx_lenNil) '(La1i yod_tyNil)) (La1i (iani cgx_belowNil (ax_mp mEqId cgx_fullNil))))))
		(theorem F cgx_yodLongStep ((h l set)) (str #"(sx_isOTy h /\ sx_isList sxt_OTy l) /\ " (long "yod_ty" "l") " -> " (long "yod_ty" "(sx_Cons h l)"))
			(let ((n '(Lsyl natvNat (sylc list_lenTy anlr (La1i sxt_OTySized)))))
				`(mpbird ,(long-cg
						(tr `(Lsyl natvEq ,(mps 'sxa_lenC '(Lsyl sxx_elSet (Lsyl sx_isOTy_el anll))'(Lsyl sx_indSet anlr) '(sylc sx_isListSized (La1i sxt_OTySized) (sylc sx_isList_Cons (Lsyl sx_isOTy_el anll) anlr))))
							'(Lsyl sxa_incV (sylc list_lenTy anlr (La1i sxt_OTySized))))
						'(sylc yod_tyCons anll (Lsyl sx_isList__OTyMem anlr)))
					(iand (Lsyl cgx_belowCons (iand ,n anrl)) (Lsyl (cgx_fullCons sxd_trSet) (iand ,n anrr))))))
		(theorem F cgx_yodLong ((X class) (bound h l u v set)) (str "sx_isList sxt_OTy X -> " (long "yod_ty" "X"))
			(by-list 'cgx_yodLongCg 'cgx_yodLongNil 'sx_isOTy_elE 'cgx_yodLongStep))
		# not shorter, if all positions of the 2nd list are in the 1st one
		(def F local cgx_within ((B A class) (dummy i v w set)) wff "A. i (E. v pr i v e. B -> E. w pr i w e. A)")
		(theorem F cgx_withinAt ((B A class) (bound i v w set)) "cgx_within B A -> E. v pr i v e. B -> E. w pr i w e. A" '(!! eal i))
		(theorem F cgx_notShort ((N K A B class) (bound n v w set))
			#"((pNat N /\ cgx_below N A) /\ cgx_full K B) /\ cgx_within B A -> ~ paLT N K"
			(let ((n-nat (pth 'anl 'anl 'anl)))
				`(mtd (Lsyl ordIrrefl ,n-nat) (exp (!! opsUseNat n (Lsyl ,n-nat anl)
					(Lmpd (Lmpd (Lmpd (iand (mpbird (Lsyl obl_natC anrr) (Lsyl ,n-nat (Lsyl anl anl))) (mpbird (Lsyl congr_paLT (iand anrr ,same)) (Lsyl anr anl)))
							(Lsyl (!! eal n) ,(pth (up 2) 'anl 'anr))) (Lsyl (!! cgx_withinAt n w v) ,(pth (up 2) 'anr)))
						(!! opsElim v (exp (mpbid (Lsyl congr_paLT (iand (Lsyl anrr anl) ,same)) (Lsyl anr (sylc cgx_belowAt ,(pth (up 3) 'anl 'anl 'anr) anr)))))))))))
		(define nat-both #"(pNat N /\ pNat K) -> ")
		(theorem F cgx_upTo ((N K class)) (str nat-both "~ paLT N K -> paLT K (ms N)") (proof (by lia :cert ((0 1)))))
		(theorem F cgx_sucSame ((N K class)) (str nat-both "ms K = ms N -> N = K") (proof (by lia :cert ((0 -1)))))
		(theorem F cgx_sucLess ((N K class)) (str nat-both "paLT (ms K) (ms N) -> paLT K N") (proof (by lia :cert ((0 1)))))
		(theorem F cgx_neither ((N K class)) (str nat-both "~ paLT N K -> ~ paLT K N -> N = K")
			`(exp (exp (Lmpd (sylc ordSuccBound (Lsyl anr anll) (sylc cgx_upTo anll anlr)) (eord
				(exp (sylc cgx_sucSame ,(pth (up 1) 'anll) anr)) (exp (sylc absurd ,(pth (up 1) 'anr) (sylc cgx_sucLess ,(pth (up 1) 'anll) anr))))))))
		(def F local cgx_sameDom ((A B class) (dummy i v w set)) wff "A. i (E. v pr i v e. A <-> E. w pr i w e. B)")
		(theorem F cgx_domTo ((A B class)) "cgx_sameDom A B -> cgx_within A B" (named (all '(i) '(Lsyl bi1 (!! eal i)))))
		(theorem F cgx_domFrom ((A B class)) "cgx_sameDom A B -> cgx_within B A" (named (all '(i) '(Lsyl bi2 (!! eal i)))))
		(theorem F cgx_sameLong ((N K A B class) (bound n v w set))
			#"((pNat N /\ pNat K) /\ ((cgx_below N A /\ cgx_full N A) /\ (cgx_below K B /\ cgx_full K B))) /\ cgx_sameDom A B -> N = K"
			(let* ((nats (pth 'anl 'anl)) (a (λ (w) (pth 'anl 'anr 'anl w))) (b (λ (w) (pth 'anl 'anr 'anr w))))
				(mps 'cgx_neither nats
					`(Lsyl (!! cgx_notShort n v w) (iand (iand (iand ,(fst nats) ,(a 'anl)) ,(b 'anr)) (Lsyl cgx_domFrom anr)))
					`(Lsyl (!! cgx_notShort n v w) (iand (iand (iand ,(snd nats) ,(b 'anl)) ,(a 'anr)) (Lsyl cgx_domTo anr))))))
		(define (list-nat ty sized) `(Lsyl natvNat (sylc list_lenTy ,ty (La1i ,sized))))
		(theorem F cgx_lowDom ((A B class) (bound i v w set)) "obl_lows A B -> cgx_sameDom A B"
			(let ((one (λ (side x y) `(!! opsElim ,x (exp (Lmpd (Lmpd anr (Lsyl (!! eal ,x) (Lsyl (!! eal i) ,(pth 'anl side)))) (!! eximd ,y (La1i anr))))))))
				`(!! iald i (ibid ,(one 'anl 'v 'w) ,(one 'anr 'w 'v)))))
		(theorem F cgx_lowLong1 ((S class) (bound i v w n h l u set)) "sx_isList sxt_OTy S -> natv (list_len (ol_types S)) = natv (list_len S)"
			(sym `(Lsyl (!! cgx_sameLong n v w) (iand (iand (iand ,(list-nat 'Lid 'sxt_OTySized) ,(list-nat 'ol_typesTy 'sxt_BTySized)) (iand (!! cgx_yodLong h l u v) (Lsyl cgx_tyLong ol_typesTy)))
				(Lsyl (!! cgx_lowDom i v w) obl_typesLow)))))
		(theorem F pub cgx_lowLong ((S class)) "sx_isList sxt_OTy S -> natv (list_len (ol_types S)) = natv (list_len S)" (named 'cgx_lowLong1))

		# -- In the output

		(theorem F cgx_okTail ((U W M class)) "yb_argsOk U (sxd_cons W M) -> yb_argsOk U M"
			(named `(iand
				,(all '(i x) `(exp (!! opsUse k (La1i obl_msSet) (sylc (!! obl_okHas k x v) anll (mpbird (Lsyl obl_consUp anr) anlr)))))
				(Lsyl obl_mapUncons obl_okMap))))
		(theorem F cgx_okFrom ((U M class)) "yb_argsOk U (sxd_from1 M) -> yb_argsOk U M"
			(named `(iand
				,(all '(i x) `(exp (!! opsUse k (La1i obl_msSet) (sylc (!! obl_okHas k x v) anll (mpbird (Lsyl obl_fromUp anr) anlr)))))
				(Lsyl obl_mapOf1 obl_okMap))))
		(theorem F cgx_typesDom ((U M T class) (bound i v w x a set))
			#"(abp_ybEnv U /\ yb_argsOk U M) /\ obl_same (yb_types (yb_args U M)) T -> cgx_sameDom M T"
			`(!! iald i (ibid
				(!! opsElim v (exp (Lmpd (sylc (!! obl_okHas i v x) ,(pth (up 1) 'anl 'anr) anr) (!! opsElim x (exp
					(Lmpd (Lmpd anr (Lsyl (!! cgr_nats v x w a) ,(pth (up 2) 'anl 'anl 'anr))) (!! eximd w (!! opsElim a (exp
						(mpbid (Lsyl (obl_sameAt ,V ,V) ,(pth (up 3) 'anr)) (Lsyl obl_typesI (iand ,(pth (up 2) 'anr) (sylc xElL (Lsyl xEq2 anrl) ,(pth (up 1) 'anr))))))))))))))
				(!! opsElim w (exp (Lmpd (Lsyl (bi1i (!! cgr_typesAt x)) (mpbird (Lsyl (obl_sameAt ,V ,V) ,(pth (up 1) 'anr)) anr))
					(!! opsElim x (exp (Lmpd (Lsyl (bi1i (!! obl_argsAt v ,V ,VV)) anr) (!! eximd v (exp anrl)))))))))))
		(define given #"((obl_env L V G t p q /\ sx_isList sxt_Nat X) /\ (yb_argsOk G (sxd_from1 (sxd_nats X)) /\ (sx_isList sxt_OTy S /\ yb_types (yb_args G (sxd_from1 (sxd_nats X))) = sxd_from1 (yod_ty S))))")
		(define env (pth 'anl 'anl))
		(define nats (pth 'anl 'anr))
		(define types (pth 'anr 'anr 'anl))
		(define names-up `(iand ,(pth 'anl 'anl 'anl 'anr) (Lsyl obl_xsUp ,nats)))
		(define word-set (pS bv64 V))
		(theorem F cgx_lowOk ((L V G X S class) (t p q set)) (str given " -> yb_argsOk t (sxd_nats (ol_xs X))")
			`(Lsyl cgx_okTail (Lsyl cgx_okTail (Lsyl cgx_okFrom (Lsyl (obl_argsOk ,word-set ,word-set)
				(iand (iand ,names-up ,(pth 'anr 'anl)) (iand ,(pth 'anl 'anl 'anr 'anl) ,(pth 'anl 'anl 'anr 'anr))))))))
		# the 2 names of the arena in front
		(theorem F cgx_frontTypes ((U M class) (p q set)) (str #"(abp_ybEnv U /\ (pr u1 (pr (yb_bv u40) p) e. U /\ pr u2 (pr (yb_bv u40) q) e. U)) /\ yb_argsOk U M -> "
				"yb_types (yb_args U (obl_front u1 u2 M)) = sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (yb_types (yb_args U M))))")
			`(mEqTrd (Lsyl congr_yb_types (Lsyl anr (Lsyl cgr_argsFrom
					,(mps `(cgr_argsCons ,(num 1) ,word-set) `(iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl))
						(mps `(cgr_argsCons ,(num 2) ,word-set) `(iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anr)) `(iand anr ,same))))))
				(Lsyl cgr_typesFrom (Lsyl (cgr_typesCons ,bv64 ,V) (Lsyl (cgr_typesCons ,bv64 ,V) ,same)))))
		(theorem F cgx_lowTypes ((L V G X S class) (t p q set)) (str given " -> obl_same (yb_types (yb_args t (sxd_nats (ol_xs X)))) (sxd_ty (ol_types S))")
			`(Lsyl anr (Lsyl (obl_sameCons ,bv64 ,bv64) (Lsyl anr (Lsyl (obl_sameCons ,bv64 ,bv64) (Lsyl obl_sameFrom (Lsyl obl_sameEq
				,(tr (sym `(Lsyl cgx_frontTypes (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)) cgx_lowOk)))
					`(Lsyl (obl_argsTypes ,(num 1) ,(num 2) ,V ,V) (iand (iand ,names-up (iand ,(pth 'anr 'anl) ,(pth 'anl 'anl 'anl 'anl 'anl)))
						(iand ,(pth 'anl 'anl 'anr) (iand (Lsyl sx_isList__OTyMem ,types) ,(pth 'anr 'anr 'anr)))))
					`(Lsyl obl_sigFront (Lsyl sx_isList__OTyMem ,types))))))))))
		(theorem F cgx_lowCount ((L V G X S class) (t p q set) (bound i v w x a n set)) (str given " -> natv (list_len (ol_xs X)) = natv (list_len S)")
			(tr `(Lsyl (!! cgx_sameLong n v w) (iand
					(iand (iand ,(list-nat `(Lsyl ol_xsTy ,nats) 'sxt_NatSized) ,(list-nat `(Lsyl ol_typesTy ,types) 'sxt_BTySized))
						(iand (Lsyl cgx_natsLong (Lsyl ol_xsTy ,nats)) (Lsyl cgx_tyLong (Lsyl ol_typesTy ,types))))
					(Lsyl (!! cgx_typesDom i v w x a) (iand (iand ,(pth 'anl 'anl 'anl 'anl) cgx_lowOk) cgx_lowTypes))))
				`(Lsyl cgx_lowLong ,types)))
		(theorem F pub cgx_lowered ((L V G X S class) (t p q set))
			(str given #" -> (yb_argsOk t (sxd_nats (ol_xs X)) /\ obl_same (yb_types (yb_args t (sxd_nats (ol_xs X)))) (sxd_ty (ol_types S))) /\ natv (list_len (ol_xs X)) = natv (list_len S)")
			(named '(iand (iand cgx_lowOk cgx_lowTypes) cgx_lowCount)))))
