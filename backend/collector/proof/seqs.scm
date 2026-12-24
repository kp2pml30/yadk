# The arguments and the types of the jump that ends the block `cg_reload`
(define-library (backend collector proof seqs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof eval) equation)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof loads) F) backend/collector/proof/loads:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/seqs"))
		(import-unit F backend/collector/proof/loads:F)
		(define pair (pS V V))

		# --The names of `cg_seq`
		(def F cgr_seqFits ((Q T I class) (dummy j a t set)) wff
			#"A. j A. a (pr j a e. Q -> E. t pr j t e. T /\ (pNat j /\ a = pAdd I j)) /\ A. j A. t (pr j t e. T -> E. a pr j a e. Q)")
		(define F (congr-lemmas F '((cgr_seqFits 3 #t))))
		(theorem F cgr_fitsName ((Q T I class) (bound j a t set)) #"cgr_seqFits Q T I -> pr j a e. Q -> E. t pr j t e. T /\ (pNat j /\ a = pAdd I j)" (named `(Lsyl ,(inst '(j a)) anl)))
		(theorem F cgr_fitsType ((Q T I class) (bound j a t set)) #"cgr_seqFits Q T I -> pr j a e. Q -> E. t pr j t e. T" '(exp (Lsyl anl (imp (!! cgr_fitsName j a t)))))
		(theorem F cgr_fitsIs ((Q T I class) (bound j a t set)) #"cgr_seqFits Q T I -> pr j a e. Q -> pNat j /\ a = pAdd I j" '(exp (Lsyl anr (imp (!! cgr_fitsName j a t)))))
		(theorem F cgr_fitsHas ((Q T I class) (bound j a t set)) #"cgr_seqFits Q T I -> pr j t e. T -> E. a pr j a e. Q" (named `(Lsyl ,(inst '(j t)) anr)))
		(theorem F cgr_fitsNil ((I class)) #"T. -> cgr_seqFits mz mz I"
			(named `(iand ,(all '(j a) '(exp (Lsyl obl_inNone anr))) ,(all '(j t) '(exp (Lsyl obl_inNone anr))))))
		(theorem F cgr_seqHereNat ((J class)) #"J = mz -> pNat J" (proof (by lia)))
		(theorem F cgr_seqHere ((I J A class)) #"pNat I /\ (J = mz /\ A = I) -> A = pAdd I J" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F cgr_seqNextNat ((J K class)) #"pNat K /\ J = ms K -> pNat J" (proof (by lia)))
		(theorem F cgr_seqNext ((I J K A class)) #"(pNat I /\ pNat K) /\ (J = ms K /\ A = pAdd (ms I) K) -> A = pAdd I J" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F cgr_fitsCons ((Q T I V class) (bound j a t k set) (hI #"xSet I") (hV #"xSet V"))
			#"pNat I /\ cgr_seqFits Q T (ms I) -> cgr_seqFits (sxd_cons I Q) (sxd_cons V T) I"
			(let ((split (λ (here next) `(exp (Lmpd (Lsyl (!! cgr_consE k ,V) anr) (eord (exp ,here) (!! opsElim k (exp ,next))))))))
				(named `(iand
					,(all '(j a) (split
						`(iand (!! xPut t hV (mpbird (Lsyl (obl_consZeroC ,V) ,(fst (at 2 1))) anr))
							(iand (Lsyl cgr_seqHereNat anrl) (Lsyl cgr_seqHere (iand (Lsyl anl anll) anr))))
						`(Lmpd ,(mps '(!! cgr_fitsIs k a t) (pth (up 2) 'anr) 'anrr)
							(exp (iand (Lmpd ,(mps '(!! cgr_fitsType k a t) (pth (up 3) 'anr) '(Lsyl anr anlr)) (!! eximd t (exp (mpbird (Lsyl (obl_consUpC ,V) (Lsyl anl ,(at 3 1))) anr))))
								(iand (Lsyl cgr_seqNextNat (iand anrl (Lsyl anl anlr)))
									(Lsyl cgr_seqNext (iand (iand ,(pth (up 3) 'anl) anrl) (iand (Lsyl anl anlr) anrr)))))))))
					,(all '(j t) (split
						`(!! xPut a hI (mpbird (Lsyl (obl_consZeroC ,V) ,(fst (at 2 1))) anr))
						`(Lmpd ,(mps '(!! cgr_fitsHas k a t) (pth (up 2) 'anr) 'anrr)
							(!! eximd a (exp (mpbird (Lsyl (obl_consUpC ,V) (Lsyl anl anlr)) anr))))))))))

		(generate F (λ (env mutation) (list
			(equation env '(cgr_seqNilEq (I) ((sx_isList (sxt_OTy) (sx_Nil)) (sx_isNat I)) (cg_seq (sx_Nil) I)) 'cg_code)
			(equation env '(cgr_seqConsEq (H R I) ((sx_isList (sxt_OTy) (sx_Cons H R)) (sx_isNat I)) (cg_seq (sx_Cons H R) I)) 'cg_code))))
		(theorem F cgr_natsC ((A B class)) #"A = B -> sxd_nats A = sxd_nats B" 'sxb_spEq)
		(def F local cgr_seqOk ((S class) (dummy i set)) wff #"A. i (sx_isNat i -> cgr_seqFits (sxd_nats (cg_seq S i)) (yod_ty S) (natv i))")
		(define F (congr-lemmas F '((cgr_seqOk 1 #t))))
		(theorem F cgr_seqOkAt ((S I class) (bound i set)) #"cgr_seqOk S /\ sx_isNat I -> cgr_seqFits (sxd_nats (cg_seq S I)) (yod_ty S) (natv I)"
			(named `(!! opsUse i (Lsyl sx_indSet anr) (mpbid ,(congr 'congr_cgr_seqFits `(Lsyl cgr_natsC ,(mps 'cg_seqEq same 'anr)) same '(Lsyl natvEq anr))
				(Lmpd (mpbird (Lsyl sx_indCong anr) anlr) (Lsyl (!! eal i) anll))))))
		(theorem F cgr_seqOkNil () #"T. -> cgr_seqOk sx_Nil"
			(named `(!! iald i (exp (mpbird ,(congr 'congr_cgr_seqFits '(mEqTrd (Lsyl cgr_natsC (sylc cgr_seqNilEq (La1i sx_isList_Nil) anr)) (La1i sxd_natsNil)) '(La1i yod_tyNil) same)
				(La1i (ax_mp tru cgr_fitsNil)))))))
		(theorem F cgr_seqOkCons ((x l set)) #"(sx_isOTy x /\ sx_isList__OTy l) /\ cgr_seqOk l -> cgr_seqOk (sx_Cons x l)"
			(let ((list-ty '(Lsyl sx_isList__OTyInst (Lsyl anlr anl))))
				(named `(!! iald i (exp (mpbird
					,(congr 'congr_cgr_seqFits
						`(mEqTrd (Lsyl cgr_natsC ,(mps 'cgr_seqConsEq '(Lsyl sx_isList__OTyInst (sylc sx_isList__OTy_Cons (Lsyl anll anl) (Lsyl anlr anl))) 'anr))
							,(mps 'sxd_natsCons 'anr (mps 'cg_seqTy list-ty '(Lsyl nat_incTy anr) '(La1i sxt_OTySized))))
						'(Lsyl (imp yod_tyCons) (Lsyl anl anl)) same)
					(Lsyl (cgr_fitsCons ,nat sxd_trSet) (iand (Lsyl natvNat anr)
						(mpbid ,(congr 'congr_cgr_seqFits same same '(Lsyl sxa_incV anr)) (Lsyl (!! cgr_seqOkAt n) (iand (Lsyl anr anl) (Lsyl nat_incTy anr))))))))))))
		(theorem F cgr_seqOkAll ((S class) (bound x l w v set)) #"sx_isList sxt_OTy S -> cgr_seqOk S"
			'(Lsyl (!! sx_abE w v congr_cgr_seqOk) (!! sx_isListInd x l
				(ax_mp (ax_mp tru cgr_seqOkNil) (ax_mp sx_Nil_set (!! sx_abI w v congr_cgr_seqOk)))
				(exp (exp (sylc (!! sx_abI w v congr_cgr_seqOk) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl cgr_seqOkCons (iand (iand (Lsyl sx_isOTy_elE (Lsyl sx_elOf anll)) (Lsyl sx_isList__OTyMem anlr))
						(Lsyl (!! sx_abE w v congr_cgr_seqOk) (Lsyl sx_elOf anr))))))))))
		(theorem F pub cgr_seqAll ((S I class)) #"sx_isList sxt_OTy S /\ sx_isNat I -> cgr_seqFits (sxd_nats (cg_seq S I)) (yod_ty S) (natv I)"
			'(Lsyl (!! cgr_seqOkAt n) (iand (Lsyl (!! cgr_seqOkAll x l w v) anl) anr)))

		# --The arguments
		(def F cgr_shifted ((G I H class) (dummy j k v set)) wff #"A. j A. k A. v ((pNat j /\ k = pAdd I j) /\ pr j v e. H -> pr k v e. G)")
		(theorem F cgr_shiftedAt1 ((G I H class) (bound j k v set)) #"cgr_shifted G I H -> (pNat j /\ k = pAdd I j) /\ pr j v e. H -> pr k v e. G" (named (inst '(j k v))))
		(theorem F cgr_shiftedAt ((G I H V class) (bound j k v set) (hV #"xSet V")) #"cgr_shifted G I H -> (pNat j /\ k = pAdd I j) /\ pr j V e. H -> pr k V e. G"
			(of-names '((v hV)) '(imp (cgr_shifted G I H) (imp (and (and (pNat j) (= k (pAdd I j))) (wcel (pr j v) H)) (wcel (pr k v) G))) '(!! cgr_shiftedAt1 j k v)))
		(theorem F cgr_valuesOf1 ((P L T H class) (bound j v t set)) #"cgr_values P L T H -> pr j v e. H -> E. t pr j t e. T" (named `(Lsyl ,(inst '(j v)) (Lsyl anr (Lsyl anr anl)))))
		(theorem F cgr_valuesOf ((P L T H V class) (bound j v t set) (hV #"xSet V")) #"cgr_values P L T H -> pr j V e. H -> E. t pr j t e. T"
			(of-names '((v hV)) '(imp (cgr_values P L T H) (imp (wcel (pr j v) H) (ex t (wcel (pr j t) T)))) '(!! cgr_valuesOf1 j v t)))
		(define given #"(abp_ybMap G /\ cgr_values P L T H) /\ (cgr_seqFits Q T I /\ cgr_shifted G I H)")
		(define (g-map k) (pth (up k) 'anl 'anl))
		(define (g-values k) (pth (up k) 'anl 'anr))
		(define (g-fits k) (pth (up k) 'anr 'anl))
		(define (g-has k) (pth (up k) 'anr 'anr))
		(define str string-append)
		# the value at the position of a name
		(theorem F cgr_seqValue ((P L T H G Q I class) (bound i x t u w set)) (str given #" /\ pr i x e. Q -> E. u E. w (pr i (pr u w) e. H /\ pr x (pr u w) e. G)")
			`(Lmpd ,(mps '(!! cgr_fitsType i x t) (g-fits 1) 'anr) (!! opsElim t (exp
				(Lmpd (Lsyl (!! cgr_valueAt i t u w) (iand ,(g-values 2) anr)) (!! eximd u (!! eximd w (exp
					(iand anrl ,(mps `(!! cgr_shiftedAt i x v ,pair) (g-has 3) `(iand ,(mps '(!! cgr_fitsIs i x t) (g-fits 3) (at 3 1)) anrl)))))))))))
		(theorem F cgr_seqArgsOk ((P L T H G Q I class) (bound i x y v u w t j k n set)) (str given " -> yb_argsOk G Q")
			(let ((name-of (λ (y p) `(Lsyl anr (Lsyl anr ,(mps `(!! cgr_fitsName i ,y t) (g-fits 2) p))))))
				(named `(iand
					,(all '(i x) `(exp (Lmpd (!! cgr_seqValue i x t u w) ,(elim '(u w) `(!! xPut v ,pair (sylc xElL (sylc xPairEq ,same (opsSym anr)) (Lsyl anr anlr)))))))
					,(all '(i x y) `(exp (exp (mEqTrd ,(name-of 'x 'anlr) (opsSym ,(name-of 'y 'anr))))))))))
		(theorem F cgr_seqArgsSame ((P L T H G Q I class) (bound i v x t u w a j k set)) (str given " -> obl_same (yb_args G Q) H")
			(named (all '(i v) `(bitrd (La1i (!! obl_argsAt x ,V ,V)) (ibid
				(!! opsElim x (exp (Lmpd (Lsyl (!! cgr_seqValue i x t u w) (iand anl anrl)) ,(elim '(u w)
					`(sylc xElL (sylc xPairEq ,same ,(mps `(abpD_mapAt ,V ,pair ,V) (g-map 2) 'anrr '(Lsyl anr anlr))) anrl)))))
				(exp (Lmpd ,(mps `(!! cgr_valuesOf i a t ,V) (g-values 1) 'anr) (!! opsElim t (exp
					(Lmpd ,(mps '(!! cgr_fitsHas i x t) (g-fits 2) 'anr) (!! eximd x (exp (iand anr
						,(mps `(!! cgr_shiftedAt i x a ,V) (g-has 3) `(iand (Lsyl anr ,(mps '(!! cgr_fitsName i x t) (g-fits 3) 'anr)) ,(at 3 1))))))))))))))))
		(theorem F pub cgr_seqArgs ((P L T H G Q I class)) (str given #" -> yb_argsOk G Q /\ obl_same (yb_args G Q) H")
			(named '(iand (!! cgr_seqArgsOk i x y v u w t j k n) (!! cgr_seqArgsSame i v x t u w a j k))))

		# --The types
		(theorem F cgr_valuesFun ((P L T H class)) #"cgr_values P L T H -> abp_ybMap H" (named (pth 'anl 'anl)))
		(theorem F cgr_lowsTo ((T N class) (bound i t u set)) #"obl_lows T N -> pr i t e. T -> E. u (obl_low t u /\ pr i u e. N)" (named `(Lsyl ,(inst '(i t)) anl)))
		(theorem F cgr_lowsOf ((T N class) (bound i t u set)) #"obl_lows T N -> pr i u e. N -> E. t (obl_low t u /\ pr i t e. T)" (named `(Lsyl ,(inst '(i u)) anr)))
		(theorem F pub cgr_valuesTypes ((P L T H N class)) #"cgr_values P L T H /\ obl_lows T N -> obl_same (yb_types H) N"
			(let ((value (λ (k x p) `(Lsyl (!! cgr_valueAt i t u ,x) (iand ,(fst (up k)) ,p)))))
				(named (all '(i v) `(bitrd (La1i (!! cgr_typesAt x)) (ibid
					(!! opsElim x (exp (Lmpd ,(mps `(!! cgr_valuesOf i a t ,pair) 'anll 'anr) (!! opsElim t (exp (Lmpd ,(value 2 'w 'anr) ,(elim '(u w)
						`(Lmpd ,(mps '(!! cgr_lowsTo i t y) (snd (up 3)) (at 3 2)) (!! opsElim y (exp (sylc xElL (sylc xPairEq ,same
							(mEqTrd (Lsyl obl_lowFun (iand anrl (Lsyl anr anlr)))
								,(fst `(xInjD ,V ,V ,V ,V ,(mps `(abpD_mapAt ,V ,pair ,pair) `(Lsyl cgr_valuesFun ,(fst (up 4))) '(Lsyl anl anlr) (at 4 1)))))) anrr)))))))))))
					(exp (Lmpd ,(mps '(!! cgr_lowsOf i t v) '(Lsyl anr anl) 'anr) (!! opsElim t (exp (Lmpd ,(value 2 'x 'anrr) (!! opsElim u (!! eximd x (exp
						(sylc xElL (sylc xPairEq ,same (sylc xPairEq (Lsyl obl_lowFun (iand anrr (Lsyl anl anlr))) ,same)) anrl)))))))))))))))
		(theorem F cgr_consSub ((V M N class) (i w set) (bound j set)) #"obl_same M N -> pr i w e. sxd_cons V M -> pr i w e. sxd_cons V N"
			`(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) (eord
				(exp (mpbird (Lsyl obl_consZero anrl) anrr))
				(!! opsElim j (exp (mpbird (Lsyl obl_consUp anrl) (mpbid (Lsyl (obl_sameAt ,V ,V) ,(up 2)) anrr))))))))
		(theorem F pub cgr_consSame ((V M N class)) #"obl_same M N -> sxd_cons V M = sxd_cons V N"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i w) '(ibid (!! cgr_consSub j) (Lsyl (!! cgr_consSub j) obl_sameSym))))))
		))
