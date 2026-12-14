# Transpiled once from R3.1.3/stage/R3.1.2/fg/run2b.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg run2b)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg defs) F) R3.1.3/fg/defs:)
		(prefix (only (R3.1.3 fe valid) F) R3.1.3/fe/valid:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc)
		(only (R3.1.1 stage R2.2-zf.1b run step) ws-nat))
	(export F fgr-sOI fgr-sO fgr-sI fgr-sR fgr-sBr fgr-deq fgr-opc fgr-immc)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/run2b"))
		(import-unit F R3.1.3/fg/defs:F)
		(import-unit F R3.1.3/fe/valid:F)
		# Reachable code lists of `fe_prog M` and its blocks
		# Components of a set pair are sets: a component lies in the union of the union of the pair
		(theorem F fgr_inHull ((p U q set) (bound y z set))
			#"q es. p -> A. y (E. z (y es. z /\ z es. p) -> y es. U) -> incl q U"
			(fresh
				'(alimd @ Lsyl imim1 @ exp @ !! put z @ exp @ iand (sylc ax_9 (Lsyl eqcom anl) anrr)
					(sylc memberFlip anl anrl))))
		(theorem F fgr_inclAt ((C D a set)) #"incl C D -> a es. C -> a es. D"
			(fresh
				'(exp @ !! opsUse i (La1i (! ax_6 i a)) @ mpbid (Lsyl elemEq anr)
					(Lmpd (mpbird (Lsyl elemEq anr) (Lsyl anr anl)) (Lsyl eal anll)))))
		(theorem F fgr_compIn ((p U V q t a set) (bound y z set))
			#"A. y (E. z (y es. z /\ z es. p) -> y es. U) -> A. y (E. z (y es. z /\ z es. U) -> y es. V) -> zOp t a q -> q es. p -> a es. V"
			(fresh
				'(exp @ exp @ exp @ Lmpd anlr @ Lcom12 @ !! eex s @ !! eex u @ Lcom12 @ exp @ sylc fgr_inclAt
					(sylc fgr_inHull
						(sylc fgr_inclAt (sylc fgr_inHull (Lsyl anr anl) (Lsyl an3l anl))
							(Lsyl upRight (Lsyl anr anr))) (Lsyl anllr anl)) (Lsyl upRight (Lsyl anlr anr)))))
		(theorem F fgr_fstSet ((P class)) #"ws_isSet P -> ws_isSet (ws_fst P)"
			(fresh
				'(!! eex p @ !! opsUse U (La1i (! ax_un U y z p)) @ !! opsUse V (La1i (! ax_un V y z U)) @
					Lsyl bsSep @ !! iald a @ exp @ Lmpd (Lsyl (bi1i ws_fstAt) anr) @ Lcom12 @ !! eex t @ !!
					eex q @ Lcom12 @ exp @ Lmpd
					(Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (Lsyl anl an3l)) (Lsyl anr anr))) @ Lmpd
					(Lsyl anlr anr) @ Lmpd (Lsyl anr anll) (Lsyl fgr_compIn (Lsyl anr an3l)))))
		(theorem F fgr_sndSet ((P class)) #"ws_isSet P -> ws_isSet (ws_snd P)"
			(fresh
				'(!! eex p @ !! opsUse U (La1i (! ax_un U y z p)) @ !! opsUse V (La1i (! ax_un V y z U)) @
					Lsyl bsSep @ !! iald a @ exp @ Lmpd (Lsyl (bi1i ws_sndAt) anr) @ Lcom12 @ !! eex t @ !!
					eex q @ Lcom12 @ exp @ Lmpd
					(Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (Lsyl anl an3l)) (Lsyl anr anr))) @ Lmpd
					(Lsyl anlr anr) @ Lmpd (Lsyl anr anll) (Lsyl fgr_compIn (Lsyl anr an3l)))))
		(theorem F fgr_prSetL ((A B class)) #"ws_isSet (ws_pr A B) -> ws_isSet A"
			'(Lsyl (bi1i (ws_isSetCong ws_fstPr)) fgr_fstSet))
		(theorem F fgr_prSetR ((A B class)) #"ws_isSet (ws_pr A B) -> ws_isSet B"
			'(Lsyl (bi1i (ws_isSetCong ws_sndPr)) fgr_sndSet))
		(theorem F fgr_predSet ((I class)) #"ws_isSet I -> ws_isSet (ws_pred I)"
			(fresh
				'(!! eex i @ !! opsUse U (La1i (! ax_un U y z i)) @ Lsyl bsSep @ !! iald x @ exp @ !! opsUse d
					(Lsyl (bi1i ws_predAt) anr) @ sylc fgr_inclAt
					(sylc fgr_inHull
						(Lsyl (bi1i mMember)
							(mpbird (Lsyl bCEval (sylc Teqtr an3l (Lsyl anlr anr)))
								(La1i (bi2i mSuccBit (orr eqid))))) (Lsyl anlr anl)) (Lsyl anr anr))))
		# An empty class is `mz`
		(theorem F fgr_emptyI ((A class) (bound x set) (h #"~ x ec. A")) #"A = mz"
			'(mpbir df_cleq (ax_gen (ibii (ax_mp h absurd) (ax_mp mNoBits absurd)))))
		(theorem F fgr_fstMz () #"ws_fst mz = mz"
			(fresh
				'(!! fgr_emptyI x @ mtbir ws_fstAt @ mt
					(!! eex t @ !! eex p @ Lsyl (ax_mp mNoBits absurd) anr) mNoBits)))
		(theorem F fgr_sndMz () #"ws_snd mz = mz"
			(fresh
				'(!! fgr_emptyI x @ mtbir ws_sndAt @ mt
					(!! eex t @ !! eex p @ Lsyl (ax_mp mNoBits absurd) anr) mNoBits)))
		(theorem F fgr_atNs ((S I class)) #"~ ws_isSet I -> ws_at S I = mz"
			(fresh
				'(Lsyl (bi2i df_cleq) @ !! iald x @ ibid
					(exp @ sylc absurd anl @ Lsyl (!! eximi i @ !! eex b @ Lsyl anl anl) @ Lsyl (bi1i ws_atAt)
						anr) (La1i (ax_mp mNoBits absurd)))))
		# Membership of a class in a class
		(theorem F fgr_elSet ((A X class)) #"A e. X -> ws_isSet A"
			(fresh '(!! eximi x anl)))
		(theorem F fgr_elI
			((G wff) (A X class) (bound x set) (s #"G -> ws_isSet A") (h #"G -> x = A -> x ec. X"))
			#"G -> A e. X"
			'(Lmpd s @ eximd @ exp @ iand anr @ Lmpd anr @ Lsyl h anl))
		# Codes and their parts
		(theorem F fgr_opC ((O I R class)) #"fe_op (ws_cons (ws_inst O I) R) = O"
			'(mEqTr (ws_fstEq ws_fstPr) ws_fstPr))
		(theorem F fgr_immC ((O I R class)) #"fe_imm (ws_cons (ws_inst O I) R) = I"
			'(mEqTr (ws_sndEq ws_fstPr) ws_sndPr))
		(theorem F fgr_restC ((O I R class)) #"fe_rest (ws_cons (ws_inst O I) R) = R"
			'ws_sndPr)
		(theorem F fgr_setT ((A class)) #"ws_isSet A -> fe_set A = A"
			'ws_ifT)
		(theorem F fgr_setEq ((A B class)) #"A = B -> fe_set A = fe_set B"
			(mm1-proof (tac-bind (ws-cc '(fe_set A) 'A) (lambda (%v1) (fresh %v1)))))
		(theorem F fgr_opEq ((A B class)) #"A = B -> fe_op A = fe_op B"
			(mm1-proof (tac-bind (ws-cc '(fe_op A) 'A) (lambda (%v2) (fresh %v2)))))
		(theorem F fgr_immEq ((A B class)) #"A = B -> fe_imm A = fe_imm B"
			(mm1-proof (tac-bind (ws-cc '(fe_imm A) 'A) (lambda (%v3) (fresh %v3)))))
		(theorem F fgr_restEq ((A B class)) #"A = B -> fe_rest A = fe_rest B"
			(mm1-proof (tac-bind (ws-cc '(fe_rest A) 'A) (lambda (%v4) (fresh %v4)))))
		(theorem F fgr_brEq ((D R E S class)) #"D = E -> R = S -> fe_brCode D R = fe_brCode E S"
			'(exp @ sylc ws_prEq (Lsyl (ws_prEq mEqId) anl) anr))
		# A successor `D` of a reachable code `C` is reachable
		(theorem F fgr_subStep
			((G wff) (M C D class) (bound c d set) (e #"G -> C e. fe_sub M") (s #"G -> ws_isSet D")
				(h #"G -> c = C -> d = D -> fe_succ c d"))
			#"G -> D e. fe_sub M"
			'(!! opsUse c e @ !! fgr_elI d (anwl s) @ exp @ sylc fev_subSucc (Lsyl anrr anl) @ Lmpd anr @ Lmpd
				(Lsyl anrl anl) @ Lsyl h (Lsyl anl anl)))
		(theorem F fgr_subRoot ((M A class) (bound d set) (s #"ws_isSet A") (h #"d = A -> fe_root M d"))
			#"A e. fe_sub M"
			'(ax_mp tru @ !! fgr_elI d (La1i s) @ La1i @ Lsyl fev_subRoot h))
		(theorem F fg_subInvoke ((M class)) #"fe_cInvoke e. fe_sub M"
			(fresh '(!! fgr_subRoot d fev_cInvS (Lsyl orl (Lsyl orl orl)))))
		(theorem F fg_subEnd ((M class)) #"mz e. fe_sub M"
			(fresh '(!! fgr_subRoot d (ws_natSet pZeroNat) (Lsyl orl (Lsyl orl orr)))))
		(theorem F fg_subRet ((M class)) #"fe_cRet e. fe_sub M"
			(fresh '(!! fgr_subRoot d fev_cRetS (Lsyl orl orr))))
		(theorem F fgr_rootCall ((M I class) (bound d set))
			#"ws_isSet I -> d = fe_set (ws_body (fe_fn M I)) -> fe_root M d"
			(fresh
				'(exp @ Lsyl orr @ Lmpd anl @ !! eximd i @ exp @ sylc ir_eqtr (Lsyl anr anl)
					(Lsyl fev_bodyEq (Lsyl ir_eqcom anr)))))
		(theorem F fgr_bodyNs ((M I class)) #"~ ws_isSet I -> fe_set (ws_body (fe_fn M I)) = mz"
			'(mEqTrd
				(Lsyl fgr_setEq @ mEqTrd
					(Lsyl ws_fstEq @ mEqTrd
						(Lsyl ws_sndEq @ mEqTrd
							(Lsyl ws_sndEq @ mEqTrd (Lsyl ws_sndEq fgr_atNs) (La1i fgr_sndMz))
							(La1i fgr_sndMz)) (La1i fgr_sndMz)) (La1i fgr_fstMz))
				(La1i (fgr_setT (ws_natSet pZeroNat)))))
		(theorem F fg_subBody ((M I class)) #"fe_set (ws_body (fe_fn M I)) e. fe_sub M"
			(fresh
				'(cases (!! fgr_elI d (La1i fev_setS) @ exp @ Lsyl fev_subRoot @ sylc fgr_rootCall anl anr)
					(!! fgr_elI d (La1i fev_setS) @ exp @ Lsyl fev_subRoot @ Lsyl (Lsyl orl (Lsyl orl orr)) @
						mEqTrd anr (Lsyl fgr_bodyNs anl)))))
		# Setness of the parts of a reachable code `ws_cons (ws_inst O I) R` from its membership
		(define fgr-sOI '(Lsyl fgr_prSetL fgr_elSet))
		(define fgr-sO (list 'Lsyl 'fgr_prSetL fgr-sOI))
		(define fgr-sI (list 'Lsyl 'fgr_prSetR fgr-sOI))
		(define fgr-sR '(Lsyl fgr_prSetR fgr_elSet))
		(define fgr-sBr (list 'La1i (list 'ws_natSet (ws-nat 14))))
		# In the context `((G /\ c = C) /\ d = D)` of `fgr_subStep`: `d = X` from `X(c) = X(C)`, `X(C) = D` and `ws_isSet D`
		(define (fgr-deq cc lit s)
			(list 'mEqTrd 'anr
				(list 'opsSym
					(list 'mEqTrd cc
						(list 'mEqTrd (list 'La1i lit) (list 'Lsyl 'fgr_setT (list 'Lsyl s 'anll)))))))
		(define fgr-opc '(mEqTrd (Lsyl fgr_opEq anlr) (La1i fgr_opC)))
		(define fgr-immc '(mEqTrd (Lsyl fgr_immEq anlr) (La1i fgr_immC)))
		(theorem F fg_subRest ((M O I R class))
			#"ws_cons (ws_inst O I) R e. fe_sub M -> ws_isSet O /\ ws_isSet I /\ ws_isSet R /\ R e. fe_sub M"
			(fresh
				(list 'iand (list 'iand (list 'iand fgr-sO fgr-sI) fgr-sR)
					(list '!! 'fgr_subStep 'c 'd 'Lid fgr-sR
						(list 'exp
							(list 'exp
								(list 'Lsyl '(Lsyl orl (Lsyl orl orl)) (fgr-deq '(Lsyl fgr_setEq (Lsyl fgr_restEq anlr)) '(fgr_setEq fgr_restC) fgr-sR))))))))
		(theorem F fg_subInner ((M O I R class))
			#"ws_cons (ws_inst O I) R e. fe_sub M -> O = ws_tBlock \/ O = ws_tLoop -> ws_snd I e. fe_sub M"
			(mm1-proof
				(let ((s (list 'Lsyl 'fgr_sndSet (list 'Lsyl fgr-sI 'anl))))
					(fresh
						(list 'exp
							(list '!! 'fgr_subStep 'c 'd 'anl s
								(list 'exp (list 'exp (list 'Lsyl '(Lsyl orl (Lsyl orl orr)) (list 'iand (list 'mpbird (list 'oreqd (list 'Lsyl 'Teqeq1 fgr-opc) (list 'Lsyl 'Teqeq1 fgr-opc)) '(Lsyl anr anll)) (fgr-deq '(Lsyl fgr_setEq (Lsyl ws_sndEq (Lsyl fgr_immEq anlr))) '(fgr_setEq (ws_sndEq fgr_immC)) s)))))))))))
		(theorem F fg_subBrIf ((M I R class))
			#"ws_cons (ws_inst ws_tBrIf I) R e. fe_sub M -> fe_brCode I R e. fe_sub M"
			(mm1-proof
				(let ((s (list 'sylc 'ws_prSet (list 'sylc 'ws_prSet fgr-sBr fgr-sI) fgr-sR)))
					(fresh
						(list '!! 'fgr_subStep 'c 'd 'Lid s
							(list 'exp
								(list 'exp (list 'Lsyl '(Lsyl orl orr) (list 'iand fgr-opc (fgr-deq '(Lsyl fgr_setEq (sylc fgr_brEq (Lsyl fgr_immEq anlr) (Lsyl fgr_restEq anlr))) '(fgr_setEq (fgr_brEq fgr_immC fgr_restC)) s))))))))))
		(theorem F fg_subBrUp ((M I R class))
			#"ws_cons (ws_inst ws_tBr I) R e. fe_sub M -> ~ I = mz -> fe_brCode (ws_pred I) mz e. fe_sub M"
			(mm1-proof
				(let
					((s
							(list 'sylc 'ws_prSet
								(list 'sylc 'ws_prSet fgr-sBr (list 'Lsyl 'fgr_predSet (list 'Lsyl fgr-sI 'anl)))
								'(La1i (ws_natSet pZeroNat)))))
					(fresh
						(list 'exp
							(list '!! 'fgr_subStep 'c 'd 'anl s
								(list 'exp (list 'exp (list 'Lsyl 'orr (list 'iand (list 'iand fgr-opc (list 'mtbird (list 'Lsyl 'Teqeq1 fgr-immc) '(Lsyl anr anll))) (fgr-deq (list 'Lsyl 'fgr_setEq (list 'sylc 'fgr_brEq (list 'Lsyl 'ws_predEq fgr-immc) '(La1i mEqId))) 'mEqId s)))))))))))))
