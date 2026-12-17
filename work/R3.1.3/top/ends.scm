(define-library (R3.1.3 top ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top kinds) F) R3.1.3/top/kinds:)
		(only (R3.1.3 stage R2.3.2b yair irData) ir_numSet)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/ends"))
		(import-unit F R3.1.3/top/kinds:F)
		# What `p4c_endOk` asks of an exit and of a jump
		(def F local tm_x0 ((L J M T X class)) wff #"p4c_arg L J M T X (ir_tWord ir_w1) /\ ~ paLT bk_fs (bk_en L J M T)")
		(def F local tm_j1 ((L J M T A S class) (dummy i t u y set)) wff
			#"(bk_list A (bk_len S) /\ ~ paLT bk_fs (pAdd (bk_en L J M T) (bk_len S))) /\ A. t A. i (word_below (bk_len S) t -> pAdd (pAdd i t) u1 = bk_len S -> E. y E. u ((bk_nth A t y /\ bk_nth S i u) /\ p4c_arg L J M T y u))")
		(def F local tm_j0 ((L J M T X A class) (dummy s set)) wff #"E. s (p4c_arg L J M T X (ir_tCode s) /\ tm_j1 L J M T A s)")
		(theorem F tm_xOk ((L J M T class) (bound x set)) #"E. x (bk_node L J M T = ir_exit x /\ tm_x0 L J M T x) -> p4c_endOk L J M T" (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) 'orl))
		(theorem F tm_jOk ((L J M T class) (bound x a set)) #"E. x E. a (bk_node L J M T = ir_jmp x a /\ tm_j0 L J M T x a) -> p4c_endOk L J M T" (with-dummies () 'orr))
		(theorem F tm_x0Cong ((L J M T X X2 class)) #"X = X2 -> (tm_x0 L J M T X <-> tm_x0 L J M T X2)" (proof (by cong)))
		(theorem F tm_j0Cong ((G wff) (L J M T X A X2 A2 class) (hX #"G -> X = X2") (hA #"G -> A = A2")) #"G -> (tm_j0 L J M T X A <-> tm_j0 L J M T X2 A2)" (proof (by cong)))
		(theorem F tm_j1Cong ((L J M T A S S2 class)) #"S = S2 -> (tm_j1 L J M T A S <-> tm_j1 L J M T A S2)" (proof (by cong)))
		(define nt (bkA 6 3))
		(theorem F tm_exit ((P wff) (L D J N G X class) (hX #"tm_at G X (ir_tWord ir_w1)") (lN #"~ paLT bk_fs N")) #"P -> tm_end L D J N G (ir_exit X)"
			(with-dummies () `(iand (La1i (ir_pairIsSet ,(ir_numSet 4) (tm_atX hX))) (!! iald m @ !! iald t @ exp @ exp @ exp @ exp @ exp @ Lsyl (!! tm_xOk x) @ !! tm_exI x (La1i (tm_atX hX)) @
				iand (mEqTrd (Lsyl anllr anl) (Lsyl (ir_pairEq mEqId) (Lsyl Teqcom anr)))
					(mpbird (Lsyl tm_x0Cong anr) (iand (sylc tm_atArg (Lsyl anr anl) (La1i hX)) (mpbird (noteqd (Lsyl ordLtCongR (Lsyl anlr anl))) (La1i lN))))))))
		# The arguments `A`, as many as `I`, have the first `I` types of `S`, the last argument the first
		(def F local tm_argAt ((G S A T I class) (dummy u y set)) wff #"E. y E. u ((bk_nth A T y /\ bk_nth S I u) /\ tm_at G y u)")
		(def F local tm_args ((G S A I class) (dummy i t set)) wff
			#"(pNat I /\ (ir_isSet A /\ bk_list A I)) /\ A. t A. i (word_below I t -> pAdd (pAdd i t) u1 = I -> tm_argAt G S A t i)")
		(theorem F tm_argAtCong ((W wff) (G S A T I T2 I2 class) (hT #"W -> T = T2") (hI #"W -> I = I2")) #"W -> (tm_argAt G S A T I <-> tm_argAt G S A T2 I2)" (proof (by cong)))
		(theorem F tm_argsZ ((G S class)) #"tm_args G S cz mz"
			(with-dummies () '(iani (iani pZeroNat (iani ir_czIsSet r34t_listCz)) (ax_mp (! mEqId mz) @ !! iald t @ !! iald i @ exp @ sylc absurd (Lsyl ordZeroLeast (word_belowNat anr)) (Lsyl anr anr)))))
		(theorem F tm_atCong ((W wff) (G X Y X2 Y2 class) (hX #"W -> X = X2") (hY #"W -> Y = Y2")) #"W -> (tm_at G X Y <-> tm_at G X2 Y2)" (proof (by cong)))
		(theorem F tm_argHead ((G S A X I U class) (hX #"tm_at G X U") (hA #"ir_isSet A") (hU #"ir_isSet U")) #"bk_nth S I U -> tm_argAt G S (ir_pair X A) mz I"
			(with-dummies () '(!! tm_exI y (La1i (tm_atX hX)) @ !! tm_exI u (La1i hU) @
				iand (iand (mpbird (Lsyl bkS_LnthCongX anlr) (La1i (r34t_nthHead (tm_atX hX) hA))) (mpbird (Lsyl bkS_LnthCongX anr) anll))
					(mpbird (tm_atCong anlr anr) (La1i hX)))))
		(theorem F tm_argTail ((G S A X T I class) (hX #"ir_isSet X") (hA #"ir_isSet A")) #"tm_argAt G S A T I -> tm_argAt G S (ir_pair X A) (ms T) I"
			(with-dummies () '(!! eximi y @ !! eximi u @ anim1 @ anim1 (r34t_nthCons hX hA))))
		# `i + t + 1 = I` for the positions `t` from the end
		(theorem F tm_sucEq ((A B C class)) #"pNat A -> pNat B -> C = ms B -> pAdd A u1 = C -> A = B"
			'(exp @ exp @ exp @ mpbid (sylc pPeano2 an3l anllr) (mEqTrd (opsSym (bkS_nadd1 an3l)) (mEqTrd anr anlr))))
		(theorem F tm_posZ ((i set) (I class)) #"pNat I -> pAdd (pAdd i mz) u1 = ms I -> i = I"
			(let* ((s0 '(bkS_Tsyl3 xs_finTop (La1i pZeroNat) (Lsyl pSuccNat anl) anr)) (n `(Lsyl indNatCv (Lsyl xs_finZ ,s0))))
				`(exp @ mEqTrd (opsSym (Dadd02 ,n)) (Lmpd anr (Lmpd (La1i mEqId) (sylc tm_sucEq ,s0 anl))))))
		(theorem F tm_posS ((i set) (T I class)) #"pNat T -> pNat I -> pAdd (pAdd i (ms T)) u1 = ms I -> pAdd (pAdd i T) u1 = I"
			(let*
				((q '(bkS_Tsyl3 xs_finTop (Lsyl pSuccNat anll) (Lsyl pSuccNat anlr) anr)) (e '(sylc xs_addS (La1i ir_setIsSet) anll))
					(r `(sylc xs_sucNat (sylc xs_addSet (La1i ir_setIsSet) anll) (mpbid (Lsyl bNatCong ,e) ,q))))
				`(exp @ exp @ mEqTrd (bkS_nadd1 ,r) (mEqTrd (opsSym ,e) (Lmpd anr (Lmpd (La1i mEqId) (sylc tm_sucEq ,q anlr)))))))
		(theorem F tm_argsIs ((G S A I class)) #"tm_args G S A I -> pNat I /\ (ir_isSet A /\ bk_list A I)" (with-dummies (aux1 aux2) 'anl))
		(theorem F tm_argsAt ((G S A I class) (bound i t set)) #"tm_args G S A I -> word_below I t -> pAdd (pAdd i t) u1 = I -> tm_argAt G S A t i"
			(with-dummies () '(Lsyl (!! eal i) (Lsyl (!! eal t) anr))))
		(theorem F tm_argsS ((G S A X U I I2 class) (hX #"tm_at G X U") (hU #"ir_isSet U") (hS #"bk_nth S I U") (h #"tm_args G S A I") (eI #"ms I = I2")) #"tm_args G S (ir_pair X A) I2"
			(let* ((is '(tm_argsIs h)) (nI `(La1i (anl ,is))) (sA `(anl (anr ,is))) (sum '(mEqTrd (Lsyl anr anl) (La1i (Teqcom eI)))))
				(with-dummies () `(iani (iani (ax_mp (pSuccNat (anl ,is)) (bi1i (bNatCong eI))) (iani (ir_pairIsSet (tm_atX hX) ,sA)
						(ax_mp (r34t_listCons (tm_atX hX) ,sA (anr (anr ,is))) (bi1i (r34t_listCongN eI)))))
					(ax_mp (! mEqId mz) @ !! iald t @ !! iald i @ exp @ exp @ Lmpd (Lsyl word_splitNat (word_belowNat anlr)) @ eord
						(exp @ mpbird (tm_argAtCong anr (sylc tm_posZ ,nI (mEqTrd (Lsyl Taddeq1 (Lsyl Taddeq2 (Lsyl Teqcom anr))) ,sum)))
							(La1i (tm_argHead hX ,sA hU hS)))
						(!! sem_eexd k @ exp @ mpbird (tm_argAtCong (Lsyl anr anr) (La1i mEqId)) @ Lsyl (tm_argTail (tm_atX hX) ,sA) @
							Lmpd (bkS_Tsyl3 tm_posS (Lsyl indNatCv (Lsyl anl anr)) ,nI (mEqTrd (Lsyl Taddeq1 (Lsyl Taddeq2 (Lsyl Teqcom (Lsyl anr anr)))) ,sum)) @
							Lmpd (iand (Lsyl anl anr) (mpbid (sylc ordSucc (Lsyl indNatCv (Lsyl anl anr)) ,nI)
								(mpbid (bitrd (Lsyl word_ltCongL (Lsyl anr anr)) (La1i (ordLtCongR (Teqcom eI)))) (Lsyl (Lsyl anr anlr) anl)))) @
							La1i (ax_mp h (!! tm_argsAt i k))))))))
		(theorem F tm_j1Of ((L D J G M T A S K N class) (bound i t y u set) (hk #"bk_len S = K") (ha #"tm_args G S A K") (hf #"~ paLT bk_fs (pAdd N K)"))
			#"tm_env L D J M T G -> bk_en L J M T = N -> tm_j1 L J M T A S"
			(with-dummies () '(exp @ iand
				(iand (La1i (ax_mp (anr (anr (tm_argsIs ha))) (bi1i (r34t_listCongN (Teqcom hk)))))
					(mpbird (noteqd (Lsyl ordLtCongR (mEqTrd (Lsyl Taddeq1 anr) (La1i (Taddeq2 hk))))) (La1i hf)))
				(!! iald t @ !! iald i @ exp @ exp @ Lmpd
					(Lmpd (mEqTrd anr (La1i hk)) (Lmpd (mpbid (La1i (xBelowBound hk)) anlr) (La1i (ax_mp ha (!! tm_argsAt i t)))))
					(!! eximd y @ !! eximd u @ anim2d @ exp @ sylc tm_atArg (Lsyl an3l anl) anr)))))
		# A jump through a typed code value with arguments of its signature
		(theorem F tm_jump
			((P wff) (L D J N G X A S K class) (hX #"tm_at G X (ir_tCode S)") (hS #"ir_isSet S") (hk #"bk_len S = K") (ha #"tm_args G S A K") (hf #"~ paLT bk_fs (pAdd N K)"))
			#"P -> tm_end L D J N G (ir_jmp X A)"
			(let ((sA '(anl (anr (tm_argsIs ha)))))
				(with-dummies () `(iand (La1i (ir_pairIsSet ,(ir_numSet 3) (ir_pairIsSet (tm_atX hX) ,sA)))
					(!! iald m @ !! iald t @ exp @ exp @ exp @ exp @ exp @ Lsyl (!! tm_jOk x a) @ !! tm_exI x (La1i (tm_atX hX)) @ !! tm_exI a (La1i ,sA) @
						iand (mEqTrd (Lsyl anllr anll) (Lsyl (ir_pairEq mEqId) (sylc ir_pairEq (Lsyl Teqcom anlr) (Lsyl Teqcom anr)))) @
						mpbird (tm_j0Cong anlr anr) @ !! tm_exI s (La1i hS) @
						iand (mpbird (Lsyl tm_argY (Lsyl (ir_pairEq mEqId) anr)) (sylc tm_atArg (Lsyl anr an3l) (La1i hX)))
							(mpbird (Lsyl tm_j1Cong anr) (Lsyl (imp (!! tm_j1Of i q y u hk ha hf)) (iand (Lsyl anr an3l) (Lsyl anlr an3l)))))))))))
