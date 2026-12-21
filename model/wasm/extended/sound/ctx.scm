# Transpiled once from R2.2-zf.3/sound/ctx.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended sound ctx)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended sound code) F) model/wasm/extended/sound/code:)
		(only (model wasm core cong) ws-cong ws-cong-add)
		(prefix (only (model wasm extended sound code) ws-cong-table ws-cw) code:)
		(only (model wasm extended validation validation) ws-ccw ws-cw-of ws-mcw))
	(export F ws-cong-table ws-cc ws-cw)
	(begin
		(define F (unit "model/wasm/extended/sound/ctx"))
		(import-unit F model/wasm/extended/sound/code:F)
		(theorem F ws_cxEx1
			((G wff) (A class) (bound x set) (P (wff x)) (hA #"G -> ws_isSet A") (h #"G /\ x = A -> P"))
			#"G -> E. x P"
			'(Lmpd hA @ eximd @ exp h))
		(theorem F ws_cxEx2
			((G wff) (A B class) (bound x y set) (P (wff x y)) (hA #"G -> ws_isSet A") (hB #"G -> ws_isSet B")
				(h #"G /\ x = A /\ y = B -> P"))
			#"G -> E. x E. y P"
			'(ws_cxEx1 hA @ ws_cxEx1 (Lsyl hB anl) h))
		(theorem F ws_cxSeqI ((S N V class)) #"seq_of S N V -> ws_isSeq S"
			'(!! ws_cxEx1 aux1 (Lsyl ws_natSet seq_nat) @ mpbid (Lsyl seq_lenCong @ Lsyl Teqcom anr)
				(Lsyl ws_univSeq anl)))
		(theorem F ws_cxSeqNil () #"ws_isSeq bytes_empty"
			'(ax_mp (! seq_emptySeq (seq_univ)) ws_cxSeqI))
		(theorem F ws_cxSeqSet ((S class)) #"ws_isSeq S -> ws_isSet S"
			'(!! eex aux1 ws_seqSet))
		(theorem F ws_cxSeqCons ((X S class)) #"ws_isSet X -> ws_isSeq S -> ws_isSeq (seq_cons X S)"
			'(Lcom12 @ !! eex aux1 @ Lcom12 @ exp @ Lsyl ws_cxSeqI @ sylc ws_consSeq (Lsyl ws_univ anl) anr))
		(theorem F ws_cxSeqEq ((S T class)) #"S = T -> (ws_isSeq S <-> ws_isSeq T)"
			(mm1-proof (mm1-with-dummies (aux1) (code:ws-cw '(ws_isSeq S) 'S))))
		(theorem F ws_cxSurj ((X A B C class))
			#"X = ws_lc A B C -> X = ws_lc (ws_fst X) (ws_fst (ws_snd X)) (ws_snd (ws_snd X))"
			'(mEqTrd Lid @ Lsyl Teqcom @ sylc ws_prEq (mEqTrd (Lsyl ws_fstEq Lid) (La1i ws_fstPr)) @ sylc
				ws_prEq (mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq Lid) (La1i ws_fst1))
				(mEqTrd (Lsyl ws_sndEq @ Lsyl ws_sndEq Lid) (La1i ws_snd2))))
		(theorem F ws_cxSurjF ((X A B class)) #"X = ws_fc A B -> X = ws_fc (ws_fst X) (ws_snd X)"
			'(mEqTrd Lid @ Lsyl Teqcom @ sylc ws_prEq (mEqTrd (Lsyl ws_fstEq Lid) (La1i ws_fstPr))
				(mEqTrd (Lsyl ws_sndEq Lid) (La1i ws_sndPr))))
		# Fields of a label context record
		(theorem F ws_cxLfields ((V Ls G Z class))
			#"V = ws_lc Ls G Z -> ws_fst V = Ls /\ ws_fst (ws_snd V) = G /\ ws_snd (ws_snd V) = Z"
			'(iand
				(iand (mEqTrd (Lsyl ws_fstEq Lid) (La1i ws_fstPr))
					(mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq Lid) (La1i ws_fst1)))
				(mEqTrd (Lsyl ws_sndEq @ Lsyl ws_sndEq Lid) (La1i ws_snd2))))
		(theorem F ws_cxBase ((S Rl class) (bound s t k set))
			#"ws_isSet S -> E. s E. t E. k (s = S /\ t = S /\ foldVal s Rl k t)"
			'(ws_cxEx2 Lid Lid @ Lmpd (La1i emptySet) @ eximd @ exp @ iand
				(iand (Lsyl anlr anl) (Lsyl anr anl)) @ mpbid
				(Lsyl foldR @ Lsyl (bi1i mSetEq) @ sylc Teqtr4 (Lsyl anlr anl) (Lsyl anr anl))
				(Lsyl foldZero anr)))
		(theorem F ws_cxInvAt ((z set) (R class) (n v set) (bound a b m u set))
			#"iterEdge n v (relationClass a b (foldVal z R a b /\ (b = z \/ E. m E. u (foldVal z R m u /\ iterEdge u b R)))) <-> foldVal z R n v /\ (v = z \/ E. m E. u (foldVal z R m u /\ iterEdge u v R))"
			'(relationAt @ exp @ aneqd (bitrd (Lsyl foldL anl) (Lsyl foldR anr)) @ oreqd
				(Teqeq1d @ Lsyl (bi2i mSetEq) anr) @ exeqd @ exeqd @ aneq2d @ Lsyl edgeR anr))
		(theorem F ws_cxWit ((z set) (R class) (n v w set) (bound m u set))
			#"foldVal z R n v /\ iterEdge v w R -> E. m E. u (foldVal z R m u /\ iterEdge u w R)"
			'(ws_cxEx2 (La1i ws_setSet) (La1i ws_setSet) @ iand
				(mpbird
					(bitrd (Lsyl foldL @ Lsyl (bi1i mSetEq) @ Lsyl anr anl)
						(Lsyl foldR @ Lsyl (bi1i mSetEq) anr)) (Lsyl anl anll))
				(mpbird (Lsyl edgeL @ Lsyl (bi1i mSetEq) anr) (Lsyl anr anll))))
		(theorem F ws_cxInvStable ((z set) (R class) (bound a b m u set))
			#"foldStable z R (relationClass a b (foldVal z R a b /\ (b = z \/ E. m E. u (foldVal z R m u /\ iterEdge u b R))))"
			'(iani (!! ax_gen aux1 @ Lsyl (bi2i ws_cxInvAt) @ iand foldZero @ Lsyl orl @ La1i mEqId)
				(!! ax_gen aux3 @ !! ax_gen aux2 @ !! ax_gen aux4 @ !! ax_gen aux5 @ exp @ exp @ Lsyl (bi2i ws_cxInvAt) @ iand
					(Lmpd anr @ Lmpd anlr @ Lsyl foldSucc @ Lsyl anl @ Lsyl (bi1i ws_cxInvAt) anll) @ Lsyl
					orr @ Lsyl ws_cxWit @ iand (Lsyl anl @ Lsyl (bi1i ws_cxInvAt) anll) anr)))
		# A fold value is the start or one edge after an earlier fold value
		(theorem F pub ws_foldInv ((z set) (R class) (n v set) (bound m u set))
			#"foldVal z R n v -> v = z \/ E. m E. u (foldVal z R m u /\ iterEdge u v R)"
			'(Lsyl anr @ Lsyl (bi1i (!! ws_cxInvAt aux1 aux2)) @ ax_mp ws_cxInvStable foldInduction))
		(theorem F ws_cxLokEq ((F L R G Z X T Zi O G2 Z2 X2 Zi2 class))
			#"G = G2 /\ Z = Z2 /\ X = X2 /\ Zi = Zi2 -> (ws_lok F L R G Z X T Zi O <-> ws_lok F L R G2 Z2 X2 T Zi2 O)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-mcw code:ws-cw '(ws_lok F L R G Z X T Zi O) '(G Z X Zi) '(G2 Z2 X2 Zi2) 4))))
		(theorem F ws_cxLbodyEq ((F L R A B X1 T1 Z1 O1 X T Zi O class))
			#"X1 = X /\ T1 = T /\ Z1 = Zi /\ O1 = O -> ((B = ws_lc (ws_cons X1 (ws_fst A)) (seq_cons T1 (ws_fst (ws_snd A))) Z1 /\ ws_isSeq (ws_fst (ws_snd A)) /\ ws_lok F L R (ws_fst (ws_snd A)) (ws_snd (ws_snd A)) X1 T1 Z1 O1) <-> (B = ws_lc (ws_cons X (ws_fst A)) (seq_cons T (ws_fst (ws_snd A))) Zi /\ ws_isSeq (ws_fst (ws_snd A)) /\ ws_lok F L R (ws_fst (ws_snd A)) (ws_snd (ws_snd A)) X T Zi O))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(ws-mcw code:ws-cw
						'(wa
							(wa (wceq B (ws_lc (ws_cons X1 (ws_fst A)) (seq_cons T1 (ws_fst (ws_snd A))) Z1))
								(ws_isSeq (ws_fst (ws_snd A))))
							(ws_lok F L R (ws_fst (ws_snd A)) (ws_snd (ws_snd A)) X1 T1 Z1 O1)) '(X1 T1 Z1 O1)
						'(X T Zi O) 4))))
		(theorem F ws_cxLstepCong ((F L R A B A2 B2 class))
			#"A = A2 /\ B = B2 -> (ws_lstep F L R A B <-> ws_lstep F L R A2 B2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-mcw code:ws-cw '(ws_lstep F L R A B) '(A B) '(A2 B2) 2))))
		(theorem F ws_cxLrelAt ((F L R class) (a b set))
			#"iterEdge a b (ws_lrel F L R) <-> ws_lstep F L R a b"
			'(!! relationAt aux1 aux2 @ exp @ Lsyl ws_cxLstepCong @ iand (Lsyl (bi2i mSetEq) anl)
				(Lsyl (bi2i mSetEq) anr)))
		(theorem F ws_cxLstepI
			((G wff) (F L R A B X T Zi O class)
				(h1 #"G -> B = ws_lc (ws_cons X (ws_fst A)) (seq_cons T (ws_fst (ws_snd A))) Zi")
				(h2 #"G -> ws_isSeq (ws_fst (ws_snd A))")
				(h3 #"G -> ws_lok F L R (ws_fst (ws_snd A)) (ws_snd (ws_snd A)) X T Zi O")
				(hX #"G -> ws_isSet X") (hT #"G -> ws_isSet T") (hZ #"G -> ws_isSet Zi")
				(hO #"G -> ws_isSet O"))
			#"G -> ws_lstep F L R A B"
			'(!! ws_cxEx2 aux1 aux2 hX hT @ !! ws_cxEx2 aux3 aux4 (Lsyl hZ anll) (Lsyl hO anll) @ mpbird
				(Lsyl ws_cxLbodyEq @ iand (iand (iand (Lsyl anllr anl) (Lsyl anlr anl)) (Lsyl anr anl))
					anr) @ iand (iand (Lsyl h1 an4l) (Lsyl h2 an4l)) (Lsyl h3 an4l)))
		(theorem F ws_cxLstepE
			((G Q wff) (F L R A B class) (bound x t z o set)
				(h
					#"G /\ (B = ws_lc (ws_cons x (ws_fst A)) (seq_cons t (ws_fst (ws_snd A))) z /\ ws_isSeq (ws_fst (ws_snd A)) /\ ws_lok F L R (ws_fst (ws_snd A)) (ws_snd (ws_snd A)) x t z o) -> Q"))
			#"G -> ws_lstep F L R A B -> Q"
			'(Lcom12 @ eex @ eex @ eex @ eex @ Lcom12 @ exp h))
		(theorem F ws_cxLstepE2
			((G wff) (F L R A B class) (bound x t z o set) (P (wff t o))
				(h
					#"G /\ (B = ws_lc (ws_cons x (ws_fst A)) (seq_cons t (ws_fst (ws_snd A))) z /\ ws_isSeq (ws_fst (ws_snd A)) /\ ws_lok F L R (ws_fst (ws_snd A)) (ws_snd (ws_snd A)) x t z o) -> P"))
			#"G -> ws_lstep F L R A B -> E. t E. o P"
			'(Lcom12 @ eex @ Lcom12 @ eximd @ Lcom12 @ eex @ Lcom12 @ eximd @ exp h))
		# Every label fold value is a record
		(theorem F ws_cxLrec ((F L R class) (s m u set))
			#"s = ws_lc mz (seq_cons R bytes_empty) R -> foldVal s (ws_lrel F L R) m u -> u = ws_lc (ws_fst u) (ws_fst (ws_snd u)) (ws_snd (ws_snd u))"
			'(exp @ Lmpd (Lsyl ws_foldInv anr) @ eord
				(exp @ Lsyl ws_cxSurj @ sylc Teqtr anr (Lsyl anl anl)) @ La1i @ !! eex aux1 @ !! eex aux2 @ Lsyl
				(Lsyl (!! eex aux3 @ !! eex aux4 @ !! eex aux5 @ !! eex aux6 @ Lsyl ws_cxSurj anll) (bi1i ws_cxLrelAt)) anr))
		# Label contexts
		(theorem F pub ws_lctxBase ((F L R class)) #"ws_tys R -> ws_lctx F L R mz (seq_cons R bytes_empty) R"
			'(Lsyl (!! ws_cxBase aux1 aux2 aux3) @ sylc ws_prSet (La1i @ ax_mp pZeroNat ws_natSet) @ sylc ws_prSet
				(Lsyl ws_cxSeqSet @ sylc ws_cxSeqCons ws_tysSet (La1i ws_cxSeqNil)) ws_tysSet))
		(theorem F pub ws_lctxNil ((F L R G Z class))
			#"ws_lctx F L R mz G Z -> G = seq_cons R bytes_empty /\ Z = R"
			'(!! eex aux1 @ !! eex aux2 @ !! eex aux3 @ Lmpd (Lsyl ws_foldInv anr) @ eord
				(exp @ Lsyl ws_prInj @ Lsyl anr @ Lsyl ws_prInj @ sylc Teqtr3 (Lsyl anlr anl)
					(sylc Teqtr anr (Lsyl anll anl)))
				(Lcom12 @ !! eex aux4 @ !! eex aux5 @ Lcom12 @ exp @ Lmpd (Lsyl (bi1i ws_cxLrelAt) @ Lsyl anr anr) @
					!! ws_cxLstepE aux6 aux7 aux8 aux9 @ sylc absurd (La1i ws_prNe) @ Lsyl Teqcom @ Lsyl anl @ Lsyl ws_prInj @
					sylc Teqtr3 (Lsyl anlr @ Lsyl anl anl) (Lsyl anll anr))))
		(theorem F pub ws_lctxSeq ((F L R Ls G Z class))
			#"ws_lctx F L R Ls G Z -> ws_isSeq G /\ ws_isSet Ls /\ ws_isSet R"
			'(!! eex aux9 @ !! eex aux8 @ !! eex aux1 @ iand
				(iand
					(Lmpd (Lsyl ws_foldInv anr) @ eord
						(exp @ mpbird
							(Lsyl ws_cxSeqEq @ Lsyl anl @ Lsyl ws_prInj @ Lsyl anr @ Lsyl ws_prInj @ sylc Teqtr3 (Lsyl anlr anl) (sylc Teqtr anr (Lsyl anll anl)))
							(sylc ws_cxSeqCons (Lsyl ws_prSetR @ Lsyl ws_prSetR @ mpbid (Lsyl ws_isSetCong @ Lsyl anll anl) (La1i ws_setSet)) (La1i ws_cxSeqNil)))
						(Lcom12 @ !! eex aux2 @ !! eex aux3 @ Lcom12 @ exp @ Lmpd (Lsyl (bi1i ws_cxLrelAt) @ Lsyl anr anr)
							@ !! ws_cxLstepE aux4 aux7 aux5 aux6 @ mpbird
							(Lsyl ws_cxSeqEq @ Lsyl anl @ Lsyl ws_prInj @ Lsyl anr @ Lsyl ws_prInj @ sylc Teqtr3 (Lsyl anlr @ Lsyl anl anl) (Lsyl anll anr))
							(sylc ws_cxSeqCons (La1i ws_setSet) (Lsyl anlr anr))))
					(Lsyl ws_prSetL @ mpbid (Lsyl ws_isSetCong anlr) (La1i ws_setSet)))
				(Lsyl ws_prSetR @ Lsyl ws_prSetR @ mpbid (Lsyl ws_isSetCong anll) (La1i ws_setSet))))
		(theorem F pub ws_lctxPush ((F L R Ls G Z X T Zi O class))
			#"ws_lctx F L R Ls G Z -> ws_isSet X -> ws_lok F L R G Z X T Zi O -> ws_lctx F L R (ws_cons X Ls) (seq_cons T G) Zi"
			(mm1-proof
				(let*
					((bd '(Lsyl anll anll)) (fs '(Lsyl ws_cxLfields (Lsyl anlr (Lsyl anll anll))))
						(lok '(Lsyl anr anll)) (sq '(Lsyl ws_lctxSeq (Lsyl iex (Lsyl iex (Lsyl iex anll))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						`(eex
							(eex
								(eex (exp (exp (Lsyl iex (ws_cxEx1 (sylc ws_prSet (sylc ws_prSet anlr (Lsyl anlr ,sq)) (sylc ws_prSet (Lsyl ws_cxSeqSet (sylc ws_cxSeqCons (Lsyl ws_tysSet (Lsyl an5l anr)) (Lsyl anll ,sq))) (Lsyl ws_tysSet (Lsyl an4lr anr)))) (Lmpd (La1i successorExists) (eximd (exp (iand (iand (Lsyl anll ,bd) anlr) (Lmpd (Lsyl (bi2i ws_cxLrelAt) (ws_cxLstepI (mEqTrd anlr (Lsyl Teqcom (sylc ws_prEq (sylc ws_prEq (La1i mEqId) (Lsyl anll ,fs)) (sylc ws_prEq (Lsyl seq_consCong (Lsyl anlr ,fs)) (La1i mEqId))))) (mpbird (Lsyl ws_cxSeqEq (Lsyl anlr ,fs)) (Lsyl anll (Lsyl ws_lctxSeq (Lsyl iex (Lsyl iex (Lsyl iex ,bd)))))) (mpbird (Lsyl ws_cxLokEq (iand (iand (iand (Lsyl anlr ,fs) (Lsyl anr ,fs)) (La1i mEqId)) (La1i mEqId))) ,lok) (Lsyl anlr anll) (Lsyl ws_tysSet (Lsyl an5l ,lok)) (Lsyl ws_tysSet (Lsyl an4lr ,lok)) (Lsyl ws_tysSet (Lsyl ws_stkTys (Lsyl anr (Lsyl anl ,lok)))))) (Lmpd anr (Lsyl foldSucc (Lsyl anr ,bd)))))))))))))))))))
		(theorem F pub ws_lctxPop ((F L R Ls G Z class) (bound g z t o set))
			#"ws_lctx F L R Ls G Z -> ~ Ls = mz -> E. g E. z E. t E. o (Ls = ws_cons (ws_fst Ls) (ws_snd Ls) /\ G = seq_cons t g /\ ws_isSeq g /\ ws_lctx F L R (ws_snd Ls) g z /\ ws_lok F L R g z (ws_fst Ls) t Z o)"
			(mm1-proof
				(let*
					((bd '(Lsyl anll (Lsyl anll anl))) (fvu '(Lsyl anrl (Lsyl anll anl)))
						(geq '(Lsyl anlr anl)) (zeq '(Lsyl anr anl))
						(ij
							'(Lsyl ws_prInj
								(sylc Teqtr3 (Lsyl anlr (Lsyl anll (Lsyl anll anl))) (Lsyl anll anr)))))
					(let* ((s0 `(Lsyl anll ,bd)) (q1 `(Lsyl anl ,ij)) (ij2 `(Lsyl ws_prInj (Lsyl anr ,ij))))
						(let*
							((q4 `(mEqTrd (Lsyl ws_fstEq ,q1) (La1i ws_fstPr)))
								(q5 `(mEqTrd (Lsyl ws_sndEq ,q1) (La1i ws_sndPr))))
							(refine
								`(!! eex aux8 (!! eex aux1 (!! eex aux2 (exp (Lmpd (Lsyl ws_foldInv (Lsyl anr anl)) (eord (exp (sylc absurd (Lsyl anr anl) (Lsyl anl (Lsyl ws_prInj (sylc Teqtr3 (Lsyl anlr (Lsyl anl anl)) (sylc Teqtr anr (Lsyl anll (Lsyl anl anl)))))))) (Lcom12 (!! eex aux6 (!! eex aux3 (Lcom12 (exp (ws_cxEx2 (Lsyl ws_fstSet (Lsyl ws_sndSet (La1i ws_setSet))) (Lsyl ws_sndSet (Lsyl ws_sndSet (La1i ws_setSet))) (Lmpd (Lsyl (bi1i ws_cxLrelAt) (Lsyl anr (Lsyl anr anll))) (!! ws_cxLstepE2 aux4 _ aux5 _ (iand (iand (iand (iand (mEqTrd ,q1 (Lsyl Teqcom (sylc ws_prEq ,q4 ,q5))) (mEqTrd (Lsyl anl ,ij2) (Lsyl seq_consCong (Lsyl Teqcom ,geq)))) (mpbird (Lsyl ws_cxSeqEq ,geq) (Lsyl anlr anr))) (Lsyl iex (!! ws_cxEx2 aux9 aux7 (La1i ws_setSet) (La1i ws_setSet) (iand (iand (Lsyl ,s0 anll) (mEqTrd (Lsyl anr anl) (mEqTrd (Lmpd (Lsyl ,fvu anll) (Lsyl ws_cxLrec (Lsyl ,s0 anll))) (Lsyl Teqcom (sylc ws_prEq (Lsyl ,q5 anll) (sylc ws_prEq (Lsyl ,geq anll) (Lsyl ,zeq anll))))))) (mpbird (bitrd (Lsyl foldL (Lsyl (bi1i mSetEq) anr)) (Lsyl foldR (Lsyl (bi1i mSetEq) (Lsyl anr anl)))) (Lsyl ,fvu anll)))))) (mpbird (Lsyl ws_cxLokEq (iand (iand (iand ,geq ,zeq) ,q4) (Lsyl anr ,ij2))) (Lsyl anr anr)))))))))))))))))))))))
		# Opaque congruences keep the `ws_fok` unfolding below the bound variable limit
		(theorem F ws_cxStkCong ((A K A2 K2 class)) #"A = A2 -> K = K2 -> (ws_stk A K <-> ws_stk A2 K2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-ccw code:ws-cw '(ws_stk A K) '(A K) '(A2 K2) 2))))
		(theorem F ws_cxCtypeCong ((F L R G C A Z L2 R2 G2 C2 A2 Z2 class))
			#"L = L2 -> R = R2 -> G = G2 -> C = C2 -> A = A2 -> Z = Z2 -> (ws_ctype F L R G C A Z <-> ws_ctype F L2 R2 G2 C2 A2 Z2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-ccw code:ws-cw '(ws_ctype F L R G C A Z) '(L R G C A Z) '(L2 R2 G2 C2 A2 Z2) 6))))
		(define ws-cong-table1
			(ws-cong-add code:ws-cong-table '((ws_stk ws_cxStkCong (0 1)) (ws_ctype ws_cxCtypeCong (1 2 3 4 5 6)))))
		(theorem F ws_cxLctxCong ((F L R Ls G Z L2 R2 Ls2 G2 Z2 class))
			#"L = L2 -> R = R2 -> Ls = Ls2 -> G = G2 -> Z = Z2 -> (ws_lctx F L R Ls G Z <-> ws_lctx F L2 R2 Ls2 G2 Z2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25) (ws-ccw (ws-cw-of ws-cong-table1) '(ws_lctx F L R Ls G Z) '(L R Ls G Z) '(L2 R2 Ls2 G2 Z2) 5))))
		(define ws-cong-table (ws-cong-add ws-cong-table1 '((ws_lctx ws_cxLctxCong (1 2 3 4 5)))))
		(define-values (ws-cc ws-cw) (ws-cong ws-cong-table))
		(theorem F ws_cxFokEq ((M Root Fs R X Rn Fs2 R2 X2 Rn2 class))
			#"Fs = Fs2 /\ R = R2 /\ X = X2 /\ Rn = Rn2 -> (ws_fok M Root Fs R X Rn <-> ws_fok M Root Fs2 R2 X2 Rn2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-mcw ws-cw '(ws_fok M Root Fs R X Rn) '(Fs R X Rn) '(Fs2 R2 X2 Rn2) 4))))
		(theorem F ws_cxFbodyEq ((M Root A B X1 R1 X Rn class))
			#"X1 = X /\ R1 = Rn -> ((B = ws_fc (ws_cons X1 (ws_fst A)) R1 /\ ws_fok M Root (ws_fst A) (ws_snd A) X1 R1) <-> (B = ws_fc (ws_cons X (ws_fst A)) Rn /\ ws_fok M Root (ws_fst A) (ws_snd A) X Rn))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(ws-mcw ws-cw
						'(wa (wceq B (ws_fc (ws_cons X1 (ws_fst A)) R1))
							(ws_fok M Root (ws_fst A) (ws_snd A) X1 R1)) '(X1 R1) '(X Rn) 2))))
		(theorem F ws_cxFstepCong ((M Root A B A2 B2 class))
			#"A = A2 /\ B = B2 -> (ws_fstep M Root A B <-> ws_fstep M Root A2 B2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ws-mcw ws-cw '(ws_fstep M Root A B) '(A B) '(A2 B2) 2))))
		(theorem F ws_cxFrelAt ((M Root class) (a b set))
			#"iterEdge a b (ws_frel M Root) <-> ws_fstep M Root a b"
			'(!! relationAt aux1 aux2 @ exp @ Lsyl ws_cxFstepCong @ iand (Lsyl (bi2i mSetEq) anl)
				(Lsyl (bi2i mSetEq) anr)))
		(theorem F ws_cxFstepI
			((G wff) (M Root A B X Rn class) (h1 #"G -> B = ws_fc (ws_cons X (ws_fst A)) Rn")
				(h2 #"G -> ws_fok M Root (ws_fst A) (ws_snd A) X Rn") (hX #"G -> ws_isSet X")
				(hR #"G -> ws_isSet Rn"))
			#"G -> ws_fstep M Root A B"
			'(!! ws_cxEx2 aux1 aux2 hX hR @ mpbird (Lsyl ws_cxFbodyEq @ iand (Lsyl anr anl) anr) @ iand (Lsyl h1 anll)
				(Lsyl h2 anll)))
		(theorem F ws_cxFstepE
			((G Q wff) (M Root A B class) (bound x r set)
				(h
					#"G /\ (B = ws_fc (ws_cons x (ws_fst A)) r /\ ws_fok M Root (ws_fst A) (ws_snd A) x r) -> Q"))
			#"G -> ws_fstep M Root A B -> Q"
			'(Lcom12 @ eex @ eex @ Lcom12 @ exp h))
		# Every frame fold value is a record
		(theorem F ws_cxFrec ((M Root class) (s m u set))
			#"s = ws_fc mz Root -> foldVal s (ws_frel M Root) m u -> u = ws_fc (ws_fst u) (ws_snd u)"
			'(exp @ Lmpd (Lsyl ws_foldInv anr) @ eord
				(exp @ Lsyl ws_cxSurjF @ sylc Teqtr anr (Lsyl anl anl)) @ La1i @ !! eex aux1 @ !! eex aux2 @ Lsyl
				(Lsyl (!! eex aux3 @ !! eex aux4 @ Lsyl ws_cxSurjF anl) (bi1i ws_cxFrelAt)) anr))
		# Frame contexts
		(theorem F pub ws_fctxBase ((M Root class)) #"ws_isSet Root -> ws_fctx M Root mz Root"
			'(Lsyl (!! ws_cxBase aux1 aux2 aux3) @ sylc ws_prSet (La1i @ ax_mp pZeroNat ws_natSet) Lid))
		(theorem F pub ws_fctxSet ((M Root Fs R class))
			#"ws_fctx M Root Fs R -> ws_isSet Fs /\ ws_isSet R /\ ws_isSet Root"
			'(!! eex aux3 @ !! eex aux2 @ !! eex aux1 @ iand
				(iand (Lsyl ws_prSetL @ mpbid (Lsyl ws_isSetCong anlr) (La1i ws_setSet))
					(Lsyl ws_prSetR @ mpbid (Lsyl ws_isSetCong anlr) (La1i ws_setSet)))
				(Lsyl ws_prSetR @ mpbid (Lsyl ws_isSetCong anll) (La1i ws_setSet))))
		(theorem F pub ws_fctxPush ((M Root Fs R X Rn class))
			#"ws_fctx M Root Fs R -> ws_isSet X -> ws_fok M Root Fs R X Rn -> ws_fctx M Root (ws_cons X Fs) Rn"
			(mm1-proof
				(let* ((bd '(Lsyl anll anll)) (fok '(Lsyl anr anll)))
					(let*
						((ff1 `(mEqTrd (Lsyl ws_fstEq (Lsyl anlr ,bd)) (La1i ws_fstPr)))
							(ff2 `(mEqTrd (Lsyl ws_sndEq (Lsyl anlr ,bd)) (La1i ws_sndPr))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
							`(eex
								(eex (eex (exp (exp (Lsyl iex (ws_cxEx1 (sylc ws_prSet (sylc ws_prSet anlr (Lsyl anll (Lsyl ws_fctxSet (Lsyl iex (Lsyl iex (Lsyl iex anll)))))) (Lsyl ws_tysSet (Lsyl anll anr))) (Lmpd (La1i successorExists) (eximd (exp (iand (iand (Lsyl anll ,bd) anlr) (Lmpd (Lsyl (bi2i ws_cxFrelAt) (ws_cxFstepI (mEqTrd anlr (Lsyl Teqcom (sylc ws_prEq (sylc ws_prEq (La1i mEqId) ,ff1) (La1i mEqId)))) (mpbird (Lsyl ws_cxFokEq (iand (iand (iand ,ff1 ,ff2) (La1i mEqId)) (La1i mEqId))) ,fok) (Lsyl anlr anll) (Lsyl ws_tysSet (Lsyl anll ,fok)))) (Lmpd anr (Lsyl foldSucc (Lsyl anr ,bd))))))))))))))))))))
		(theorem F pub ws_fctxPop ((M Root Fs Rn class) (bound r set))
			#"ws_fctx M Root Fs Rn -> ~ Fs = mz -> E. r (Fs = ws_cons (ws_fst Fs) (ws_snd Fs) /\ ws_fctx M Root (ws_snd Fs) r /\ ws_fok M Root (ws_snd Fs) r (ws_fst Fs) Rn)"
			(mm1-proof
				(let*
					((bd '(Lsyl anll (Lsyl anl anl))) (fvu '(Lsyl anrl (Lsyl anl anl))) (req '(Lsyl anr anl))
						(ij
							'(Lsyl ws_prInj
								(sylc Teqtr3 (Lsyl anlr (Lsyl anll (Lsyl anl anl))) (Lsyl anl anr)))))
					(let* ((s0 `(Lsyl anll ,bd)) (q1 `(Lsyl anl ,ij)))
						(let*
							((q4 `(mEqTrd (Lsyl ws_fstEq ,q1) (La1i ws_fstPr)))
								(q5 `(mEqTrd (Lsyl ws_sndEq ,q1) (La1i ws_sndPr))))
							(refine
								`(!! eex aux8 (!! eex aux1 (!! eex aux2 (exp (Lmpd (Lsyl ws_foldInv (Lsyl anr anl)) (eord (exp (sylc absurd (Lsyl anr anl) (Lsyl anl (Lsyl ws_prInj (sylc Teqtr3 (Lsyl anlr (Lsyl anl anl)) (sylc Teqtr anr (Lsyl anll (Lsyl anl anl)))))))) (Lcom12 (!! eex aux6 (!! eex aux3 (Lcom12 (exp (ws_cxEx1 (Lsyl ws_sndSet (La1i ws_setSet)) (Lmpd (Lsyl (bi1i ws_cxFrelAt) (Lsyl anr (Lsyl anr anl))) (!! ws_cxFstepE aux4 aux5 (iand (iand (mEqTrd ,q1 (Lsyl Teqcom (sylc ws_prEq ,q4 ,q5))) (Lsyl iex (!! ws_cxEx2 aux9 aux7 (La1i ws_setSet) (La1i ws_setSet) (iand (iand (Lsyl ,s0 anll) (mEqTrd (Lsyl anr anl) (mEqTrd (Lmpd (Lsyl ,fvu anll) (Lsyl ws_cxFrec (Lsyl ,s0 anll))) (Lsyl Teqcom (sylc ws_prEq (Lsyl ,q5 anll) (Lsyl ,req anll)))))) (mpbird (bitrd (Lsyl foldL (Lsyl (bi1i mSetEq) anr)) (Lsyl foldR (Lsyl (bi1i mSetEq) (Lsyl anr anl)))) (Lsyl ,fvu anll)))))) (mpbird (Lsyl ws_cxFokEq (iand (iand (iand ,q5 ,req) ,q4) (Lsyl anr ,ij))) (Lsyl anr anr)))))))))))))))))))))))))
