# Source steps of the byte operations: what `fer_op` gives for an operation, as a step of the value machine
(define-library (backend amd64 step src)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step mems) F) backend/amd64/step/mems:)
		(prefix (only (backend amd64 block sTab) F) backend/amd64/block/sTab:)
		(prefix (only (backend amd64 block stepOp) F) backend/amd64/block/stepOp:)
		(only (backend amd64 block sSrc) bks-an)
		(only (backend amd64 block image) iUp iH iExps iApp))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/src"))
		(import-unit F backend/amd64/step/mems:F)
		(import-unit F backend/amd64/block/sTab:F)
		(import-unit F backend/amd64/block/stepOp:F)
		(define (use th hs) (let loop ((hs (cdr hs)) (p `(Lsyl ,th ,(car hs)))) (if (null? hs) p (loop (cdr hs) `(Lmpd ,(car hs) ,p)))))
		(theorem F p4cB_use ((bound f m x set) (V P F Q class) (c set))
			#"fer_op V P F Q c -> f = F -> m = Q -> ir_opG V f m /\ (ir_opR V f m x /\ ir_gate V P f x <-> x =s c)"
			(let ((u '(Lmpd anr (Lmpd anlr (Lsyl (!! eal m) (Lsyl (!! eal f) anll))))))
				(with-dummies (aux1)
					`(exp (exp (iand (Lsyl anl ,u) (bitrd (Lsyl (!! eal x) (Lsyl anr ,u)) (La1i mSetEq))))))))
		(theorem F p4cB_core1 ((V P F class) (xi a c k t g w s z n g2 s2 o set) (hF #"ir_isSet F"))
			#"fer_op V P F (ir_l2 a w) c /\ (ir_look g xi a /\ ((zEmpty z /\ zEmpty n) /\ (zOp c g g2 /\ ir_state z k g2 w n s2))) -> zEmpty z -> t = ir_op F (ir_l1 xi) k -> ir_state z t g w n s -> (ir_out V P s o <-> ir_out V P s2 o)"
			(let*
				((A (bks-an 4)) (H `(Lsyl ,(bks-an 3) (Lsyl anl (Lsyl anl ,A)))) (R `(Lsyl anr (Lsyl anr ,H)))
					(l2 `(Lmpd (Lsyl anr anl) (Lmpd (Lsyl anr ,(bks-an 2)) (Lsyl bkS_dl2 (Lsyl anr ,(bks-an 3))))))
					(sem `(Lmpd ,l2 (Lmpd anr (Lsyl p4cB_use (Lsyl anl ,(bks-an 4))))))
					(env `(sylc opUnique (mpbid (Lsyl opCongA (Lsyl anr (Lsyl anl ,A))) (Lsyl anr ,A)) (Lsyl anrl ,R)))
					(end
						`(exp (exp (exp (exp ,(use 'bkS_soutSt
							`((sylc bkS_demptyEq (Lsyl anr ,(bks-an 3)) (Lsyl anll ,R)) (Lsyl (bi1i mSetEq) (Lsyl anr anl)) ,env
								(La1i eqid) (sylc bkS_demptyEq (Lsyl anr (Lsyl anl anl)) (Lsyl anlr ,R)) anr (Lsyl anrr ,R)))))))))
				(with-dummies (aux1)
					`(bkS_dtr4
						(!! bkS_drCode y1 c1 m0 n1 d1 hF (ir_pairIsSet ir_setIsSet ir_czIsSet) ir_setIsSet
							(!! bkS_drArg xa ca m da ia ir_setIsSet ir_czIsSet (ir_pairIsSet ir_czIsSet (ir_pairIsSet hF ir_setIsSet))
								(Lsyl bkS_slkEq (Lsyl anl (Lsyl anr ,(bks-an 2))))
								(!! bkS_drKop x z2 h2 n2 d2 f bb hF ir_setIsSet (exp (bithd (Lsyl anl ,sem) (La1i tru)))
									(exp (Lsyl anr ,sem)) Lid ,end)))
						(La1i bkS_dresEq)))))
		# An operation node with 0, 1 or 2 arguments, on values where it has the result `c`
		(theorem F p4cB_node0 ((bound g2 s2 o set) (V P F class) (c k t g w s z n set) (hF #"ir_isSet F"))
			#"fer_op V P F (ir_l1 w) c -> zEmpty z -> zEmpty n -> t = ir_op F cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp c g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out V P s o <-> ir_out V P s2 o))"
			(with-dummies (aux1 aux2 aux3)
				(iExps 5 (use '(bkS_snode0 hF p4cB_use) (list (iH 5 2) (iH 5 3) (iH 5 1) (iH 5 4) (iH 5 5))))))
		(define (node-go n core ctx t)
			`(mpi orderedPairExists (!! eximd g2 (exp (mpi ir_stateExists (!! eximd s2 (exp
				(iand (iand anlr anr) (!! iald o ,(use core (list ctx (iH (+ n 2) 2) (iH (+ n 2) t) (iH (+ n 2) (+ t 1)))))))))))))
		(theorem F p4cB_node1 ((bound g2 s2 o set) (V P F class) (xi a c k t g w s z n set) (hF #"ir_isSet F"))
			#"fer_op V P F (ir_l2 a w) c -> zEmpty z -> zEmpty n -> ir_look g xi a -> t = ir_op F (ir_l1 xi) k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp c g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out V P s o <-> ir_out V P s2 o))"
			(let ((h (lambda (k) (iH 8 k))))
				(iExps 6
					(node-go 6 '(p4cB_core1 hF)
						`(iand ,(h 1) (iand ,(h 4) (iand (iand ,(h 2) ,(h 3)) (iand anlr anr)))) 5))))
		(theorem F p4cB_node2 ((bound g2 s2 o set) (V P F class) (xi yi a b c k t g w s z n set) (hF #"ir_isSet F"))
			#"fer_op V P F (ir_l3 b a w) c -> zEmpty z -> zEmpty n -> ir_look g xi a -> ir_look g yi b -> t = ir_op F (ir_l2 xi yi) k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp c g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out V P s o <-> ir_out V P s2 o))"
			(let ((h (lambda (k) (iH 9 k))))
				(with-dummies (aux1 aux2 aux3)
					(iExps 7
						(node-go 7 '(bkS_score2 hF p4cB_use)
							`(iand ,(h 1) (iand (iand ,(h 4) ,(h 5)) (iand (iand ,(h 2) ,(h 3)) (iand anlr anr)))) 6)))))
		# The conversions on arguments of their types
		(theorem F p4cB_divUniq ((a x c set) (K class))
			#"pNat K -> pNat x -> pNat c -> word_div a K x -> word_div a K c -> x = c"
			(iExps 5
				`(!! opsUse r ,(iH 5 4)
					(!! opsUse j ,(iUp 1 (iH 5 5))
						(cv_quo ,(iUp 2 (iH 5 2)) ,(iUp 2 (iH 5 3)) (Lsyl indNatCv (Lsyl anll anlr)) (Lsyl indNatCv (Lsyl anll anr))
							,(iUp 2 (iH 5 1)) (Lsyl anlr anlr) (Lsyl anlr anr)
							(mEqTrd (Lsyl anr anlr) (opsSym (Lsyl anr anr))))))))
		# An operation with one argument: `sem` its semantics, `val` its value relation, `cong` and `uniq` of that relation
		(define (conv sem val gate cong uniq)
			(let* ((E '(Lsyl (bi1i mSetEq) anr)) (H '(Lsyl anll anl)))
				`(fer_opId
					(exp
						(exp
							(iand (mpbird (Lsyl anl (sylc ,sem anlr anr)) (Lsyl anll anll))
								(bitrd (aneqd (sylc ,val anlr anr) (Lsyl ,gate anlr))
									(ibid (exp ,uniq)
										(exp
											(mpbird (aneqd (aneqd (aneq2d (Lsyl wWCong ,E)) (Lsyl ,cong anr)) (Lsyl wWCong ,E))
												(iand ,H (Lsyl anlr ,H))))))))))))
		(define old-rel '(Lsyl anr (Lsyl anll anl)))
		(define new-rel '(Lsyl anr (Lsyl anl anr)))
		(theorem F p4cB_opShr ((P class) (a w c set))
			#"wW word_V c64 a /\ wW word_V c64 c /\ word_div a u100000000 c -> fer_op word_V P ir_fShr32 (ir_l2 a w) c"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (conv 'ir_semShr32 'word_shrVal 'ir_gateShr32 'cv_divCongQ
				(use '(p4cB_divUniq tu100000000) (list '(cv_natW (Lsyl anr anr)) '(cv_natW (Lsyl anlr (Lsyl anll anl))) new-rel old-rel)))))
		(theorem F p4cB_opShl ((P class) (a w c set))
			#"wW word_V c64 a /\ wW word_V c64 c /\ paRem (pMul a u100000000) word_mod64 c -> fer_op word_V P ir_fShl32 (ir_l2 a w) c"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (conv 'ir_semShl32 'word_shlVal 'ir_gateShl32 'word_remCongR
				`(word_uniqueD (La1i word_mod64Nat) (cv_natW (Lsyl anr anr)) (cv_natW (Lsyl anlr (Lsyl anll anl))) ,new-rel ,old-rel))))
		(theorem F p4cB_natW8 ((x set)) #"wW word_V c8 x -> pNat x /\ paLT x word_mod8"
			'(Lsyl (iand (word_belowNat Lid) anr) (bi1i word_W8)))
		(theorem F p4cB_opTrunc ((P class) (a w c set))
			#"wW word_V c64 a /\ wW word_V c8 c /\ paRem a word_mod8 c -> fer_op word_V P ir_fTrunc8 (ir_l2 a w) c"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) (conv 'ir_semTrunc8 'word_truncVal 'ir_gateTrunc8 'word_remCongR
				`(word_uniqueD (La1i word_mod8Nat) (Lsyl anl (Lsyl p4cB_natW8 (Lsyl anr anr)))
					(Lsyl anl (Lsyl p4cB_natW8 (Lsyl anlr (Lsyl anll anl)))) ,new-rel ,old-rel)))
)
		# The store effect: guard, result and step
		(theorem F p4cB_offCong ((V N class) (a a2 k k2 q i set))
			#"a =s a2 /\ k =s k2 -> (store_offset V N a k q i <-> store_offset V N a2 k2 q i)"
			'(aneqd (!! exeqd aux1 @ aneq1d @ Lsyl opCongB anr) (Lsyl ir_catAddCong1 anl)))
		(theorem F p4cB_byteCong ((V N class) (x x2 i b set)) #"x =s x2 -> (wByte V N x i b <-> wByte V N x2 i b)"
			'(!! exeqd aux1 @ aneq2d @ !! exeqd aux2 @ aneq1d opCongA))
		(theorem F p4cB_updCong ((V N W class) (w h h2 a a2 k k2 v v2 d set))
			#"(h =s h2 /\ v =s v2) /\ (a =s a2 /\ k =s k2) -> (store_update V N W w h a k v d <-> store_update V N W w h2 a2 k2 v2 d)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ !! exeqd aux5 @ aneq1d @ aneqd
				(aneqd (aneq2d (Lsyl state_atCongH anll))
					(!! aleqd aux6 @ bieq2d @ oreqd
						(!! exeqd aux7 @ !! exeqd aux8 @ !! exeqd aux9 @ aneq1d @ aneqd (Lsyl p4cB_offCong anr) (Lsyl p4cB_byteCong anlr))
						(aneq2d @ noteqd @ !! exeqd aux10 @ !! exeqd aux11 @ !! exeqd aux12 @ aneq1d (Lsyl p4cB_offCong anr))))
				(Lsyl bkS_bgpCongH anll)))
		(theorem F p4cB_updFun ((V N W class) (w h a k v d d2 set))
			#"store_update V N W w h a k v d -> store_update V N W w h a k v d2 -> d =s d2"
			(let*
				((A (lambda (k s) `(Lsyl ,(list-ref '(an4l an3lr anllr anlr anr) k) ,s))) (gt `(sylc opInject ,(A 0 'anl) ,(A 0 'anr)))
					(gg `(Lsyl anl ,gt))
					(mm `(sylc bkS_wAtFun ,(A 1 'anl) (mpbird (Lsyl state_atCongG ,gg) ,(A 1 'anr))))
					(nn
						`(Lsyl ax_ext
							(!! iald i
								(bitrd (Lsyl (!! eal i) ,(A 2 'anl))
									(bitr4d (oreq2d (aneq1d (Lsyl memREq (Lsyl eqcom ,mm)))) (Lsyl (!! eal i) ,(A 2 'anr)))))))
					(g2 (use 'bkS_bputFun (list gg nn (A 3 'anl) (A 3 'anr)))))
				`(!! eex g (!! eex t (!! eex m (!! eex n (!! eex g2
					(Lcom12 (!! eex gB (!! eex tB (!! eex mB (!! eex nB (!! eex g2B (Lcom12
						(exp
							(sylc opUnique ,(A 4 'anl)
								(mpbird (bitrd (Lsyl opCongA ,g2) (Lsyl opCongB (Lsyl anr ,gt))) ,(A 4 'anr))))))))))))))))))
		# A store of 8 or 64 bits: the world after it is unique and is what its effect gives
		(define (st-fun width)
			(let*
				((e (lambda (p) `(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl ,p (Lsyl anl anr)) (opsSym (Lsyl ,p (Lsyl anl anl)))))))
					(k1 (lambda (h) `(Lsyl (bi1i (ax_mp ,width fer_num64)) (Lsyl anl (Lsyl anr ,h))))))
				`(!! eex h (!! eex e (!! eex b (imp (Lcom12 (!! eex k (Lcom12 (exp
					(Lcom12 (!! eex h2 (!! eex e2 (!! eex b2 (imp (Lcom12 (!! eex k2 (Lcom12 (exp (exp
						(sylc p4cB_updFun (Lsyl anr (Lsyl anr anr))
							(mpbird
								(Lsyl p4cB_updCong
									(iand (iand ,(e 'anll) ,(e 'anr))
										(iand ,(e 'anlr) (Lsyl (bi1i mSetEq) (mEqTrd ,(k1 'anr) (opsSym ,(k1 'anl)))))))
								(Lsyl anr (Lsyl anr anl))))))))))))))))))))))))
		(define st-cong '(exeqd @ exeqd @ exeqd @ aneq2d @ exeqd @ aneq2d @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq2d opCongP))
		(define (eff-r res fun cong)
			(iExps 5
				`(bitrd ,(use res (map (lambda (k) (iH 5 k)) '(1 2 3 4)))
					(ibid (exp (sylc ,fun anr anlr)) (exp (mpbird (Lsyl ,cong anr) anlr))))))
		(theorem F p4cB_stFun ((w d d2 set) (E B class)) #"fe_st w E B d -> fe_st w E B d2 -> d =s d2" (st-fun 'fer_w64u))
		(theorem F p4cB_stCongD ((w d d2 set) (E B class)) #"d =s d2 -> (fe_st w E B d <-> fe_st w E B d2)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) st-cong))
		(theorem F p4cB_effR ((f q w d u set) (X E class))
			#"ir_isSet X -> ir_isSet E -> f = ir_eStore8 -> q = ir_pair X (ir_l3 E fe_hM w) -> fe_st w E X d -> (ir_effR word_V f q u <-> u =s d)"
			(eff-r 'fem_effRSt 'p4cB_stFun 'p4cB_stCongD))
		(theorem F p4cB_stFun64 ((w d d2 set) (E X class)) #"p4_st64 w E X d -> p4_st64 w E X d2 -> d =s d2"
			(st-fun '(iani (mpbir (bNatCong p4Q_c8) tu8) (mpbir (word_ltCongL p4Q_c8) p4Q_lt8))))
		(theorem F p4cB_stCongD64 ((w d d2 set) (E X class)) #"d =s d2 -> (p4_st64 w E X d <-> p4_st64 w E X d2)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) st-cong))
		(theorem F p4cB_effR64 ((f q w d u set) (X E class))
			#"ir_isSet X -> ir_isSet E -> f = ir_eStore64 -> q = ir_pair X (ir_l3 E fe_hM w) -> p4_st64 w E X d -> (ir_effR word_V f q u <-> u =s d)"
			(eff-r 'p4_refStoreRes64 'p4cB_stFun64 'p4cB_stCongD64))
		# The store `F` of `X` at `E` has its precondition in world `w` and gives exactly `d`
		(def F local p4cB_does ((F P X E class) (w d set) (dummy f q u set)) wff
			#"A. f A. q (f = F -> q = ir_pair X (ir_l3 E fe_hM w) -> ir_effG word_V P f q /\ A. u (ir_effR word_V f q u <-> u =s d))")
		(theorem F p4cB_doesAt ((bound f q u set) (F P X E class) (w d set))
			#"p4cB_does F P X E w d -> f = F -> q = ir_pair X (ir_l3 E fe_hM w) -> ir_effG word_V P f q /\ A. u (ir_effR word_V f q u <-> u =s d)"
			'(Lsyl (!! eal q) (Lsyl (!! eal f) Lid)))
		(define (does ok res)
			(let ((h (lambda (k) (iUp 2 (iH 3 k)))))
				(let ((f= `(mEqTrd anlr ,(h 1))))
					(iExps 3
						`(!! iald f (!! iald q (exp (exp
							(iand ,(use ok (list (h 2) f= 'anr))
								(!! iald u ,(use res (list `(Lsyl an3l ,(h 2)) `(Lsyl anllr ,(h 2)) f= 'anr (h 3)))))))))))))
		(theorem F p4cB_does8 ((F P X E class) (w d set)) #"F = ir_eStore8 -> fem_sok P X E w -> fe_st w E X d -> p4cB_does F P X E w d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (does 'fem_sokG 'p4cB_effR)))
		(theorem F p4cB_sokG64 ((bound f q set) (P X E class) (w set))
			#"p4_sok64 P X E w -> f = ir_eStore64 -> q = ir_pair X (ir_l3 E fe_hM w) -> ir_effG word_V P f q"
			(with-dummies (aux1) '(Lsyl (!! eal q) @ Lsyl (!! eal f) anlr)))
		(theorem F p4cB_does64 ((F P X E class) (w d set)) #"F = ir_eStore64 -> p4_sok64 P X E w -> p4_st64 w E X d -> p4cB_does F P X E w d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (does 'p4cB_sokG64 'p4cB_effR64)))
		(theorem F p4cB_doesSt ((P X E class) (f w d set)) #"p4c_store f -> p4cM_can f P X E w -> p4cM_st f w E X d -> p4cB_does f P X E w d"
			(let ((h (lambda (at k) `(mpbid (Lsyl ,at anr) (Lsyl ,(iH 3 k) anl)))))
				(iExps 3
					`(Lmpd ,(iH 3 1)
						(eord (exp ,(use 'p4cB_does8 (list 'anr (h 'p4cM_at8 2) (h 'p4cM_at8 3))))
							(exp ,(use 'p4cB_does64 (list 'anr (h 'p4cM_at64 2) (h 'p4cM_at64 3)))))))))
		(theorem F p4cB_coreSt ((P F class) (x y y3 a b c d k t g w s z n s2 o set) (hF #"ir_isSet F"))
			#"(p4cB_does F P c b w d /\ a = fe_hM) /\ (((ir_look g x a /\ ir_look g y b) /\ ir_look g y3 c) /\ ((zEmpty z /\ zEmpty n) /\ ir_state z k g d n s2)) -> zEmpty z -> t = ir_eff F (ir_l3 x y y3) k -> ir_state z t g w n s -> (ir_out word_V P s o <-> ir_out word_V P s2 o)"
			(let*
				((at (lambda (p h) `(Lsyl ,p ,h))) (T (lambda (p) `(Lsyl ,p anl))) (L (lambda (p) `(Lsyl ,p (Lsyl anl anr))))
					(Z (lambda (p) `(Lsyl ,p (Lsyl anl (Lsyl anr anr))))) (U '(Lsyl anr (Lsyl anr anr)))
					(H4 '(Lsyl an5l anl))
					(l3 (use 'bkS_dl3 '((Lsyl an4lr anl) (Lsyl an3lr anl) (Lsyl anllr anl) (Lsyl anlr anl))))
					(arg
						`(mEqTrd (Lsyl (bi1i ir_pairOp) (Lsyl anr anl))
							(sylc ir_pairEq (La1i mEqId)
								(mEqTrd ,l3
									(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(at (T 'anr) H4) (La1i mEqId)))))))
					(sem (use 'p4cB_doesAt (list (at (T 'anl) H4) 'anr arg)))
					(guard `(exp (Lsyl anl ,sem))) (result `(exp (Lsyl eal (Lsyl anr ,sem))))
					(Hn `(Lsyl an5l ,(bks-an 4)))
					(end
						`(exp (exp (exp (exp ,(use 'bkS_soutSt
							`((sylc bkS_demptyEq (Lsyl anr ,(bks-an 3)) ,(at (Z 'anl) Hn)) (Lsyl (bi1i mSetEq) (Lsyl anr anl)) (La1i eqid)
								(La1i eqid) (sylc bkS_demptyEq (Lsyl anr ,(bks-an 2)) ,(at (Z 'anr) Hn)) anr ,(at U Hn))))))))
					(hK '(ir_pairIsSet ir_n1IsSet (ir_pairIsSet hF ir_setIsSet)))
					(a1 '(ir_pairIsSet ir_setIsSet ir_czIsSet)) (a2 `(ir_pairIsSet ir_setIsSet ,a1))
					(look (lambda (p n) `(Lsyl bkS_slkEq ,(at (L p) (bks-an n))))))
				(with-dummies (aux1)
					`(!! bkS_brCodeE y1 c1 m0 n1 d1 hF (ir_pairIsSet ir_setIsSet ,a2) ir_setIsSet
						(!! bkS_drArg xa ca m1 da ia ir_setIsSet ,a2 ,hK ,(look 'anll 2)
							(!! bkS_drArg xb cb m2 db ib ir_setIsSet ,a1 ,hK ,(look 'anlr 3)
								(!! bkS_drArg xc cc m3 dc ic ir_setIsSet ir_czIsSet ,hK ,(look 'anr 4)
									(!! bkS_brKEff u2 z2 n2 d2 f bb hF ir_setIsSet ,guard ,result ,end))))))))
		(theorem F p4cB_nodeEff ((bound s2 o set) (P F class) (x y y3 a b c d k t g w s z n set) (hF #"ir_isSet F"))
			#"p4cB_does F P c b w d -> a = fe_hM -> zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> ir_look g y3 c -> t = ir_eff F (ir_l3 x y y3) k -> ir_state z t g w n s -> E. s2 (ir_state z k g d n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(let ((h (lambda (k) (iH 10 k))))
				(iExps 9
					`(mpi ir_stateExists (!! eximd s2 (exp
						(iand anr
							(!! iald o
								,(use '(p4cB_coreSt hF)
									(list
										`(iand (iand ,(h 1) ,(h 2)) (iand (iand (iand ,(h 5) ,(h 6)) ,(h 7)) (iand (iand ,(h 3) ,(h 4)) anr)))
										(h 3) (h 8) (h 9)))))))))))
		(theorem F p4cB_nodeSt ((bound s2 o set) (P class) (x y y3 a b c d k t g w s z n set))
			#"fem_sok P c b w -> a = fe_hM -> zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> ir_look g y3 c -> fe_st w b c d -> t = ir_eff ir_eStore8 (ir_l3 x y y3) k -> ir_state z t g w n s -> E. s2 (ir_state z k g d n s2 /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(let ((h (lambda (k) (iH 10 k))))
				(iExps 10 (use '(p4cB_nodeEff (ir_pairIsSet ir_czIsSet ir_czIsSet)) `((sylc (ax_mp mEqId p4cB_does8) ,(h 1) ,(h 8)) ,@(map h '(2 3 4 5 6 7 9 10)))))))))
