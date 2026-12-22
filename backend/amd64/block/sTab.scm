# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/sTab.mm1 at 53d8059; this is the source
(define-library (backend amd64 block sTab)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 block sSrc) F) backend/amd64/block/sSrc:)
		(prefix (only (model yair tableRules) F) model/yair/tableRules:)
		(only (model yair irData) ir_numNe)
		(only (backend amd64 block sSrc) bkd-mp2 bkd-mp3 bkd-pth bks-an bks-ar))
	(export F)
	(begin
		(define F (unit "backend/amd64/block/sTab"))
		(import-unit F backend/amd64/block/sSrc:F)
		(import-unit F model/yair/tableRules:F)
		(theorem F bkS_wAtFun ((g h v u set)) #"state_at g h v -> state_at g h u -> u =s v"
			(with-dummies (aux1)
				'(exp @ Lmpd (Lsyl anl anr) @ Lsyl (!! get y @ bi1d @ imeqd byteValueCong eqeq1)
					(Lsyl anr anl))))
		(theorem F bkS_wAtIff ((g h v n set)) #"state_at g h v -> (state_at g h n <-> n =s v)"
			'(ibid bkS_wAtFun (Lcom12 @ bi2d state_atCongM)))
		(theorem F bkS_wTabOf ((a b s g n set)) #"zOp a b s -> (state_table s g n <-> state_at b g n)"
			'(ibid
				(Lcom12 @ !! eex a2 @ !! eex b2 @ exp @ mpbid
					(Lsyl state_atCongG (Lsyl anr (sylc opInject anll anr))) anlr) table_bankFrom))
		(theorem F bkS_wTabFun ((s h m m2 set)) #"state_table s h m -> state_table s h m2 -> m2 =s m"
			'(!! eex g @ !! eex t @ Lcom12 @ !! eex g2 @ !! eex t2 @ exp @ sylc bkS_wAtFun anrr
				(mpbid (Lsyl state_atCongG (Lsyl anr (sylc opInject anll anrl))) anlr)))
		(theorem F bkS_cellFun ((s h i x y set)) #"table_cell s h i x -> table_cell s h i y -> y =s x"
			'(!! eex t @ Lcom12 @ !! eex t2 @ exp @ sylc bkS_wAtFun anrr
				(mpbid (Lsyl state_atCongG (sylc bkS_wTabFun anrl anll)) anlr)))
		(theorem F bkS_wTabCongH ((s h h2 m set)) #"h =s h2 -> (state_table s h m <-> state_table s h2 m)"
			'(!! exeqd g @ !! exeqd t @ aneq2d state_atCongH))
		(theorem F bkS_wCellCong ((s h i x h2 i2 set))
			#"h =s h2 -> i =s i2 -> (table_cell s h i x <-> table_cell s h2 i2 x)"
			'(exp @ !! exeqd t @ aneqd (Lsyl bkS_wTabCongH anl) (Lsyl state_atCongH anr)))
		(theorem F bkS_wCellAt ((s a b h m j y set))
			#"zOp a b s -> state_at b h m -> (table_cell s h j y <-> state_at m j y)"
			'(exp @ bitrd (!! exeqd n @ aneq1d @ bitrd (Lsyl bkS_wTabOf anl) (Lsyl bkS_wAtIff anr))
				(La1i @ ibii (!! eex n @ mpbid (Lsyl state_atCongG anl) anr)
					(!! put n @ exp @ iand anl (mpbird (Lsyl state_atCongG anl) anr)))))
		(theorem F bkS_wMemOther ((m k x m2 j u t set))
			#"graph_put m k x m2 -> ~ j =s k -> zOp j u t -> (t es. m2 <-> t es. m)"
			'(!! eex f @ !! eex p @ exp @ exp @ bitrd (Lsyl insertAt (Lsyl anr anll)) @ bitrd
				(Lsyl bior2 @ mtd anlr @ exp @ Lsyl anl @ sylc opInject
					(mpbid (Lsyl opCongP anr) (Lsyl anr anl)) (Lsyl (Lsyl anlr anll) anl)) @ bitrd
				(Lsyl graph_cutAt (Lsyl anll anll))
				(Lsyl bian2 @ !! nexd v @ mtd anlr (exp @ Lsyl anl (sylc opInject (Lsyl anr anl) anr)))))
		(theorem F bkS_wByteOther ((m k x m2 j u set))
			#"graph_put m k x m2 -> ~ j =s k -> (yByte m2 j u <-> yByte m j u)"
			'(exp @ !! exeqd t @ aneq2da @ imp @ imp bkS_wMemOther))
		(theorem F bkS_wPutOther ((m k x m2 j y set))
			#"graph_put m k x m2 -> ~ j =s k -> (state_at m2 j y <-> state_at m j y)"
			'(exp @ aneqd (imp bkS_wByteOther) (!! aleqd u @ imeq1d @ imp bkS_wByteOther)))
		(theorem F bkS_updSame ((w h i x d y set))
			#"table_update w h i x d -> (table_cell d h i y <-> y =s x)"
			'(!! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ bitrd
				(sylc bkS_wCellAt anr (Lsyl graph_putAt anlr)) (Lsyl bkS_wAtIff (Lsyl graph_putAt anllr))))
		(theorem F bkS_wUpdI ((w h i x d g j y set))
			#"table_update w h i x d -> g =s h -> ~ j =s i -> (table_cell d g j y <-> table_cell w g j y)"
			'(!! eex g0 @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ exp @ exp @ bitr4d
				(bitrd (sylc bkS_wCellCong anlr eqidd) @ bitrd
					(Lsyl (sylc bkS_wCellAt anr (Lsyl graph_putAt anlr)) anll)
					(sylc bkS_wPutOther (Lsyl anllr anll) anr))
				(bitrd (sylc bkS_wCellCong anlr eqidd) (Lsyl (sylc bkS_wCellAt an4l an3lr) anll))))
		(theorem F bkS_wUpdT ((w h i x d g j y set))
			#"table_update w h i x d -> ~ g =s h -> (table_cell d g j y <-> table_cell w g j y)"
			'(!! eex g0 @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ exp @ !! exeqd n @ aneq1d @ bitrd
				(Lsyl bkS_wTabOf (Lsyl anr anl)) @ bitr4d (sylc bkS_wPutOther (Lsyl anlr anl) anr)
				(Lsyl bkS_wTabOf (Lsyl an4l anl))))
		(theorem F bkS_cellOff ((w h i x d g j y set))
			#"table_update w h i x d -> ~ (g =s h /\ j =s i) -> (table_cell d g j y <-> table_cell w g j y)"
			'(exp @ casesd
				(exp @ Lmpd (mtd (Lsyl anr anl) (exp @ iand (Lsyl anr anl) anr)) (sylc bkS_wUpdI anll anr))
				(exp @ sylc bkS_wUpdT anll anr)))
		# Source steps of a table handle and a table read
		(theorem F bkS_bgateTab ((V P class) (h e f x set)) #"f = ir_fTable h e -> ir_gate V P f x"
			'(!! iald aux1 @ !! iald aux2 @ exp @ Lsyl (ax_mp ir_setIsSet (ax_mp ir_n2IsSet ir_valTable)) @ Lsyl anr @
				mpbid (Lsyl (ax_mp ir_setIsSet ir_tyTable) anl) anr))
		(theorem F bkS_bhsT ((bound f m x set) (G wff) (P class) (h e w set))
			#"G -> f = ir_fTable h e -> m = ir_l1 w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s h)"
			(mm1-proof
				(let* ((SEM '(Lmpd anr (Lmpd anlr (La1i (ax_mp ir_setIsSet ir_semTable))))))
					(with-dummies (aux1)
						`(exp
							(exp
								(iand (Lsyl anl ,SEM) (bitrd (Lsyl bian2 (Lsyl bkS_bgateTab anlr)) (Lsyl anr ,SEM)))))))))
		(theorem F bkS_srcTable ((P class) (h e k t g w s z n set) (bound g2 s2 o set))
			#"zEmpty z -> zEmpty n -> t = ir_op (ir_fTable h e) cz k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp h g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			'(exp @ Lmpd anr @ imp
				(!! bkS_snode0 aux1 aux2 aux3 _ _ _ (ir_pairIsSet ir_n10IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)) bkS_bhsT)))
		(theorem F bkS_bgateGet ((V P class) (e f x set))
			#"f = ir_fGet e -> (ir_gate V P f x <-> ir_val V P e x)"
			'(!! ir_catGate aux1 aux2
				(La1i
					(ir_pairIsSet (ir_pairIsSet ir_czIsSet ir_n2IsSet)
						(ir_pairIsSet (ir_pairIsSet ir_n3IsSet (ir_pairIsSet ir_n2IsSet ir_setIsSet))
							ir_czIsSet))) (La1i ir_setIsSet) (ax_mp ir_setIsSet ir_tyGet)
				(sylc ir_valCong (Lsyl (bi1i mSetEq) anr) (La1i eqid))))
		(theorem F bkS_bcellX ((s h i x y set)) #"x =s y -> (table_cell s h i x <-> table_cell s h i y)"
			'(!! exeqd t @ aneq2d state_atCongM))
		(theorem F bkS_bhsG ((bound f m x set) (P class) (e a b u w set))
			#"(wW word_V c64 b /\ table_cell w a b u) /\ ir_val word_V P e u -> f = ir_fGet e -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s u)"
			(mm1-proof
				(let*
					((SEM '(Lmpd anr (Lmpd anlr (La1i (ax_mp ir_setIsSet ir_semGet))))) (CL '(Lsyl anlr anll))
						(VL '(Lsyl anr anll)))
					(with-dummies (aux1)
						`(exp
							(exp
								(iand (mpbird (Lsyl anl ,SEM) (Lsyl anll anll)) (bitrd (aneqd (Lsyl anr ,SEM) (Lsyl bkS_bgateGet anlr)) (ibid (exp (sylc bkS_cellFun (anwl ,CL) (Lsyl anl anr))) (exp (iand (mpbird (Lsyl bkS_bcellX anr) (anwl ,CL)) (mpbird (sylc ir_valCong (La1i eqid) anr) (anwl ,VL)))))))))))))
		(theorem F bkS_srcGet ((P class) (e x y a b u k t g w s z n set) (bound g2 s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> wW word_V c64 b -> table_cell w a b u -> ir_val word_V P e u -> t = ir_op (ir_fGet e) (ir_l2 x y) k -> ir_state z t g w n s -> E. g2 E. s2 ((zOp u g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(mm1-proof
				(let* ((X (lambda (k) (list 'Lsyl 'anr (bks-an k)))))
					(refine
						`(exp
							(exp
								(exp (exp (exp (exp (exp (exp (mpi orderedPairExists (!! eximd g2 (exp (mpi ir_stateExists (!! eximd s2 (exp (iand (iand anlr anr) (!! iald o (Lmpd ,(X 2) (Lmpd ,(X 3) (Lmpd ,(bks-an 10) (Lsyl (!! bkS_score2 aux1 aux2 aux3 (ir_pairIsSet ir_n7IsSet ir_setIsSet) bkS_bhsG) (iand (iand (iand ,(X 6) ,(X 5)) ,(X 4)) (iand (iand ,(X 8) ,(X 7)) (iand (iand ,(bks-an 10) ,(X 9)) (iand anlr anr))))))))))))))))))))))))))))
		# A table write has one result
		(theorem F bkS_bputFun ((g h v d g2 v2 d2 set))
			#"g =s g2 -> v =s v2 -> graph_put g h v d -> graph_put g2 h v2 d2 -> d =s d2"
			(mm1-proof
				(let* ((gg '(Lsyl anl anll)) (vv '(Lsyl anr anll)))
					(let*
						((pp
								(list 'sylc 'opUnique '(Lsyl anlr anlr) (list 'mpbird (list 'Lsyl 'opCongB vv) '(Lsyl anlr anr)))))
						(refine
							`(exp
								(Lcom12 (!! eex f (!! eex p (Lcom12 (exp (Lcom12 (!! eex f2 (!! eex p2 (Lcom12 (exp (Lsyl ax_ext (!! iald i (bitrd (Lsyl insertAt (Lsyl anr anlr)) (bitr4d (oreqd (bitrd (Lsyl (!! graph_cutAt aux1) (Lsyl anll anlr)) (aneq1d (Lsyl memREq ,gg))) (Lsyl eqeq2 ,pp)) (bitrd (Lsyl insertAt (Lsyl anr anr)) (oreq1d (Lsyl graph_cutAt (Lsyl anll anr))))))))))))))))))))))))
		(theorem F bkS_bupdFun ((w h i x d d2 set))
			#"table_update w h i x d -> table_update w h i x d2 -> d =s d2"
			(mm1-proof
				(let*
					((A
							(lambda (k S)
								(list 'Lsyl (let ((%m0 k)) (cond ((mm1-equal? %m0 1) 'an4l) ((mm1-equal? %m0 2) 'an3lr) ((mm1-equal? %m0 3) 'anllr) ((mm1-equal? %m0 4) 'anlr) ((mm1-equal? %m0 5) 'anr) (else (error "match: no arm matches" %m0)))) S))))
					(let* ((gt (list 'sylc 'opInject (A 1 'anl) (A 1 'anr))))
						(let* ((gg (list 'Lsyl 'anl gt)) (tt (list 'Lsyl 'anr gt)))
							(let*
								((mm (list 'sylc 'bkS_wAtFun (A 2 'anl) (list 'mpbird (list 'Lsyl 'state_atCongG tt) (A 2 'anr)))))
								(let* ((m2 (list 'Lmpd (A 3 'anr) (list 'Lmpd (A 3 'anl) (list 'Lmpd '(La1i eqid) (list 'Lsyl 'bkS_bputFun (list 'Lsyl 'eqcom mm))))))) (let* ((t2 (list 'Lmpd (A 4 'anr) (list 'Lmpd (A 4 'anl) (list 'Lmpd m2 (list 'Lsyl 'bkS_bputFun tt)))))) (refine `(!! eex g (!! eex t (!! eex m (!! eex m2 (!! eex t2 (Lcom12 (!! eex gB (!! eex tB (!! eex mB (!! eex m2B (!! eex t2B (Lcom12 (exp (sylc opUnique ,(A 5 'anl) (mpbird (bitrd (Lsyl opCongA ,gg) (Lsyl opCongB ,t2)) ,(A 5 'anr)))))))))))))))))))))))))
		# The `set` effect: its guard and its result (after R3.1.1 `fer_effGs`, `fer_effRSet`)
		(theorem F bkS_btuCongW ((s h i x d s2 set))
			#"s =s s2 -> (table_update s h i x d <-> table_update s2 h i x d)"
			'(!! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq1d @ aneq1d @ aneq1d @ aneq1d opCongP))
		(theorem F bkS_bgcCongH ((g h f h2 set)) #"h =s h2 -> (graph_cut g h f <-> graph_cut g h2 f)"
			'(!! aleqd aux2 @ bieq2d @ aneq2d @ noteqd @ !! exeqd aux1 opCongA))
		(theorem F bkS_bgpCongH ((g h v d h2 set)) #"h =s h2 -> (graph_put g h v d <-> graph_put g h2 v d)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ aneq1d @ aneqd bkS_bgcCongH opCongA))
		(theorem F bkS_bgpCongV ((g h v d v2 set)) #"v =s v2 -> (graph_put g h v d <-> graph_put g h v2 d)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ aneq1d @ aneq2d opCongB))
		(theorem F bkS_btuCongH ((s h i x d h2 set))
			#"h =s h2 -> (table_update s h i x d <-> table_update s h2 i x d)"
			'(!! exeqd aux1 @ !! exeqd aux3 @ !! exeqd aux2 @ !! exeqd aux4 @ !! exeqd aux5 @ aneq1d @ aneqd (aneq1d @ aneq2d state_atCongH)
				bkS_bgpCongH))
		(theorem F bkS_btuCongI ((s h i x d i2 set))
			#"i =s i2 -> (table_update s h i x d <-> table_update s h i2 x d)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux3 @ aneq1d @ aneq1d @ aneq2d bkS_bgpCongH))
		(theorem F bkS_btuCongX ((s h i x d x2 set))
			#"x =s x2 -> (table_update s h i x d <-> table_update s h i x2 d)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux3 @ aneq1d @ aneq1d @ aneq2d bkS_bgpCongV))
		(theorem F bkS_bcellExW ((bound u set) (V P class) (w w2 a b e set))
			#"w =s w2 -> (E. u (table_cell w a b u /\ ir_val V P e u) <-> E. u (table_cell w2 a b u /\ ir_val V P e u))"
			'(exeqd @ aneq1d @ Lmpd (La1i eqid) @ Lmpd (La1i eqid) @ Lsyl ir_catCellCong Lid))
		(theorem F bkS_bcellExC ((bound u set) (V P class) (w a b e w2 a2 b2 e2 set))
			#"w =s w2 -> a =s a2 -> b =s b2 -> e =s e2 -> (E. u (table_cell w a b u /\ ir_val V P e u) <-> E. u (table_cell w2 a2 b2 u /\ ir_val V P e2 u))"
			'(exp @ exp @ exp @ exeqd @ aneqd (Lmpd (Lsyl anr anl) @ Lmpd anllr @ Lsyl ir_catCellCong an3l)
				(sylc ir_valCong anr (La1i eqid))))
		(theorem F bkS_beffGs ((bound u set) (V P class) (e c b a f q w set))
			#"f = ir_eSet e -> q = ir_pair c (ir_l3 b a w) -> wW V c64 b -> ir_val V P e c -> E. u (table_cell w a b u /\ ir_val V P e u) -> ir_effG V P f q"
			(mm1-proof
				(let* ((P (lambda (k) (if (= k 0) 'anl (list 'Lsyl 'anl (bks-ar k))))) (H (bks-ar 5)))
					(let*
						((E (lambda (k) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom (P k)))))
							(Q (lambda (k) (list 'Lsyl 'eqcom (P k)))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							`(exp
								(exp (exp (exp (orld (orrd (put (exp (put (exp (put (exp (put (exp (put (exp (iand (iand (iand (iand (mEqTrd (Lsyl an4l ,H) (sylc ir_pairEq (La1i mEqId) ,(E 4))) (mEqTrd (Lsyl an3lr ,H) (sylc ir_pairEq ,(E 3) (sylc ir_pairEq ,(E 2) (sylc ir_pairEq ,(E 1) (sylc ir_pairEq ,(E 0) (La1i mEqId))))))) (mpbid (Lsyl wWCong ,(Q 2)) (Lsyl anllr ,H))) (mpbid (sylc ir_valCong ,(Q 4) ,(Q 3)) (Lsyl anlr ,H))) (mpbid (Lmpd ,(Q 4) (Lmpd ,(Q 2) (Lmpd ,(Q 1) (Lsyl bkS_bcellExC ,(Q 0))))) (Lsyl anr ,H))))))))))))))))))))))))
		(theorem F bkS_bqInj ((c b a w2 set) (X I Hh class) (w set))
			#"ir_isSet X -> ir_isSet I -> ir_isSet Hh -> ir_pair c (ir_l3 b a w2) = ir_pair X (ir_l3 I Hh w) -> c = X /\ b = I /\ a = Hh /\ w2 =s w"
			(begin (define wS '(ir_pairIsSet ir_setIsSet ir_czIsSet))
				(define (l3S x y)
					(list 'sylc 'ir_pairIsSet x (list 'sylc 'ir_pairIsSet y (list 'La1i wS))))
				(define S1
					(list 'Lmpd 'anr
						(list 'Lmpd (l3S 'anllr 'anlr)
							(list 'Lmpd 'an3l (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_setIsSet (list 'ir_pairIsSet 'ir_setIsSet wS))) '(La1i (ir_pairInjC ir_setIsSet)))))))
				(define S2
					(list 'Lmpd (list 'Lsyl 'anr S1)
						(list 'Lmpd (list 'sylc 'ir_pairIsSet 'anlr (list 'La1i wS))
							(list 'Lmpd 'anllr (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_setIsSet wS)) '(La1i (ir_pairInjC ir_setIsSet)))))))
				(define S3
					(list 'Lmpd (list 'Lsyl 'anr S2)
						(list 'Lmpd (list 'La1i wS)
							(list 'Lmpd 'anlr (list 'Lmpd (list 'La1i wS) '(La1i (ir_pairInjC ir_setIsSet)))))))
				(define S4
					(list 'Lmpd (list 'Lsyl 'anr S3)
						'(La1i (ir_pairInjC ir_setIsSet ir_czIsSet ir_setIsSet ir_czIsSet))))
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'iand (list 'iand (list 'iand (list 'Lsyl 'anl S1) (list 'Lsyl 'anl S2)) (list 'Lsyl 'anl S3)) (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anl S4))))))))
		(theorem F bkS_beffR ((V class) (e c b a w f q d set))
			#"f = ir_eSet e -> q = ir_pair c (ir_l3 b a w) -> (ir_effR V f q d <-> table_update w a b c d)"
			(mm1-proof
				(let* ((P (lambda (k) (if (= k 0) 'anl (list 'Lsyl 'anl (bks-ar k))))) (H (bks-ar 5)))
					(let* ((E (lambda (k) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom (P k))))))
						(with-dummies (aux1)
							`(exp
								(bitrd (sem_orF (nexd (nexd (nexd (nexd (sem_nanl (sem_nanl (mtd (La1i (ir_pairNe1 ir_n1IsSet ir_setIsSet ir_n2IsSet ir_czIsSet ,(ir_numNe 1 2))) (exp (sylc ir_eqtr3 (Lsyl anl anl) anr)))))))))) (bitrd (sem_orFl (nexd (nexd (nexd (nexd (sem_nanl (sem_nanl (mtd (La1i (ir_pairNe1 ir_n1IsSet ir_setIsSet ir_czIsSet ir_czIsSet ir_sNeCz)) (exp (sylc ir_eqtr3 (Lsyl anl anl) anr)))))))))) (ibid (Lcom12 (!! eex e2 (!! eex c2 (!! eex b2 (!! eex a2 (!! eex w2 (Lcom12 (exp (Lmpd (Lmpd (sylc ir_eqtr3 (Lsyl anlr anr) (Lsyl anr anl)) (La1i (bkS_bqInj ir_setIsSet ir_setIsSet ir_setIsSet))) (exp (mpbid (bitrd (Lsyl bkS_btuCongW (Lsyl anr anr)) (bitrd (Lsyl bkS_btuCongH (Lsyl (bi1i mSetEq) (Lsyl anlr anr))) (bitrd (Lsyl bkS_btuCongI (Lsyl (bi1i mSetEq) (Lsyl anllr anr))) (Lsyl bkS_btuCongX (Lsyl (bi1i mSetEq) (Lsyl an3l anr)))))) (Lsyl anr (Lsyl anr anl))))))))))))) (exp (put (exp (put (exp (put (exp (put (exp (put (exp (iand (iand (mEqTrd (Lsyl anll ,H) (sylc ir_pairEq (La1i mEqId) ,(E 4))) (mEqTrd (Lsyl anlr ,H) (sylc ir_pairEq ,(E 3) (sylc ir_pairEq ,(E 2) (sylc ir_pairEq ,(E 1) (sylc ir_pairEq ,(E 0) (La1i mEqId))))))) (mpbird (bitrd (Lsyl bkS_btuCongW ,(P 0)) (bitrd (Lsyl bkS_btuCongH ,(P 1)) (bitrd (Lsyl bkS_btuCongI ,(P 2)) (Lsyl bkS_btuCongX ,(P 3))))) (Lsyl anr ,H)))))))))))))))))))))))
		(theorem F bkS_btuCongD ((s h i x d d2 set))
			#"d =s d2 -> (table_update s h i x d <-> table_update s h i x d2)"
			'(!! exeqd aux4 @ !! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux5 @ aneq2d opCongP))
		(theorem F bkS_bupdIff ((w h i x d u set))
			#"table_update w h i x d -> (table_update w h i x u <-> u =s d)"
			'(ibid (exp @ Lsyl eqcom (sylc bkS_bupdFun anl anr)) (exp @ mpbird (Lsyl bkS_btuCongD anr) anl)))
		# Value machine steps of an effect: the code phase and the consumer phase (after `bkS_drCode`, `bkS_drKop`)
		(theorem F bkS_beffEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_eff f a k = ir_eff F A K"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll @ sylc ir_pairEq anlr anr))
		(theorem F bkS_bkEffEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_pair a (ir_kEff f k) = ir_pair A (ir_kEff F K)"
			'(exp @ exp @ sylc ir_pairEq anlr @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll anr))
		(theorem F bkS_bkEffEq2 ((f k set) (F K class))
			#"f = F -> k = K -> ir_pair cz (ir_kEff f k) = ir_pair cz (ir_kEff F K)"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr))))
		(theorem F bkS_brCodeE
			((bound y c m n d set) (V P F A K class) (G R wff) (p b g w q s o set) (hF #"ir_isSet F")
				(hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kEff F K) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_eff F A K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(with-dummies (aux1 aux2 aux3)
				(begin (define XH '(Lsyl anl anll)) (define Xf '(Lsyl anr anll)) (define Xa 'anlr)
					(define Xk 'anr) (define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
					(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
					(define bop (list 'sylc 'bkS_deqR Hb (bkd-mp3 'bkS_beffEq Xf Xa Xk)))
					(define ceq
						(list 'sylc 'ir_eqtr '(Lsyl anr anr)
							(bkd-mp3 'bkS_bkEffEq (bkd-pth Xf 'anl) (bkd-pth Xa 'anl) (bkd-pth Xk 'anl))))
					(define hdet
						(list 'Lmpd ceq
							(list 'Lmpd '(Lsyl anl (Lsyl anll anr))
								(list 'Lsyl 'h (list 'iand (list 'iand (bkd-pth HG 'anl) '(Lsyl anr (Lsyl anll anr))) '(Lsyl anlr anr))))))
					`(exp
						(exp
							(exp
								(bkS_duse hF (exp (bkS_duse hA (exp (bkS_duse hK (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,(bkd-mp3 'ir_termEff Hs Hp bop)) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepEff Hs Hp bop))) (bkS_ddet4 ,hdet (La1i (bkS_dexCode (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_n1IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)))))))))))))))))))))
		(theorem F bkS_bexEq
			((bound u set) (G wff) (A B (wff u)) (C wff) (d0 set) (hA #"G -> (A <-> u =s d0)")
				(hB #"G -> u =s d0 -> (B <-> C)"))
			#"G -> (E. u (A /\ B) <-> C)"
			'(ibid
				(Lcom12 @ !! eex u @ Lcom12 @ exp @ mpbid (sylc hB anl (mpbid (anwl hA) (Lsyl anl anr)))
					(Lsyl anr anr))
				(exp @ mpi ax_6 @ !! eximd u @ exp @ iand (mpbird (Lsyl hA anll) anr)
					(mpbird (sylc hB anll anr) anlr))))
		(theorem F bkS_bstEx ((bound d z n set) (k g u set))
			#"E. d E. z E. n (zEmpty z /\ zEmpty n /\ ir_state z k g u n d)"
			'(ax_mp
				(ax_mp emptySet @ eximi @ mpi emptySet @ !! eximd n @ exp @ mpi ir_stateExists @ !! eximd
					d @ exp Lid) (Lsyl excom (eximi excom))))
		(theorem F bkS_brKEff
			((bound u z n d f bb set) (V P F K class) (G R wff) (p b g w q s o d0 set) (hF #"ir_isSet F")
				(hK #"ir_isSet K") (hg #"G -> f = F -> ir_effG V P f q")
				(hr #"G -> f = F -> (ir_effR V f q u <-> u =s d0)")
				(hn #"G -> zEmpty z -> zEmpty n -> bb = K -> ir_state z bb g d0 n d -> (ir_out V P d o <-> R)"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kEff F K) -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(begin (define XH '(Lsyl anl anl)) (define Xf '(Lsyl anr anl)) (define Xk 'anr)
				(define HG (bkd-pth 'anl 'anll XH)) (define Hp (bkd-pth 'anr 'anll XH))
				(define Hb (bkd-pth 'anlr XH)) (define Hs (bkd-pth 'anr XH))
				(define bop (list 'sylc 'bkS_deqR Hb (bkd-mp2 'bkS_bkEffEq2 Xf Xk)))
				(define hgX (list 'sylc 'hg HG Xf)) (define hrX (list 'sylc 'hr HG Xf))
				(define EG
					(list 'iand hgX
						(list 'mpi 'ax_6
							(list '!! 'eximd 'u (list 'exp (list 'mpbird (list 'anwl hrX) 'anr))))))
				(define TI (bkd-mp3 'ir_termKEff Hs Hp bop))
				(define NT
					(list 'mtd (list 'Lsyl 'notnot1 EG)
						(list 'exp (list 'Lsyl 'anl (list 'mpbid (list 'anwl TI) 'anr)))))
				(define HQ '(exp (!! exeqd z (!! exeqd n (aneq2d (Lsyl sem_stCw anr))))))
				(define HDET
					(list 'Lcom12
						(list '!! 'eex 'z
							(list '!! 'eex 'n (list 'Lcom12 (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'Lmpd (bkd-pth Xk 'anl) (list 'Lmpd '(Lsyl anlr anr) (list 'Lmpd '(Lsyl anll anr) (list 'Lsyl 'hn (bkd-pth HG 'anl))))))))))))
				`(exp
					(exp
						(exp
							(bkS_duse hF (exp (bkS_duse hK (exp (bitrd (La1i ir_outUnfold) (bitrd (Lsyl bior1 ,NT) (bitrd (exeqd (aneq1d ,(bkd-mp3 'ir_stepKEff Hs Hp bop))) (bitrd (exeqd (aneq1d (bitrd (Lsyl bian1 ,hgX) (bkS_bexEq ,hrX ,HQ)))) (bkS_ddet0 ,HDET (La1i bkS_bstEx)))))))))))))))
		# Source step of a table write
		(theorem F bkS_bcoreSet ((P class) (e x y y3 a b c d k t g w s z n s2 o set) (bound u set))
			#"((wW word_V c64 b /\ ir_val word_V P e c) /\ E. u (table_cell w a b u /\ ir_val word_V P e u)) /\ (((ir_look g x a /\ ir_look g y b) /\ ir_look g y3 c) /\ ((zEmpty z /\ zEmpty n) /\ (table_update w a b c d /\ ir_state z k g d n s2))) -> zEmpty z -> t = ir_eff (ir_eSet e) (ir_l3 x y y3) k -> ir_state z t g w n s -> (ir_out word_V P s o <-> ir_out word_V P s2 o)"
			(begin (define (T k) (list 'Lsyl k 'anl)) (define (L k) (list 'Lsyl k '(Lsyl anl anr)))
				(define (Z k) (list 'Lsyl k '(Lsyl anl (Lsyl anr anr))))
				(define (U k) (list 'Lsyl k '(Lsyl anr (Lsyl anr anr))))
				(define (at p H) (list 'Lsyl p H)) (define H4 '(Lsyl an5l anl))
				(define zn '(Lsyl an4lr anl)) (define zw '(Lsyl an3lr anl)) (define za '(Lsyl anllr anl))
				(define zb '(Lsyl anlr anl)) (define zc '(Lsyl anr anl))
				(define L3 (list 'Lmpd zb (list 'Lmpd za (list 'Lmpd zw (list 'Lsyl 'bkS_dl3 zn)))))
				(define MEQ
					(list 'mEqTrd (list 'Lsyl '(bi1i ir_pairOp) zc)
						(list 'sylc 'ir_pairEq '(La1i mEqId) L3)))
				(define HG
					(list 'exp
						(list 'Lmpd (at (T 'anr) H4)
							(list 'Lmpd (at (T 'anlr) H4) (list 'Lmpd (at (T 'anll) H4) (list 'Lmpd MEQ '(Lsyl bkS_beffGs anr)))))))
				(define HR
					(list 'exp
						(list 'bitrd (list 'Lmpd MEQ '(Lsyl bkS_beffR anr))
							(list 'Lsyl 'bkS_bupdIff (at (U 'anl) H4)))))
				(define Hn (list 'Lsyl 'an5l (bks-an 4)))
				(define HN
					(list 'exp
						(list 'exp
							(list 'exp (list 'exp (list 'Lmpd (at (U 'anr) Hn) (list 'Lmpd 'anr (list 'Lmpd (list 'sylc 'bkS_demptyEq (list 'Lsyl 'anr (bks-an 2)) (at (Z 'anr) Hn)) (list 'Lmpd '(La1i eqid) (list 'Lmpd '(La1i eqid) (list 'Lmpd '(Lsyl (bi1i mSetEq) (Lsyl anr anl)) (list 'Lsyl 'bkS_soutSt (list 'sylc 'bkS_demptyEq (list 'Lsyl 'anr (bks-an 3)) (at (Z 'anl) Hn))))))))))))))
				(define hF '(ir_pairIsSet ir_n1IsSet ir_setIsSet))
				(define hK1 (list 'ir_pairIsSet 'ir_n1IsSet (list 'ir_pairIsSet hF 'ir_setIsSet)))
				(define HL1 (list 'Lsyl 'bkS_slkEq (at (L 'anll) 'anll)))
				(define HL2 (list 'Lsyl 'bkS_slkEq (at (L 'anlr) (bks-an 3))))
				(define HL3 (list 'Lsyl 'bkS_slkEq (at (L 'anr) (bks-an 4))))
				(list '!! 'bkS_brCodeE 'y1 'c1 'm0 'n1 'd1 hF
					'(ir_pairIsSet ir_setIsSet
						(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet))) 'ir_setIsSet
					(list '!! 'bkS_drArg 'xa 'ca 'm1 'da 'ia 'ir_setIsSet
						'(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) hK1 HL1
						(list '!! 'bkS_drArg 'xb 'cb 'm2 'db 'ib 'ir_setIsSet
							'(ir_pairIsSet ir_setIsSet ir_czIsSet) hK1 HL2
							(list '!! 'bkS_drArg 'xc 'cc 'm3 'dc 'ic 'ir_setIsSet 'ir_czIsSet hK1 HL3 (list '!! 'bkS_brKEff 'u2 'z2 'n2 'd2 'f 'bb hF 'ir_setIsSet HG HR HN)))))))
		(theorem F bkS_srcSet ((P class) (e x y y3 a b c k t g w s z n set) (bound u d s2 o set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> ir_look g y3 c -> wW word_V c64 b -> ir_val word_V P e c -> E. u (table_cell w a b u /\ ir_val word_V P e u) -> t = ir_eff (ir_eSet e) (ir_l3 x y y3) k -> ir_state z t g w n s -> E. d E. s2 ((table_update w a b c d /\ ir_state z k g d n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o))"
			(mm1-proof
				(let* ((X (lambda (k) (list 'Lsyl 'anr (bks-an k)))))
					(refine
						`(exp
							(exp
								(exp (exp (exp (exp (exp (exp (exp (Lmpd (Lsyl (!! eex u (Lsyl (!! eex t2 (Lsyl table_updateExists anl)) anl)) ,(X 2)) (!! eximd d (exp (mpi ir_stateExists (!! eximd s2 (exp (iand (iand anlr anr) (!! iald o (Lmpd ,(X 2) (Lmpd ,(X 3) (Lmpd ,(bks-an 11) (Lsyl bkS_bcoreSet (iand (iand (iand ,(X 6) ,(X 5)) ,(X 4)) (iand (iand (iand ,(X 9) ,(X 8)) ,(X 7)) (iand (iand ,(bks-an 11) ,(X 10)) (iand anlr anr)))))))))))))))))))))))))))))))
