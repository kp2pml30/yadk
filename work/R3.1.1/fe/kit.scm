# Transpiled once from R3.1.1/fe/kit.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 fe kit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 fe vocab) F) R3.1.1/fe/vocab:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe))
	(export F fek_acc fek_n6 fek_n2 fek_no fek_no%m fek_case fek_cell fek_up fek_lay fek_rr)
	(begin
		(define F (unit "R3.1.1/fe/kit"))
		(import-unit F R3.1.1/fe/vocab:F)
		# Value written to table `H` has its element type
		(def F fe_wv ((P H X class)) wff
			#"((H = fe_hOS \/ H = fe_hK \/ H = fe_hN \/ H = fe_hB \/ H = fe_hF \/ H = fe_hU) /\ ws_w64 X) \/ ((H = fe_hC1 \/ H = fe_hC2) /\ fe_has P X fe_S0)")
		(theorem F pub fe_czMz () #"cz = mz"
			(fresh 'mEqId))
		(theorem F pub fe_c1Ms () #"c1 = ms mz"
			(fresh 'mEqId))
		(theorem F pub fe_c2Ms () #"c2 = ms (ms mz)"
			(fresh 'mEqId))
		(theorem F pub fe_reachRefl ((Pc class) (c set)) #"yReach Pc c c"
			'reachRefl)
		(theorem F pub fe_reachStep ((Pc class) (a b d set)) #"yReach Pc a b -> yStep Pc b d -> yReach Pc a d"
			'ir_reachSnoc)
		(theorem F pub fe_reachInv
			((bound a b set) (Pc X class) (c d set) (hc #"c ec. X")
				(h #"A. a A. b (a ec. X -> yStep Pc a b -> b ec. X)"))
			#"yReach Pc c d -> d ec. X"
			'(reachInd (eal @ eal h) hc))
		(theorem F pub fe_machRun ((V P class) (c o set))
			#"ir_valid P -> (yRun (ir_machine V P) c o <-> yRun (ir_den V P) c o)"
			'(syl5bb ir_machineRun bian1))
		(theorem F fek_xNotJ ((o r c set)) #"yX o r -> ~ yJc o c"
			(fresh '(!! eex w @ imp @ Lcom12 @ !! eex t @ Lcom12 @ syl5 anr tagNotJc)))
		(theorem F pub fe_goNotExit ((V X class) (o set) (C class)) #"fe_go o C -> ~ fe_exit V X o"
			(fresh '(!! eex c @ Lsyl (!! nexd r @ Lsyl (con3 anr) (Lcon2 fek_xNotJ)) anr)))
		(theorem F fek_xInj0 ((r s t u w v o set))
			#"(upair r r t /\ zOp w t o) -> (upair s s u /\ zOp v u o) -> r =s s"
			'(exp @ Lsyl (bi1i oridm) @ mpbid (Lsyl upAt anrl) @ sylc ax_9
				(Lsyl anr (sylc opInject anlr anrr)) (Lsyl upLeft anll)))
		(theorem F fek_xInj ((o r s set)) #"yX o r -> yX o s -> r =s s"
			(fresh
				'(!! eex w @ Lsyl (!! eex t @ Lcom12 @ !! eex v @ Lsyl (!! eex u @ Lcom12 fek_xInj0) anr) anr)))
		(theorem F pub fe_exitBits ((o set)) #"fe_exit word_V c1 o -> ~ fe_exit word_V cz o"
			(fresh
				'(!! eex r @ !! nexd s @ mtand (La1i (!! eal r word_lawBool))
					(iand anll (mpbid (Lsyl wNumCong (sylc fek_xInj anrr anlr)) anrl)))))
		(theorem F fek_jcI ((bound z set) (o d set)) #"zEmpty z -> zOp z d o -> yJc o d"
			'(exp (!! iex z)))
		(theorem F fek_jcEx ((bound o set) (d set)) #"E. o yJc o d"
			(fresh '(!! eex z (mpi (!! orderedPairExists o) @ !! eximd o fek_jcI) (!! emptySet z))))
		(theorem F fek_goJ ((o d set) (C class)) #"fe_go o C -> yJc o d -> d = C"
			(fresh '(!! eex e @ exp @ mEqTrd (Lsyl (bi2i mSetEq) (sylc yJcInj anr anlr)) anll)))
		(theorem F fek_goOf ((o d set) (C class)) #"d = C -> yJc o d -> fe_go o C"
			(fresh
				'(exp @ !! put e @ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anl anr))
					(mpbird (Lsyl yJcCong anl) (Lsyl anr anr)))))
		(theorem F pub fe_goFun ((o set) (C D class)) #"fe_go o C -> fe_go o D -> C = D"
			(fresh
				'(!! eex c @ Lcom12 @ !! eex d @ Lcom12 @ exp @ mEqTrd (Lsyl ir_eqcom anll) @ mEqTrd
					(Lsyl (bi2i mSetEq) (sylc yJcInj anlr anrr)) anrl)))
		(theorem F pub fe_stepGo
			((bound o set) (Pc C class) (c d set) (h #"A. o (yRun Pc c o <-> fe_go o C)"))
			#"yStep Pc c d <-> d = C"
			(fresh
				'(ibii (!! eex o @ sylc fek_goJ (Lsyl (bi1i (eal h)) anl) anr)
					(mpi (!! fek_jcEx o) @ !! eximd o @ exp @ iand
						(Lsyl (bi2i (eal h)) (sylc fek_goOf anl anr)) anr))))
		(theorem F pub fe_stepExit
			((bound o set) (V Pc X class) (c d set) (h #"A. o (yRun Pc c o <-> fe_exit V X o)"))
			#"~ yStep Pc c d"
			(fresh '(!! nexi o @ mpbir notan2 @ Lsyl (!! eex r @ Lsyl fek_xNotJ anr) (bi1i (eal h)))))
		(theorem F fek_goNotU ((o set) (C class)) #"fe_go o C -> ~ yU o"
			(fresh '(!! eex e @ Lsyl yJcNotU anr)))
		(theorem F pub fe_okGo
			((bound o set) (Pc D C class) (c set) (hd #"yHas D c") (hc #"ws_isSet C")
				(h #"A. o (yRun Pc c o <-> fe_go o C)"))
			#"~ yBad Pc D c"
			(fresh
				'(mpbir notor @ iani
					(mpbir notor @ iani (notnot1 hd)
						(!! nexi o @ mpbir notan2 @ Lsyl fek_goNotU (bi1i (eal h))))
					(notnot1 (!! eex a (mpi (!! fek_jcEx o) @ !! eximd o @ syl6 (bi2i (eal h)) fek_goOf) hc)))))
		(theorem F fek_numEqL ((V N L M class) (x set)) #"L = M -> (wNum V N L x <-> wNum V N M x)"
			(fresh '(!! exeqd l @ aneq1d ir_eqeq2)))
		(theorem F fek_numEx ((bound r set) (X class)) #"X = c1 \/ X = cz -> E. r wNum word_V c1 X r"
			(fresh
				'(eori (mpi (anli word_lawNum1U) @ !! eximd r @ bi2d fek_numEqL)
					(mpi (anli word_lawNum1Z) @ !! eximd r @ bi2d fek_numEqL))))
		(theorem F fek_t1I ((bound z set) (w set)) #"zEmpty z -> upair z z w -> yT1 w"
			'(exp (!! iex z)))
		(theorem F fek_t1Ex ((bound w set)) #"E. w yT1 w"
			(fresh '(!! eex z (mpi (!! pairExists w) @ !! eximd w fek_t1I) (!! emptySet z))))
		(theorem F fek_xI ((bound w t set) (o r set)) #"yT1 w -> upair r r t -> zOp w t o -> yX o r"
			'(exp @ exp @ Lsyl (!! iex w) @ iand anll (Lsyl (!! iex t) (iand anlr anr))))
		(theorem F fek_xEx ((bound o set) (r set)) #"E. o yX o r"
			(fresh
				'(!! eex w
					(!! eex t (Lcom12 @ exp @ mpi (!! orderedPairExists o) @ !! eximd o @ imp fek_xI)
						(!! pairExists t)) fek_t1Ex)))
		(theorem F pub fe_okExit
			((bound o set) (Pc D X class) (c set) (hd #"yHas D c") (hx #"X = c1 \/ X = cz")
				(h #"A. o (yRun Pc c o <-> fe_exit word_V X o)"))
			#"~ yBad Pc D c"
			(fresh
				'(mpbir notor @ iani
					(mpbir notor @ iani (notnot1 hd)
						(!! nexi o @ mpbir notan2 @ Lsyl
							(!! eex r @ Lsyl (Lsyl anl (! yXGood y _ _ #"T.")) anr) (bi1i (eal h))))
					(notnot1
						(!! eex r (mpi (!! fek_xEx o) @ !! eximd o @ syl6 (bi2i (eal h)) @ exp (!! iex r))
							(fek_numEx hx))))))
		(theorem F fek_elEq ((A B P class)) #"A = B -> (A e. P <-> B e. P)"
			(fresh '(!! exeqd y @ aneq1d ir_eqeq2)))
		(theorem F fek_hasDom ((P C S class) (v set)) #"ws_isSet S -> v = C -> fe_has P C S -> v ec. ir_dom P"
			(fresh
				'(exp @ exp @ !! ir_use s anll @ mpbird (La1i ir_domMem) @ Lsyl (!! iex s) @ mpbird
					(!! exeqd b @ Lsyl fek_elEq @ sylc ir_pairEq (Lsyl anlr anl)
						(sylc ir_pairEq anr (La1i mEqId))) (Lsyl anr anl))))
		# `ws_isSet S` is needed: for a proper class `S`, `ir_block C S b` is a set that no `ir_dom` entry decodes
		(theorem F pub fe_cfgHas ((P C S E class) (c set))
			#"ws_isSet S -> ws_isSet C -> ws_isSet E -> c = ir_pair C E -> fe_has P C S -> yHas (ir_dom P) c"
			(fresh
				'(exp @ exp @ exp @ exp @ Lmpd (Lmpd anlr (sylc ir_pairOpC an3lr anllr)) @ !! eximd v @ !!
					eximd e @ exp @ iand anrr
					(Lmpd (Lsyl anr anl) (sylc fek_hasDom (Lsyl an4l anl) (Lsyl anll anr))))))
		(theorem F fek_atFun ((g h v u set)) #"state_at g h v -> state_at g h u -> u =s v"
			(fresh
				'(exp @ Lmpd (Lsyl anl anr) @ Lsyl (!! get y @ bi1d @ imeqd byteValueCong eqeq1)
					(Lsyl anr anl))))
		(theorem F fek_atIff ((g h v n set)) #"state_at g h v -> (state_at g h n <-> n =s v)"
			'(ibid fek_atFun (Lcom12 @ bi2d state_atCongM)))
		(theorem F fek_tabOf ((a b s g n set)) #"zOp a b s -> (state_table s g n <-> state_at b g n)"
			(fresh
				'(ibid
					(Lcom12 @ !! eex a2 @ !! eex b2 @ exp @ mpbid
						(Lsyl state_atCongG (Lsyl anr (sylc opInject anll anr))) anlr) table_bankFrom)))
		(theorem F fek_tabFun ((s h m m2 set)) #"state_table s h m -> state_table s h m2 -> m2 =s m"
			(fresh
				'(!! eex g @ !! eex t @ Lcom12 @ !! eex g2 @ !! eex t2 @ exp @ sylc fek_atFun anrr
					(mpbid (Lsyl state_atCongG (Lsyl anr (sylc opInject anll anrl))) anlr))))
		(theorem F fek_cellFun ((s h i x y set)) #"table_cell s h i x -> table_cell s h i y -> y =s x"
			(fresh
				'(!! eex t @ Lcom12 @ !! eex t2 @ exp @ sylc fek_atFun anrr
					(mpbid (Lsyl state_atCongG (sylc fek_tabFun anrl anll)) anlr))))
		(theorem F fek_tabCongH ((s h h2 m set)) #"h =s h2 -> (state_table s h m <-> state_table s h2 m)"
			(fresh '(!! exeqd g @ !! exeqd t @ aneq2d state_atCongH)))
		(theorem F fek_cellCong ((s h i x h2 i2 set))
			#"h =s h2 -> i =s i2 -> (table_cell s h i x <-> table_cell s h2 i2 x)"
			(fresh '(exp @ !! exeqd t @ aneqd (Lsyl fek_tabCongH anl) (Lsyl state_atCongH anr))))
		(theorem F fek_cellCongX ((s h i x x2 set)) #"x =s x2 -> (table_cell s h i x <-> table_cell s h i x2)"
			(fresh '(!! exeqd t @ aneq2d state_atCongM)))
		(theorem F fek_cellAt ((s a b h m j y set))
			#"zOp a b s -> state_at b h m -> (table_cell s h j y <-> state_at m j y)"
			(fresh
				'(exp @ bitrd (!! exeqd n @ aneq1d @ bitrd (Lsyl fek_tabOf anl) (Lsyl fek_atIff anr))
					(La1i @ ibii (!! eex n @ mpbid (Lsyl state_atCongG anl) anr)
						(!! put n @ exp @ iand anl (mpbird (Lsyl state_atCongG anl) anr))))))
		(theorem F fek_memOther ((m k x m2 j u t set))
			#"graph_put m k x m2 -> ~ j =s k -> zOp j u t -> (t es. m2 <-> t es. m)"
			(fresh
				'(!! eex f @ !! eex p @ exp @ exp @ bitrd (Lsyl insertAt (Lsyl anr anll)) @ bitrd
					(Lsyl bior2 @ mtd anlr @ exp @ Lsyl anl @ sylc opInject
						(mpbid (Lsyl opCongP anr) (Lsyl anr anl)) (Lsyl (Lsyl anlr anll) anl)) @ bitrd
					(Lsyl graph_cutAt (Lsyl anll anll))
					(Lsyl bian2 @ !! nexd v @ mtd anlr (exp @ Lsyl anl (sylc opInject (Lsyl anr anl) anr))))))
		(theorem F fek_byteOther ((m k x m2 j u set))
			#"graph_put m k x m2 -> ~ j =s k -> (yByte m2 j u <-> yByte m j u)"
			(fresh '(exp @ !! exeqd t @ aneq2da @ imp @ imp fek_memOther)))
		(theorem F fek_putOther ((m k x m2 j y set))
			#"graph_put m k x m2 -> ~ j =s k -> (state_at m2 j y <-> state_at m j y)"
			(fresh '(exp @ aneqd (imp fek_byteOther) (!! aleqd u @ imeq1d @ imp fek_byteOther))))
		(theorem F fek_updSame ((w h i x d y set))
			#"table_update w h i x d -> (table_cell d h i y <-> y =s x)"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ bitrd
					(sylc fek_cellAt anr (Lsyl graph_putAt anlr)) (Lsyl fek_atIff (Lsyl graph_putAt anllr)))))
		(theorem F fek_updI ((w h i x d g j y set))
			#"table_update w h i x d -> g =s h -> ~ j =s i -> (table_cell d g j y <-> table_cell w g j y)"
			(fresh
				'(!! eex g0 @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ exp @ exp @ bitr4d
					(bitrd (sylc fek_cellCong anlr eqidd) @ bitrd
						(Lsyl (sylc fek_cellAt anr (Lsyl graph_putAt anlr)) anll)
						(sylc fek_putOther (Lsyl anllr anll) anr))
					(bitrd (sylc fek_cellCong anlr eqidd) (Lsyl (sylc fek_cellAt an4l an3lr) anll)))))
		(theorem F fek_updT ((w h i x d g j y set))
			#"table_update w h i x d -> ~ g =s h -> (table_cell d g j y <-> table_cell w g j y)"
			(fresh
				'(!! eex g0 @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ exp @ !! exeqd n @ aneq1d @ bitrd
					(Lsyl fek_tabOf (Lsyl anr anl)) @ bitr4d (sylc fek_putOther (Lsyl anlr anl) anr)
					(Lsyl fek_tabOf (Lsyl an4l anl)))))
		(theorem F fek_cellOff ((w h i x d g j y set))
			#"table_update w h i x d -> ~ (g =s h /\ j =s i) -> (table_cell d g j y <-> table_cell w g j y)"
			'(exp @ casesd
				(exp @ Lmpd (mtd (Lsyl anr anl) (exp @ iand (Lsyl anr anl) anr)) (sylc fek_updI anll anr))
				(exp @ sylc fek_updT anll anr)))
		(theorem F pub fe_upSame ((w d set) (H I X Y class)) #"fe_up w H I X d -> (fe_cl d H I Y <-> Y = X)"
			(fresh
				'(!! eex h @ !! eex i @ !! eex x @ ibid
					(Lcom12 @ !! eex h2 @ !! eex i2 @ !! eex y @ Lcom12 @ exp @ mEqTrd
						(Lsyl ir_eqcom (Lsyl anlr anr)) @ mEqTrd
						(Lsyl (bi2i mSetEq) @ mpbid (Lsyl fek_updSame (Lsyl anr anl)) @ mpbid
							(sylc fek_cellCong
								(Lsyl (bi1i mSetEq) (sylc ir_eqtr4 (Lsyl an3l anr) (Lsyl an3l anl)))
								(Lsyl (bi1i mSetEq) (sylc ir_eqtr4 (Lsyl anllr anr) (Lsyl anllr anl))))
							(Lsyl anr anr)) (Lsyl anlr anl))
					(exp @ Lsyl (!! iex h) @ Lsyl (!! iex i) @ Lsyl (!! iex x) @ iand
						(iand (iand (Lsyl an3l anl) (Lsyl anllr anl)) (sylc ir_eqtr4 (Lsyl anlr anl) anr))
						(Lsyl table_readAfterSet (Lsyl anr anl))))))
		(theorem F pub fe_upOther ((w d set) (H I X J Y class))
			#"fe_up w H I X d -> ~ J = I -> (fe_cl d H J Y <-> fe_cl w H J Y)"
			(fresh
				'(!! eex h @ !! eex i @ !! eex x @ exp @ !! exeqd h2 @ !! exeqd j @ !! exeqd y @ aneq2da @
					Lmpd
					(mtd anlr @ exp @ sylc ir_eqtr3 (Lsyl anlr (Lsyl anr anl))
						(sylc ir_eqtr (Lsyl (bi2i mSetEq) anr) (Lsyl anllr (Lsyl anll anl)))) @ sylc fek_updI
					(Lsyl anr anll) (Lsyl (bi1i mSetEq) (sylc ir_eqtr4 (Lsyl anll anr) (Lsyl an3l anll))))))
		(theorem F pub fe_upOtherT ((w d set) (H I X G J Y class))
			#"fe_up w H I X d -> ~ G = H -> (fe_cl d G J Y <-> fe_cl w G J Y)"
			(fresh
				'(!! eex h @ !! eex i @ !! eex x @ exp @ !! exeqd g @ !! exeqd j @ !! exeqd y @ aneq2da @ Lmpd
					(mtd anlr @ exp @ sylc ir_eqtr3 (Lsyl anll (Lsyl anr anl))
						(sylc ir_eqtr (Lsyl (bi2i mSetEq) anr) (Lsyl an3l (Lsyl anll anl)))) @ Lsyl fek_updT
					(Lsyl anr anll))))
		(theorem F pub fe_clFun ((w set) (H I X Y class)) #"fe_cl w H I X -> fe_cl w H I Y -> X = Y"
			(fresh
				'(!! eex h @ !! eex i @ !! eex x @ Lcom12 @ !! eex h2 @ !! eex i2 @ !! eex y @ exp @ mEqTrd
					(Lsyl ir_eqcom (Lsyl anlr anr)) @ mEqTrd
					(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ sylc fek_cellFun (Lsyl anr anr) @ mpbid
						(sylc fek_cellCong
							(Lsyl (bi1i mSetEq) (sylc ir_eqtr4 (Lsyl an3l anl) (Lsyl an3l anr)))
							(Lsyl (bi1i mSetEq) (sylc ir_eqtr4 (Lsyl anllr anl) (Lsyl anllr anr))))
						(Lsyl anr anl)) (Lsyl anlr anl))))
		(theorem F fek_cellsUp ((bound j y set) (w h i x d g t set) (V P class))
			#"table_update w h i x d -> (g =s h -> ir_val V P t x) -> A. j (wW V c64 j -> E. y (table_cell w g j y /\ ir_val V P t y)) -> A. j (wW V c64 j -> E. y (table_cell d g j y /\ ir_val V P t y))"
			(fresh
				'(exp @ !! alimd j @ exp @ exp @ casesda
					(Lsyl (!! put y @ bi2d @ aneqd fek_cellCongX (sylc ir_valCong eqidd Lid)) @ iand
						(mpbird (sylc fek_cellCong (Lsyl anl anr) (Lsyl anr anr))
							(Lsyl table_readAfterSet (Lsyl anl an3l))) (Lmpd (Lsyl anl anr) (Lsyl anr an3l)))
					(Lmpd (Lmpd anlr anllr)
						(Lsyl (!! eximd y @ anim1d @ bi2d @ imp fek_cellOff) (iand (Lsyl anl an3l) anr))))))
		(theorem F fek_cellsI ((bound j y g t set) (w set) (V P G E class))
			#"(g = G /\ t = E) /\ A. j (wW V c64 j -> E. y (table_cell w g j y /\ ir_val V P t y)) -> fe_cells V P G E w"
			'(Lsyl (!! iex g) (!! iex t)))
		(theorem F fek_ceqS ((a t set) (E class)) #"a =s t -> (a = E <-> t = E)"
			'(Lsyl ir_eqeq1 (bi2i mSetEq)))
		(theorem F fek_hvAt ((bound a b set) (V P E X class) (t x set))
			#"A. a A. b (a = E -> b = X -> ir_val V P a b) -> t = E -> x = X -> ir_val V P t x"
			'(Lsyl (!! get b @ bi1d @ imeq2d @ imeqd fek_ceqS (sylc ir_valCong eqidd Lid)) @ !! get a @ bi1d @
				!! aleqd b @ imeqd fek_ceqS (imeq2d (sylc ir_valCong Lid eqidd))))
		(theorem F fek_cellsUpC ((bound a b set) (w d set) (V P G E H I X class))
			#"fe_up w H I X d -> fe_cells V P G E w -> (G = H -> A. a A. b (a = E -> b = X -> ir_val V P a b)) -> fe_cells V P G E d"
			(fresh
				'(!! eex h @ !! eex i @ !! eex x @ Lcom12 @ !! eex g @ !! eex t @ Lcom12 @ exp @ exp @ Lsyl
					fek_cellsI @ iand (Lsyl anl anlr) @ Lmpd (Lsyl anr anlr) @ sylc fek_cellsUp
					(Lsyl anr anll) @ exp @ Lmpd (Lsyl (Lsyl anlr anll) anl) @ Lmpd
					(Lsyl (Lsyl anlr anlr) anl) @ Lsyl fek_hvAt @ Lmpd
					(mEqTrd (Lsyl ir_eqcom (Lsyl (Lsyl anll anlr) anl))
						(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl (Lsyl an3l anll) anl))) (Lsyl anr anl))))
		(theorem F fek_natAt ((X class) (x set)) #"pNat X -> x = X -> finiteNat x"
			(fresh
				'(!! eex n @ exp @ mpbid
					(Lsyl finiteCEq @ Lsyl (bi1i mSetEq) (sylc ir_eqtr4 (Lsyl anr anl) anr)) (Lsyl anl anl))))
		(theorem F fek_w64At ((X class) (x set)) #"ws_w64 X -> x = X -> wW word_V c64 x"
			'(exp @ mpbird (La1i word_W64) @ iand (sylc fek_natAt (Lsyl anl anl) anr)
				(mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))))
		(theorem F fek_v64 ((bound a b set) (P X class))
			#"ws_w64 X -> A. a A. b (a = ir_tWord ir_w64 -> b = X -> ir_val word_V P a b)"
			'(!! iald a @ !! iald b @ exp @ exp @ mpbird (Lsyl ir_valW64 anlr) (sylc fek_w64At anll anr)))
		(theorem F fek_twSet () #"ir_isSet (ir_tWord ir_w64)"
			'(ir_pairIsSet ir_czIsSet ir_n2IsSet))
		(theorem F fek_S0Set () #"ir_isSet fe_S0"
			'(ir_pairIsSet fek_twSet @ ir_pairIsSet fek_twSet @ ir_pairIsSet fek_twSet @ ir_pairIsSet
				fek_twSet ir_czIsSet))
		(theorem F fek_vCode ((bound a b set) (V P X class))
			#"fe_has P X fe_S0 -> A. a A. b (a = ir_tCode fe_S0 -> b = X -> ir_val V P a b)"
			(fresh
				'(!! iald a @ !! iald b @ exp @ exp @ mpbird (sylc ir_valCode (La1i fek_S0Set) anlr) @ mpbird
					(Lsyl (!! exeqd c @ Lsyl fek_elEq @ sylc ir_pairEq Lid (La1i mEqId)) anr) anll)))
		(theorem F fek_ne1 ((G A H class) (h #"~ G = A")) #"H = A -> ~ G = H"
			'(Lmpd (La1i h) (con3d (Lcom12 ir_eqtr))))
		(theorem F fek_ne2 ((G A B H class) (h1 #"~ G = A") (h2 #"~ G = B")) #"H = A \/ H = B -> ~ G = H"
			'(eori (fek_ne1 h1) (fek_ne1 h2)))
		(theorem F fek_ne6
			((G A B C D E F H class) (h1 #"~ G = A") (h2 #"~ G = B") (h3 #"~ G = C") (h4 #"~ G = D")
				(h5 #"~ G = E") (h6 #"~ G = F"))
			#"H = A \/ H = B \/ H = C \/ H = D \/ H = E \/ H = F -> ~ G = H"
			'(eori
				(eori (eori (eori (eori (fek_ne1 h1) (fek_ne1 h2)) (fek_ne1 h3)) (fek_ne1 h4)) (fek_ne1 h5))
				(fek_ne1 h6)))
		(theorem F fek_cellsInst ((bound i x y set) (V P class) (w h t n set))
			#"A. i (wW V c64 i -> E. x (table_cell w h i x /\ ir_val V P t x)) -> wW V c64 n -> E. y (table_cell w h n y /\ ir_val V P t y)"
			'(syl6 (!! eex x @ !! put y @ bi2d @ aneqd fek_cellCongX (sylc ir_valCong eqidd Lid)) @ !! get i @
				bi1d @ imeqd wWCong (!! exeqd x @ aneq1d (sylc fek_cellCong eqidd Lid))))
		(theorem F fek_ltS ((i n set) (B class)) #"i =s n -> (paLT i B <-> paLT n B)"
			'(Lsyl word_ltCongL (bi2i mSetEq)))
		(theorem F fek_bitsInst ((bound i x set) (V B class) (w g n y set))
			#"A. i A. x (wW V c64 i -> table_cell w g i x -> (paLT i B -> wNum V c1 c1 x) /\ (~ paLT i B -> wNum V c1 cz x)) -> wW V c64 n -> table_cell w g n y -> (paLT n B -> wNum V c1 c1 y) /\ (~ paLT n B -> wNum V c1 cz y)"
			'(Lsyl
				(!! get x @ bi1d @ imeq2d @ imeqd fek_cellCongX (aneqd (imeq2d wNumCong) (imeq2d wNumCong))) @
				!! get i @ bi1d @ !! aleqd x @ imeqd wWCong @ imeqd (sylc fek_cellCong eqidd Lid) @ aneqd
				(imeq1d fek_ltS) (imeq1d (noteqd fek_ltS))))
		(theorem F fek_bitsI ((bound i x g set) (w set) (V B class))
			#"g = fe_hBT -> A. i A. x (wW V c64 i -> table_cell w g i x -> (paLT i B -> wNum V c1 c1 x) /\ (~ paLT i B -> wNum V c1 cz x)) -> fe_bits V B w"
			'(exp (!! iex g)))
		(theorem F fek_offAll ((bound i x set) (w h i0 x0 d g set))
			#"table_update w h i0 x0 d -> ~ g =s h -> A. i A. x (table_cell d g i x <-> table_cell w g i x)"
			'(exp @ !! iald i @ !! iald x @ imp fek_updT))
		(theorem F fek_bitsMono ((bound i x set) (V B class) (w d g set))
			#"A. i A. x (table_cell d g i x <-> table_cell w g i x) -> A. i A. x (wW V c64 i -> table_cell w g i x -> (paLT i B -> wNum V c1 c1 x) /\ (~ paLT i B -> wNum V c1 cz x)) -> A. i A. x (wW V c64 i -> table_cell d g i x -> (paLT i B -> wNum V c1 c1 x) /\ (~ paLT i B -> wNum V c1 cz x))"
			'(!! al2imi i @ !! al2imi x @ imim2d @ imim1d @ bi1d Lid))
		# Accessor of conjunct `k` of `fe_full`, its nine handles numbered as their tables
		(define (fek_acc k)
			(nth k '((Lsyl an6l (Lsyl anl anl)) (Lsyl an6lr anl) an6lr an5lr an4lr an3lr anllr anlr anr)))
		(define (fek_n6 k)
			(list 'fek_ne6 (ir_numNe k 0) (ir_numNe k 1) (ir_numNe k 2) (ir_numNe k 3) (ir_numNe k 4)
				(ir_numNe k 5)))
		(define (fek_n2 k) (list 'fek_ne2 (ir_numNe k 6) (ir_numNe k 7)))
		(define (fek_no k f) (list 'Lsyl 'absurd (list 'Lsyl (f k) 'anl)))
		(define (fek_no%m k f)
			(mm1-lazy
				(tac-bind (tac-bind (mm1-call f k) (lambda (%v1) (tac-return (list 'Lsyl %v1 'anl))))
					(lambda (%v2) (tac-return (list 'Lsyl 'absurd %v2))))))
		(define (fek_case k)
			(if (< k 6) (list 'eori '(Lsyl ax_1 (Lsyl fek_v64 anr)) (fek_no k fek_n2))
				(if (< k 8) (list 'eori (fek_no k fek_n6) '(Lsyl ax_1 (Lsyl fek_vCode anr)))
					(list 'eori (fek_no k fek_n6) (fek_no k fek_n2)))))
		(define (fek_cell k)
			(list 'Lmpd (list 'Lsyl (fek_case k) 'anr)
				(list 'sylc 'fek_cellsUpC 'anllr (list 'Lsyl (fek_acc k) 'an3l))))
		# `G -> L` for layer `L` of `G = G0 /\ L1 /\ ... /\ Ln`, counted from the right
		(define (fek_up k) (if (= k 0) 'Lid (list 'Lsyl (fek_up (- k 1)) 'anl)))
		(define (fek_lay k) (list 'Lsyl 'anr (fek_up k)))
		# In `fe_bitsRead`: the budget bit at index `n` read from the cell `x`
		(define fek_rr
			(list 'Lmpd
				(list 'mpbid
					(list 'sylc 'fek_cellCong
						(list 'Lsyl '(bi1i mSetEq)
							(list 'sylc 'ir_eqtr4 (list 'Lsyl 'anll (fek_lay 2)) (list 'Lsyl 'anl (fek_lay 0))))
						'eqidd) (list 'Lsyl 'anl (fek_lay 1)))
				(list 'Lmpd (list 'sylc 'fek_w64At (list 'Lsyl 'anr (fek_up 4)) (list 'Lsyl 'anr (fek_lay 3)))
					(list 'Lsyl 'fek_bitsInst (list 'Lsyl 'anr (fek_lay 0))))))
		(theorem F pub fe_upFull ((w d set) (P H I X class))
			#"fe_full word_V P w -> fe_up w H I X d -> ws_w64 I -> fe_wv P H X -> fe_full word_V P d"
			(fresh
				(list 'exp
					(list 'exp
						(list 'exp
							(foldl '(1 2 3 4 5 6 7 8) (fek_cell 0)
								(lambda (acc k) (list 'iand acc (fek_cell k)))))))))
		(theorem F pub fe_upBits ((w d set) (B H I X class))
			#"fe_bits word_V B w -> fe_up w H I X d -> ~ H = fe_hBT -> fe_bits word_V B d"
			(fresh
				'(!! eex g @ Lcom12 @ !! eex hu @ !! eex iu @ !! eex xu @ exp @ exp @ sylc fek_bitsI
					(Lsyl anl anlr) @ sylc fek_bitsMono
					(sylc fek_offAll (Lsyl anr anll) @ mtd anr @ exp @ mEqTrd
						(Lsyl ir_eqcom (Lsyl (Lsyl an3l anll) anl))
						(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl eqcom anr)) (Lsyl (Lsyl anl anlr) anl)))
					(Lsyl anr anlr))))
		(theorem F fek_use2
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ Lcom12 @ exp h))
		(theorem F pub fe_bitsRead ((w set) (P B I class))
			#"fe_world word_V P B w -> ws_w64 I -> (paLT I B -> fe_cl w fe_hBT I c1) /\ (~ paLT I B -> fe_cl w fe_hBT I cz)"
			(fresh
				`(exp @ !! ir_use n (Lsyl anl anr) @ !! fek_use2 h t (Lsyl anr (Lsyl anl (Lsyl anl anl))) @ !!
					ir_use xv
					(Lmpd (sylc fek_w64At (Lsyl anr (Lsyl anl anl)) (Lsyl anrr anl))
						(Lsyl fek_cellsInst (Lsyl anr anr))) @ !! ir_use g
					(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))) @ iand
					(exp @ Lsyl (!! iex h) @ Lsyl (!! iex n) @ Lsyl (!! iex xv) @ iand
						(iand (iand (Lsyl (Lsyl anll ,(fek_lay 2)) anl) (Lsyl (Lsyl anr ,(fek_lay 3)) anl))
							(Lsyl anr @ Lsyl (bi1i word_Num1) @ Lmpd
								(mpbird (Lsyl word_ltCongL (Lsyl (Lsyl anr ,(fek_lay 3)) anl)) anr) @ Lsyl anl
								@ Lsyl ,fek_rr anl)) (Lsyl (Lsyl anl ,(fek_lay 1)) anl))
					(exp @ Lsyl (!! iex h) @ Lsyl (!! iex n) @ Lsyl (!! iex xv) @ iand
						(iand (iand (Lsyl (Lsyl anll ,(fek_lay 2)) anl) (Lsyl (Lsyl anr ,(fek_lay 3)) anl))
							(Lsyl anr @ Lsyl (bi1i word_Num1) @ Lmpd
								(mtbird (Lsyl word_ltCongL (Lsyl (Lsyl anr ,(fek_lay 3)) anl)) anr) @ Lsyl anr
								@ Lsyl ,fek_rr anl)) (Lsyl (Lsyl anl ,(fek_lay 1)) anl)))))))
