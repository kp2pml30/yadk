# Transpiled once from R2.3.4/yair/cmpEval.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any cmpEval)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any cmpDen) F) model/yair/any/cmpDen:)
		(prefix (only (model yair any wordCmp) F) model/yair/any/wordCmp:)
		(only (model yair any sumDen) fS law))
	(export F)
	(begin
		(define F (unit "model/yair/any/cmpEval"))
		(import-unit F model/yair/any/cmpDen:F)
		(import-unit F model/yair/any/wordCmp:F)
		(theorem F ce_res
			((bound x set) (o set) (H G Z wff) (R K (wff x)) (hg #"H -> G") (he #"H -> E. x R")
				(hk #"H /\ R -> (K <-> Z)"))
			#"H -> (yRes o G x R K <-> Z)"
			'(bitrd (sem_orF @ Lsyl (con3 anl) @ Lsyl notnot1 @ iand hg he) @ bitrd (sem_anTl hg) @ bitrd
				(exeqd @ aneq2da hk) @ bitrd (La1i den_exAnc2) (sem_anTl he)))
		# Literals of the example as numbers: `1` and `257`
		(theorem F ce_nat1 () #"pNat (Tb1 mz)"
			'word_tcOneNat)
		(theorem F ce_nat257 () #"pNat (Tb1 u80)"
			'(gd1 tu80))
		(theorem F ce_lt1w64 () #"paLT (Tb1 mz) word_mod64"
			'(ordTrans ce_nat1 word_tcOneLt word_bound256w64))
		(theorem F ce_lt1to257 () #"paLT (Tb1 mz) (Tb1 u80)"
			'(ordTrans ce_nat1 word_tcOneLt (ordLtSuccSelf tu100)))
		(theorem F ce_below ((A M class) (x set) (hn #"pNat A") (hl #"paLT A M")) #"x = A -> word_below M x"
			'(iand (mpi hn word_tcFin) (mpbiri hl word_ltCongL)))
		(theorem F ce_w64one ((x set)) #"x = Tb1 mz -> wW word_V c64 x"
			'(sylibr word_W64 @ ce_below ce_nat1 ce_lt1w64))
		(theorem F ce_w8one ((x set)) #"x = Tb1 mz -> wW word_V c8 x"
			'(sylibr word_W8 @ ce_below ce_nat1 word_tcOneLt))
		(theorem F ce_w64lit ((x set)) #"x = Tb1 u80 -> wW word_V c64 x"
			'(sylibr word_W64 @ ce_below ce_nat257 word_tc257))
		(theorem F ce_lt ((a b set)) #"a = Tb1 mz /\ b = Tb1 u80 -> wLt word_V c64 a b"
			'(sylibr word_Lt64 @ iand
				(iand (Lsyl (ce_below ce_nat1 ce_lt1w64) anl) (Lsyl (ce_below ce_nat257 word_tc257) anr))
				(mpbird (Lsyl word_ltCongL anl) @ mpbird (Lsyl ordLtCongR anr) (La1i ce_lt1to257))))
		(theorem F ce_num11 ((hL #"sumLaws word_V")) #"wLawNum word_V c1 c1"
			(law 15))
		(theorem F ce_one ((x y set)) #"wNum word_V c1 c1 x -> wNum word_V c1 c1 y -> x =s y"
			'(exp @ sylib mSetEq @ sylc ir_eqtr (Lsyl (bi1i (word_tcBit word_tag1Nat word_bound1w1)) anl)
				(Lsyl ir_eqcom @ Lsyl (bi1i (word_tcBit word_tag1Nat word_bound1w1)) anr)))
		# The exit code is the 1-bit word 1, whichever representative of it is named
		(theorem F ce_exitOne ((bound v set) (o c set))
			#"wNum word_V c1 c1 c -> (yExit word_V o c <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ibid
				(exp @ !! put v
					(exp @ iand (mpbird (Lsyl wNumCong anl) (Lsyl anl anr))
						(mpbird (Lsyl den_exitCong anl) (Lsyl anr anr))))
				(Lcom12 @ !! eex v @ exp @ mpbid (Lsyl den_exitCong @ sylc ce_one (Lsyl anl anl) anr)
					(Lsyl anr anl))))
		(theorem F ce_L3 ((bound v cv set) (o yv xv set))
			#"yv = Tb1 mz /\ xv = Tb1 u80 -> (yRes o (wW word_V c64 yv /\ wW word_V c64 xv) cv ((wLt word_V c64 yv xv /\ wNum word_V c1 c1 cv \/ ~ wLt word_V c64 yv xv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res (iand (Lsyl ce_w64one anl) (Lsyl ce_w64lit anr))
				(Lmpd (La1i @ anl @ ce_num11 word_sumLaws) @ !! eximd cv @ exp @ iand
					(orld @ iand (Lsyl ce_lt anl) anr) (Lsyl (eal @ anr @ ce_num11 word_sumLaws) anr))
				(Lsyl ce_exitOne @ Lmpd (Lsyl anl anr) @ eord (La1i anr)
					(exp @ sylc absurd (Lsyl anl anr) (Lsyl ce_lt @ Lsyl anl anl)))))
		(theorem F ce_L2 ((bound v cv yv set) (o tv xv set))
			#"tv = Tb1 mz /\ xv = Tb1 u80 -> (yRes o (wW word_V c8 tv) yv (wZext word_V c8 c64 tv yv /\ wW word_V c64 yv) (yRes o (wW word_V c64 yv /\ wW word_V c64 xv) cv ((wLt word_V c64 yv xv /\ wNum word_V c1 c1 cv \/ ~ wLt word_V c64 yv xv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv)) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res (Lsyl ce_w8one anl)
				(!! put yv @ exp @ iand
					(sylibr word_Zext8To64 @ iand
						(iand (Lsyl (ce_below ce_nat1 word_tcOneLt) @ Lsyl anl anr)
							(Lsyl (ce_below ce_nat1 ce_lt1w64) @ sylc ir_eqtr (Lsyl (bi2i mSetEq) anl)
								(Lsyl anl anr))) (Lsyl eqcom anl))
					(Lsyl ce_w64one @ sylc ir_eqtr (Lsyl (bi2i mSetEq) anl) (Lsyl anl anr)))
				(Lsyl ce_L3 @ iand
					(sylc ir_eqtr
						(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anr @ Lsyl (bi1i word_Zext8To64) @ Lsyl anl
							anr) (Lsyl anl anl)) (Lsyl anr anl))))
		(theorem F ce_trunc ((bound k set) (xv tv set))
			#"xv = Tb1 u80 -> (E. k (wNum word_V c64 cz k /\ wByte word_V c64 xv k tv) <-> tv = Tb1 mz)"
			`(!! den_use aux2 ,(fS 12) @ exp @ !! den_use aux3 (! ir_catL2S _ aux1) @ exp @ bitr3d
				(Lsyl anr @ sylc ir_semTrunc8 (Lsyl anr anl) anr)
				(Lmpd (Lsyl anl anl) @ sylc word_trunc257 (Lsyl anr anl) anr)))
		(theorem F ce_L1 ((bound v cv yv tv k set) (o xv set))
			#"xv = Tb1 u80 -> (yRes o (wW word_V c64 xv) tv (E. k (wNum word_V c64 cz k /\ wByte word_V c64 xv k tv) /\ wW word_V c8 tv) (yRes o (wW word_V c8 tv) yv (wZext word_V c8 c64 tv yv /\ wW word_V c64 yv) (yRes o (wW word_V c64 yv /\ wW word_V c64 xv) cv ((wLt word_V c64 yv xv /\ wNum word_V c1 c1 cv \/ ~ wLt word_V c64 yv xv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv))) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res ce_w64lit
				(Lmpd (La1i ce_nat1) @ !! eximd tv @ exp @ iand (mpbird (Lsyl ce_trunc anl) (Lsyl anr anr))
					(Lsyl ce_w8one @ Lsyl anr anr))
				(Lsyl ce_L2 @ iand (mpbid (Lsyl ce_trunc anl) (Lsyl anl anr)) anl)))
		# In the word model the body exits with the 1-bit word 1, and with nothing else
		(theorem F ce_L0 ((bound v set) (o set))
			#"cmp_out word_V o <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v)"
			'(ax_mp tru @ ce_res Lid
				(La1i @ eximi
					(Lsyl (iand (sylibr word_Num64 @ iand (ce_below ce_nat257 word_tc257) Lid) ce_w64lit)
						anr) ce_nat257) (Lsyl (! ce_L1 _ aux1 aux2 aux3 aux4 _ aux5) @ Lsyl anr @ Lsyl (bi1i word_Num64) @ Lsyl anl anr)))
		# Every typed entry of the executed comparison example runs to exactly one outcome: exit with the 1-bit word 1
		(theorem F pub word_cmpExit ((bound v set) (a c o set))
			#"c ec. ir_ent word_V (cmp_prog a) -> (yRun (ir_machine word_V (cmp_prog a)) c o <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(syl6bb ce_L0 cmp_runEnt))
		(theorem F ce_outEx ((bound o v set)) #"E. o E. v (wNum word_V c1 c1 v /\ yExit word_V o v)"
			'(ax_mp (anl @ ce_num11 word_sumLaws) @ Lsyl excom @ eximi @ Lmpd (La1i progress_x) @ !! eximd o @
				exp @ iand anl (Lsyl orl @ Lsyl orl @ iand anl anr)))
		# The executed comparison example is safe on its typed entries: no UB and no stuck configuration is reachable
		(theorem F pub word_cmpSafe ((a set))
			#"ySafe (ir_machine word_V (cmp_prog a)) (ir_dom (cmp_prog a)) (ir_ent word_V (cmp_prog a))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				'(yBlockRule @ !! ax_gen c @ iand
					(iand
						(Lsyl (eximi @ eximi @ anim2 @ Lsyl (bi2i ir_domMem) (eximi @ eximi anl))
							(bi1i ir_entMem)) (mpi ce_outEx @ eximd @ bi2d word_cmpExit))
					(iald @ sylbid word_cmpExit @ La1i @ eex @ Lmpd anr @ Lsyl wpExit @ Lsyl orl anl))))
		# Non-vacuity: the comparison example admits a typed entry
		(theorem F pub word_cmpNonvac ((bound c set) (a set)) #"E. c c ec. ir_ent word_V (cmp_prog a)"
			'(ax_mp emptySet @ !! eex r @ Lmpd (La1i @ ! orderedPairExists aux1 _ e) @ Lcom12 @ !! eex e @
				Lcom12 @ exp @ Lmpd (La1i @ !! orderedPairExists c) @ !! eximd c @ exp @ sylibr cd_entIff
				@ !! put v @ exp @ Lsyl (!! iex e) @ iand (mpbird (Lsyl opCongA anl) (Lsyl anr anr)) @
				iand anl @ !! put x @ exp @ Lsyl (!! iex r) @ iand (Lsyl anl @ Lsyl anl @ Lsyl anr anr)
				(mpbird (Lsyl opCongA anl) (Lsyl anr @ Lsyl anl @ Lsyl anr anr))))))
