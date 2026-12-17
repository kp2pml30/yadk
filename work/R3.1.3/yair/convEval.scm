# Transpiled once from R3.1.3/yair/convEval.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 yair convEval)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 yair convDen) F) R3.1.3/yair/convDen:)
		(prefix (only (R3.1.3 yair cmpEval) F) R3.1.3/yair/cmpEval:)
		(prefix (only (R3.1.3 yair wordConv) F) R3.1.3/yair/wordConv:)
		(only (R3.1.3 stage R2.3.2b yair sumDen) fS)
		(only (R3.1.3 yair wordConv) chain))
	(export F)
	(begin
		(define F (unit "R3.1.3/yair/convEval"))
		(import-unit F R3.1.3/yair/convDen:F)
		(import-unit F R3.1.3/yair/cmpEval:F)
		(import-unit F R3.1.3/yair/wordConv:F)
		# Values of the example: `x = 513 * 2^32`, `y = 513`, `t = z = 1`, `s = 1 * 2^32 = k`
		(theorem F ve_n513 () #"pNat (Tb1 u100)"
			'(gd1 tu100))
		(theorem F ve_lt513 () #"paLT (Tb1 u100) u100000000"
			(chain 've_n513
				`(ax_mp
					(ax_mp tru
						(cv_ltAddL (La1i tu200) (La1i (pSuccNat pZeroNat)) (La1i tu200)
							(La1i ,(chain '(pSuccNat pZeroNat) 'word_bound1w1 1 9))))
					(bi1i (word_ltCongL (Tadd12 tu200)))) 10 32))
		(theorem F ve_513M () #"paLT (Tb1 u100) word_mod64"
			'(ordTrans ve_n513 ve_lt513 cv_kM))
		# `513 = 2 * 256 + 1`
		(theorem F ve_rem513 () #"paRem (Tb1 u100) word_mod8 (Tb1 mz)"
			'(iani word_tcOneLt @ ax_mp tru @ word_quoI (La1i @ pSuccNat @ pSuccNat pZeroNat) @ La1i @ Teqtr
				(Taddeq1 (Tb0mul21 tu100)) (Teqtr (Taddeq2 Tb10) (Tadd12 (Tb0Nat tu100)))))
		(theorem F ve_trunc513 ((f q a w x set))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> a = Tb1 u100 -> (ir_opR word_V f q x <-> x = Tb1 mz)"
			'(exp @ exp @ bitrd (sylc word_truncVal anll anlr) @ ibida
				(word_uniqueD (La1i word_mod8Nat) (word_belowNat @ Lsyl (bi1i word_W8) @ Lsyl anlr anr)
					(La1i word_tcOneNat) (Lsyl anr anr)
					(mpbird (Lsyl word_remCongT @ anwl anr) (La1i ve_rem513)))
				(iand
					(iand
						(sylibr word_W64 @ iand (sylc word_tcFin (anwl anr) (La1i ve_n513))
							(mpbird (Lsyl word_ltCongL @ anwl anr) (La1i ve_513M)))
						(sylibr word_W8 @ iand (sylc word_tcFin anr (La1i word_tcOneNat))
							(mpbird (Lsyl word_ltCongL anr) (La1i word_tcOneLt))))
					(mpbird (bitrd (Lsyl word_remCongT @ anwl anr) (Lsyl word_remCongR anr)) (La1i ve_rem513)))))
		(theorem F ve_lt1K () #"paLT (Tb1 mz) u100000000"
			'(ordTrans word_tcOneNat word_tcOneLt cv_m8K))
		(theorem F ve_nL () #"pNat conv_lit"
			'(pMulNat ve_n513 tu100000000))
		(theorem F ve_ltL () #"paLT conv_lit word_mod64"
			'(ax_mp tru (cv_mulLtD (La1i ve_n513) (La1i ve_lt513))))
		(theorem F ve_nS () #"pNat (pMul (Tb1 mz) u100000000)"
			'(pMulNat word_tcOneNat tu100000000))
		(theorem F ve_ltS () #"paLT (pMul (Tb1 mz) u100000000) word_mod64"
			'(ax_mp tru (cv_mulLtD (La1i word_tcOneNat) (La1i ve_lt1K))))
		(theorem F ve_sK () #"pMul (Tb1 mz) u100000000 = u100000000"
			'(Teqtr (Tmuleq1 Tb10) (Tmul11 tu100000000)))
		(theorem F ve_w64x ((x set)) #"x = conv_lit -> wW word_V c64 x"
			'(sylibr word_W64 @ ce_below ve_nL ve_ltL))
		(theorem F ve_w64y ((x set)) #"x = Tb1 u100 -> wW word_V c64 x"
			'(sylibr word_W64 @ ce_below ve_n513 ve_513M))
		(theorem F ve_w64s ((x set)) #"x = pMul (Tb1 mz) u100000000 -> wW word_V c64 x"
			'(sylibr word_W64 @ ce_below ve_nS ve_ltS))
		(theorem F ve_w64k ((x set)) #"x = u100000000 -> wW word_V c64 x"
			'(sylibr word_W64 @ ce_below tu100000000 cv_kM))
		(theorem F ve_eq ((a b set)) #"a = pMul (Tb1 mz) u100000000 /\ b = u100000000 -> a =s b"
			'(Lsyl (bi1i mSetEq) @ mEqTrd anl @ mEqTrd (La1i ve_sK) (opsSym anr)))
		(theorem F ve_shr ((bound k l set) (xv yv set))
			#"xv = conv_lit -> (E. l E. k (wNum word_V c64 l xv /\ wNum word_V c64 k yv /\ word_div l u100000000 k) <-> yv = Tb1 u100)"
			`(!! den_use aux2 ,(fS 13) @ exp @ !! den_use aux3 (! ir_catL2S _ aux1) @ exp @ bitr3d
				(Lsyl anr @ sylc ir_semShr32 (Lsyl anr anl) anr)
				(Lmpd (Lsyl anl anl) @ sylc (ax_mp ve_lt513 @ ax_mp ve_n513 word_shrEnc) (Lsyl anr anl)
					anr)))
		(theorem F ve_trunc ((bound k set) (yv tv set))
			#"yv = Tb1 u100 -> (E. k (wNum word_V c64 cz k /\ wByte word_V c64 yv k tv) <-> tv = Tb1 mz)"
			`(!! den_use aux2 ,(fS 12) @ exp @ !! den_use aux3 (! ir_catL2S _ aux1) @ exp @ bitr3d
				(Lsyl anr @ sylc ir_semTrunc8 (Lsyl anr anl) anr)
				(Lmpd (Lsyl anl anl) @ sylc ve_trunc513 (Lsyl anr anl) anr)))
		(theorem F ve_shl ((bound k l set) (zv sv set))
			#"zv = Tb1 mz -> (E. l E. k (wNum word_V c64 l zv /\ wNum word_V c64 k sv /\ paRem (pMul l u100000000) word_mod64 k) <-> sv = pMul (Tb1 mz) u100000000)"
			`(!! den_use aux2 ,(fS 14) @ exp @ !! den_use aux3 (! ir_catL2S _ aux1) @ exp @ bitr3d
				(Lsyl anr @ sylc ir_semShl32 (Lsyl anr anl) anr)
				(Lmpd (Lsyl anl anl) @ sylc (ax_mp ve_lt1K @ ax_mp word_tcOneNat word_shlEnc)
					(Lsyl anr anl) anr)))
		(theorem F ve_L6 ((bound v cv set) (o sv kv set))
			#"sv = pMul (Tb1 mz) u100000000 /\ kv = u100000000 -> (yRes o (wW word_V c64 sv /\ wW word_V c64 kv) cv ((sv =s kv /\ wNum word_V c1 c1 cv \/ ~ sv =s kv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res (iand (Lsyl ve_w64s anl) (Lsyl ve_w64k anr))
				(Lmpd (La1i @ anl @ ce_num11 word_sumLaws) @ !! eximd cv @ exp @ iand
					(orld @ iand (Lsyl ve_eq anl) anr) (Lsyl (eal @ anr @ ce_num11 word_sumLaws) anr))
				(Lsyl ce_exitOne @ Lmpd (Lsyl anl anr) @ eord (La1i anr)
					(exp @ sylc absurd (Lsyl anl anr) (Lsyl ve_eq @ Lsyl anl anl)))))
		(theorem F ve_L5 ((bound v cv kv set) (o sv set))
			#"sv = pMul (Tb1 mz) u100000000 -> (yRes o T. kv (wNum word_V c64 u100000000 kv /\ wW word_V c64 kv) (yRes o (wW word_V c64 sv /\ wW word_V c64 kv) cv ((sv =s kv /\ wNum word_V c1 c1 cv \/ ~ sv =s kv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv)) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res (La1i tru)
				(La1i @ eximi
					(Lsyl (iand (sylibr word_Num64 @ iand (ce_below tu100000000 cv_kM) Lid) ve_w64k) anr)
					tu100000000) (Lsyl ve_L6 @ iand anl (Lsyl anr @ Lsyl (bi1i word_Num64) @ Lsyl anl anr))))
		(theorem F ve_L4 ((bound v cv kv sv l k set) (o zv set))
			#"zv = Tb1 mz -> (yRes o (wW word_V c64 zv) sv (E. l E. k (wNum word_V c64 l zv /\ wNum word_V c64 k sv /\ paRem (pMul l u100000000) word_mod64 k) /\ wW word_V c64 sv) (yRes o T. kv (wNum word_V c64 u100000000 kv /\ wW word_V c64 kv) (yRes o (wW word_V c64 sv /\ wW word_V c64 kv) cv ((sv =s kv /\ wNum word_V c1 c1 cv \/ ~ sv =s kv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv))) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res ce_w64one
				(!! opsUseNat s (La1i ve_nS) @ !! put sv @ exp @ iand
					(mpbird (Lsyl ve_shl @ Lsyl anl anr) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr)))
					(Lsyl ve_w64s @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr)))
				(Lsyl ve_L5 @ mpbid (Lsyl ve_shl anl) (Lsyl anl anr))))
		(theorem F ve_L3 ((bound v cv kv sv l k zv set) (o tv set))
			#"tv = Tb1 mz -> (yRes o (wW word_V c8 tv) zv (wZext word_V c8 c64 tv zv /\ wW word_V c64 zv) (yRes o (wW word_V c64 zv) sv (E. l E. k (wNum word_V c64 l zv /\ wNum word_V c64 k sv /\ paRem (pMul l u100000000) word_mod64 k) /\ wW word_V c64 sv) (yRes o T. kv (wNum word_V c64 u100000000 kv /\ wW word_V c64 kv) (yRes o (wW word_V c64 sv /\ wW word_V c64 kv) cv ((sv =s kv /\ wNum word_V c1 c1 cv \/ ~ sv =s kv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv)))) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res ce_w8one
				(!! put zv @ exp @ iand
					(sylibr word_Zext8To64 @ iand
						(iand (Lsyl (ce_below ce_nat1 word_tcOneLt) anr)
							(Lsyl (ce_below ce_nat1 ce_lt1w64) @ sylc ir_eqtr (Lsyl (bi2i mSetEq) anl) anr))
						(Lsyl eqcom anl)) (Lsyl ce_w64one @ sylc ir_eqtr (Lsyl (bi2i mSetEq) anl) anr))
				(Lsyl ve_L4 @ sylc ir_eqtr
					(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anr @ Lsyl (bi1i word_Zext8To64) @ Lsyl anl anr)
					anl)))
		(theorem F ve_L2 ((bound v cv kv sv l k zv tv set) (o yv set))
			#"yv = Tb1 u100 -> (yRes o (wW word_V c64 yv) tv (E. k (wNum word_V c64 cz k /\ wByte word_V c64 yv k tv) /\ wW word_V c8 tv) (yRes o (wW word_V c8 tv) zv (wZext word_V c8 c64 tv zv /\ wW word_V c64 zv) (yRes o (wW word_V c64 zv) sv (E. l E. k (wNum word_V c64 l zv /\ wNum word_V c64 k sv /\ paRem (pMul l u100000000) word_mod64 k) /\ wW word_V c64 sv) (yRes o T. kv (wNum word_V c64 u100000000 kv /\ wW word_V c64 kv) (yRes o (wW word_V c64 sv /\ wW word_V c64 kv) cv ((sv =s kv /\ wNum word_V c1 c1 cv \/ ~ sv =s kv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv))))) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res ve_w64y
				(Lmpd (La1i ce_nat1) @ !! eximd tv @ exp @ iand (mpbird (Lsyl ve_trunc anl) (Lsyl anr anr))
					(Lsyl ce_w8one @ Lsyl anr anr)) (Lsyl ve_L3 @ mpbid (Lsyl ve_trunc anl) (Lsyl anl anr))))
		(theorem F ve_L1 ((bound v cv kv sv l k zv tv yv set) (o xv set))
			#"xv = conv_lit -> (yRes o (wW word_V c64 xv) yv (E. l E. k (wNum word_V c64 l xv /\ wNum word_V c64 k yv /\ word_div l u100000000 k) /\ wW word_V c64 yv) (yRes o (wW word_V c64 yv) tv (E. k (wNum word_V c64 cz k /\ wByte word_V c64 yv k tv) /\ wW word_V c8 tv) (yRes o (wW word_V c8 tv) zv (wZext word_V c8 c64 tv zv /\ wW word_V c64 zv) (yRes o (wW word_V c64 zv) sv (E. l E. k (wNum word_V c64 l zv /\ wNum word_V c64 k sv /\ paRem (pMul l u100000000) word_mod64 k) /\ wW word_V c64 sv) (yRes o T. kv (wNum word_V c64 u100000000 kv /\ wW word_V c64 kv) (yRes o (wW word_V c64 sv /\ wW word_V c64 kv) cv ((sv =s kv /\ wNum word_V c1 c1 cv \/ ~ sv =s kv /\ wNum word_V c1 cz cv) /\ wW word_V c1 cv) (yExit word_V o cv)))))) <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(ce_res ve_w64x
				(Lmpd (La1i ve_n513) @ !! eximd yv @ exp @ iand (mpbird (Lsyl ve_shr anl) (Lsyl anr anr))
					(Lsyl ve_w64y @ Lsyl anr anr)) (Lsyl ve_L2 @ mpbid (Lsyl ve_shr anl) (Lsyl anl anr))))
		# In the word model the body exits with the 1-bit word 1, and with nothing else
		(theorem F ve_L0 ((bound v set) (o set))
			#"conv_out word_V o <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v)"
			'(ax_mp tru @ ce_res Lid
				(La1i @ eximi
					(Lsyl (iand (sylibr word_Num64 @ iand (ce_below ve_nL ve_ltL) Lid) ve_w64x) anr) ve_nL)
				(Lsyl (! ve_L1 _ aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 _ aux9) @ Lsyl anr @ Lsyl (bi1i word_Num64) @ Lsyl anl anr)))
		# Every typed entry of the executed conversion example runs to exactly one outcome: exit with the 1-bit word 1
		(theorem F pub word_convExit ((bound v set) (a c o set))
			#"c ec. ir_ent word_V (conv_prog a) -> (yRun (ir_machine word_V (conv_prog a)) c o <-> E. v (wNum word_V c1 c1 v /\ yExit word_V o v))"
			'(syl6bb ve_L0 conv_runEnt))
		# The executed conversion example is safe on its typed entries: no UB and no stuck configuration is reachable
		(theorem F pub word_convSafe ((a set))
			#"ySafe (ir_machine word_V (conv_prog a)) (ir_dom (conv_prog a)) (ir_ent word_V (conv_prog a))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				'(yBlockRule @ !! ax_gen c @ iand
					(iand
						(Lsyl (eximi @ eximi @ anim2 @ Lsyl (bi2i ir_domMem) (eximi @ eximi anl))
							(bi1i ir_entMem)) (mpi ce_outEx @ eximd @ bi2d word_convExit))
					(iald @ sylbid word_convExit @ La1i @ eex @ Lmpd anr @ Lsyl wpExit @ Lsyl orl anl))))
		# Non-vacuity: the conversion example admits a typed entry
		(theorem F pub word_convNonvac ((bound c set) (a set)) #"E. c c ec. ir_ent word_V (conv_prog a)"
			'(ax_mp emptySet @ !! eex r @ Lmpd (La1i @ ! orderedPairExists aux1 _ e) @ Lcom12 @ !! eex e @
				Lcom12 @ exp @ Lmpd (La1i @ !! orderedPairExists c) @ !! eximd c @ exp @ sylibr dv_entIff
				@ !! put v @ exp @ Lsyl (!! iex e) @ iand (mpbird (Lsyl opCongA anl) (Lsyl anr anr)) @
				iand anl @ !! put x @ exp @ Lsyl (!! iex r) @ iand (Lsyl anl @ Lsyl anl @ Lsyl anr anr)
				(mpbird (Lsyl opCongA anl) (Lsyl anr @ Lsyl anl @ Lsyl anr anr))))))
