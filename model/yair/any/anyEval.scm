# Transpiled once from R2.3.4/yair/anyEval.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any anyEval)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any anyDen) F) model/yair/any/anyDen:)
		(prefix (only (model yair any anyValid) F) model/yair/any/anyValid:)
		(prefix (only (model yair any wordCmp) F) model/yair/any/wordCmp:)
		(prefix (only (model yair frame) F) model/yair/frame:)
		(only (model yair any anyDen) ad-sem-cong1 tw1S)
		(only (model yair any sumDen) czS lS law nS pS prj))
	(export F ae-unstore s7 ae-in g7 g6 kp gk eqp en nonvPf g8)
	(begin
		(define F (unit "model/yair/any/anyEval"))
		(import-unit F model/yair/any/anyDen:F)
		(import-unit F model/yair/any/anyValid:F)
		(import-unit F model/yair/any/wordCmp:F)
		(import-unit F model/yair/frame:F)
		# Cells 0 and 1 of table `th` are present in world `st` and hold `any` values of the program
		(def F any_ready ((V class) (th a0 a1 a2 st set) (dummy n u w z set)) wff
			#"E. z (wNum V c64 cz z /\ E. u (table_cell st th z u /\ ir_anyVal (any_prog th a0 a1 a2) u)) /\ E. n (wNum V c64 c1 n /\ E. w (table_cell st th n w /\ ir_anyVal (any_prog th a0 a1 a2) w))")
		# `d` is a world after the two stores of `main` on world `st`
		(def F any_stored ((V class) (th a1 a2 st d set) (dummy d1 n u1 u2 z set)) wff
			#"E. u1 (u1 = ir_pair (ir_tCode any_sig1) a1 /\ E. z (wNum V c64 cz z /\ E. d1 (table_update st th z u1 d1 /\ E. u2 (u2 = ir_pair (ir_tCode any_sig2) a2 /\ E. n (wNum V c64 c1 n /\ table_update d1 th n u2 d)))))")
		# Words of the word model
		(theorem F ae_L4 ((hL #"sumLaws word_V")) #"wLawNum word_V c64 cz"
			(law 4))
		(theorem F ae_L5 ((hL #"sumLaws word_V")) #"wLawNum word_V c64 c1"
			(law 5))
		(theorem F ae_L14 ((hL #"sumLaws word_V")) #"wLawNum word_V c1 cz"
			(law 14))
		(theorem F ae_L15 ((hL #"sumLaws word_V")) #"wLawNum word_V c1 c1"
			(law 15))
		(theorem F ae_n0 ((x set)) #"wNum word_V c64 cz x -> x = cz"
			'(Lsyl anr (bi1i word_Num64)))
		(theorem F ae_n1 ((x set)) #"wNum word_V c64 c1 x -> x = c1"
			'(Lsyl anr (bi1i word_Num64)))
		(theorem F ae_b1 ((x set)) #"wNum word_V c1 c1 x <-> x = c1"
			'(word_tcBit word_tag1Nat word_bound1w1))
		(theorem F ae_b0 ((x set)) #"wNum word_V c1 cz x <-> x = cz"
			'(word_tcBit word_tag0Nat word_bound0w1))
		(theorem F ae_w0 ((x set)) #"wNum word_V c64 cz x -> wW word_V c64 x"
			'(sylibr word_W64 @ Lsyl anl (bi1i word_Num64)))
		(theorem F ae_w1 ((x set)) #"wNum word_V c64 c1 x -> wW word_V c64 x"
			'(sylibr word_W64 @ Lsyl anl (bi1i word_Num64)))
		(theorem F ae_nEq0 ((a b set)) #"wNum word_V c64 cz a -> wNum word_V c64 cz b -> a =s b"
			'(exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr (Lsyl ae_n0 anl) (Lsyl ir_eqcom (Lsyl ae_n0 anr))))
		(theorem F ae_nEq1 ((a b set)) #"wNum word_V c64 c1 a -> wNum word_V c64 c1 b -> a =s b"
			'(exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr (Lsyl ae_n1 anl) (Lsyl ir_eqcom (Lsyl ae_n1 anr))))
		(theorem F ae_ne01 ((z n set)) #"wNum word_V c64 cz z -> wNum word_V c64 c1 n -> ~ z =s n"
			'(exp @ mtd (La1i word_width0Ne1) @ exp @ sylc ir_eqtr (Lsyl ir_eqcom (Lsyl ae_n0 anll))
				(sylc ir_eqtr (Lsyl (bi2i mSetEq) anr) (Lsyl ae_n1 anlr))))
		(theorem F ae_ne10 ((n z set)) #"wNum word_V c64 c1 n -> wNum word_V c64 cz z -> ~ n =s z"
			'(exp @ mtd (La1i word_width0Ne1) @ exp @ sylc ir_eqtr (Lsyl ir_eqcom (Lsyl ae_n0 anlr))
				(sylc ir_eqtr (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anr)) (Lsyl ae_n1 anll))))
		(theorem F ae_bne10 ((c set)) #"wNum word_V c1 c1 c -> ~ wNum word_V c1 cz c"
			'(mtd (La1i word_width0Ne1) @ exp @ sylc ir_eqtr (Lsyl ir_eqcom (Lsyl (bi1i ae_b0) anr))
				(Lsyl (bi1i ae_b1) anl)))
		(theorem F ae_bne01 ((c set)) #"wNum word_V c1 cz c -> ~ wNum word_V c1 c1 c"
			'(mtd (La1i word_width0Ne1) @ exp @ sylc ir_eqtr (Lsyl ir_eqcom (Lsyl (bi1i ae_b0) anl))
				(Lsyl (bi1i ae_b1) anr)))
		(theorem F ae_br1 ((o c set) (K1 K2 wff)) #"wNum word_V c1 c1 c -> (yBr word_V o c K1 K2 <-> K1)"
			'(bitrd (sem_orF @ sem_nanl @ sem_nanl @ Lsyl notnot1 Lid) @ bitrd (sem_orF @ sem_nanl ae_bne10)
				(sem_anTl Lid)))
		(theorem F ae_br0 ((o c set) (K1 K2 wff)) #"wNum word_V c1 cz c -> (yBr word_V o c K1 K2 <-> K2)"
			'(bitrd (sem_orF @ sem_nanl @ sem_nanr @ Lsyl notnot1 Lid) @ bitrd (sem_orFl @ sem_nanl ae_bne01)
				(sem_anTl Lid)))
		# Tables
		(theorem F ae_cellCongX ((s h i x x2 set)) #"x =s x2 -> (table_cell s h i x <-> table_cell s h i x2)"
			(mm1-proof (mm1-with-dummies (aux1) (ad-sem-cong1 'table_cell 'x))))
		(theorem F ae_stCongM ((s h m m2 set)) #"m =s m2 -> (state_table s h m <-> state_table s h m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ad-sem-cong1 'state_table 'm))))
		(theorem F ae_cellAt ((g t s h m j y set))
			#"zOp g t s -> state_at t h m -> (table_cell s h j y <-> state_at m j y)"
			'(exp @ ibid
				(Lcom12 @ !! eex tt @ Lcom12 @ exp @ mpbid
					(Lsyl state_atCongG @ sylc frameAtUnique
						(mpbid (Lsyl frameTabBank anll) (Lsyl anl anr)) anlr) (Lsyl anr anr))
				(exp @ !! put tt @ exp @ iand
					(mpbird (Lsyl ae_stCongM anl) (Lsyl (sylc table_bankFrom anll anlr) anr))
					(mpbird (Lsyl state_atCongG anl) (Lsyl anr anr)))))
		(theorem F ae_cellFrame ((s h i x d j y set))
			#"table_update s h i x d -> ~ j =s i -> (table_cell d h j y <-> table_cell s h j y)"
			'(!! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ exp @ bitrd
				(sylc ae_cellAt (Lsyl anr anl) (Lsyl graph_putAt (Lsyl anlr anl)))
				(bitr4d (sylc graph_putFrame (Lsyl anllr anl) anr)
					(sylc ae_cellAt (Lsyl an4l anl) (Lsyl an3lr anl)))))
		(theorem F ae_cellUniq ((s h i x y set)) #"table_cell s h i x -> table_cell s h i y -> x =s y"
			'(!! eex tt @ imp @ !! eex g @ !! eex t @ exp @ exp @ sylc frameAtUnique (Lsyl anr anl)
				(mpbid (sylc ae_cellAt (Lsyl anl (Lsyl anl anl)) (Lsyl anr (Lsyl anl anl))) anr)))
		(theorem F ae_updEx ((bound u d set) (R (wff u)) (s h i j x set))
			#"E. u (table_cell s h i u /\ R) -> E. d table_update s h j x d"
			'(!! eex u @ Lsyl (!! eex m table_updateExists) (Lsyl (eximi anl) anl)))
		# Shallow steps
		(theorem F ae_res
			((bound x set) (o set) (H G Z wff) (R K (wff x)) (hg #"H -> G") (he #"H -> E. x R")
				(hk #"H /\ R -> (K <-> Z)"))
			#"H -> (yRes o G x R K <-> Z)"
			'(bitrd (sem_orF @ Lsyl (con3 anl) @ Lsyl notnot1 @ iand hg he) @ bitrd (sem_anTl hg) @ bitrd
				(exeqd @ aneq2da hk) @ bitrd (La1i den_exAnc2) (sem_anTl he)))
		(theorem F ae_resT ((bound x set) (o set) (H G wff) (R K (wff x)) (hg #"H -> G") (he #"H -> E. x R"))
			#"H -> (yRes o G x R K <-> E. x (R /\ K))"
			'(bitrd (sem_orF @ Lsyl (con3 anl) @ Lsyl notnot1 @ iand hg he) (sem_anTl hg)))
		(theorem F ae_setT
			((bound d u set) (H wff) (V T class) (o s h j x set) (K (wff d))
				(hg #"H -> wW V c64 j /\ x ec. T /\ E. u (table_cell s h j u /\ u ec. T)"))
			#"H -> (table_set V c64 T o s h j x d K <-> E. d (table_update s h j x d /\ K))"
			'(ae_resT hg (Lsyl ae_updEx (Lsyl anr hg))))
		(theorem F ae_pull ((bound x d set) (A (wff x)) (G (wff x d)) (K (wff d)))
			#"E. x (A /\ E. d (G /\ K)) <-> E. d (E. x (A /\ G) /\ K)"
			'(ibii (Lsyl den_pull1 (eximi (Lsyl (eximi (bi2i anass)) (bi2i den_exAnc))))
				(Lsyl (eximi (Lsyl (bi1i den_exAnc) (eximi (bi1i anass))))
					(Lsyl excom (eximi (bi2i den_exAnc2))))))
		(theorem F ae_pulls
			((bound u1 z d1 u2 n d set) (A (wff u1)) (B (wff z)) (C (wff u1 z d1)) (D (wff u2)) (F (wff n))
				(U (wff d1 u2 n d)) (R (wff d)))
			#"E. u1 (A /\ E. z (B /\ E. d1 (C /\ E. u2 (D /\ E. n (F /\ E. d (U /\ R)))))) <-> E. d (E. u1 (A /\ E. z (B /\ E. d1 (C /\ E. u2 (D /\ E. n (F /\ U))))) /\ R)"
			'(bitr (rexeqi @ rexeqi @ rexeqi @ rexeqi ae_pull) @ bitr (rexeqi @ rexeqi @ rexeqi ae_pull) @
				bitr (rexeqi @ rexeqi ae_pull) @ bitr (rexeqi ae_pull) ae_pull))
		(theorem F ae_exE ((bound x set) (A C wff) (B (wff x)) (h #"A /\ B -> C")) #"A /\ E. x B -> C"
			'(imp @ Lcom12 @ !! eex x @ Lcom12 @ exp h))
		(theorem F ae_jmpCongK ((o d c k k2 set)) #"k =s k2 -> (any_jmp o d c k <-> any_jmp o d c k2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ad-sem-cong1 'any_jmp 'k))))
		# The program in the word model
		(theorem F ae_a1S ((a set)) #"ir_isSet (ir_pair (ir_tCode any_sig1) a)"
			(pS 'ad_tc1S 'ir_setIsSet))
		(theorem F ae_a2S ((a set)) #"ir_isSet (ir_pair (ir_tCode any_sig2) a)"
			(pS 'ad_tc2S 'ir_setIsSet))
		(theorem F ae_sigNe () #"~ any_sig2 = any_sig1"
			(list 'mt (list 'Lsyl 'anr (list 'ir_pairInjC tw1S (lS tw1S) tw1S czS)) (list 'ir_pairNeCz tw1S)))
		(theorem F ae_tcNe () #"~ ir_tCode any_sig2 = ir_tCode any_sig1"
			(list 'mt (list 'Lsyl 'anr (list 'ir_pairInjC (nS 1) 'ad_sig2S (nS 1) 'ad_sig1S)) 'ae_sigNe))
		(theorem F ae_readyZ ((bound u set) (th a0 a1 a2 st z set))
			#"any_ready word_V th a0 a1 a2 st -> wNum word_V c64 cz z -> E. u (table_cell st th z u /\ u ec. any_T (any_prog th a0 a1 a2))"
			(with-dummies (aux1 aux2)
				'(Lsyl
					(!! eex z2 @ exp @ Lmpd anlr @ Lsyl
						(!! eximd u @ exp @ iand
							(mpbid
								(Lmpd (sylc ae_nEq0 (Lsyl anl anl) (Lsyl anr anl)) @ Lmpd (La1i eqid) @ Lmpd (La1i eqid) @ La1i ir_catCellCong)
								(Lsyl anl anr)) (Lsyl (bi2i ad_TMem) (Lsyl anr anr))) (iand anll anr)) anl)))
		(theorem F ae_readyN ((bound u set) (th a0 a1 a2 st n set))
			#"any_ready word_V th a0 a1 a2 st -> wNum word_V c64 c1 n -> E. u (table_cell st th n u /\ u ec. any_T (any_prog th a0 a1 a2))"
			(with-dummies (aux1 aux2)
				'(Lsyl
					(!! eex z2 @ exp @ Lmpd anlr @ Lsyl
						(!! eximd u @ exp @ iand
							(mpbid
								(Lmpd (sylc ae_nEq1 (Lsyl anl anl) (Lsyl anr anl)) @ Lmpd (La1i eqid) @ Lmpd (La1i eqid) @ La1i ir_catCellCong)
								(Lsyl anl anr)) (Lsyl (bi2i ad_TMem) (Lsyl anr anr))) (iand anll anr)) anr)))
		(theorem F ae_g2 ((bound w set) (th a0 a1 a2 st z u1 d1 n set))
			#"any_ready word_V th a0 a1 a2 st /\ wNum word_V c64 cz z /\ table_update st th z u1 d1 /\ wNum word_V c64 c1 n -> E. w (table_cell d1 th n w /\ w ec. any_T (any_prog th a0 a1 a2))"
			'(mpbird (exeqd @ aneq1d @ sylc ae_cellFrame anlr (sylc ae_ne10 anr anllr))
				(sylc ae_readyN an3l anr)))
		# With cells 0 and 1 ready, both stores happen; what follows is the read
		(theorem F ae_seq ((bound u1 z d1 u2 n d2 set) (th a0 a1 a2 o i st set))
			#"any_ready word_V th a0 a1 a2 st -> (any_out word_V th a0 a1 a2 o i st <-> E. u1 (u1 = ir_pair (ir_tCode any_sig1) a1 /\ E. z (wNum word_V c64 cz z /\ E. d1 (table_update st th z u1 d1 /\ E. u2 (u2 = ir_pair (ir_tCode any_sig2) a2 /\ E. n (wNum word_V c64 c1 n /\ E. d2 (table_update d1 th n u2 d2 /\ any_rd word_V (any_prog th a0 a1 a2) o i d2 th)))))))"
			`(bitrd (ae_resT (La1i tru) (La1i ae_a1S)) @ rexeqda @ bitrd
				(ae_resT (La1i tru) (La1i (anl (ae_L4 word_sumLaws)))) @ rexeqda @ bitrd
				(!! ae_setT _ aux1 @ iand
					(iand (Lsyl (eal (anr (ae_L4 word_sumLaws))) anr)
						(Lsyl (bi2i ad_TMem) (Lsyl ad_anyU1 (Lsyl anr anl))))
					(sylc ae_readyZ (Lsyl anl anl) anr)) @ rexeqda @ bitrd
				(ae_resT (La1i tru) (La1i ae_a2S)) @ rexeqda @ bitrd
				(ae_resT (La1i tru) (La1i (anl (ae_L5 word_sumLaws)))) @ rexeqda @ !! ae_setT _ aux2 @ iand
				(iand (Lsyl (eal (anr (ae_L5 word_sumLaws))) anr)
					(Lsyl (bi2i ad_TMem) (Lsyl ad_anyU2 (Lsyl anr anl))))
				(Lsyl ae_g2 @ iand (iand (iand ,(prj 0 6) ,(prj 2 6)) ,(prj 3 6)) anr)))
		# The read after the stores
		(theorem F ae_tst1 ((bound c set) (th a0 a1 a2 o x d set))
			#"x = ir_pair (ir_tCode any_sig1) a1 -> (any_tst word_V (any_prog th a0 a1 a2) o x d <-> E. c (wNum word_V c1 c1 c /\ any_jmp o d c a1))"
			(begin
				(define EB
					'(!! put b
						(exp
							(sylc ir_eqtr anr (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl)))))))
				`(bitrd
					(ae_resT (La1i tru)
						(mpi (anl (ae_L15 word_sumLaws))
							(!! eximd c (exp (orld (iand (Lsyl ,EB anl) anr))))))
					(exeqd
						(bitrd (aneq1d (bitrd (sem_orF (sem_nanl (Lsyl notnot1 ,EB))) (sem_anTl ,EB)))
							(aneq2da (bitrd (Lsyl ae_br1 anr) (ae_res (Lsyl ,EB anl) (!! put k (exp (iand (sylc ir_eqtr (Lsyl anl anr) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl)))) (Lsyl ad_addr1 anl)))) (Lsyl ae_jmpCongK (Lsyl (bi1i mSetEq) (Lmpd (Lsyl anl anr) (Lmpd anll (Lmpd (La1i ir_setIsSet) (Lmpd (La1i ir_setIsSet) (La1i (ir_catArg ad_tc1S))))))))))))))))
		(theorem F ae_tst2 ((bound c set) (th a0 a1 a2 o x d set))
			#"x = ir_pair (ir_tCode any_sig2) a2 -> (any_tst word_V (any_prog th a0 a1 a2) o x d <-> E. c (wNum word_V c1 cz c /\ yExit word_V o c))"
			(begin
				(define NEB
					'(!! nexd b
						(mtd (La1i ae_tcNe)
							(exp (Lsyl anl (Lsyl (ax_mp ir_setIsSet (ax_mp ad_tc1S (ax_mp ir_setIsSet (ax_mp ad_tc2S ir_pairInjC)))) (sylc ir_eqtr (Lsyl ir_eqcom anl) anr)))))))
				`(bitrd
					(ae_resT (La1i tru)
						(mpi (anl (ae_L14 word_sumLaws))
							(!! eximd c (exp (orrd (iand (Lsyl ,NEB anl) anr))))))
					(exeqd
						(bitrd (aneq1d (bitrd (sem_orFl (sem_nanl ,NEB)) (sem_anTl ,NEB)))
							(aneq2da (Lsyl ae_br0 anr)))))))
		(theorem F ae_rd1 ((bound c set) (th a0 a1 a2 o i d u set))
			#"wW word_V c64 i /\ (table_cell d th i u /\ u = ir_pair (ir_tCode any_sig1) a1) -> (any_rd word_V (any_prog th a0 a1 a2) o i d th <-> E. c (wNum word_V c1 c1 c /\ any_jmp o d c a1))"
			'(ae_res anl
				(!! put x @ exp @ iand (mpbird (Lsyl ae_cellCongX anl) (Lsyl anrl anr))
					(mpbird (Lsyl clCong anl) (Lsyl (bi2i ad_TMem) (Lsyl ad_anyU1 (Lsyl anrr anr)))))
				(Lsyl ae_tst1 @ sylc ir_eqtr
					(Lsyl (bi2i mSetEq) (sylc ae_cellUniq (Lsyl anl anr) (Lsyl anrl anl))) (Lsyl anrr anl))))
		(theorem F ae_rd2 ((bound c set) (th a0 a1 a2 o i d u set))
			#"wW word_V c64 i /\ (table_cell d th i u /\ u = ir_pair (ir_tCode any_sig2) a2) -> (any_rd word_V (any_prog th a0 a1 a2) o i d th <-> E. c (wNum word_V c1 cz c /\ yExit word_V o c))"
			'(ae_res anl
				(!! put x @ exp @ iand (mpbird (Lsyl ae_cellCongX anl) (Lsyl anrl anr))
					(mpbird (Lsyl clCong anl) (Lsyl (bi2i ad_TMem) (Lsyl ad_anyU2 (Lsyl anrr anr)))))
				(Lsyl ae_tst2 @ sylc ir_eqtr
					(Lsyl (bi2i mSetEq) (sylc ae_cellUniq (Lsyl anl anr) (Lsyl anrl anl))) (Lsyl anrr anl))))
		(theorem F ae_rd1E ((bound u c set) (th a0 a1 a2 o i d set))
			#"wW word_V c64 i -> E. u (table_cell d th i u /\ u = ir_pair (ir_tCode any_sig1) a1) -> (any_rd word_V (any_prog th a0 a1 a2) o i d th <-> E. c (wNum word_V c1 c1 c /\ any_jmp o d c a1))"
			'(Lcom12 @ !! eex u @ Lcom12 @ exp ae_rd1))
		(theorem F ae_rd2E ((bound u c set) (th a0 a1 a2 o i d set))
			#"wW word_V c64 i -> E. u (table_cell d th i u /\ u = ir_pair (ir_tCode any_sig2) a2) -> (any_rd word_V (any_prog th a0 a1 a2) o i d th <-> E. c (wNum word_V c1 cz c /\ yExit word_V o c))"
			'(Lcom12 @ !! eex u @ Lcom12 @ exp ae_rd2))
		(define (ae-unstore fin)
			(mm1-lazy
				(with-dummies (aux1 aux2 aux3 aux4 aux5)
					(list 'ae_exE
						(list 'Lsyl
							(list 'ae_exE
								(list 'Lsyl (list 'ae_exE (list 'Lsyl (list 'ae_exE (list 'Lsyl (list 'ae_exE (list 'Lsyl fin '(bi2i anass))) '(bi2i anass))) '(bi2i anass))) '(bi2i anass)))
							'(bi2i anass))))))
		(define (s7 k) (list 'Lsyl (prj k 7) 'anr))
		# The cells the stores leave behind
		(theorem F ae_C0 ((bound u set) (th a1 a2 st d i set))
			#"wNum word_V c64 cz i /\ any_stored word_V th a1 a2 st d -> E. u (table_cell d th i u /\ u = ir_pair (ir_tCode any_sig1) a1)"
			(mm1-proof
				(ae-unstore
					(list '!! 'put 'u
						(list 'exp
							(list 'iand
								(list 'mpbird (list 'bitrd (list 'Lmpd (list 'sylc 'ae_nEq0 (s7 0) (s7 2)) '(Lmpd (La1i eqid) (Lmpd (La1i eqid) (La1i ir_catCellCong)))) '(Lsyl ae_cellCongX anl)) (list 'mpbird (list 'sylc 'ae_cellFrame (s7 6) (list 'sylc 'ae_ne01 (s7 2) (s7 5))) (list 'Lsyl 'table_readAfterSet (s7 3))))
								(list 'sylc 'ir_eqtr '(Lsyl (bi2i mSetEq) anl) (s7 1))))))))
		(theorem F ae_C1 ((bound u set) (th a1 a2 st d i set))
			#"wNum word_V c64 c1 i /\ any_stored word_V th a1 a2 st d -> E. u (table_cell d th i u /\ u = ir_pair (ir_tCode any_sig2) a2)"
			(mm1-proof
				(ae-unstore
					(list '!! 'put 'u
						(list 'exp
							(list 'iand
								(list 'mpbird (list 'bitrd (list 'Lmpd (list 'sylc 'ae_nEq1 (s7 0) (s7 5)) '(Lmpd (La1i eqid) (Lmpd (La1i eqid) (La1i ir_catCellCong)))) '(Lsyl ae_cellCongX anl)) (list 'Lsyl 'table_readAfterSet (s7 6)))
								(list 'sylc 'ir_eqtr '(Lsyl (bi2i mSetEq) anl) (s7 4))))))))
		(theorem F ae_storedEx ((bound d set) (th a0 a1 a2 st set))
			#"any_ready word_V th a0 a1 a2 st -> E. d any_stored word_V th a1 a2 st d"
			`(Lsyl (Lsyl (eximi anl) (bi1i ae_pulls)) @ mpi ae_a1S @ !! eximd u1 @ exp @ iand anr @ mpi
				(anl (ae_L4 word_sumLaws)) @ !! eximd z @ exp @ iand anr @ Lmpd
				(Lsyl (!! ae_updEx aux1) (sylc ae_readyZ (Lsyl anl anl) anr)) @ !! eximd d1 @ exp @ iand anr @ mpi
				ae_a2S @ !! eximd u2 @ exp @ iand anr @ mpi (anl (ae_L5 word_sumLaws)) @ !! eximd n @ exp
				@ iand anr @ Lmpd
				(Lsyl ae_updEx @ Lsyl (!! ae_g2 aux2) @ iand (iand (iand ,(prj 0 6) ,(prj 2 6)) ,(prj 3 6)) anr) @
				!! eximd d @ exp @ iand anr (La1i tru)))
		# On an entry `<a0, [0, st]>` of `main` whose world holds `any` values in cells 0 and 1 of `th`, the executed example
		# stores both `to-any` values and then jumps to `a1` with the entry `[1, d]`, `d` the world after the two stores
		(theorem F pub word_anyOk ((bound d v z m e set) (th a0 a1 a2 c o i st set))
			#"~ a0 =s a1 -> ~ a0 =s a2 -> any_entry a0 c i st -> wNum word_V c64 cz i -> any_ready word_V th a0 a1 a2 st -> (yRun (ir_machine word_V (any_prog th a0 a1 a2)) c o <-> E. d (any_stored word_V th a1 a2 st d /\ E. v (wNum word_V c1 c1 v /\ yMk0 z (yMk d z m (yMk v m e (yJmp o a1 e))))))"
			'(exp @ exp @ exp @ exp @ bitrd
				(Lmpd (Lsyl ae_w0 anlr) @ Lmpd anllr @ Lmpd an3lr @ Lsyl
					(any_runEnt word_sumLaws any_valid) an4l) @ bitrd (Lsyl (!! ae_seq aux1 aux2 aux3 aux4 aux5) anr) @ bitrd
				(La1i ae_pulls) @ rexeqda @ sylc ae_rd1E (Lsyl (Lsyl ae_w0 anlr) anl)
				(Lsyl (!! ae_C0 aux6) @ iand (Lsyl anlr anl) anr)))
		# The same entry with index 1: the stored `any` came from `code any_sig2`, so `is` gives 0 and `main` traps by exit 0
		(theorem F pub word_anyTrap ((bound v set) (th a0 a1 a2 c o i st set))
			#"~ a0 =s a1 -> ~ a0 =s a2 -> any_entry a0 c i st -> wNum word_V c64 c1 i -> any_ready word_V th a0 a1 a2 st -> (yRun (ir_machine word_V (any_prog th a0 a1 a2)) c o <-> E. v (wNum word_V c1 cz v /\ yExit word_V o v))"
			'(exp @ exp @ exp @ exp @ bitrd
				(Lmpd (Lsyl ae_w1 anlr) @ Lmpd anllr @ Lmpd an3lr @ Lsyl
					(any_runEnt word_sumLaws any_valid) an4l) @ bitrd (Lsyl (!! ae_seq aux3 aux4 aux5 aux6 aux7 aux2) anr) @ bitrd
				(La1i ae_pulls) @ bitrd
				(rexeqda @ sylc ae_rd2E (Lsyl (Lsyl ae_w1 anlr) anl)
					(Lsyl (!! ae_C1 aux1) @ iand (Lsyl anlr anl) anr)) @ bitrd (La1i den_exAnc2)
				(sem_anTl (Lsyl ae_storedEx anr))))
		(define (ae-in ex x q)
			(list 'Lmpd (list 'La1i ex) (list 'Lcom12 (list '!! 'eex x (list 'Lcom12 (list 'exp q))))))
		(define (g7 k) (list 'Lsyl (prj k 7) 'anr))
		(define (g6 k) (list 'Lsyl (prj k 6) '(Lsyl anr (Lsyl anr anr))))
		(define (kp p) (list 'Lsyl p '(Lsyl anr (Lsyl anr anr))))
		(define (gk k) (kp (g6 k)))
		(define (eqp nm)
			(let ((%m0 nm))
				(cond ((equal? %m0 'nE) 'anl) ((equal? %m0 'rE) '(Lsyl anl anr))
					((equal? %m0 'eE) '(Lsyl anl (Lsyl anr anr))) ((equal? %m0 'sE) (kp 'anl))
					((equal? %m0 'iE) (kp '(Lsyl anl anr))) ((equal? %m0 'cE) (kp '(Lsyl anl (Lsyl anr anr))))
					(else (error "match: no arm matches" %m0)))))
		(define (en lem nm) (list 'Lsyl lem (eqp nm)))
		(define (nonvPf law)
			(list 'ax_mp 'ae_readyEx
				(list '!! 'eex 's0
					(ae-in (list 'anl (list law 'word_sumLaws)) 'i0
						(ae-in '(! emptySet n0) 'n0
							(ae-in '(! orderedPairExists s0 n0 r0) 'r0
								(ae-in '(! orderedPairExists i0 r0 e0) 'e0 (ae-in '(! orderedPairExists a0 e0 c0) 'c0 (list '!! 'put 'c (list 'exp (list '!! 'put 'i (list 'exp (list '!! 'put 'st (list 'exp (list 'iand (list 'iand (list '!! 'put 'e (list 'exp (list '!! 'put 'r (list 'exp (list '!! 'put 'n (list 'exp (list 'iand (list 'iand (list 'iand (list 'mpbird (list 'bitrd (en 'opCongB 'eE) (en 'opCongP 'cE)) (gk 5)) (list 'mpbird (list 'bitrd (en 'opCongA 'iE) (list 'bitrd (en 'opCongB 'rE) (en 'opCongP 'eE))) (gk 4))) (list 'mpbird (list 'bitrd (en 'opCongA 'sE) (list 'bitrd (en 'opCongB 'nE) (en 'opCongP 'rE))) (gk 3))) (list 'mpbird (en 'emptyCong 'nE) (gk 2))))))))) (list 'mpbird '(Lsyl wNumCong (Lsyl anl anr)) (g6 1))) (list 'mpbird '(Lsyl ae_readyCong anl) (g6 0)))))))))))))))))
		(theorem F ae_readyCong ((th a0 a1 a2 st st2 set))
			#"st =s st2 -> (any_ready word_V th a0 a1 a2 st <-> any_ready word_V th a0 a1 a2 st2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ad-sem-cong1 'any_ready 'st))))
		(define (g8 k) (list 'Lsyl (prj k 8) 'anr))
		(theorem F ae_readyEx ((bound st set) (th a0 a1 a2 set)) #"E. st any_ready word_V th a0 a1 a2 st"
			(list 'ax_mp '(anl (ae_L4 word_sumLaws))
				(list '!! 'eex 'z
					(ae-in '(anl (ae_L5 word_sumLaws)) 'n
						(ae-in 'ae_a1S 'u
							(ae-in 'ae_a1S 'w (ae-in '(! graph_putExists th z u m1) 'm1 (ae-in '(! graph_putExists m1 n w m2) 'm2 (ae-in '(! graph_putExists th th m2 t) 't (ae-in '(! orderedPairExists th t s0) 's0 (list '!! 'put 'st (list 'exp (list 'mpbird '(Lsyl ae_readyCong anl) (list 'iand (list 'Lsyl '(!! iex z) (list 'iand (g8 0) (list 'Lsyl '(!! iex u) (list 'iand (list 'mpbird (list 'sylc 'ae_cellAt (g8 7) (list 'Lsyl 'graph_putAt (g8 6))) (list 'mpbird (list 'sylc 'graph_putFrame (g8 5) (list 'sylc 'ae_ne01 (g8 0) (g8 1))) (list 'Lsyl 'graph_putAt (g8 4)))) (list 'Lsyl 'ad_anyU1 (g8 2)))))) (list 'Lsyl '(!! iex n) (list 'iand (g8 1) (list 'Lsyl '(!! iex w) (list 'iand (list 'mpbird (list 'sylc 'ae_cellAt (g8 7) (list 'Lsyl 'graph_putAt (g8 6))) (list 'Lsyl 'graph_putAt (g8 5))) (list 'Lsyl 'ad_anyU1 (g8 3))))))))))))))))))))
		# Neither evaluation is vacuous: entries with index 0 and with index 1 whose worlds are ready exist
		(theorem F pub word_anyNonvac ((bound c i st set) (th a0 a1 a2 set))
			#"E. c E. i E. st (any_entry a0 c i st /\ wNum word_V c64 cz i /\ any_ready word_V th a0 a1 a2 st) /\ E. c E. i E. st (any_entry a0 c i st /\ wNum word_V c64 c1 i /\ any_ready word_V th a0 a1 a2 st)"
			(list 'ax_mp (nonvPf 'ae_L5) (list 'ax_mp (nonvPf 'ae_L4) 'ian)))))
