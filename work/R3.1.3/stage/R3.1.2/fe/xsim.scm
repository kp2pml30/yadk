# Transpiled once from R3.1.3/stage/R3.1.2/fe/xsim.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fe xsim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fe run) F) R3.1.3/stage/R3.1.2/fe/run:)
		(prefix (only (R3.1.3 stage R3.1.2 fe xfacts) F) R3.1.3/stage/R3.1.2/fe/xfacts:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc ws-cw)
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xlt ws-xnk ws-xset)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-app irt-pj)
		(only (R3.1.3 stage R2.3.2b yair sumDen) app2 nth))
	(export F fes-tset fes-tne fes-nest fes-orin fes-pset fes-tw fes-tws fes-iands length fes-carry fes-carry%m fes-cellT fes-cellT%m fes-range fes-batchNew fes-batchKeepJ fes-batchKeepOS fes-osKeep fes-exadd fes-exout fes-world fes-world%m fes-ups fes-ups%m fes-upkind fes-dblR fes-dbl2 fes-mulT fes-add fes-L fes-gp fes-memI fes-w fes-R fes-go fes-upS fes-gk fes-wrap fes-bud fes-Ls append fes-cc fes-andeq fes-ork fes-orcong fes-tn fes-in8 fes-in7 fes-eoris fes-tk fes-hb fes-h8 fes-h7 fes-chain)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fe/xsim"))
		(import-unit F R3.1.3/stage/R3.1.2/fe/run:F)
		(import-unit F R3.1.3/stage/R3.1.2/fe/xfacts:F)
		# Configuration `a` is safe, and each of its outcomes jumps into `S`
		(def F fes_nx ((S class) (a set) (dummy b o set)) wff
			#"~ yBad (ir_machine word_V fe_xProg) (ir_dom fe_xProg) a /\ A. o (yRun (ir_machine word_V fe_xProg) a o -> E. b (yJc o b /\ b ec. S))")
		(theorem F fes_memE ((bound x w set) (c set) (C (class w)) (P (wff w)))
			#"c ec. {x | E. w (x = C /\ P)} <-> E. w (c = C /\ P)"
			'(clabE @ exeqd @ aneq1d bEqSet1))
		(theorem F fes_jcPick ((bound c set) (S class) (o b set))
			#"yJc o b -> E. c (yJc o c /\ c ec. S) -> b ec. S"
			'(Lcom12 @ eex @ exp @ sylc ax_8b (sylc yJcInj (Lsyl anl anl) anr) (Lsyl anr anl)))
		(theorem F fes_nxStep ((S class) (a b set))
			#"fes_nx S a -> yStep (ir_machine word_V fe_xProg) a b -> b ec. S"
			'(Lcom12 @ !! eex aux1 @ exp @ sylc (!! fes_jcPick aux2) (Lsyl anr anl) @ Lmpd (Lsyl anl anl) @ Lsyl eal @ Lsyl
				anr anr))
		(theorem F fes_badRun ((bound o set) (Pc D class) (a set)) #"~ yBad Pc D a -> E. o yRun Pc a o"
			'(Lsyl dne @ ax_mp orr con3))
		(theorem F fes_stepI ((bound o set) (Pc class) (a b set)) #"yRun Pc a o -> yJc o b -> yStep Pc a b"
			'(exp iex))
		(theorem F fes_nxEx ((bound b set) (S class) (a set))
			#"fes_nx S a -> E. b (yStep (ir_machine word_V fe_xProg) a b /\ b ec. S)"
			(with-dummies (aux1 aux2 aux3)
				'(Lmpd (Lsyl fes_badRun anl) @ sem_eexd @ exp @ Lmpd (Lmpd anr @ Lsyl eal @ Lsyl anr anl) @
					eximd @ exp @ iand (sylc fes_stepI (Lsyl anr anl) (Lsyl anl anr)) (Lsyl anr anr))))
		(theorem F fes_jcGo ((o c set)) #"yJc o c -> fe_go o c"
			'(!! put aux1 @ exp @ iand (Lsyl sem_cvEq anl) (bi2a yJcCong)))
		(theorem F fes_nxNoExit ((bound o set) (V X S class) (a set))
			#"fes_nx S a -> yRun (ir_machine word_V fe_xProg) a o -> ~ fe_exit V X o"
			'(syl6 (!! eex aux1 @ Lsyl (Lsyl fe_goNotExit fes_jcGo) anl) @ Lsyl eal anr))
		(theorem F fes_nxI
			((bound o b set) (G wff) (S class) (a set) (R (wff o)) (hh #"G -> yHas (ir_dom fe_xProg) a")
				(hr #"G -> A. o (yRun (ir_machine word_V fe_xProg) a o <-> R)") (he #"G -> E. o R")
				(hu #"G -> R -> ~ yU o") (hj #"G -> R -> E. b (yJc o b /\ b ec. S)"))
			#"G -> fes_nx S a"
			'(iand
				(sem_orN (sem_orN (Lsyl notnot1 hh) (nexd @ sylibr notan2 @ syld (bi1d @ Lsyl eal hr) hu))
					(Lsyl notnot1 @ Lmpd he @ eximd @ bi2d @ Lsyl eal hr)) (iald @ sylbid (Lsyl eal hr) hj)))
		(theorem F fes_goI ((C class) (o a set)) #"a = C -> yJc o a -> fe_go o C"
			'(exp @ !! put aux1 @ exp @ iand (sylc Teqtr (Lsyl sem_cvEq anl) (Lsyl anl anr))
				(mpbird (Lsyl yJcCong anl) (Lsyl anr anr))))
		(theorem F fes_goEx ((bound o set) (C class)) #"ws_isSet C -> E. o fe_go o C"
			'(!! eex aux1 @ Lmpd (La1i progress_jc) (eximd fes_goI)))
		(theorem F fes_goU ((C class) (o set)) #"fe_go o C -> ~ yU o"
			'(!! eex aux1 @ Lsyl yJcNotU anr))
		(theorem F fes_goJ ((bound b set) (G wff) (S C class) (o set) (hS #"G -> b = C -> b ec. S"))
			#"G -> fe_go o C -> E. b (yJc o b /\ b ec. S)"
			'(eximd @ exp @ iand (Lsyl anr anr) (Lmpd (Lsyl anl anr) (Lsyl hS anl))))
		(theorem F fes_hr
			((bound o set) (G wff) (R (wff o)) (a set) (h #"G -> (yRun (ir_den word_V fe_xProg) a o <-> R)"))
			#"G -> A. o (yRun (ir_machine word_V fe_xProg) a o <-> R)"
			'(iald @ bitrd (La1i @ ax_mp fe_xValid fe_machRun) h))
		(theorem F fes_nxGo
			((bound o b set) (G wff) (S C class) (a set) (hh #"G -> yHas (ir_dom fe_xProg) a")
				(hr #"G -> (yRun (ir_den word_V fe_xProg) a o <-> fe_go o C)") (hc #"G -> ws_isSet C")
				(hS #"G -> b = C -> b ec. S"))
			#"G -> fes_nx S a"
			'(fes_nxI hh (fes_hr hr) (Lsyl fes_goEx hc) (La1i fes_goU) (fes_goJ hS)))
		(theorem F fes_ltCongL ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(paLT A C) 'A))))
		(theorem F fes_upI ((bound h i x set) (w d set) (H I X class))
			#"h = H /\ i = I /\ x = X /\ table_update w h i x d -> fe_up w H I X d"
			'(Lsyl iex @ Lsyl iex iex))
		(theorem F fes_upCell ((bound d x set) (P class) (w h i a t n set))
			#"E. x (table_cell w h i x /\ ir_val word_V P t x) -> E. d table_update w h n a d"
			'(eex @ Lsyl (!! eex aux1 @ Lsyl table_updateExists anl) anl))
		(theorem F fes_upCore ((bound d h t i x n a set) (P H E I X class) (w set))
			#"(h = H /\ t = E /\ A. i (wW word_V c64 i -> E. x (table_cell w h i x /\ ir_val word_V P t x))) /\ (finiteNat n /\ n = I) /\ paLT I word_mod64 /\ a = X -> E. d fe_up w H I X d"
			'(Lmpd
				(Lmpd
					(mpbird (La1i word_W64) @ iand (Lsyl anl anllr) @ mpbird
						(Lsyl fes_ltCongL @ Lsyl anr anllr) @ Lsyl anr anl) @ Lsyl
					(get @ exp @ exp @ Lsyl fes_upCell @ Lmpd (mpbird (Lsyl wWCong anll) anr)
						(Lsyl anr anl)) @ Lsyl anr an3l) @ eximd @ exp @ Lsyl fes_upI @ iand
				(iand (iand (Lsyl anll @ Lsyl an3l anl) (Lsyl anr @ Lsyl anllr anl)) (Lsyl anr anl)) anr))
		(theorem F fes_upEx ((bound d set) (P H E I X class) (w set))
			#"fe_cells word_V P H E w -> ws_w64 I -> ws_isSet X -> E. d fe_up w H I X d"
			'(eex @ eex @ impd @ sem_eexd @ exp @ exp @ sem_eexd @ exp (!! fes_upCore _ aux1 aux2 aux3 aux4 aux5 aux6)))
		# table `k` (0 operand stack .. 7 code after, 8 budget) is a set; tables `i` and `j` differ
		(define (fes-tset k)
			(if (= k 0) 'ir_czIsSet (string->symbol (string-append "ir_n" (mm1-string k) "IsSet"))))
		(define (fes-tne i j)
			(if (= i 0) 'ir_czNeS
				(if (= j 0) 'ir_sNeCz
					(list 'ir_sNe (fes-tset (- i 1)) (fes-tset (- j 1)) (fes-tne (- i 1) (- j 1))))))
		(define (fes-nest k f p) (if (= k 0) p (list f (fes-nest (- k 1) f p))))
		# `p1 \/ .. \/ pn` (left nested) from a proof of `pi`
		(define (fes-orin n i p)
			(if (= n 1) p (if (= i n) (list 'ax_mp p 'orr) (list 'ax_mp (fes-orin (- n 1) i p) 'orl))))
		(theorem F fes_set ((A class)) #"ws_w64 A -> ws_isSet A"
			'(Lsyl (!! eximi aux1 anr) anl))
		(theorem F fes_regsSet ((SP FP CP U T class))
			#"fe_regs SP FP CP U -> ws_isSet T -> ws_isSet (ir_pair SP (ir_pair FP (ir_pair CP (ir_pair U T))))"
			'(exp @ sylc ir_pairIsSet (Lsyl fes_set @ Lsyl an3l anl) @ sylc ir_pairIsSet
				(Lsyl fes_set @ Lsyl anllr anl) @ sylc ir_pairIsSet (Lsyl fes_set @ Lsyl anlr anl) @ sylc
				ir_pairIsSet (Lsyl fes_set @ Lsyl anr anl) anr))
		(theorem F fes_wSet ((K class) (w set)) #"ws_isSet K -> ws_isSet (ir_pair K (ir_pair w cz))"
			'(Lsyl (Lcom12 ir_pairIsSet @ ir_pairIsSet ir_setIsSet ir_czIsSet) Lid))
		(theorem F fes_cfgSet ((Cv SP FP CP U class) (w set))
			#"ws_isSet Cv -> fe_regs SP FP CP U -> ws_isSet (fe_cfg Cv SP FP CP U w)"
			'(exp @ sylc ir_pairIsSet anl @ Lsyl
				(Lcom12 fes_regsSet @ ir_pairIsSet ir_setIsSet ir_czIsSet) anr))
		(theorem F fes_cfgZSet ((V Q N SP FP CP U K class) (w set))
			#"ws_isSet V -> ws_w64 Q -> ws_w64 N -> fe_regs SP FP CP U -> ws_isSet K -> ws_isSet (fe_cfgZ V Q N SP FP CP U K w)"
			'(exp @ exp @ exp @ exp @ sylc ir_pairIsSet (Lsyl an3l anl) @ sylc ir_pairIsSet
				(Lsyl fes_set @ Lsyl anllr anl) @ sylc ir_pairIsSet (Lsyl fes_set @ Lsyl anlr anl) @ sylc
				fes_regsSet (Lsyl anr anl) @ Lsyl fes_wSet anr))
		(theorem F fes_cfgCSet ((V Sr Ds N SP FP CP U K class) (w set))
			#"ws_isSet V -> ws_w64 Sr -> ws_w64 Ds -> ws_w64 N -> fe_regs SP FP CP U -> ws_isSet K -> ws_isSet (fe_cfgC V Sr Ds N SP FP CP U K w)"
			'(exp @ exp @ exp @ exp @ exp @ sylc ir_pairIsSet (Lsyl an4l anl) @ sylc ir_pairIsSet
				(Lsyl fes_set @ Lsyl an3lr anl) @ sylc ir_pairIsSet (Lsyl fes_set @ Lsyl anllr anl) @ sylc
				ir_pairIsSet (Lsyl fes_set @ Lsyl anlr anl) @ sylc fes_regsSet (Lsyl anr anl) @ Lsyl
				fes_wSet anr))
		(define (fes-pset a b) (list 'ax_mp b (list 'ax_mp a 'ir_pairIsSet)))
		(define fes-tw (fes-pset 'ir_czIsSet 'ir_n2IsSet))
		(define (fes-tws k tl) (if (= k 0) tl (fes-pset fes-tw (fes-tws (- k 1) tl))))
		(theorem F fes_s0Set () #"ws_isSet fe_S0"
			(fes-tws 4 'ir_czIsSet))
		(theorem F fes_sZfSet () #"ws_isSet fe_sZf"
			(fes-tws 6 (fes-pset (fes-pset 'ir_n1IsSet 'fes_s0Set) 'ir_czIsSet)))
		(theorem F fes_sCpSet () #"ws_isSet fe_sCp"
			(fes-pset fes-tw 'fes_sZfSet))
		(theorem F fes_hasCfg ((P Cv SP FP CP U class) (a w set))
			#"fe_has P Cv fe_S0 -> ws_isSet Cv -> fe_regs SP FP CP U -> a = fe_cfg Cv SP FP CP U w -> yHas (ir_dom P) a"
			`(exp @ exp @ exp
				,(irt-app 'fe_cfgHas '(La1i fes_s0Set) (irt-pj 4 2)
					`(Lsyl (Lcom12 fes_regsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) ,(irt-pj 4 3)) 'anr
					(irt-pj 4 1))))
		(theorem F fes_hasCfgZ ((P V Q N SP FP CP U K class) (a w set))
			#"fe_has P V fe_sZf -> ws_isSet V -> ws_w64 Q -> ws_w64 N -> fe_regs SP FP CP U -> ws_isSet K -> a = fe_cfgZ V Q N SP FP CP U K w -> yHas (ir_dom P) a"
			`(exp @ exp @ exp @ exp @ exp @ exp
				,(irt-app 'fe_cfgHas '(La1i fes_sZfSet) (irt-pj 7 2)
					`(sylc ir_pairIsSet (Lsyl fes_set ,(irt-pj 7 3))
						(sylc ir_pairIsSet (Lsyl fes_set ,(irt-pj 7 4))
							(sylc fes_regsSet ,(irt-pj 7 5) (Lsyl fes_wSet ,(irt-pj 7 6))))) 'anr
					(irt-pj 7 1))))
		(theorem F fes_hasCfgC ((P V Sr Ds N SP FP CP U K class) (a w set))
			#"fe_has P V fe_sCp -> ws_isSet V -> ws_w64 Sr -> ws_w64 Ds -> ws_w64 N -> fe_regs SP FP CP U -> ws_isSet K -> a = fe_cfgC V Sr Ds N SP FP CP U K w -> yHas (ir_dom P) a"
			`(exp @ exp @ exp @ exp @ exp @ exp @ exp
				,(irt-app 'fe_cfgHas '(La1i fes_sCpSet) (irt-pj 8 2)
					`(sylc ir_pairIsSet (Lsyl fes_set ,(irt-pj 8 3))
						(sylc ir_pairIsSet (Lsyl fes_set ,(irt-pj 8 4))
							(sylc ir_pairIsSet (Lsyl fes_set ,(irt-pj 8 5)) (sylc fes_regsSet ,(irt-pj 8 6) (Lsyl fes_wSet ,(irt-pj 8 7))))))
					'anr (irt-pj 8 1))))
		(theorem F fes_wd ((P B H I X class) (w d set))
			#"fe_world word_V P B w -> fe_up w H I X d -> ws_w64 I -> fe_wv P H X -> ~ H = fe_hBT -> fe_world word_V P B d"
			`(exp @ exp @ exp @ exp @ iand
				,(irt-app 'fe_upFull `(Lsyl anl ,(irt-pj 5 1)) (irt-pj 5 2) (irt-pj 5 3) (irt-pj 5 4))
				,(irt-app 'fe_upBudget `(Lsyl anr ,(irt-pj 5 1)) (irt-pj 5 2) 'anr)))
		(theorem F fes_wv0 ((P X class)) #"ws_w64 X -> fe_wv P fe_hOS X"
			`(Lsyl orl @ iand (La1i ,(fes-orin 6 1 'mEqId)) Lid))
		(theorem F fes_wv1 ((P X class)) #"ws_w64 X -> fe_wv P fe_hK X"
			`(Lsyl orl @ iand (La1i ,(fes-orin 6 2 'mEqId)) Lid))
		(theorem F fes_wv2 ((P X class)) #"ws_w64 X -> fe_wv P fe_hN X"
			`(Lsyl orl @ iand (La1i ,(fes-orin 6 3 'mEqId)) Lid))
		(theorem F fes_wv3 ((P X class)) #"ws_w64 X -> fe_wv P fe_hB X"
			`(Lsyl orl @ iand (La1i ,(fes-orin 6 4 'mEqId)) Lid))
		(theorem F fes_wv4 ((P X class)) #"ws_w64 X -> fe_wv P fe_hF X"
			`(Lsyl orl @ iand (La1i ,(fes-orin 6 5 'mEqId)) Lid))
		(theorem F fes_wv5 ((P X class)) #"ws_w64 X -> fe_wv P fe_hU X"
			`(Lsyl orl @ iand (La1i ,(fes-orin 6 6 'mEqId)) Lid))
		(theorem F fes_wv6 ((P X class)) #"fe_has P X fe_S0 -> fe_wv P fe_hC1 X"
			`(Lsyl orr @ iand (La1i ,(fes-orin 2 1 'mEqId)) Lid))
		(theorem F fes_wv7 ((P X class)) #"fe_has P X fe_S0 -> fe_wv P fe_hC2 X"
			`(Lsyl orr @ iand (La1i ,(fes-orin 2 2 'mEqId)) Lid))
		(theorem F fes_keepT ((w d set) (H I X G J Y class))
			#"fe_up w H I X d -> ~ G = H -> fe_cl w G J Y -> fe_cl d G J Y"
			'(exp @ bi2d @ sylc fe_upOtherT anl anr))
		(theorem F fes_keepI ((w d set) (H I X J Y class))
			#"fe_up w H I X d -> ~ J = I -> fe_cl w H J Y -> fe_cl d H J Y"
			'(exp @ bi2d @ sylc fe_upOther anl anr))
		(theorem F fes_clCong ((w set) (G H J Y class)) #"G = H -> (fe_cl w G J Y <-> fe_cl w H J Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fe_cl w G J Y) 'G))))
		(theorem F fes_keepJ ((w d set) (H I X G J Y class))
			#"fe_up w H I X d -> ~ J = I -> fe_cl w G J Y -> fe_cl d G J Y"
			'(exp @ casesd
				(exp @ syld (bi1d @ Lsyl fes_clCong anr) @ syld (sylc fes_keepI (Lsyl anl anl) (Lsyl anr anl))
					@ bi2d @ Lsyl fes_clCong anr) (exp @ sylc fes_keepT (Lsyl anl anl) anr)))
		(theorem F fes_upGet ((w d set) (H I X class)) #"fe_up w H I X d -> fe_cl d H I X"
			'(Lmpd (La1i mEqId) (bi2d fe_upSame)))
		# Frame record (kind 2) and label record at control slot `J` of world `w`
		(def F fes_frm ((w set) (J N B F U R class)) wff
			#"fe_cl w fe_hK J c2 /\ fe_cl w fe_hN J N /\ fe_cl w fe_hB J B /\ fe_cl w fe_hF J F /\ fe_cl w fe_hU J U /\ fe_cl w fe_hC1 J R")
		(def F fes_lbl ((w set) (J K N B R1 R2 class)) wff
			#"fe_cl w fe_hK J K /\ fe_cl w fe_hN J N /\ fe_cl w fe_hB J B /\ fe_cl w fe_hC1 J R1 /\ fe_cl w fe_hC2 J R2")
		# The table updates of `call` and `block` at slot `CP`
		(def F fes_qCall ((w d1 d2 d3 d4 d5 d6 set) (CP Nr OB FP U R class)) wff
			#"fe_up w fe_hK CP c2 d1 /\ fe_up d1 fe_hN CP Nr d2 /\ fe_up d2 fe_hB CP OB d3 /\ fe_up d3 fe_hF CP FP d4 /\ fe_up d4 fe_hU CP U d5 /\ fe_up d5 fe_hC1 CP R d6")
		(def F fes_qBlk ((w d1 d2 d3 d4 d5 set) (CP Kd N SP Bd R class)) wff
			#"fe_up w fe_hK CP Kd d1 /\ fe_up d1 fe_hN CP N d2 /\ fe_up d2 fe_hB CP SP d3 /\ fe_up d3 fe_hC1 CP Bd d4 /\ fe_up d4 fe_hC2 CP R d5")
		(define (fes-iands l) (foldl (cdr l) (car l) (lambda (acc p) (list 'iand acc p))))
		(define (length l) (if (mm1-null? l) 0 (+ 1 (length (cdr l)))))
		# carry `acc` across updates `j..n` with `lem` (`fes_keepT` or `fes_keepJ`), update `j` proved by `(up j)`,
		# its side condition by `(side j)`
		(define (fes-carry lem up side j n acc)
			(if (< n j) acc (fes-carry lem up side (+ j 1) n (irt-app lem (up j) (side j) acc))))
		(define (fes-carry%m lem up side j n acc)
			(mm1-lazy
				(if (< n j) (tac-return acc)
					(tac-bind
						(tac-bind (mm1-call up j)
							(lambda (%v3)
								(tac-bind (mm1-call side j) (lambda (%v4) (tac-return (irt-app lem %v3 %v4 acc))))))
						(lambda (%v5) (fes-carry%m lem up side (+ j 1) n %v5))))))
		# cell `i` written by update `i` of a batch on tables `tabs`, seen after update `n`
		(define (fes-cellT up tabs i n)
			(fes-carry 'fes_keepT up (lambda (j) (list 'La1i (fes-tne (nth (- i 1) tabs) (nth (- j 1) tabs))))
				(+ i 1) n (list 'Lsyl 'fes_upGet (up i))))
		(define (fes-cellT%m up tabs i n)
			(mm1-lazy
				(tac-bind (tac-bind (mm1-call up i) (lambda (%v6) (tac-return (list 'Lsyl 'fes_upGet %v6))))
					(lambda (%v7)
						(fes-carry%m 'fes_keepT up
							(lambda (j) (list 'La1i (fes-tne (nth (- i 1) tabs) (nth (- j 1) tabs)))) (+ i 1)
							n %v7)))))
		(define (fes-range i n) (if (< n i) '() (cons i (fes-range (+ i 1) n))))
		(define (fes-batchNew tabs)
			(let* ((n (length tabs)))
				(fes-iands (map (lambda (i) (fes-cellT (lambda (j) (irt-pj n j)) tabs i n)) (fes-range 1 n)))))
		(define (fes-batchKeepJ n m)
			(list 'exp
				(list 'exp
					(fes-iands
						(map
							(lambda (i)
								(fes-carry 'fes_keepJ (lambda (j) (list 'Lsyl (irt-pj n j) '(Lsyl anl anl))) (lambda (j) '(Lsyl anr anl)) 1 n (list 'Lsyl (irt-pj m i) 'anr)))
							(fes-range 1 m))))))
		(define (fes-batchKeepOS tabs)
			(let* ((n (length tabs)))
				(list 'exp
					(fes-carry 'fes_keepT (lambda (j) (list 'Lsyl (irt-pj n j) 'anl))
						(lambda (j) (list 'La1i (fes-tne 0 (nth (- j 1) tabs)))) 1 n 'anr))))
		(define (fes-osKeep tabs)
			(let* ((m (length tabs)))
				(list 'exp
					(fes-iands
						(map
							(lambda (i)
								(irt-app 'fes_keepT 'anl (list 'La1i (fes-tne (nth (- i 1) tabs) 0)) (list 'Lsyl (irt-pj m i) 'anr)))
							(fes-range 1 m))))))
		(theorem F fes_qCallFrm ((w d1 d2 d3 d4 d5 d6 set) (CP Nr OB FP U R class))
			#"fes_qCall w d1 d2 d3 d4 d5 d6 CP Nr OB FP U R -> fes_frm d6 CP Nr OB FP U R"
			(fes-batchNew '(1 2 3 4 5 6)))
		(theorem F fes_qBlkLbl ((w d1 d2 d3 d4 d5 set) (CP Kd N SP Bd R class))
			#"fes_qBlk w d1 d2 d3 d4 d5 CP Kd N SP Bd R -> fes_lbl d5 CP Kd N SP Bd R"
			(fes-batchNew '(1 2 3 6 7)))
		(theorem F fes_qCallKeepFrm ((w d1 d2 d3 d4 d5 d6 set) (CP Nr OB FP U R J N2 B2 F2 U2 R2 class))
			#"fes_qCall w d1 d2 d3 d4 d5 d6 CP Nr OB FP U R -> ~ J = CP -> fes_frm w J N2 B2 F2 U2 R2 -> fes_frm d6 J N2 B2 F2 U2 R2"
			(fes-batchKeepJ 6 6))
		(theorem F fes_qBlkKeepFrm ((w d1 d2 d3 d4 d5 set) (CP Kd N SP Bd R J N2 B2 F2 U2 R2 class))
			#"fes_qBlk w d1 d2 d3 d4 d5 CP Kd N SP Bd R -> ~ J = CP -> fes_frm w J N2 B2 F2 U2 R2 -> fes_frm d5 J N2 B2 F2 U2 R2"
			(fes-batchKeepJ 5 6))
		(theorem F fes_qCallKeepOS ((w d1 d2 d3 d4 d5 d6 set) (CP Nr OB FP U R J Y class))
			#"fes_qCall w d1 d2 d3 d4 d5 d6 CP Nr OB FP U R -> fe_cl w fe_hOS J Y -> fe_cl d6 fe_hOS J Y"
			(fes-batchKeepOS '(1 2 3 4 5 6)))
		(theorem F fes_qBlkKeepOS ((w d1 d2 d3 d4 d5 set) (CP Kd N SP Bd R J Y class))
			#"fes_qBlk w d1 d2 d3 d4 d5 CP Kd N SP Bd R -> fe_cl w fe_hOS J Y -> fe_cl d5 fe_hOS J Y"
			(fes-batchKeepOS '(1 2 3 6 7)))
		(theorem F fes_osKeepFrm ((w d set) (I X J N B F U R class))
			#"fe_up w fe_hOS I X d -> fes_frm w J N B F U R -> fes_frm d J N B F U R"
			(fes-osKeep '(1 2 3 4 5 6)))
		(theorem F fes_osKeepLbl ((w d set) (I X J K N B R1 R2 class))
			#"fe_up w fe_hOS I X d -> fes_lbl w J K N B R1 R2 -> fes_lbl d J K N B R1 R2"
			(fes-osKeep '(1 2 3 6 7)))
		(theorem F fes_osKeepK ((w d set) (I X J Y class))
			#"fe_up w fe_hOS I X d -> fe_cl w fe_hK J Y -> fe_cl d fe_hK J Y"
			(fes-osKeep '(1)))
		(theorem F fes_anex ((bound x set) (a wff) (b (wff x))) #"a /\ E. x b -> E. x (a /\ b)"
			'(Lsyl alanex @ iand (Lsyl ial anl) anr))
		# from `G -> E. x1 .. E. xk Q` and `G /\ Q -> E. y T` to `G -> E. x1 .. E. xk E. y (Q /\ T)`
		(define (fes-exadd k h1 h2)
			(list 'Lmpd h1 (fes-nest k 'eximd (list 'exp (list 'Lsyl 'fes_anex (list 'iand 'anr h2))))))
		# `E. x1 .. E. xk E. y A -> E. y E. x1 .. E. xk A`
		(define (fes-exout k)
			(if (= k 0) 'Lid (list 'Lsyl (fes-exout (- k 1)) (fes-nest (- k 1) 'eximi 'excom))))
		# world after updates `1..k` from the world `hw0` before them, each update `(up j)`, all at an index of
		# 64-bit proof `w64`, with `fe_wv` proofs `wvs` and `~ H = fe_hBT` proofs `nes`
		(define (fes-world k hw0 up w64 wvs nes)
			(if (= k 0) hw0
				(irt-app 'fes_wd (fes-world (- k 1) hw0 up w64 wvs nes) (up k) (list 'La1i w64)
					(list 'La1i (nth (- k 1) wvs)) (list 'La1i (nth (- k 1) nes)))))
		(define (fes-world%m k hw0 up w64 wvs nes)
			(mm1-lazy
				(if (= k 0) (tac-return hw0)
					(tac-bind (fes-world%m (- k 1) hw0 up w64 wvs nes)
						(lambda (%v8)
							(tac-bind (mm1-call up k)
								(lambda (%v9) (tac-return (irt-app 'fes_wd %v8 %v9 (list 'La1i w64) (list 'La1i (nth (- k 1) wvs)) (list 'La1i (nth (- k 1) nes)))))))))))
		# proof of `G -> fes_nx S a` for a batch of `n` updates on tables `tabs` at index `hcp`, values with `fe_wv`
		# proofs `wvs` and set proofs `sets`, new cells by `newlem`; hypotheses named as in `fes_nxCall`
		(define (fes-ups n step j acc)
			(if (< n j) acc (fes-ups n step (+ j 1) (fes-exadd (- j 1) acc (step j)))))
		(define (fes-ups%m n step j acc)
			(mm1-lazy
				(if (< n j) (tac-return acc)
					(tac-bind
						(tac-bind (mm1-call step j) (lambda (%v10) (tac-return (fes-exadd (- j 1) acc %v10))))
						(lambda (%v11) (fes-ups%m n step (+ j 1) %v11))))))
		(define (fes-upkind n tabs wvs sets newlem) (define nes (map (lambda (t) (fes-tne t 8)) tabs))
			(define (cells t world) (list 'Lsyl (irt-pj 9 (+ t 1)) (list 'Lsyl 'anl world)))
			(define (step j)
				(irt-app 'fes_upEx
					(cells (nth (- j 1) tabs)
						(fes-world (- j 1) '(Lsyl hw anl) (lambda (i) (list 'Lsyl (irt-pj (- j 1) i) 'anr))
							'hcp wvs nes)) '(La1i hcp) (list 'La1i (nth (- j 1) sets))))
			(define first (irt-app 'fes_upEx (cells (car tabs) 'hw) '(La1i hcp) (list 'La1i (car sets))))
			(define ctxQ '(Lsyl anl anr))
			(define worldN
				(fes-world n '(Lsyl hw anl) (lambda (i) (list 'Lsyl (irt-pj n i) ctxQ)) 'hcp wvs nes))
			(define inner
				(list 'Lmpd (list 'Lsyl newlem ctxQ) (list 'Lmpd worldN (list 'Lmpd ctxQ '(Lsyl hS anl)))))
			(list 'fes_nxI 'hh '(fes_hr hr)
				(list 'Lsyl (fes-exout n) (fes-exadd n (fes-ups n step 2 first) '(La1i (ax_mp hf fes_goEx))))
				(list 'La1i (fes-nest n 'eex '(Lsyl fes_goU anr)))
				(fes-nest n 'sem_eexd (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'fes_goJ inner))))))
		(theorem F fes_w64Cong ((A B class)) #"A = B -> (ws_w64 A <-> ws_w64 B)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(ws_w64 A) 'A))))
		(theorem F fes_lt64n7 () #"paLT ws_n7 word_mod64"
			'(ordTrans ws_n7Nat ws_xLt7 wasm_mod32Lt64))
		(define (fes-dblR k na nb0 p)
			(if (= k 0) p (list 'ws_ltDbl na (fes-nest (- k 1) 'gd0 nb0) (fes-dblR (- k 1) na nb0 p))))
		(define (fes-dbl2 k na0 nb0 p)
			(if (= k 0) p
				(list 'fes_dbl2 (fes-nest (- k 1) 'gd0 na0) (fes-nest (- k 1) 'gd0 nb0)
					(fes-dbl2 (- k 1) na0 nb0 p))))
		(define (fes-mulT k)
			(if (= k 0) '(mEqTr (Tmuleq2 Tb10) (Tmul12 ws_n7Nat))
				(list 'Teqtr (list 'fes_mulTb0 'ws_n7Nat (fes-nest (- k 1) 'gd0 'tu1))
					(list 'Tb0eq (fes-mulT (- k 1))))))
		(define (fes-add a b)
			(if (= b 0) (list 'pAdd0 (ws-xnk a))
				(list 'mEqTr (list 'pAddS (ws-xnk a) (ws-xnk (- b 1))) (list 'Tsuceq (fes-add a (- b 1))))))
		(theorem F fes_dbl2 ((A B class) (na #"pNat A") (nb #"pNat B") (h #"paLT A B"))
			#"paLT (Tb0 A) (Tb0 B)"
			'(ordTrans (pAddNat na na) (ax_mp tru @ bytes_shiftLt (La1i na) (La1i na) (La1i h))
				(mpbir (fes_ltCongL @ Taddcom na nb) @ ax_mp tru @ bytes_shiftLt (La1i nb) (La1i na) (La1i h))))
		(theorem F fes_mulTb0 ((A B class)) #"pNat A -> pNat B -> pMul A (Tb0 B) = Tb0 (pMul A B)"
			'(exp @ Dmuladd anl anr anr))
		(theorem F fes_lt7u8 () #"paLT ws_n7 u8"
			'(mpbi
				(ordLtCongR @ Teqtr
					(Tsuceq @ Teqtr
						(Tsuceq @ Teqtr
							(Tsuceq @ Teqtr
								(Tsuceq @ Teqtr (Tsuceq @ Teqtr (Tsuceq @ Teqtr (Tsuceq wasm_succ0) wasm_succ1) wasm_succ2) wasm_succ3)
								wasm_succ4) wasm_succ5) wasm_succ6) wasm_succ7) (ordLtSuccSelf ws_n7Nat)))
		(theorem F fes_lt8 () #"paLT ws_n8 word_mod64"
			(list 'ordTrans 'ws_n8Nat
				(list 'mpbi '(fes_ltCongL ws_n4n4)
					(list 'fes_dbl2 'ws_n4Nat (fes-nest 28 'gd0 'tu8)
						(fes-dblR 28 'ws_n4Nat 'tu8 (list 'ordTrans 'ws_n4Nat (ws-xlt 4 7) 'fes_lt7u8))))
				'wasm_mod32Lt64))
		(theorem F fes_wE7 () #"ws_w64 (pMul ws_n7 u100000000)"
			(list 'iani '(pMulNat ws_n7Nat tu100000000)
				(list 'mpbir (list 'fes_ltCongL (fes-mulT 32))
					(fes-dblR 29 (fes-nest 32 'gd0 'ws_n7Nat) 'tu800000000
						(fes-dbl2 32 'ws_n7Nat 'tu8 'fes_lt7u8)))))
		(theorem F fes_wX1 () #"ws_w64 (pMul (ms mz) u100000000)"
			'(mpbir (fes_w64Cong @ Tmul11 tu100000000) @ iani tu100000000 wasm_mod32Lt64))
		(theorem F fes_w0 () #"ws_w64 mz"
			`(iani pZeroNat @ ordTrans pZeroNat ,(ws-xlt 0 7) fes_lt64n7))
		(theorem F fes_w1 () #"ws_w64 (ms mz)"
			`(iani ,(ws-xnk 1) @ ordTrans ,(ws-xnk 1) ,(ws-xlt 1 7) fes_lt64n7))
		(theorem F fes_w2 () #"ws_w64 (ms (ms mz))"
			`(iani ,(ws-xnk 2) @ ordTrans ,(ws-xnk 2) ,(ws-xlt 2 7) fes_lt64n7))
		(theorem F fes_w3 () #"ws_w64 (ms (ms (ms mz)))"
			`(iani ,(ws-xnk 3) @ ordTrans ,(ws-xnk 3) ,(ws-xlt 3 7) fes_lt64n7))
		(theorem F fes_w4 () #"ws_w64 ws_n4"
			`(iani ws_n4Nat @ ordTrans ws_n4Nat ,(ws-xlt 4 7) fes_lt64n7))
		(theorem F fes_w7 () #"ws_w64 ws_n7"
			'(iani ws_n7Nat fes_lt64n7))
		(theorem F fes_w8 () #"ws_w64 ws_n8"
			'(iani ws_n8Nat fes_lt8))
		(theorem F fes_wcz () #"ws_w64 cz"
			'(mpbir (fes_w64Cong fe_czMz) fes_w0))
		(theorem F fes_ne01 () #"~ mz = ms mz"
			'(mt Teqcom @ pPeano1 pZeroNat))
		(theorem F fes_ne02 () #"~ mz = ms (ms mz)"
			'(mt Teqcom @ pPeano1 @ pSuccNat pZeroNat))
		(theorem F fes_ne12 () #"~ ms mz = ms (ms mz)"
			'(mtbir (pPeano2 pZeroNat @ pSuccNat pZeroNat) fes_ne01))
		(theorem F fes_neCz2 () #"~ cz = c2"
			'(mtbir (bitr (Teqeq1 fe_czMz) (Teqeq2 fe_c2Ms)) fes_ne02))
		(theorem F fes_c2w () #"ws_w64 c2"
			`(mpbir (ax_mp fe_c2Ms fes_w64Cong) @ iani (pSuccNat @ pSuccNat pZeroNat) @ ordTrans
				(pSuccNat @ pSuccNat pZeroNat) ,(ws-xlt 2 7) fes_lt64n7))
		(theorem F fes_nxCall
			((bound o b d1 d2 d3 d4 d5 d6 set) (G wff) (B S CP Nr OB FP U R class) (F (class d6)) (a w set)
				(hh #"G -> yHas (ir_dom fe_xProg) a")
				(hr
					#"G -> (yRun (ir_den word_V fe_xProg) a o <-> E. d1 E. d2 E. d3 E. d4 E. d5 E. d6 (fes_qCall w d1 d2 d3 d4 d5 d6 CP Nr OB FP U R /\ fe_go o F))")
				(hw #"G -> fe_world word_V fe_xProg B w") (hcp #"ws_w64 CP") (hnr #"ws_w64 Nr")
				(hob #"ws_w64 OB") (hfp #"ws_w64 FP") (hu #"ws_w64 U") (hrh #"fe_has fe_xProg R fe_S0")
				(hrs #"ws_isSet R") (hf #"ws_isSet F")
				(hS
					#"G -> fes_qCall w d1 d2 d3 d4 d5 d6 CP Nr OB FP U R -> fe_world word_V fe_xProg B d6 -> fes_frm d6 CP Nr OB FP U R -> b = F -> b ec. S"))
			#"G -> fes_nx S a"
			(fes-upkind 6 '(1 2 3 4 5 6)
				'((ax_mp fes_c2w fes_wv1) (ax_mp hnr fes_wv2) (ax_mp hob fes_wv3) (ax_mp hfp fes_wv4)
					(ax_mp hu fes_wv5) (ax_mp hrh fes_wv6))
				'((ax_mp fes_c2w fes_set) (ax_mp hnr fes_set) (ax_mp hob fes_set) (ax_mp hfp fes_set)
					(ax_mp hu fes_set) hrs) 'fes_qCallFrm))
		(theorem F fes_nxBlk
			((bound o b d1 d2 d3 d4 d5 set) (G wff) (B S CP Kd N SP Bd R class) (F (class d5)) (a w set)
				(hh #"G -> yHas (ir_dom fe_xProg) a")
				(hr
					#"G -> (yRun (ir_den word_V fe_xProg) a o <-> E. d1 E. d2 E. d3 E. d4 E. d5 (fes_qBlk w d1 d2 d3 d4 d5 CP Kd N SP Bd R /\ fe_go o F))")
				(hw #"G -> fe_world word_V fe_xProg B w") (hcp #"ws_w64 CP") (hkd #"ws_w64 Kd")
				(hn #"ws_w64 N") (hsp #"ws_w64 SP") (hbh #"fe_has fe_xProg Bd fe_S0") (hbs #"ws_isSet Bd")
				(hrh #"fe_has fe_xProg R fe_S0") (hrs #"ws_isSet R") (hf #"ws_isSet F")
				(hS
					#"G -> fes_qBlk w d1 d2 d3 d4 d5 CP Kd N SP Bd R -> fe_world word_V fe_xProg B d5 -> fes_lbl d5 CP Kd N SP Bd R -> b = F -> b ec. S"))
			#"G -> fes_nx S a"
			(fes-upkind 5 '(1 2 3 6 7)
				'((ax_mp hkd fes_wv1) (ax_mp hn fes_wv2) (ax_mp hsp fes_wv3) (ax_mp hbh fes_wv6)
					(ax_mp hrh fes_wv7)) '((ax_mp hkd fes_set) (ax_mp hn fes_set) (ax_mp hsp fes_set) hbs hrs)
				'fes_qBlkLbl))
		(theorem F fes_nxOS
			((bound o b d set) (G wff) (B S I X class) (F (class d)) (a w set)
				(hh #"G -> yHas (ir_dom fe_xProg) a")
				(hr #"G -> (yRun (ir_den word_V fe_xProg) a o <-> E. d (fe_up w fe_hOS I X d /\ fe_go o F))")
				(hw #"G -> fe_world word_V fe_xProg B w") (hi #"ws_w64 I") (hx #"ws_w64 X") (hf #"ws_isSet F")
				(hS #"G -> fe_up w fe_hOS I X d -> fe_world word_V fe_xProg B d -> b = F -> b ec. S"))
			#"G -> fes_nx S a"
			`(fes_nxI hh (fes_hr hr)
				(Lsyl ,(fes-exout 1)
					,(fes-exadd 1
						(irt-app 'fes_upEx `(Lsyl ,(irt-pj 9 1) (Lsyl anl hw)) '(La1i hi)
							'(La1i (ax_mp hx fes_set))) '(La1i (ax_mp hf fes_goEx))))
				(La1i @ eex @ Lsyl fes_goU anr)
				(sem_eexd @ exp @ Lmpd (Lsyl anr anr) @ fes_goJ @ Lmpd
					,(fes-world 1 '(Lsyl hw anl) (lambda (j) '(Lsyl anl anr)) 'hi '((ax_mp hx fes_wv0))
						(list (fes-tne 0 8))) (Lmpd (Lsyl anl anr) (Lsyl hS anl)))))
		# The configurations of the closed trace under budget `B` (PROGRESS.md), with the cells later states read
		(def F fes_s1 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg fe_aEntry (ms mz) mz mz mz w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS mz (pMul (ms mz) u100000000)))}")
		(def F fes_s2 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg fe_cInvoke (ms mz) mz mz mz w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS mz (pMul (ms mz) u100000000)))}")
		(def F fes_s3 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfgZ fe_aZf (ms mz) mz (ms mz) mz (ms mz) ws_n4 ws_xBody w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS mz (pMul (ms mz) u100000000) /\ fes_frm w mz (ms mz) mz mz mz mz))}")
		(def F fes_s4 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xBody (ms mz) mz (ms mz) ws_n4 w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS mz (pMul (ms mz) u100000000) /\ fes_frm w mz (ms mz) mz mz mz mz))}")
		(def F fes_s5 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xArm (ms mz) mz (ms (ms mz)) ws_n4 w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS mz (pMul (ms mz) u100000000) /\ fes_frm w mz (ms mz) mz mz mz mz /\ fes_lbl w (ms mz) cz mz (ms mz) ws_xArm ws_xTail))}")
		(def F fes_s6 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xCond (ms (ms mz)) mz (ms (ms mz)) ws_n4 w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS (ms mz) (pMul (ms mz) u100000000) /\ fes_frm w mz (ms mz) mz mz mz mz /\ fes_lbl w (ms mz) cz mz (ms mz) ws_xArm ws_xTail))}")
		(def F fes_s7 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg (fe_brCode mz ws_xSeven) (ms mz) mz (ms (ms mz)) ws_n4 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fes_lbl w (ms mz) cz mz (ms mz) ws_xArm ws_xTail))}")
		(def F fes_s8 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfgC fe_aCp (ms mz) (ms mz) mz (ms mz) mz (ms mz) ws_n4 ws_xTail w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz))}")
		(def F fes_s9 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xTail (ms mz) mz (ms mz) ws_n4 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz))}")
		(def F fes_s10 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xCall (ms (ms mz)) mz (ms mz) ws_n4 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fe_cl w fe_hOS (ms mz) mz))}")
		(def F fes_s11 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfgZ fe_aZf (ms (ms mz)) mz (ms (ms mz)) (ms mz) (ms (ms mz)) ws_n8 ws_xBody w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fe_cl w fe_hOS (ms mz) mz /\ fes_frm w (ms mz) (ms mz) (ms mz) mz ws_n4 ws_xRet))}")
		(def F fes_s12 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xBody (ms (ms mz)) (ms mz) (ms (ms mz)) ws_n8 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fe_cl w fe_hOS (ms mz) mz /\ fes_frm w (ms mz) (ms mz) (ms mz) mz ws_n4 ws_xRet))}")
		(def F fes_s13 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xArm (ms (ms mz)) (ms mz) (ms (ms (ms mz))) ws_n8 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fe_cl w fe_hOS (ms mz) mz /\ fes_frm w (ms mz) (ms mz) (ms mz) mz ws_n4 ws_xRet /\ fe_cl w fe_hK (ms (ms mz)) cz))}")
		(def F fes_s14 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xCond (ms (ms (ms mz))) (ms mz) (ms (ms (ms mz))) ws_n8 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fes_frm w (ms mz) (ms mz) (ms mz) mz ws_n4 ws_xRet /\ fe_cl w fe_hK (ms (ms mz)) cz /\ fe_cl w fe_hOS (ms (ms mz)) mz))}")
		(def F fes_s15 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xSeven (ms (ms mz)) (ms mz) (ms (ms (ms mz))) ws_n8 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fes_frm w (ms mz) (ms mz) (ms mz) mz ws_n4 ws_xRet /\ fe_cl w fe_hK (ms (ms mz)) cz))}")
		(def F fes_s16 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xRet (ms (ms (ms mz))) (ms mz) (ms (ms (ms mz))) ws_n8 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fes_frm w (ms mz) (ms mz) (ms mz) mz ws_n4 ws_xRet /\ fe_cl w fe_hK (ms (ms mz)) cz /\ fe_cl w fe_hOS (ms (ms mz)) (pMul ws_n7 u100000000)))}")
		(def F fes_s17 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xRet (ms (ms (ms mz))) (ms mz) (ms (ms mz)) ws_n8 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fes_frm w (ms mz) (ms mz) (ms mz) mz ws_n4 ws_xRet /\ fe_cl w fe_hOS (ms (ms mz)) (pMul ws_n7 u100000000)))}")
		(def F fes_s18 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg fe_aRet (ms (ms (ms mz))) (ms mz) (ms (ms mz)) ws_n8 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fes_frm w (ms mz) (ms mz) (ms mz) mz ws_n4 ws_xRet /\ fe_cl w fe_hOS (ms (ms mz)) (pMul ws_n7 u100000000)))}")
		(def F fes_s19 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfgC fe_aCp (ms (ms mz)) (ms mz) (ms mz) (ms (ms mz)) mz (ms mz) ws_n4 ws_xRet w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fe_cl w fe_hOS (ms (ms mz)) (pMul ws_n7 u100000000)))}")
		(def F fes_s20 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfgC fe_aCp (ms (ms (ms mz))) (ms (ms mz)) mz (ms (ms mz)) mz (ms mz) ws_n4 ws_xRet w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fe_cl w fe_hOS (ms mz) (pMul ws_n7 u100000000)))}")
		(def F fes_s21 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg ws_xRet (ms (ms mz)) mz (ms mz) ws_n4 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fe_cl w fe_hOS (ms mz) (pMul ws_n7 u100000000)))}")
		(def F fes_s22 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg fe_aRet (ms (ms mz)) mz (ms mz) ws_n4 w /\ (fe_world word_V fe_xProg B w /\ fes_frm w mz (ms mz) mz mz mz mz /\ fe_cl w fe_hOS (ms mz) (pMul ws_n7 u100000000)))}")
		(def F fes_s23 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfgC fe_aCp (ms mz) mz (ms mz) (ms mz) mz mz mz mz w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS (ms mz) (pMul ws_n7 u100000000)))}")
		(def F fes_s24 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfgC fe_aCp (ms (ms mz)) (ms mz) mz (ms mz) mz mz mz mz w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS mz (pMul ws_n7 u100000000)))}")
		(def F fes_s25 ((B class) (dummy d w set)) class
			#"{d | E. w (d = fe_cfg mz (ms mz) mz mz mz w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS mz (pMul ws_n7 u100000000)))}")
		(define (fes-L x) (list 'La1i x))
		# item `i` (1 the world) of the facts of a state with `m` cells, from `a = C /\ facts`
		(define (fes-gp m i) (list 'Lsyl (irt-pj (+ m 1) i) 'anr))
		# membership in a state class from its equation and facts
		(define (fes-memI eq ps)
			(list 'Lsyl '(bi2i fes_memE) (list 'Lsyl 'iex (list 'iand eq (fes-iands ps)))))
		(define (fes-w k) (nth k '(fes_w0 fes_w1 fes_w2 fes_w3 fes_w4 _ _ fes_w7 fes_w8)))
		(define (fes-R a b c d) (list 'iani (list 'iani (list 'iani (fes-w a) (fes-w b)) (fes-w c)) (fes-w d)))
		(define (fes-go m hh hr hc items)
			(list 'fes_nxGo hh hr hc
				(list 'exp (fes-memI 'anr (map (lambda (i) (list 'Lsyl (fes-gp m i) 'anl)) items)))))
		# `hS` of an update kind with `k` antecedents (`G` first, the equation last) and items `ps`
		(define (fes-upS k ps) (fes-nest (- k 1) 'exp (fes-memI (irt-pj k k) ps)))
		(define (fes-gk k m i) (list 'Lsyl (fes-gp m i) (irt-pj k 1)))
		(define (fes-wrap pf) (list 'sylbi 'fes_memE (list 'eex pf)))
		(theorem F fes_t1 ((B class) (a set)) #"a ec. fes_s1 B -> fes_nx (fes_s2 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 1
						(irt-app 'fes_hasCfg (fes-L 'fe_xhEntry) (fes-L 'fe_xsEntry) (fes-L (fes-R 1 0 0 0))
							'anl)
						(irt-app 'fe_rInvoke (fes-L 'fe_xbEntry) (fes-L 'fe_xsEntry) 'anl
							(fes-L (fes-R 1 0 0 0)) (fes-L 'fe_xhInvoke))
						(fes-L (list 'fes_cfgSet 'fe_xsInvoke (fes-R 1 0 0 0))) '(1 2)))))
		# the budget cell and its 64-bit proof of the world of a state with `m` cells
		(define (fes-bud m)
			(list (list 'Lsyl 'anl (irt-app 'fe_budgetRead (fes-gp m 1)))
				(list 'Lsyl 'anr (irt-app 'fe_budgetRead (fes-gp m 1)))))
		(define fes-Ls
			(mm1-fix-variadic (lambda (fes-Ls %args) (let* ((xs (list-tail %args 0))) (map fes-L xs)))))
		(define append
			(mm1-fix-variadic
				(lambda (append %args)
					(let* ((ls (list-tail %args 0)))
						(if (mm1-null? ls) '() (app2 (car ls) (mm1-apply-variadic append (cdr ls))))))))
		(theorem F fes_nlt ((A B class) (na #"pNat A") (h #"paLT B A")) #"~ paLT A B"
			'(mt (Lmpd (La1i h) (ordTrans na)) (ordIrrefl na)))
		(theorem F fes_t2 ((B class) (a set) (hb #"~ paLT B ws_n4")) #"a ec. fes_s2 B -> fes_nx (fes_s3 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				(fes-wrap
					(list 'fes_nxCall
						(irt-app 'fes_hasCfg (fes-L 'fe_xhInvoke) (fes-L 'fe_xsInvoke) (fes-L (fes-R 1 0 0 0))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rCallFit (fes-L 'fe_xbInvoke) (fes-L 'fe_xsInvoke)
							'anl (fes-L (fes-R 1 0 0 0)) (list 'Lsyl 'anl (fes-gp 1 1))
							(append (fes-Ls 'fes_w1 'fes_w0 'fes_w1 'fes_w4) (fes-bud 1) (fes-Ls 'hb)
								(fes-Ls (fes-add 0 1) 'fes_w0 (fes-add 1 0) 'fes_w1 (fes-add 0 1) 'fes_w1 (fes-add 0 4) 'fes_w4 'fe_xsBody '(fes_set fes_w0) 'fe_xhEnd 'fe_xhBody 'fe_xhZf)))
						(fes-gp 1 1) 'fes_w0 'fes_w1 'fes_w0 'fes_w0 'fes_w0 'fe_xhEnd '(fes_set fes_w0)
						(list 'fes_cfgZSet 'fe_xsZf 'fes_w1 'fes_w0 (fes-R 1 0 1 4) 'fe_xsBody)
						(fes-upS 5
							(list (irt-pj 5 3) (irt-app 'fes_qCallKeepOS (irt-pj 5 2) (fes-gk 5 1 2))
								(irt-pj 5 4)))))))
		(theorem F fes_X1ne () #"~ pMul (ms mz) u100000000 = mz"
			`(mt
				(mpbid ordLtCongR @ La1i @ mpbir (ordLtCongR @ Tmul11 tu100000000) @ ordTrans pZeroNat
					,(ws-xlt 0 7) ws_xLt7) (ordIrrefl pZeroNat)))
		(theorem F fes_clCongY ((w set) (H I X Y class)) #"X = Y -> (fe_cl w H I X <-> fe_cl w H I Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fe_cl w H I X) 'X))))
		(theorem F fes_t3 ((B class) (a set)) #"a ec. fes_s3 B -> fes_nx (fes_s4 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 2
						(mm1-apply-variadic irt-app 'fes_hasCfgZ
							(append (fes-Ls 'fe_xhZf 'fe_xsZf 'fes_w1 'fes_w0 (fes-R 1 0 1 4) 'fe_xsBody)
								'(anl)))
						(mm1-apply-variadic irt-app 'fe_rZf0 (fes-L 'fe_xbZf) (fes-L 'fe_xsZf) 'anl
							(fes-Ls 'fes_w1 (fes-R 1 0 1 4) 'fe_xsBody 'fe_xhBody))
						(fes-L (list 'fes_cfgSet 'fe_xsBody (fes-R 1 0 1 4))) '(1 2 3)))))
		(theorem F fes_t4 ((B class) (a set)) #"a ec. fes_s4 B -> fes_nx (fes_s5 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				(fes-wrap
					(list 'fes_nxBlk
						(irt-app 'fes_hasCfg (fes-L 'fe_xhBody) (fes-L 'fe_xsBody) (fes-L (fes-R 1 0 1 4))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rBlock (fes-L 'fe_xbBody) (fes-L 'fe_xsBody) 'anl
							(fes-L (fes-R 1 0 1 4)) (list 'Lsyl 'anl (fes-gp 2 1))
							(fes-Ls 'fes_wcz 'fes_w0 'fe_xsArm 'fe_xsTail 'fe_xhArm 'fe_xhTail (fes-add 1 1)
								'fes_w2)) (fes-gp 2 1) 'fes_w1 'fes_wcz 'fes_w0 'fes_w1 'fe_xhArm 'fe_xsArm
						'fe_xhTail 'fe_xsTail (list 'fes_cfgSet 'fe_xsArm (fes-R 1 0 2 4))
						(fes-upS 5
							(list (irt-pj 5 3) (irt-app 'fes_qBlkKeepOS (irt-pj 5 2) (fes-gk 5 2 2))
								(irt-app 'fes_qBlkKeepFrm (irt-pj 5 2) (fes-L 'fes_ne01) (fes-gk 5 2 3))
								(irt-pj 5 4)))))))
		(theorem F fes_t5 ((B class) (a set)) #"a ec. fes_s5 B -> fes_nx (fes_s6 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(fes-wrap
					(list 'fes_nxOS
						(irt-app 'fes_hasCfg (fes-L 'fe_xhArm) (fes-L 'fe_xsArm) (fes-L (fes-R 1 0 2 4)) 'anl)
						(mm1-apply-variadic irt-app 'fe_rGet (fes-L 'fe_xbArm) (fes-L 'fe_xsArm) 'anl
							(fes-L (fes-R 1 0 2 4)) (list 'Lsyl 'anl (fes-gp 3 1)) (fes-L 'fes_w0)
							(fes-L (fes-add 0 0)) (fes-L 'fes_w0) (fes-gp 3 2)
							(fes-Ls 'fes_wX1 (fes-add 1 1) 'fes_w2 'fe_xsCond 'fe_xhCond)) (fes-gp 3 1)
						'fes_w1 'fes_wX1 (list 'fes_cfgSet 'fe_xsCond (fes-R 2 0 2 4))
						(fes-upS 4
							(list (irt-pj 4 3) (list 'Lsyl 'fes_upGet (irt-pj 4 2))
								(irt-app 'fes_osKeepFrm (irt-pj 4 2) (fes-gk 4 3 3))
								(irt-app 'fes_osKeepLbl (irt-pj 4 2) (fes-gk 4 3 4))))))))
		(theorem F fes_t6 ((B class) (a set)) #"a ec. fes_s6 B -> fes_nx (fes_s7 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 3
						(irt-app 'fes_hasCfg (fes-L 'fe_xhCond) (fes-L 'fe_xsCond) (fes-L (fes-R 2 0 2 4))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rBrIfNz (fes-L 'fe_xbCond) (fes-L 'fe_xsCond) 'anl
							(fes-L (fes-R 2 0 2 4)) (fes-L (fes-add 1 1)) (fes-L 'fes_w1) (fes-gp 3 2)
							(fes-Ls 'fes_wX1 'fes_X1ne 'fe_xsSeven 'fe_xsBr 'fe_xhSeven 'fe_xhBr))
						(fes-L (list 'fes_cfgSet 'fe_xsBr (fes-R 1 0 2 4))) '(1 3 4)))))
		(theorem F fes_t7 ((B class) (a set)) #"a ec. fes_s7 B -> fes_nx (fes_s8 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 2
						(irt-app 'fes_hasCfg (fes-L 'fe_xhBr) (fes-L 'fe_xsBr) (fes-L (fes-R 1 0 2 4)) 'anl)
						(mm1-apply-variadic irt-app 'fe_rBr0Blk (fes-L 'fe_xbBr) (fes-L 'fe_xsBr) 'anl
							(fes-L (fes-R 1 0 2 4)) (fes-L (fes-add 1 1)) (fes-L 'fes_w1)
							(list 'Lsyl '(bi1i (fes_clCongY fe_czMz)) (list 'Lsyl (irt-pj 5 1) (fes-gp 2 3)))
							(list 'Lsyl (irt-pj 5 2) (fes-gp 2 3)) (fes-L 'fes_w0)
							(list 'Lsyl (irt-pj 5 3) (fes-gp 2 3)) (fes-L 'fes_w1)
							(list 'Lsyl (irt-pj 5 5) (fes-gp 2 3))
							(fes-Ls 'fe_xhTail (fes-add 1 0) 'fes_w1 (fes-add 1 0) 'fes_w1 'fe_xhHRet 'fe_xhCp))
						(fes-L (list 'fes_cfgCSet 'fe_xsCp 'fes_w1 'fes_w1 'fes_w0 (fes-R 1 0 1 4) 'fe_xsTail))
						'(1 2)))))
		(theorem F fes_t8 ((B class) (a set)) #"a ec. fes_s8 B -> fes_nx (fes_s9 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 1
						(mm1-apply-variadic irt-app 'fes_hasCfgC
							(append
								(fes-Ls 'fe_xhCp 'fe_xsCp 'fes_w1 'fes_w1 'fes_w0 (fes-R 1 0 1 4) 'fe_xsTail)
								'(anl)))
						(mm1-apply-variadic irt-app 'fe_rCp0 (fes-L 'fe_xbCp) (fes-L 'fe_xsCp) 'anl
							(fes-Ls 'fes_w1 'fes_w1 (fes-R 1 0 1 4) 'fe_xsTail 'fe_xhTail))
						(fes-L (list 'fes_cfgSet 'fe_xsTail (fes-R 1 0 1 4))) '(1 2)))))
		(theorem F fes_t9 ((B class) (a set)) #"a ec. fes_s9 B -> fes_nx (fes_s10 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(fes-wrap
					(list 'fes_nxOS
						(irt-app 'fes_hasCfg (fes-L 'fe_xhTail) (fes-L 'fe_xsTail) (fes-L (fes-R 1 0 1 4))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rConst (fes-L 'fe_xbTail) (fes-L 'fe_xsTail) 'anl
							(fes-L (fes-R 1 0 1 4)) (list 'Lsyl 'anl (fes-gp 1 1))
							(fes-Ls 'fes_w0 (fes-add 1 1) 'fes_w2 'fe_xsCall 'fe_xhCall)) (fes-gp 1 1) 'fes_w1
						'fes_w0 (list 'fes_cfgSet 'fe_xsCall (fes-R 2 0 1 4))
						(fes-upS 4
							(list (irt-pj 4 3) (irt-app 'fes_osKeepFrm (irt-pj 4 2) (fes-gk 4 1 2))
								(list 'Lsyl 'fes_upGet (irt-pj 4 2))))))))
		(theorem F fes_t10 ((a set)) #"a ec. fes_s10 ws_n8 -> fes_nx (fes_s11 ws_n8) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				(fes-wrap
					(list 'fes_nxCall
						(irt-app 'fes_hasCfg (fes-L 'fe_xhCall) (fes-L 'fe_xsCall) (fes-L (fes-R 2 0 1 4))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rCallFit (fes-L 'fe_xbCall) (fes-L 'fe_xsCall) 'anl
							(fes-L (fes-R 2 0 1 4)) (list 'Lsyl 'anl (fes-gp 2 1))
							(append (fes-Ls 'fes_w1 'fes_w0 'fes_w1 'fes_w4) (fes-bud 2)
								(fes-Ls '(ordIrrefl ws_n8Nat))
								(fes-Ls (fes-add 1 1) 'fes_w1 (fes-add 2 0) 'fes_w2 (fes-add 1 1) 'fes_w2 'ws_n4n4 'fes_w8 'fe_xsBody 'fe_xsRet 'fe_xhRet 'fe_xhBody 'fe_xhZf)))
						(fes-gp 2 1) 'fes_w1 'fes_w1 'fes_w1 'fes_w0 'fes_w4 'fe_xhRet 'fe_xsRet
						(list 'fes_cfgZSet 'fe_xsZf 'fes_w2 'fes_w0 (fes-R 2 1 2 8) 'fe_xsBody)
						(fes-upS 5
							(list (irt-pj 5 3)
								(irt-app 'fes_qCallKeepFrm (irt-pj 5 2) (fes-L 'fes_ne01) (fes-gk 5 2 2))
								(irt-app 'fes_qCallKeepOS (irt-pj 5 2) (fes-gk 5 2 3)) (irt-pj 5 4)))))))
		(theorem F fes_t11 ((B class) (a set)) #"a ec. fes_s11 B -> fes_nx (fes_s12 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 3
						(mm1-apply-variadic irt-app 'fes_hasCfgZ
							(append (fes-Ls 'fe_xhZf 'fe_xsZf 'fes_w2 'fes_w0 (fes-R 2 1 2 8) 'fe_xsBody)
								'(anl)))
						(mm1-apply-variadic irt-app 'fe_rZf0 (fes-L 'fe_xbZf) (fes-L 'fe_xsZf) 'anl
							(fes-Ls 'fes_w2 (fes-R 2 1 2 8) 'fe_xsBody 'fe_xhBody))
						(fes-L (list 'fes_cfgSet 'fe_xsBody (fes-R 2 1 2 8))) '(1 2 3 4)))))
		(theorem F fes_t12 ((B class) (a set)) #"a ec. fes_s12 B -> fes_nx (fes_s13 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				(fes-wrap
					(list 'fes_nxBlk
						(irt-app 'fes_hasCfg (fes-L 'fe_xhBody) (fes-L 'fe_xsBody) (fes-L (fes-R 2 1 2 8))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rBlock (fes-L 'fe_xbBody) (fes-L 'fe_xsBody) 'anl
							(fes-L (fes-R 2 1 2 8)) (list 'Lsyl 'anl (fes-gp 3 1))
							(fes-Ls 'fes_wcz 'fes_w0 'fe_xsArm 'fe_xsTail 'fe_xhArm 'fe_xhTail (fes-add 2 1)
								'fes_w3)) (fes-gp 3 1) 'fes_w2 'fes_wcz 'fes_w0 'fes_w2 'fe_xhArm 'fe_xsArm
						'fe_xhTail 'fe_xsTail (list 'fes_cfgSet 'fe_xsArm (fes-R 2 1 3 8))
						(fes-upS 5
							(list (irt-pj 5 3)
								(irt-app 'fes_qBlkKeepFrm (irt-pj 5 2) (fes-L 'fes_ne02) (fes-gk 5 3 2))
								(irt-app 'fes_qBlkKeepOS (irt-pj 5 2) (fes-gk 5 3 3))
								(irt-app 'fes_qBlkKeepFrm (irt-pj 5 2) (fes-L 'fes_ne12) (fes-gk 5 3 4))
								(list 'Lsyl (irt-pj 5 1) (irt-pj 5 4))))))))
		(theorem F fes_t13 ((B class) (a set)) #"a ec. fes_s13 B -> fes_nx (fes_s14 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(fes-wrap
					(list 'fes_nxOS
						(irt-app 'fes_hasCfg (fes-L 'fe_xhArm) (fes-L 'fe_xsArm) (fes-L (fes-R 2 1 3 8)) 'anl)
						(mm1-apply-variadic irt-app 'fe_rGet (fes-L 'fe_xbArm) (fes-L 'fe_xsArm) 'anl
							(fes-L (fes-R 2 1 3 8)) (list 'Lsyl 'anl (fes-gp 4 1)) (fes-L 'fes_w0)
							(fes-L (fes-add 1 0)) (fes-L 'fes_w1) (fes-gp 4 3)
							(fes-Ls 'fes_w0 (fes-add 2 1) 'fes_w3 'fe_xsCond 'fe_xhCond)) (fes-gp 4 1) 'fes_w2
						'fes_w0 (list 'fes_cfgSet 'fe_xsCond (fes-R 3 1 3 8))
						(fes-upS 4
							(list (irt-pj 4 3) (irt-app 'fes_osKeepFrm (irt-pj 4 2) (fes-gk 4 4 2))
								(irt-app 'fes_osKeepFrm (irt-pj 4 2) (fes-gk 4 4 4))
								(irt-app 'fes_osKeepK (irt-pj 4 2) (fes-gk 4 4 5))
								(list 'Lsyl 'fes_upGet (irt-pj 4 2))))))))
		(theorem F fes_t14 ((B class) (a set)) #"a ec. fes_s14 B -> fes_nx (fes_s15 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 4
						(irt-app 'fes_hasCfg (fes-L 'fe_xhCond) (fes-L 'fe_xsCond) (fes-L (fes-R 3 1 3 8))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rBrIfZ (fes-L 'fe_xbCond) (fes-L 'fe_xsCond) 'anl
							(fes-L (fes-R 3 1 3 8)) (fes-L (fes-add 2 1)) (fes-L 'fes_w2) (fes-gp 4 5)
							(fes-Ls 'fe_xsSeven 'fe_xsBr 'fe_xhSeven 'fe_xhBr))
						(fes-L (list 'fes_cfgSet 'fe_xsSeven (fes-R 2 1 3 8))) '(1 2 3 4)))))
		(theorem F fes_t15 ((B class) (a set)) #"a ec. fes_s15 B -> fes_nx (fes_s16 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(fes-wrap
					(list 'fes_nxOS
						(irt-app 'fes_hasCfg (fes-L 'fe_xhSeven) (fes-L 'fe_xsSeven) (fes-L (fes-R 2 1 3 8))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rConst (fes-L 'fe_xbSeven) (fes-L 'fe_xsSeven) 'anl
							(fes-L (fes-R 2 1 3 8)) (list 'Lsyl 'anl (fes-gp 3 1))
							(fes-Ls 'fes_wE7 (fes-add 2 1) 'fes_w3 'fe_xsRet 'fe_xhRet)) (fes-gp 3 1) 'fes_w2
						'fes_wE7 (list 'fes_cfgSet 'fe_xsRet (fes-R 3 1 3 8))
						(fes-upS 4
							(list (irt-pj 4 3) (irt-app 'fes_osKeepFrm (irt-pj 4 2) (fes-gk 4 3 2))
								(irt-app 'fes_osKeepFrm (irt-pj 4 2) (fes-gk 4 3 3))
								(irt-app 'fes_osKeepK (irt-pj 4 2) (fes-gk 4 3 4))
								(list 'Lsyl 'fes_upGet (irt-pj 4 2))))))))
		(theorem F fes_t16 ((B class) (a set)) #"a ec. fes_s16 B -> fes_nx (fes_s17 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 4
						(irt-app 'fes_hasCfg (fes-L 'fe_xhRet) (fes-L 'fe_xsRet) (fes-L (fes-R 3 1 3 8)) 'anl)
						(mm1-apply-variadic irt-app 'fe_rRetLbl (fes-L 'fe_xbRet) (fes-L 'fe_xsRet) 'anl
							(fes-L (fes-R 3 1 3 8)) (fes-L (fes-add 2 1)) (fes-L 'fes_w2) (fes-gp 4 4)
							(fes-Ls 'fes_wcz 'fes_neCz2 'fe_xhHRet 'fe_xhRet))
						(fes-L (list 'fes_cfgSet 'fe_xsRet (fes-R 3 1 2 8))) '(1 2 3 5)))))
		(theorem F fes_t17 ((B class) (a set)) #"a ec. fes_s17 B -> fes_nx (fes_s18 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 3
						(irt-app 'fes_hasCfg (fes-L 'fe_xhRet) (fes-L 'fe_xsRet) (fes-L (fes-R 3 1 2 8)) 'anl)
						(mm1-apply-variadic irt-app 'fe_rRetFrm (fes-L 'fe_xbRet) (fes-L 'fe_xsRet) 'anl
							(fes-L (fes-R 3 1 2 8)) (fes-L (fes-add 1 1)) (fes-L 'fes_w1)
							(list 'Lsyl (irt-pj 6 1) (fes-gp 3 3)) (fes-Ls 'fe_xhHRet 'fe_xhRet))
						(fes-L (list 'fes_cfgSet 'fe_xsHRet (fes-R 3 1 2 8))) '(1 2 3 4)))))
		(theorem F fes_t18 ((B class) (a set)) #"a ec. fes_s18 B -> fes_nx (fes_s19 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 3
						(irt-app 'fes_hasCfg (fes-L 'fe_xhHRet) (fes-L 'fe_xsHRet) (fes-L (fes-R 3 1 2 8))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rHRet (fes-L 'fe_xbHRet) (fes-L 'fe_xsHRet) 'anl
							(fes-L (fes-R 3 1 2 8)) (fes-L (fes-add 1 1)) (fes-L 'fes_w1)
							(list 'Lsyl (irt-pj 6 2) (fes-gp 3 3)) (fes-L 'fes_w1)
							(list 'Lsyl (irt-pj 6 3) (fes-gp 3 3)) (fes-L 'fes_w1)
							(list 'Lsyl (irt-pj 6 4) (fes-gp 3 3)) (fes-L 'fes_w0)
							(list 'Lsyl (irt-pj 6 5) (fes-gp 3 3)) (fes-L 'fes_w4)
							(list 'Lsyl (irt-pj 6 6) (fes-gp 3 3))
							(fes-Ls 'fe_xhRet (fes-add 2 1) 'fes_w2 (fes-add 1 1) 'fes_w2 'fe_xhCp))
						(fes-L (list 'fes_cfgCSet 'fe_xsCp 'fes_w2 'fes_w1 'fes_w1 (fes-R 2 0 1 4) 'fe_xsRet))
						'(1 2 4)))))
		(theorem F fes_t19 ((B class) (a set)) #"a ec. fes_s19 B -> fes_nx (fes_s20 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(fes-wrap
					(list 'fes_nxOS
						(mm1-apply-variadic irt-app 'fes_hasCfgC
							(append
								(fes-Ls 'fe_xhCp 'fe_xsCp 'fes_w2 'fes_w1 'fes_w1 (fes-R 2 0 1 4) 'fe_xsRet)
								'(anl)))
						(mm1-apply-variadic irt-app 'fe_rCp1 (fes-L 'fe_xbCp) (fes-L 'fe_xsCp) 'anl
							(append (fes-Ls 'fes_w2 'fes_w1 'fes_w1 (fes-R 2 0 1 4) 'fe_xsRet 'fe_xhRet)
								(list (list 'Lsyl 'anl (fes-gp 2 1))) (fes-Ls (fes-add 0 1) 'fes_w0)
								(list (fes-gp 2 3))
								(fes-Ls 'fes_wE7 (fes-add 2 1) 'fes_w3 (fes-add 1 1) 'fes_w2 'fe_xhCp)))
						(fes-gp 2 1) 'fes_w1 'fes_wE7
						(list 'fes_cfgCSet 'fe_xsCp 'fes_w3 'fes_w2 'fes_w0 (fes-R 2 0 1 4) 'fe_xsRet)
						(fes-upS 4
							(list (irt-pj 4 3) (irt-app 'fes_osKeepFrm (irt-pj 4 2) (fes-gk 4 2 2))
								(list 'Lsyl 'fes_upGet (irt-pj 4 2))))))))
		(theorem F fes_t20 ((B class) (a set)) #"a ec. fes_s20 B -> fes_nx (fes_s21 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 2
						(mm1-apply-variadic irt-app 'fes_hasCfgC
							(append
								(fes-Ls 'fe_xhCp 'fe_xsCp 'fes_w3 'fes_w2 'fes_w0 (fes-R 2 0 1 4) 'fe_xsRet)
								'(anl)))
						(mm1-apply-variadic irt-app 'fe_rCp0 (fes-L 'fe_xbCp) (fes-L 'fe_xsCp) 'anl
							(fes-Ls 'fes_w3 'fes_w2 (fes-R 2 0 1 4) 'fe_xsRet 'fe_xhRet))
						(fes-L (list 'fes_cfgSet 'fe_xsRet (fes-R 2 0 1 4))) '(1 2 3)))))
		(theorem F fes_t21 ((B class) (a set)) #"a ec. fes_s21 B -> fes_nx (fes_s22 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 2
						(irt-app 'fes_hasCfg (fes-L 'fe_xhRet) (fes-L 'fe_xsRet) (fes-L (fes-R 2 0 1 4)) 'anl)
						(mm1-apply-variadic irt-app 'fe_rRetFrm (fes-L 'fe_xbRet) (fes-L 'fe_xsRet) 'anl
							(fes-L (fes-R 2 0 1 4)) (fes-L (fes-add 0 1)) (fes-L 'fes_w0)
							(list 'Lsyl (irt-pj 6 1) (fes-gp 2 2)) (fes-Ls 'fe_xhHRet 'fe_xhRet))
						(fes-L (list 'fes_cfgSet 'fe_xsHRet (fes-R 2 0 1 4))) '(1 2 3)))))
		(theorem F fes_t22 ((B class) (a set)) #"a ec. fes_s22 B -> fes_nx (fes_s23 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 2
						(irt-app 'fes_hasCfg (fes-L 'fe_xhHRet) (fes-L 'fe_xsHRet) (fes-L (fes-R 2 0 1 4))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rHRet (fes-L 'fe_xbHRet) (fes-L 'fe_xsHRet) 'anl
							(fes-L (fes-R 2 0 1 4)) (fes-L (fes-add 0 1)) (fes-L 'fes_w0)
							(list 'Lsyl (irt-pj 6 2) (fes-gp 2 2)) (fes-L 'fes_w1)
							(list 'Lsyl (irt-pj 6 3) (fes-gp 2 2)) (fes-L 'fes_w0)
							(list 'Lsyl (irt-pj 6 4) (fes-gp 2 2)) (fes-L 'fes_w0)
							(list 'Lsyl (irt-pj 6 5) (fes-gp 2 2)) (fes-L 'fes_w0)
							(list 'Lsyl (irt-pj 6 6) (fes-gp 2 2))
							(fes-Ls 'fe_xhEnd (fes-add 1 1) 'fes_w1 (fes-add 0 1) 'fes_w1 'fe_xhCp))
						(fes-L
							(list 'fes_cfgCSet 'fe_xsCp 'fes_w1 'fes_w0 'fes_w1 (fes-R 1 0 0 0)
								'(fes_set fes_w0))) '(1 3)))))
		(theorem F fes_t23 ((B class) (a set)) #"a ec. fes_s23 B -> fes_nx (fes_s24 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				(fes-wrap
					(list 'fes_nxOS
						(mm1-apply-variadic irt-app 'fes_hasCfgC
							(append
								(fes-Ls 'fe_xhCp 'fe_xsCp 'fes_w1 'fes_w0 'fes_w1 (fes-R 1 0 0 0) '(fes_set fes_w0))
								'(anl)))
						(mm1-apply-variadic irt-app 'fe_rCp1 (fes-L 'fe_xbCp) (fes-L 'fe_xsCp) 'anl
							(append
								(fes-Ls 'fes_w1 'fes_w0 'fes_w1 (fes-R 1 0 0 0) '(fes_set fes_w0) 'fe_xhEnd)
								(list (list 'Lsyl 'anl (fes-gp 1 1))) (fes-Ls (fes-add 0 1) 'fes_w0)
								(list (fes-gp 1 2))
								(fes-Ls 'fes_wE7 (fes-add 1 1) 'fes_w2 (fes-add 0 1) 'fes_w1 'fe_xhCp)))
						(fes-gp 1 1) 'fes_w0 'fes_wE7
						(list 'fes_cfgCSet 'fe_xsCp 'fes_w2 'fes_w1 'fes_w0 (fes-R 1 0 0 0) '(fes_set fes_w0))
						(fes-upS 4 (list (irt-pj 4 3) (list 'Lsyl 'fes_upGet (irt-pj 4 2))))))))
		(theorem F fes_t24 ((B class) (a set)) #"a ec. fes_s24 B -> fes_nx (fes_s25 B) a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(fes-wrap
					(fes-go 1
						(mm1-apply-variadic irt-app 'fes_hasCfgC
							(append
								(fes-Ls 'fe_xhCp 'fe_xsCp 'fes_w2 'fes_w1 'fes_w0 (fes-R 1 0 0 0) '(fes_set fes_w0))
								'(anl)))
						(mm1-apply-variadic irt-app 'fe_rCp0 (fes-L 'fe_xbCp) (fes-L 'fe_xsCp) 'anl
							(fes-Ls 'fes_w2 'fes_w1 (fes-R 1 0 0 0) '(fes_set fes_w0) 'fe_xhEnd))
						(fes-L (list 'fes_cfgSet '(fes_set fes_w0) (fes-R 1 0 0 0))) '(1 2)))))
		# Configuration `a` is safe and exits with bit `X` on each of its outcomes
		(def F fes_ex ((X class) (a set) (dummy o set)) wff
			#"~ yBad (ir_machine word_V fe_xProg) (ir_dom fe_xProg) a /\ A. o (yRun (ir_machine word_V fe_xProg) a o <-> fe_exit word_V X o)")
		(theorem F fes_numEx ((bound r set) (X class))
			#"pNat X -> paLT X word_mod1 -> E. r wNum word_V c1 X r"
			'(exp @ Lmpd anl @ eximd @ exp @ mpbird (La1i word_Num1) @ iand
				(iand (Lsyl anl anr) @ mpbird (Lsyl fes_ltCongL @ Lsyl anr anr) (Lsyl anr anl))
				(Lsyl anr anr)))
		(theorem F fes_exitEx ((bound o set) (X class))
			#"pNat X -> paLT X word_mod1 -> E. o fe_exit word_V X o"
			'(exp @ Lsyl (!! eex aux1 @ Lmpd (La1i progress_x) @ eximd @ exp iex) (sylc fes_numEx anl anr)))
		(theorem F fes_xNU ((o r set)) #"yX o r -> ~ yU o"
			'(!! eex aux1 @ imp @ !! sem_eexd aux2 @ La1i @ Lsyl opNonEmpty anr))
		(theorem F fes_exitU ((V X class) (o set)) #"fe_exit V X o -> ~ yU o"
			'(!! eex aux1 @ Lsyl fes_xNU anr))
		(theorem F fes_xNJ ((o r c set)) #"yX o r -> ~ yJc o c"
			'(!! eex aux1 @ imp @ !! sem_eexd aux2 @ syl5 anr tagNotJc))
		(theorem F fes_exitNJ ((V X class) (o c set)) #"fe_exit V X o -> ~ yJc o c"
			'(!! eex aux1 @ Lsyl fes_xNJ anr))
		(theorem F fes_exI
			((bound o set) (G wff) (X class) (a set) (hh #"G -> yHas (ir_dom fe_xProg) a")
				(hr #"G -> (yRun (ir_den word_V fe_xProg) a o <-> fe_exit word_V X o)") (hn #"pNat X")
				(hl #"paLT X word_mod1"))
			#"G -> fes_ex X a"
			'(iand
				(sem_orN
					(sem_orN (Lsyl notnot1 hh)
						(nexd @ sylibr notan2 @ syld (bi1d @ bitrd (La1i @ ax_mp fe_xValid fe_machRun) hr)
							(La1i fes_exitU)))
					(Lsyl notnot1 @ Lmpd (La1i @ fes_exitEx hn hl) @ eximd @ bi2d @ bitrd
						(La1i @ ax_mp fe_xValid fe_machRun) hr))
				(iald @ bitrd (La1i @ ax_mp fe_xValid fe_machRun) hr)))
		(theorem F fes_exStep ((X class) (a b set)) #"fes_ex X a -> ~ yStep (ir_machine word_V fe_xProg) a b"
			'(!! nexd aux1 @ sylibr notan2 @ syl6 fes_exitNJ @ bi1d @ Lsyl eal anr))
		(theorem F fes_ltCz1 () #"paLT cz word_mod1"
			'(mpbir (fes_ltCongL fe_czMz) @ ordTrans pZeroNat (ordLtSuccSelf pZeroNat) word_bound1w1))
		(theorem F fes_natCz () #"pNat cz"
			'(mpbir (bNatCong fe_czMz) pZeroNat))
		(theorem F fes_lt11 () #"paLT c1 word_mod1"
			'(mpbir (fes_ltCongL fe_c1Ms) word_bound1w1))
		(theorem F fes_natC1 () #"pNat c1"
			'(mpbir (bNatCong fe_c1Ms) @ pSuccNat pZeroNat))
		(theorem F fes_t25 ((B class) (a set)) #"a ec. fes_s25 B -> fes_ex cz a"
			(with-dummies (aux1 aux2 aux3)
				(fes-wrap
					(list 'fes_exI
						(irt-app 'fes_hasCfg (fes-L 'fe_xhEnd) (fes-L '(fes_set fes_w0))
							(fes-L (fes-R 1 0 0 0)) 'anl)
						(irt-app 'fe_rEndRoot (fes-L 'fe_xbEnd) (fes-L '(fes_set fes_w0)) 'anl
							(fes-L (fes-R 1 0 0 0)) (fes-L 'fe_xhHRet)) 'fes_natCz 'fes_ltCz1))))
		(theorem F fes_t10x ((a set)) #"a ec. fes_s10 ws_n7 -> fes_ex c1 a"
			(with-dummies (aux1 aux2 aux3)
				(fes-wrap
					(list 'fes_exI
						(irt-app 'fes_hasCfg (fes-L 'fe_xhCall) (fes-L 'fe_xsCall) (fes-L (fes-R 2 0 1 4))
							'anl)
						(mm1-apply-variadic irt-app 'fe_rCallNoFit (fes-L 'fe_xbCall) (fes-L 'fe_xsCall) 'anl
							(fes-L (fes-R 2 0 1 4)) (list 'Lsyl 'anl (fes-gp 2 1))
							(append (fes-Ls 'fes_w1 'fes_w0 'fes_w1 'fes_w4 'fe_xsBody 'fe_xsRet) (fes-bud 2)
								(fes-Ls 'ws_n4n4 'fes_w8 '(ordLtSuccSelf ws_n7Nat)))) 'fes_natC1 'fes_lt11))))
		(theorem F fes_resEq ((A B class)) #"A = B -> ws_results A = ws_results B"
			(mm1-proof (ws-cc '(ws_results A) 'A)))
		(theorem F fes_parEq ((A B class)) #"A = B -> ws_params A = ws_params B"
			(mm1-proof (ws-cc '(ws_params A) 'A)))
		(theorem F fes_resT () #"ws_results (fe_fn ws_xMod mz) = ws_xI32"
			'(Teqtr (fes_resEq ws_xModF) ws_getResults))
		(theorem F fes_parT () #"ws_params (fe_fn ws_xMod mz) = ws_xI32"
			'(Teqtr (fes_parEq ws_xModF) ws_getParams))
		(theorem F fes_at0I () #"ws_at ws_xI32 mz = mz"
			'(ws_atCons0 (ws_natSet pZeroNat) (! seq_emptySeq seq_univ)))
		(theorem F fes_atR () #"ws_at (ws_results (fe_fn ws_xMod mz)) mz = mz"
			'(Teqtr (ws_atEq fes_resT mEqId) fes_at0I))
		(theorem F fes_atP () #"ws_at (ws_params (fe_fn ws_xMod mz)) mz = mz"
			'(Teqtr (ws_atEq fes_parT mEqId) fes_at0I))
		(theorem F fes_TeqR ()
			#"ws_results (fe_fn ws_xMod mz) = seq_cons (ws_at (ws_results (fe_fn ws_xMod mz)) mz) bytes_empty"
			'(Teqtr fes_resT @ ws_consEq2 (Teqcom fes_atR) mEqId))
		(theorem F fes_at7 () #"ws_at ws_xSevenS mz = ws_n7"
			'(ws_atCons0 (ws_natSet ws_n7Nat) (! seq_emptySeq seq_univ)))
		(theorem F fes_Keq () #"ws_xSevenS = seq_cons (ws_at ws_xSevenS mz) bytes_empty"
			'(ws_consEq2 (Teqcom fes_at7) mEqId))
		(theorem F fes_E7at () #"pMul ws_n7 u100000000 = pMul (ws_at ws_xSevenS mz) u100000000"
			'(Tmuleq1 @ Teqcom fes_at7))
		(theorem F fes_atA () #"ws_at ws_xArgs mz = ms mz"
			'(ws_atCons0 (ws_natSet @ pSuccNat pZeroNat) (! seq_emptySeq seq_univ)))
		(theorem F fes_resI ((bound v sp fp cp u w set) (M K class) (d set))
			#"d = fe_cfg v sp fp cp u w /\ fe_stack (ws_results (fe_fn M mz)) K sp w -> fe_res M K d"
			'(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex iex))
		(theorem F fes_res25c ((bound v sp fp cp u w set) (a set))
			#"(a = fe_cfg mz (ms mz) mz mz mz w /\ fe_cl w fe_hOS mz (pMul ws_n7 u100000000)) /\ v = mz /\ sp = ms mz /\ fp = mz /\ cp = mz /\ u = mz -> fe_res ws_xMod ws_xSevenS a"
			`(Lsyl fes_resI @ iand
				(mEqTrd (Lsyl anl ,(irt-pj 6 1)) @ sem_pairEqd (Lsyl Teqcom ,(irt-pj 6 2)) @ sem_pairEqd
					(Lsyl Teqcom ,(irt-pj 6 3)) @ sem_pairEqd (Lsyl Teqcom ,(irt-pj 6 4)) @ sem_pairEqd
					(Lsyl Teqcom ,(irt-pj 6 5)) @ sem_pairEqd (Lsyl Teqcom ,(irt-pj 6 6)) sem_ceqidd)
				(Lsyl orr @ Lmpd (Lsyl anr ,(irt-pj 6 1)) @ !! eximd aux1 @ !! eximd aux2 @ !! eximd aux3 @ exp
					,(fes-iands
						(list (list 'Lsyl (irt-pj 4 1) 'anr) (list 'Lsyl (irt-pj 4 2) 'anr)
							'(La1i fes_TeqR) '(La1i fes_Keq) (list 'Lsyl (irt-pj 6 3) 'anl)
							(list 'Lsyl (irt-pj 4 4) 'anr)
							(list 'Lsyl 'orl (list 'iand '(La1i fes_atR) (list 'mEqTrd (list 'Lsyl (irt-pj 4 3) 'anr) '(La1i fes_E7at)))))))))
		(theorem F fes_res25 ((B class) (a set)) #"a ec. fes_s25 B -> fe_res ws_xMod ws_xSevenS a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(fes-wrap
					(list 'ir_use '(La1i (ws_natSet pZeroNat))
						(list 'ir_use '(La1i (ws_natSet (pSuccNat pZeroNat)))
							(list 'ir_use '(La1i (ws_natSet pZeroNat))
								(list 'ir_use '(La1i (ws_natSet pZeroNat)) (list 'ir_use '(La1i (ws_natSet pZeroNat)) (list 'Lsyl 'fes_res25c (fes-iands (list (list 'iand (list 'Lsyl 'anl (irt-pj 6 1)) (list 'Lsyl (fes-gp 1 2) (irt-pj 6 1))) (irt-pj 6 2) (irt-pj 6 3) (irt-pj 6 4) (irt-pj 6 5) (irt-pj 6 6))))))))))))
		(define fes-cc '(Lmpd (La1i eqid) (Lmpd (La1i eqid) (Lsyl ir_catCellCong Lid))))
		(define (fes-andeq n p) (if (= n 1) p (list 'aneqd (fes-andeq (- n 1) p) p)))
		(theorem F fes_clCongW ((w w2 set) (H I X class)) #"w =s w2 -> (fe_cl w H I X <-> fe_cl w2 H I X)"
			`(!! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneqd biidd ,fes-cc))
		(theorem F fes_cellsCongW ((V P H E class) (w w2 set))
			#"w =s w2 -> (fe_cells V P H E w <-> fe_cells V P H E w2)"
			`(!! exeqd aux2 @ !! exeqd aux1 @ aneqd biidd @ !! aleqd aux3 @ imeqd biidd @ !! exeqd aux4 @ aneqd ,fes-cc biidd))
		(theorem F fes_budgetCongW ((V B class) (w w2 set))
			#"w =s w2 -> (fe_budget V B w <-> fe_budget V B w2)"
			`(!! exeqd aux1 @ !! exeqd aux2 @ aneqd biidd @ !! aleqd aux3 @ imeqd ,fes-cc biidd))
		(theorem F fes_worldCongW ((P B class) (w w2 set))
			#"w =s w2 -> (fe_world word_V P B w <-> fe_world word_V P B w2)"
			(list 'aneqd (fes-andeq 9 'fes_cellsCongW) 'fes_budgetCongW))
		(theorem F fes_cfgCongW ((V A B C D class) (w w2 set))
			#"w =s w2 -> fe_cfg V A B C D w = fe_cfg V A B C D w2"
			'(sem_pairEqd sem_ceqidd @ sem_pairEqd sem_ceqidd @ sem_pairEqd sem_ceqidd @ sem_pairEqd
				sem_ceqidd @ sem_pairEqd sem_ceqidd @ sem_pairEqd sem_cvEq sem_ceqidd))
		(theorem F fes_s1I ((B class) (c w set))
			#"c = fe_cfg fe_aEntry (ms mz) mz mz mz w /\ (fe_world word_V fe_xProg B w /\ fe_cl w fe_hOS mz (pMul (ms mz) u100000000)) -> c ec. fes_s1 B"
			'(Lsyl (bi2i (!! fes_memE aux1)) @ !! put aux2 @ bi2d @ aneqd (Lsyl Teqeq2 fes_cfgCongW) @ aneqd fes_worldCongW
				fes_clCongW))
		(theorem F fes_parNe () #"~ ws_params (fe_fn ws_xMod mz) = bytes_empty"
			'(mt
				(mEqTrd (La1i @ Teqcom @ Teqtr (ws_lenEq fes_parT) (ws_lenOf ws_xI32Seq))
					(mEqTrd ws_lenEq (La1i ws_lenEmpty))) (pPeano1 pZeroNat)))
		(theorem F fes_repX1 ((x set))
			#"fe_rep (ws_at (ws_params (fe_fn ws_xMod mz)) mz) (ws_at ws_xArgs mz) x -> x = pMul (ms mz) u100000000"
			'(eori (mEqTrd anr @ La1i @ Tmuleq1 fes_atA)
				(Lsyl (absurd @ pPeano1 pZeroNat) @ mEqTrd (Lsyl Teqcom anl) (La1i fes_atP))))
		(theorem F fes_entB ((bound h z x set) (w sp set))
			#"h = fe_hOS /\ z = mz /\ ws_params (fe_fn ws_xMod mz) = seq_cons (ws_at (ws_params (fe_fn ws_xMod mz)) mz) bytes_empty /\ ws_xArgs = seq_cons (ws_at ws_xArgs mz) bytes_empty /\ sp = ms mz /\ table_cell w h z x /\ fe_rep (ws_at (ws_params (fe_fn ws_xMod mz)) mz) (ws_at ws_xArgs mz) x -> sp = ms mz /\ fe_cl w fe_hOS mz (pMul (ms mz) u100000000)"
			`(iand ,(irt-pj 7 5) @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
				(iand (iand ,(irt-pj 7 1) ,(irt-pj 7 2)) (Lsyl fes_repX1 ,(irt-pj 7 7))) ,(irt-pj 7 6)))
		(theorem F fes_entry ((B class) (c w set))
			#"fe_world word_V fe_xProg B w -> fe_entry ws_xMod ws_xArgs c w -> c ec. fes_s1 B"
			'(!! sem_eexd aux7 @ exp @ Lsyl fes_s1I @ iand
				(mEqTrd (Lsyl anl anr) @ sem_pairEqd sem_ceqidd @ sem_pairEqd
					(Lsyl anl @ Lmpd (Lsyl anr anr) @ eord (La1i @ Lsyl (absurd fes_parNe) anll)
						(La1i @ !! eex aux1 @ !! eex aux2 @ !! eex aux3 fes_entB)) sem_ceqidd)
				(iand anl @ Lsyl anr @ Lmpd (Lsyl anr anr) @ eord (La1i @ Lsyl (absurd fes_parNe) anll)
					(La1i @ !! eex aux4 @ !! eex aux5 @ !! eex aux6 fes_entB))))
		# WASM side: the boot runs of R2.2-zf.1b
		(theorem F fes_stepsCongB ((M B K S X Y class))
			#"X = Y -> (ws_steps M B K S (ws_budget X) <-> ws_steps M B K S (ws_budget Y))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S (ws_budget X)) 'X))))
		(theorem F fes_stepsCongO ((M B K S R X Y class))
			#"X = Y -> (ws_steps M B K S (ws_ok R X) <-> ws_steps M B K S (ws_ok R Y))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S (ws_ok R X)) 'X))))
		(theorem F fes_wTrapI ((M B Args K Mem class))
			#"ws_steps M B K (ws_boot M Args) (ws_budget Mem) -> ws_isSet Mem -> fe_wTrap M B Args"
			'(Lcom12 @ !! eex aux1 @ Lcom12 @ exp @ Lsyl (!! eximi aux2 @ Lsyl iex orl) @ Lsyl ws_stepsReach @ mpbird
				(Lsyl fes_stepsCongB anr) anl))
		(theorem F fes_wRetI ((M B Args R K Mem class))
			#"ws_steps M B K (ws_boot M Args) (ws_ok R Mem) -> ws_isSet Mem -> fe_wRet M B Args R"
			'(Lcom12 @ !! eex aux1 @ Lcom12 @ exp @ Lsyl (!! eximi aux2 iex) @ Lsyl ws_stepsReach @ mpbird
				(Lsyl fes_stepsCongO anr) anl))
		(theorem F fes_wTrap7 () #"fe_wTrap ws_xMod ws_n7 ws_xArgs"
			'(fes_wTrapI (mpbir (ws_stepsCongS ws_xBoot) ws_xLowSteps) ws_xMemSet))
		(theorem F fes_wRet8 () #"fe_wRet ws_xMod ws_n8 ws_xArgs ws_xSevenS"
			'(fes_wRetI (mpbir (ws_stepsCongS ws_xBoot) ws_xHighSteps) ws_xMemSet))
		(theorem F fes_conjCong ((M B Args A A2 class) (d set))
			#"A = A2 -> (fe_res M A d /\ fe_wRet M B Args A <-> fe_res M A2 d /\ fe_wRet M B Args A2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (ws-cw '(wa (fe_res M A d) (fe_wRet M B Args A)) 'A))))
		(theorem F fes_exK ((bound k set) (M B Args K class) (d set))
			#"ws_isSet K -> fe_res M K d /\ fe_wRet M B Args K -> E. k (fe_res M k d /\ fe_wRet M B Args k)"
			'(!! eex aux1 @ exp @ put @ exp @ mpbird
				(Lsyl fes_conjCong @ mEqTrd (Lsyl sem_cvEq anl) (Lsyl anl anr)) (Lsyl anr anr)))
		(theorem F fes_sevSet () #"ws_isSet ws_xSevenS"
			(mm1-proof (ws-xset 'ws_xSevenS)))
		# The trace states of budget 8 and of budget 7
		(def F fes_X8 ((dummy d set)) class
			#"{d | d ec. fes_s1 ws_n8 \/ d ec. fes_s2 ws_n8 \/ d ec. fes_s3 ws_n8 \/ d ec. fes_s4 ws_n8 \/ d ec. fes_s5 ws_n8 \/ d ec. fes_s6 ws_n8 \/ d ec. fes_s7 ws_n8 \/ d ec. fes_s8 ws_n8 \/ d ec. fes_s9 ws_n8 \/ d ec. fes_s10 ws_n8 \/ d ec. fes_s11 ws_n8 \/ d ec. fes_s12 ws_n8 \/ d ec. fes_s13 ws_n8 \/ d ec. fes_s14 ws_n8 \/ d ec. fes_s15 ws_n8 \/ d ec. fes_s16 ws_n8 \/ d ec. fes_s17 ws_n8 \/ d ec. fes_s18 ws_n8 \/ d ec. fes_s19 ws_n8 \/ d ec. fes_s20 ws_n8 \/ d ec. fes_s21 ws_n8 \/ d ec. fes_s22 ws_n8 \/ d ec. fes_s23 ws_n8 \/ d ec. fes_s24 ws_n8 \/ d ec. fes_s25 ws_n8}")
		(def F fes_X7 ((dummy d set)) class
			#"{d | d ec. fes_s1 ws_n7 \/ d ec. fes_s2 ws_n7 \/ d ec. fes_s3 ws_n7 \/ d ec. fes_s4 ws_n7 \/ d ec. fes_s5 ws_n7 \/ d ec. fes_s6 ws_n7 \/ d ec. fes_s7 ws_n7 \/ d ec. fes_s8 ws_n7 \/ d ec. fes_s9 ws_n7 \/ d ec. fes_s10 ws_n7}")
		(define (fes-ork n k) (if (= n 1) 'Lid (if (= k n) 'orr (list 'Lsyl 'orl (fes-ork (- n 1) k)))))
		(define (fes-orcong n) (if (= n 1) 'clCong (list 'oreqd (fes-orcong (- n 1)) 'clCong)))
		(define (fes-tn k) (string->symbol (string-append "fes_t" (mm1-string k))))
		(define (fes-in8 k) (list 'Lsyl '(bi2i fes_X8m) (fes-ork 25 k)))
		(define (fes-in7 k) (list 'Lsyl '(bi2i fes_X7m) (fes-ork 10 k)))
		(define (fes-eoris l) (foldl (cdr l) (car l) (lambda (acc g) (list 'eori acc g))))
		# state `k`'s step lemma, `hb` the first call's admission under the budget
		(define (fes-tk k hb) (if (= k 2) (list 'fes_t2 hb) (fes-tn k)))
		# `~ paLT B ws_n4` for the budget `B = n`
		(define (fes-hb n) (list 'fes_nlt (ws-xnk n) (ws-xlt 4 n)))
		(theorem F fes_X8m ((c set))
			#"c ec. fes_X8 <-> c ec. fes_s1 ws_n8 \/ c ec. fes_s2 ws_n8 \/ c ec. fes_s3 ws_n8 \/ c ec. fes_s4 ws_n8 \/ c ec. fes_s5 ws_n8 \/ c ec. fes_s6 ws_n8 \/ c ec. fes_s7 ws_n8 \/ c ec. fes_s8 ws_n8 \/ c ec. fes_s9 ws_n8 \/ c ec. fes_s10 ws_n8 \/ c ec. fes_s11 ws_n8 \/ c ec. fes_s12 ws_n8 \/ c ec. fes_s13 ws_n8 \/ c ec. fes_s14 ws_n8 \/ c ec. fes_s15 ws_n8 \/ c ec. fes_s16 ws_n8 \/ c ec. fes_s17 ws_n8 \/ c ec. fes_s18 ws_n8 \/ c ec. fes_s19 ws_n8 \/ c ec. fes_s20 ws_n8 \/ c ec. fes_s21 ws_n8 \/ c ec. fes_s22 ws_n8 \/ c ec. fes_s23 ws_n8 \/ c ec. fes_s24 ws_n8 \/ c ec. fes_s25 ws_n8"
			(list '!! 'clabE 'aux1 (fes-orcong 25)))
		(theorem F fes_X7m ((c set))
			#"c ec. fes_X7 <-> c ec. fes_s1 ws_n7 \/ c ec. fes_s2 ws_n7 \/ c ec. fes_s3 ws_n7 \/ c ec. fes_s4 ws_n7 \/ c ec. fes_s5 ws_n7 \/ c ec. fes_s6 ws_n7 \/ c ec. fes_s7 ws_n7 \/ c ec. fes_s8 ws_n7 \/ c ec. fes_s9 ws_n7 \/ c ec. fes_s10 ws_n7"
			(list '!! 'clabE 'aux1 (fes-orcong 10)))
		# What the simulation needs of a reachable configuration `a` under budget 8, and under budget 7
		(def F fes_g8 ((a set) (dummy b o set)) wff
			#"~ yBad (ir_machine word_V fe_xProg) (ir_dom fe_xProg) a /\ A. b (yStep (ir_machine word_V fe_xProg) a b -> b ec. fes_X8) /\ A. o (yRun (ir_machine word_V fe_xProg) a o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS a))")
		(def F fes_g7 ((a set) (dummy b o set)) wff
			#"~ yBad (ir_machine word_V fe_xProg) (ir_dom fe_xProg) a /\ A. b (yStep (ir_machine word_V fe_xProg) a b -> b ec. fes_X7) /\ A. o (yRun (ir_machine word_V fe_xProg) a o -> ~ fe_exit word_V cz o)")
		(theorem F fes_g8nx ((bound b set) (S class) (a set) (h #"b ec. S -> b ec. fes_X8"))
			#"fes_nx S a -> fes_g8 a"
			(with-dummies (aux1 aux2 aux3)
				'(iand (iand anl @ iald @ syl6 h fes_nxStep) @ iald @ exp @ iand (imp fes_nxNoExit)
					(imp @ syl6 absurd fes_nxNoExit))))
		(theorem F fes_g7nx ((bound b set) (S class) (a set) (h #"b ec. S -> b ec. fes_X7"))
			#"fes_nx S a -> fes_g7 a"
			(with-dummies (aux1 aux2 aux3) '(iand (iand anl @ iald @ syl6 h fes_nxStep) @ iald fes_nxNoExit)))
		(theorem F fes_g8ex ((a set)) #"a ec. fes_s25 ws_n8 -> fes_g8 a"
			(with-dummies (aux1 aux2 aux3)
				'(iand (iand (Lsyl anl fes_t25) @ iald @ Lsyl absurd @ Lsyl fes_exStep fes_t25) @ iald @ exp @
					iand (Lsyl (Lcon2 fe_exitBits) @ mpbid (Lsyl eal @ Lsyl anr @ Lsyl fes_t25 anl) anr)
					(Lsyl (Lsyl ax_1 fes_res25) anl))))
		(theorem F fes_g7ex ((a set)) #"a ec. fes_s10 ws_n7 -> fes_g7 a"
			(with-dummies (aux1 aux2 aux3)
				'(iand (iand (Lsyl anl fes_t10x) @ iald @ Lsyl absurd @ Lsyl fes_exStep fes_t10x) @ iald @
					syl6 fe_exitBits @ bi1d @ Lsyl eal @ Lsyl anr fes_t10x)))
		(theorem F fes_g8all ((a set)) #"a ec. fes_X8 -> fes_g8 a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
				(list 'sylbi 'fes_X8m
					(fes-eoris
						(append
							(map
								(lambda (k) (list 'Lsyl (list 'fes_g8nx (fes-in8 (+ k 1))) (fes-tk k (fes-hb 8))))
								(fes-range 1 24)) '(fes_g8ex))))))
		(theorem F fes_g7all ((a set)) #"a ec. fes_X7 -> fes_g7 a"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
				(list 'sylbi 'fes_X7m
					(fes-eoris
						(append
							(map
								(lambda (k) (list 'Lsyl (list 'fes_g7nx (fes-in7 (+ k 1))) (fes-tk k (fes-hb 7))))
								(fes-range 1 9)) '(fes_g7ex))))))
		(theorem F fes_start ((bound d set) (S class) (c set))
			#"c ec. S -> E. d (yReach (ir_machine word_V fe_xProg) c d /\ d ec. S)"
			'(put @ exp @ iand (mpbid (Lsyl reachCongR @ Lsyl eqcom anl) (La1i reachRefl))
				(mpbird (Lsyl clCong anl) anr)))
		(theorem F fes_adv ((bound d e set) (S T class) (c set) (h #"d ec. S -> fes_nx T d"))
			#"E. d (yReach (ir_machine word_V fe_xProg) c d /\ d ec. S) -> E. e (yReach (ir_machine word_V fe_xProg) c e /\ e ec. T)"
			'(eex @ Lmpd (Lsyl fes_nxEx @ Lsyl h anr) @ eximd @ exp @ iand
				(sylc fe_reachStep (Lsyl anl anl) (Lsyl anl anr)) (Lsyl anr anr)))
		(theorem F fes_fin8 ((bound d o set) (c set))
			#"E. d (yReach (ir_machine word_V fe_xProg) c d /\ d ec. fes_s25 ws_n8) -> E. d E. o (yReach (ir_machine word_V fe_xProg) c d /\ yRun (ir_machine word_V fe_xProg) d o /\ (fe_exit word_V c1 o \/ fe_exit word_V cz o))"
			(with-dummies (aux1)
				'(eximi @ Lmpd (Lsyl fes_badRun @ Lsyl anl @ Lsyl fes_t25 anr) @ eximd @ exp @ iand
					(iand (Lsyl anl anl) anr) @ Lsyl orr @ mpbid
					(Lsyl eal @ Lsyl anr @ Lsyl fes_t25 @ Lsyl anr anl) anr)))
		(theorem F fes_fin7 ((bound d o set) (c set))
			#"E. d (yReach (ir_machine word_V fe_xProg) c d /\ d ec. fes_s10 ws_n7) -> E. d E. o (yReach (ir_machine word_V fe_xProg) c d /\ yRun (ir_machine word_V fe_xProg) d o /\ (fe_exit word_V c1 o \/ fe_exit word_V cz o))"
			(with-dummies (aux1)
				'(eximi @ Lmpd (Lsyl fes_badRun @ Lsyl anl @ Lsyl fes_t10x anr) @ eximd @ exp @ iand
					(iand (Lsyl anl anl) anr) @ Lsyl orl @ mpbid
					(Lsyl eal @ Lsyl anr @ Lsyl fes_t10x @ Lsyl anr anl) anr)))
		(theorem F fes_exitCongO ((V X class) (o o2 set)) #"o =s o2 -> (fe_exit V X o <-> fe_exit V X o2)"
			'(!! exeqd aux1 @ aneqd biidd @ !! exeqd aux2 @ aneqd biidd @ !! exeqd aux3 @ aneqd biidd opCongP))
		(theorem F fes_spec8 ((bound o set) (a o2 set))
			#"A. o (yRun (ir_machine word_V fe_xProg) a o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS a)) -> yRun (ir_machine word_V fe_xProg) a o2 -> ~ fe_exit word_V c1 o2 /\ (fe_exit word_V cz o2 -> fe_res ws_xMod ws_xSevenS a)"
			'(get @ bi1d @ imeqd runCongO @ aneqd (noteqd fes_exitCongO) (imeqd fes_exitCongO biidd)))
		(theorem F fes_spec7 ((bound o set) (a o2 set))
			#"A. o (yRun (ir_machine word_V fe_xProg) a o -> ~ fe_exit word_V cz o) -> yRun (ir_machine word_V fe_xProg) a o2 -> ~ fe_exit word_V cz o2"
			'(get @ bi1d @ imeqd runCongO @ noteqd fes_exitCongO))
		(theorem F fes_o8 ((bound k set) (d o set))
			#"~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS d) -> (fe_exit word_V c1 o -> fe_wTrap ws_xMod ws_n8 ws_xArgs) /\ (fe_exit word_V cz o -> E. k (fe_res ws_xMod k d /\ fe_wRet ws_xMod ws_n8 ws_xArgs k))"
			'(iand (Lsyl absurd anl)
				(Lsyl (imim2i @ Lsyl (fes_exK fes_sevSet) @ iand Lid @ La1i fes_wRet8) anr)))
		(theorem F fes_o7 ((bound k set) (d o set))
			#"~ fe_exit word_V cz o -> (fe_exit word_V c1 o -> fe_wTrap ws_xMod ws_n7 ws_xArgs) /\ (fe_exit word_V cz o -> E. k (fe_res ws_xMod k d /\ fe_wRet ws_xMod ws_n7 ws_xArgs k))"
			'(iand (La1i @ La1i fes_wTrap7) absurd))
		(define fes-h8 '(Lsyl (Lsyl eal (Lsyl anr anl)) fes_g8all))
		(define fes-h7 '(Lsyl (Lsyl eal (Lsyl anr anl)) fes_g7all))
		(define (fes-chain n s1 fin)
			(foldl (fes-range 1 (- n 1)) (list 'Lsyl 'fes_start s1)
				(lambda (acc k) (list 'Lsyl (list 'fes_adv (fes-tk k (fes-hb (if (= n 25) 8 7)))) acc))))
		(theorem F pub fe_xOut8 ((c w d o set))
			#"fe_world word_V fe_xProg ws_n8 w -> fe_entry ws_xMod ws_xArgs c w -> yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V c1 o /\ (fe_exit word_V cz o -> fe_res ws_xMod ws_xSevenS d)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(list 'syl6 '(imim2i (Lsyl (Lsyl fes_spec8 anr) fes_g8all))
					(list 'syl6 (list 'reachInd fes-h8) (list 'syl6 (fes-in8 1) 'fes_entry)))))
		(theorem F pub fe_xOut7 ((c w d o set))
			#"fe_world word_V fe_xProg ws_n7 w -> fe_entry ws_xMod ws_xArgs c w -> yReach (ir_machine word_V fe_xProg) c d -> yRun (ir_machine word_V fe_xProg) d o -> ~ fe_exit word_V cz o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(list 'syl6 '(imim2i (Lsyl (Lsyl fes_spec7 anr) fes_g7all))
					(list 'syl6 (list 'reachInd fes-h7) (list 'syl6 (fes-in7 1) 'fes_entry)))))
		(theorem F pub fe_xSim8 ((c w set))
			#"fe_world word_V fe_xProg ws_n8 w -> fe_entry ws_xMod ws_xArgs c w -> fe_sim word_V ws_xMod fe_xProg ws_n8 ws_xArgs c"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37)
				(let*
					((R
							(list 'Lsyl (list 'reachInd fes-h8)
								(list 'Lsyl (fes-in8 1) '(sylc fes_entry anl anr)))))
					(list 'exp
						(list 'iand
							(list 'iand (list 'iald (list 'syl6 '(Lsyl anll fes_g8all) R))
								(list 'Lsyl 'fes_fin8 (fes-chain 25 '(sylc fes_entry anl anr) 'fes_fin8)))
							(list 'iald
								(list 'iald (list 'syl6 '(imim2i fes_o8) (list 'syl6 '(Lsyl (Lsyl eal anr) fes_g8all) R)))))))))
		(theorem F pub fe_xSim7 ((c w set))
			#"fe_world word_V fe_xProg ws_n7 w -> fe_entry ws_xMod ws_xArgs c w -> fe_sim word_V ws_xMod fe_xProg ws_n7 ws_xArgs c"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
				(let*
					((R
							(list 'Lsyl (list 'reachInd fes-h7)
								(list 'Lsyl (fes-in7 1) '(sylc fes_entry anl anr)))))
					(list 'exp
						(list 'iand
							(list 'iand (list 'iald (list 'syl6 '(Lsyl anll fes_g7all) R))
								(list 'Lsyl 'fes_fin7 (fes-chain 10 '(sylc fes_entry anl anr) 'fes_fin7)))
							(list 'iald
								(list 'iald (list 'syl6 '(imim2i fes_o7) (list 'syl6 '(Lsyl (Lsyl eal anr) fes_g7all) R)))))))))))
