# Transpiled once from R2.3.4/yair/anyDen.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any anyDen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any sumDen) F) model/yair/any/sumDen:)
		(prefix (only (model yair any anyProg) F) model/yair/any/anyProg:)
		(only (model yair any irCat) bS catExN catNegD catNegF catSel dF dQ eqAt fP gAt qP seqAt catSel%m)
		(only (model yair any irSem) sem-body sem-cong1 sem-lemma sem-tab sem-with)
		(only (model yair any sumDen) argsPf codePf czS gE getE hgT hgW hrG hv64 hz0 lS lastPf law lkPf lv mkChain mp2 mp3 nS nth opS pS pre prj pth pushE pushEe semP startPf tW64S lv%m))
	(export F tw1S effS ad-sig1S ad-sig2S L12S K11S L10S L9S L8S L7S L6S L5S L4S L3S L2S L1S L0S ad-ql4 ad-semE ad-hgE ad-hrE ad-lvE ad-hrAddr ad-hrToAny ad-hrTab ad-gIs ad-sem-cong1)
	(begin
		(define F (unit "model/yair/any/anyDen"))
		(import-unit F model/yair/any/sumDen:F)
		(import-unit F model/yair/any/anyProg:F)
		# The `any` values of a program as a class
		(def F any_T ((P class) (dummy x set)) class #"{x | ir_anyVal P x}")
		# Code suffixes of `any_mainBody`
		(def F any_c12 () class
			#"ir_op (ir_fCast (ir_tCode any_sig1)) (ir_l1 ir_n1) (ir_jmp cz (ir_l1 ir_n1))")
		(def F any_c11 () class #"ir_br cz any_c12 (ir_exit cz)")
		(def F any_c10 () class #"ir_op (ir_fIs (ir_tCode any_sig1)) (ir_l1 cz) any_c11")
		(def F any_c8 () class #"ir_eff (ir_eSet ir_tAny) (ir_l3 ir_n6 cz ir_n1) any_check")
		(def F any_c7 () class #"ir_op (ir_fConst64 c1) cz any_c8")
		(def F any_c6 () class #"ir_op (ir_fToAny (ir_tCode any_sig2)) (ir_l1 cz) any_c7")
		(def F any_c5 ((a2 set)) class #"ir_op (ir_fAddr a2 any_sig2) cz any_c6")
		(def F any_c4 ((a2 set)) class #"ir_eff (ir_eSet ir_tAny) (ir_l3 ir_n3 cz ir_n1) (any_c5 a2)")
		(def F any_c3 ((a2 set)) class #"ir_op (ir_fConst64 cz) cz (any_c4 a2)")
		(def F any_c2 ((a2 set)) class #"ir_op (ir_fToAny (ir_tCode any_sig1)) (ir_l1 cz) (any_c3 a2)")
		(def F any_c1 ((a1 a2 set)) class #"ir_op (ir_fAddr a1 any_sig1) cz (any_c2 a2)")
		# The shallow outcomes of `main`, stage by stage: jump with the entry `[c, d]`, the checked cast, `is`, the read
		(def F any_jmp ((o d c k set) (dummy e m z set)) wff #"yMk0 z (yMk d z m (yMk c m e (yJmp o k e)))")
		(def F any_arm ((P class) (o x c d set) (dummy b k set)) wff
			#"yRes o (E. b x = ir_pair (ir_tCode any_sig1) b) k (x = ir_pair (ir_tCode any_sig1) k /\ E. b ir_block k any_sig1 b e. P) (any_jmp o d c k)")
		(def F any_tst ((V P class) (o x d set) (dummy b c set)) wff
			#"yRes o T. c (E. b x = ir_pair (ir_tCode any_sig1) b /\ wNum V c1 c1 c \/ ~ E. b x = ir_pair (ir_tCode any_sig1) b /\ wNum V c1 cz c) (yBr V o c (any_arm P o x c d) (yExit V o c))")
		(def F any_rd ((V P class) (o i d h set) (dummy x set)) wff
			#"table_get V c64 (any_T P) o d h i x (any_tst V P o x d)")
		(def F any_st2 ((V P class) (o i d h a2 set) (dummy e n u set)) wff
			#"yRes o T. u (u = ir_pair (ir_tCode any_sig2) a2) (yConst V c64 c1 o n (table_set V c64 (any_T P) o d h n u e (any_rd V P o i e h)))")
		# What `main` of the `any` example does on index `i` and world `st`, in any word model
		(def F any_out ((V class) (th a0 a1 a2 o i st set) (dummy d u z set)) wff
			#"yRes o T. u (u = ir_pair (ir_tCode any_sig1) a1) (yConst V c64 cz o z (table_set V c64 (any_T (any_prog th a0 a1 a2)) o st th z u d (any_st2 V (any_prog th a0 a1 a2) o i d th a2)))")
		# An entry `<a0, [i, st]>` of `main`
		(def F any_entry ((a0 c i st set) (dummy e n r set)) wff
			#"E. e E. r E. n (zOp a0 e c /\ zOp i r e /\ zOp st n r /\ zEmpty n)")
		(def F any_body ((V class) (th a0 a1 a2 e o set) (dummy n r st x set)) wff
			#"yDec e (sW V) x r (yDec r yAnyT st n (yNil n (any_out V th a0 a1 a2 o x st)))")
		(define tw1S (pS czS czS))
		(define (effS f a k) (pS (nS 1) (pS f (pS a k))))
		(define ad-sig1S (lS tw1S))
		(define ad-sig2S (lS tw1S tw1S))
		(theorem F ad_tAnyS () #"ir_isSet ir_tAny"
			(pS (nS 4) czS))
		(theorem F ad_sig1S () #"ir_isSet any_sig1"
			ad-sig1S)
		(theorem F ad_sig2S () #"ir_isSet any_sig2"
			ad-sig2S)
		(theorem F ad_sigMS () #"ir_isSet any_sigMain"
			(lS tW64S))
		(theorem F ad_tc1S () #"ir_isSet (ir_tCode any_sig1)"
			(pS (nS 1) 'ad_sig1S))
		(theorem F ad_tc2S () #"ir_isSet (ir_tCode any_sig2)"
			(pS (nS 1) 'ad_sig2S))
		(theorem F ad_exitS () #"ir_isSet any_exitBody"
			(pS (nS 4) czS))
		(theorem F ad_l1AnyS () #"ir_isSet (ir_l1 ir_tAny)"
			(lS 'ad_tAnyS))
		(theorem F ad_l3S ((b a w set)) #"ir_isSet (ir_l3 b a w)"
			'(ax_mp ir_catL2S @ ax_mp ir_setIsSet ir_pairIsSet))
		(theorem F ad_blkS ((v q b set)) #"ir_isSet (ir_block v q b)"
			(pS 'ir_setIsSet (pS 'ir_setIsSet 'ir_setIsSet)))
		(define L12S (list (pS (nS 15) 'ad_tc1S) (lS (nS 1)) (pS (nS 3) (pS czS (lS (nS 1))))))
		(define K11S (pS (nS 2) (pS czS (pS (mm1-apply-spread opS L12S) (pS (nS 4) czS)))))
		(define L10S (list (pS (nS 14) 'ad_tc1S) (lS czS) K11S))
		(define L9S (list (pS (nS 7) 'ad_tAnyS) (lS (nS 6) (nS 7)) (mm1-apply-spread opS L10S)))
		(define L8S (list (pS (nS 1) 'ad_tAnyS) (lS (nS 6) czS (nS 1)) (mm1-apply-spread opS L9S)))
		(define L7S (list (pS (nS 1) 'ir_c1IsSet) czS (mm1-apply-spread effS L8S)))
		(define L6S (list (pS (nS 13) 'ad_tc2S) (lS czS) (mm1-apply-spread opS L7S)))
		(define L5S (list (pS (nS 8) (pS 'ir_setIsSet 'ad_sig2S)) czS (mm1-apply-spread opS L6S)))
		(define L4S (list (pS (nS 1) 'ad_tAnyS) (lS (nS 3) czS (nS 1)) (mm1-apply-spread opS L5S)))
		(define L3S (list (pS (nS 1) czS) czS (mm1-apply-spread effS L4S)))
		(define L2S (list (pS (nS 13) 'ad_tc1S) (lS czS) (mm1-apply-spread opS L3S)))
		(define L1S (list (pS (nS 8) (pS 'ir_setIsSet 'ad_sig1S)) czS (mm1-apply-spread opS L2S)))
		(define L0S (list (pS (nS 10) (pS 'ir_setIsSet 'ad_tAnyS)) czS (mm1-apply-spread opS L1S)))
		(theorem F ad_bodyS ((th a1 a2 set)) #"ir_isSet (any_mainBody th a1 a2)"
			(mm1-apply-spread opS L0S))
		# Blocks of the program
		(theorem F ad_progMem ((th a0 a1 a2 x set))
			#"x ec. any_prog th a0 a1 a2 <-> x = ir_block a0 any_sigMain (any_mainBody th a1 a2) \/ x = ir_block a1 any_sig1 any_exitBody \/ x = ir_block a2 any_sig2 any_exitBody"
			'(!! clabE aux1 @ oreqd (oreqd den_eqCongS den_eqCongS) den_eqCongS))
		(theorem F ad_elProg ((th a0 a1 a2 set) (A class))
			#"ir_isSet A -> (A e. any_prog th a0 a1 a2 <-> A = ir_block a0 any_sigMain (any_mainBody th a1 a2) \/ A = ir_block a1 any_sig1 any_exitBody \/ A = ir_block a2 any_sig2 any_exitBody)"
			'(ibid
				(La1i @ sylbi df_clel @ !! eex x @ Lmpd (Lsyl (bi1i ad_progMem) anr)
					(orimd (orimd (Lsyl ir_eqtr (Lsyl ir_eqcom anl)) (Lsyl ir_eqtr (Lsyl ir_eqcom anl)))
						(Lsyl ir_eqtr (Lsyl ir_eqcom anl))))
				(!! eex a @ exp @ sylibr df_clel @ Lsyl iex @ iand anl
					(Lsyl (bi2i ad_progMem)
						(Lmpd anr (orimd (orimd (Lsyl ir_eqtr anl) (Lsyl ir_eqtr anl)) (Lsyl ir_eqtr anl)))))))
		(theorem F ad_blkIn ((th a0 a1 a2 v q b set))
			#"v =s a0 /\ q = any_sigMain /\ b = any_mainBody th a1 a2 \/ v =s a1 /\ q = any_sig1 /\ b = any_exitBody \/ v =s a2 /\ q = any_sig2 /\ b = any_exitBody -> ir_block v q b e. any_prog th a0 a1 a2"
			'(sylibr (ad_elProg ad_blkS)
				(orim
					(orim (sylc ir_pairEq (Lsyl (bi2i mSetEq) anll) (sylc ir_pairEq anlr anr))
						(sylc ir_pairEq (Lsyl (bi2i mSetEq) anll) (sylc ir_pairEq anlr anr)))
					(sylc ir_pairEq (Lsyl (bi2i mSetEq) anll) (sylc ir_pairEq anlr anr)))))
		(theorem F ad_blk1 ((bound b set) (th a0 a1 a2 x q set))
			#"x =s a1 -> q = any_sig1 -> E. b ir_block x q b e. any_prog th a0 a1 a2"
			'(exp @ mpi ad_exitS @ !! eximd b @ exp @ Lsyl ad_blkIn @ orld @ orrd @ iand (iand anll anlr) anr))
		(theorem F ad_addr1 ((bound b set) (th a0 a1 a2 x set))
			#"x =s a1 -> E. b ir_block x any_sig1 b e. any_prog th a0 a1 a2"
			`(mpi ad_exitS @ !! eximd b @ exp @ sylibr
				(ad_elProg ,(pS 'ir_setIsSet (pS 'ad_sig1S 'ir_setIsSet))) @ orld @ orrd @ sylc ir_pairEq
				(Lsyl (bi2i mSetEq) anl) (sylc ir_pairEq (La1i mEqId) anr)))
		(theorem F ad_addr2 ((bound b set) (th a0 a1 a2 x set))
			#"x =s a2 -> E. b ir_block x any_sig2 b e. any_prog th a0 a1 a2"
			`(mpi ad_exitS @ !! eximd b @ exp @ sylibr
				(ad_elProg ,(pS 'ir_setIsSet (pS 'ad_sig2S 'ir_setIsSet))) @ orrd @ sylc ir_pairEq
				(Lsyl (bi2i mSetEq) anl) (sylc ir_pairEq (La1i mEqId) anr)))
		(theorem F ad_addr2b ((bound b set) (th a0 a1 a2 x q set))
			#"x =s a2 -> q = any_sig2 -> E. b ir_block x q b e. any_prog th a0 a1 a2"
			'(exp @ mpi ad_exitS @ !! eximd b @ exp @ Lsyl ad_blkIn @ orrd @ iand (iand anll anlr) anr))
		# With `a0` apart from `a1` and `a2`, the code value `a0` names `main` alone
		(theorem F ad_blkA0 ((th a0 a1 a2 v q b set))
			#"v =s a0 /\ ~ a0 =s a1 /\ ~ a0 =s a2 -> (ir_block v q b e. any_prog th a0 a1 a2 <-> q = any_sigMain /\ b = any_mainBody th a1 a2)"
			'(ibid
				(exp @ Lmpd (Lsyl (bi1i (ad_elProg ad_blkS)) anr) @ eord
					(eord
						(La1i @ Lsyl anr
							(den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet ad_sigMS ad_bodyS))
						(exp @ sylc absurd (Lsyl anlr (Lsyl anl anl)) @ mpbid
							(Lsyl eqeq1 (Lsyl anll (Lsyl anl anl)))
							(Lsyl (bi1i mSetEq) @ Lsyl anl @ Lsyl
								(den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet ad_sig1S ad_exitS)
								anr)))
					(exp @ sylc absurd (Lsyl anr (Lsyl anl anl)) @ mpbid
						(Lsyl eqeq1 (Lsyl anll (Lsyl anl anl)))
						(Lsyl (bi1i mSetEq) @ Lsyl anl @ Lsyl
							(den_blkEq ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet ad_sig2S ad_exitS) anr)))
				(exp @ Lsyl ad_blkIn @ orld @ orld @ iand (iand (Lsyl anll anl) (Lsyl anl anr)) (Lsyl anr anr))))
		# `any` values
		(theorem F ad_anyValCong ((P class) (x x2 set)) #"x =s x2 -> (ir_anyVal P x <-> ir_anyVal P x2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sem-cong1 'ir_anyVal 'x))))
		(theorem F ad_TMem ((P class) (x set)) #"x ec. any_T P <-> ir_anyVal P x"
			'(!! clabE aux1 ad_anyValCong))
		(theorem F ad_opq1 () #"ir_opq (ir_tCode any_sig1)"
			(with-dummies (aux1 aux2) '(ax_mp (!! eximi s (sylc ir_pairEq (La1i mEqId) ir_eqcom) ad_sig1S) (Lsyl orl orl))))
		(theorem F ad_opq2 () #"ir_opq (ir_tCode any_sig2)"
			(with-dummies (aux1 aux2) '(ax_mp (!! eximi s (sylc ir_pairEq (La1i mEqId) ir_eqcom) ad_sig2S) (Lsyl orl orl))))
		(theorem F ad_tcArg ((S class) (e s set) (hS #"ir_isSet S"))
			#"e = ir_tCode S -> e = ir_tCode s -> s = S"
			'(exp @ Lmpd anr @ Lmpd anl @ Lmpd (La1i ir_setIsSet) @ Lmpd (La1i hS) @ La1i (ir_catArg ir_catS1)))
		(theorem F ad_anyU1 ((th a0 a1 a2 x set))
			#"x = ir_pair (ir_tCode any_sig1) a1 -> ir_anyVal (any_prog th a0 a1 a2) x"
			(with-dummies (aux1 aux2)
				'(mpi ad_tc1S @ !! eximd e @ exp @ !! put w @ exp @ iand
					(iand
						(sylc ir_eqtr (Lsyl anl anr)
							(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr anr))
								(Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl))))
						(orld @ orld @ mpi ad_sig1S @ !! eximd s @ exp @ sylc ir_eqtr
							(Lsyl anr (Lsyl anr anl)) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr))))
					(!! iald s @ exp @ sylc (!! ad_blk1 b) (Lsyl anl anl)
						(sylc (ad_tcArg ad_sig1S) (Lsyl anr (Lsyl anr anl)) anr)))))
		(theorem F ad_anyU2 ((th a0 a1 a2 x set))
			#"x = ir_pair (ir_tCode any_sig2) a2 -> ir_anyVal (any_prog th a0 a1 a2) x"
			(with-dummies (aux1 aux2)
				'(mpi ad_tc2S @ !! eximd e @ exp @ !! put w @ exp @ iand
					(iand
						(sylc ir_eqtr (Lsyl anl anr)
							(sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr anr))
								(Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl))))
						(orld @ orld @ mpi ad_sig2S @ !! eximd s @ exp @ sylc ir_eqtr
							(Lsyl anr (Lsyl anr anl)) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr))))
					(!! iald s @ exp @ sylc (!! ad_addr2b b) (Lsyl anl anl)
						(sylc (ad_tcArg ad_sig2S) (Lsyl anr (Lsyl anr anl)) anr)))))
		# irSem's lemma table with state_at and wW, and the provers on it, from here on and for importers
		(define ad-tab
			(sem-lemma (sem-lemma sem-tab 'state_at 'state_atCongG 'state_atCongH 'state_atCongM) 'wW mm1-undef mm1-undef 'wWCong))
		(define-values (ad-sem-cong ad-sem-cong1) (lets ((cong _ cong1 (sem-with ad-tab))) (values cong cong1)))
		(theorem F ad_updCong ((s h i x d s2 h2 i2 x2 set))
			#"s =s s2 /\ h =s h2 /\ i =s i2 /\ x =s x2 -> (table_update s h i x d <-> table_update s2 h2 i2 x2 d)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(tac-bind (sem-body 'table_update)
						(lambda (%v1) (ad-sem-cong %v1 '((s an3l) (h anllr) (i anlr) (x anr))))))))
		(theorem F ad_q4 ((q c b a w c2 b2 a2 w2 set))
			#"q = ir_pair c (ir_l3 b a w) -> q = ir_pair c2 (ir_l3 b2 a2 w2) -> c2 = c /\ b2 = b /\ a2 = a /\ w2 = w"
			'(exp @ Lsyl
				(iand (iand (iand anl (Lsyl anll (Lsyl ir_catL3E anr))) (Lsyl anlr (Lsyl ir_catL3E anr)))
					(Lsyl anr (Lsyl ir_catL3E anr)))
				(Lsyl (ax_mp ad_l3S @ ax_mp ir_setIsSet @ ax_mp ad_l3S @ ax_mp ir_setIsSet ir_pairInjC)
					(sylc ir_eqtr (Lsyl ir_eqcom anr) anl))))
		# Run-time semantics of a table `set` of `any` values on its decoded arguments: table, index, element
		(theorem F ad_semSet ((bound u set) (V P class) (f q c b a w d set))
			#"f = ir_eSet ir_tAny -> q = ir_pair c (ir_l3 b a w) -> ((ir_effG V P f q <-> wW V c64 b /\ c ec. any_T P /\ E. u (table_cell w a b u /\ u ec. any_T P)) /\ (ir_effR V f q d <-> table_update w a b c d))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(let ((gB '(La1i ad_tAnyS)))
						(letrec
							((neg (lambda (p) (lambda (j) (catNegD 4 p (catNegF 'anl gB 1 0 'ir_czIsSet))))))
							(letrec
								((bsE (lambda (pF pQ) (list (lambda (m) (list (gAt (- m 1) gB) (dF m 'anl gB pF 1))) (lambda (m) (list bS (dQ m 'anr pQ 'ad_q4 'an3l))) (lambda (m) (list bS (dQ m 'anr pQ 'ad_q4 'anllr))) (lambda (m) (list bS (dQ m 'anr pQ 'ad_q4 'anlr))) (lambda (m) (list bS (dQ m 'anr pQ 'ad_q4 'anr)))))))
								(let ((fq (list 'iand (fP 5 'anl 1) (qP 5 'anr '(2 3 4 5))))) (let ((valE (list 'bitrd (list 'Lsyl 'ir_valAny (eqAt 5 1)) '(La1i (bicom ad_TMem))))) (let ((VC (list 'bitrd (list 'Lsyl 'ir_valAny (eqAt 5 1)) (list 'bitrd (list 'Lsyl 'ad_anyValCong (seqAt 5 2)) '(La1i (bicom ad_TMem)))))) (let ((cellC (list 'Lmpd (seqAt 5 3) (list 'Lmpd (seqAt 5 4) (list 'Lmpd (seqAt 5 5) '(La1i ir_catCellCong)))))) (tac-bind (tac-bind (tac-bind (catExN (bsE 'an4l 'an3lr) 1 (list 'bitrd '(La1i (bitr anass anass)) (list 'bitrd (list 'Lsyl 'bian1 fq) (list 'bitrd (list 'aneqd (list 'Lsyl 'wWCong (seqAt 5 3)) (list 'aneqd VC (list 'exeqd (list 'aneqd cellC valE)))) '(La1i (bicom anass)))))) (lambda (%v3) (catSel%m (neg 'an3l) 2 2 %v3))) (lambda (%v5) (tac-bind (tac-bind (catExN (bsE 'anll 'anlr) 1 (list 'bitrd (list 'Lsyl 'bian1 fq) (list 'Lsyl 'ad_updCong (list 'iand (list 'iand (list 'iand (seqAt 5 5) (seqAt 5 4)) (seqAt 5 3)) (seqAt 5 2))))) (lambda (%v4) (catSel%m (neg 'anll) 2 2 %v4))) (lambda (%v6) (tac-return (list 'iand %v5 %v6)))))) (lambda (%v7) (tac-return (list 'exp %v7))))))))))))))
		(theorem F ad_semSetR ((V class) (f q c b a w d set))
			#"f = ir_eSet ir_tAny -> q = ir_pair c (ir_l3 b a w) -> (ir_effR V f q d <-> table_update w a b c d)"
			'(exp @ Lsyl anr @ sylc (! ad_semSet u V cz f q c b a w d) anl anr))
		# Result typing of `table`, `get`, `is` and `cast` as the example uses them
		(theorem F ad_gateTable ((V P class) (f h x set)) #"f = ir_fTable h ir_tAny -> ir_gate V P f x"
			'(!! iald aux1 @ !! iald aux2 @ exp @ Lsyl (ax_mp ad_tAnyS @ ax_mp ir_catS2 ir_valTable) @ Lsyl anr @ mpbid
				(Lsyl (ax_mp ad_tAnyS ir_tyTable) anl) anr))
		(theorem F ad_gateGet ((V P class) (f x set))
			#"f = ir_fGet ir_tAny -> (ir_gate V P f x <-> x ec. any_T P)"
			`(bitrd
				(!! ir_catGate aux1 aux2 (La1i ,(lS tW64S (pS (nS 3) (pS (nS 2) 'ad_tAnyS)))) (La1i ad_tAnyS)
					(ax_mp ad_tAnyS ir_tyGet) (Lsyl ir_valAny anr)) (La1i (bicom ad_TMem))))
		(theorem F ad_gateIs1 ((V P class) (f x set))
			#"f = ir_fIs (ir_tCode any_sig1) -> (ir_gate V P f x <-> wW V c1 x)"
			'(bitrd (ir_gateIs ad_tc1S) (La1i (biim1 ad_opq1))))
		(theorem F ad_gateCast1 ((bound b set) (V P class) (f x set))
			#"f = ir_fCast (ir_tCode any_sig1) -> (ir_gate V P f x <-> E. b ir_block x any_sig1 b e. P)"
			'(bitrd
				(!! ir_catGateC aux1 aux2 (La1i ad_l1AnyS) (La1i ad_tc1S) (ax_mp ad_tc1S ir_tyCast)
					(Lsyl (ax_mp ad_sig1S ir_valCode) anr)) (La1i (biim1 ad_opq1))))
		# Effect steps of the machine: the code phase of `ir_eff` and its consumer `ir_kEff`
		(theorem F ad_effEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_eff f a k = ir_eff F A K"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll @ sylc ir_pairEq anlr anr))
		(theorem F ad_kEffEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_pair a (ir_kEff f k) = ir_pair A (ir_kEff F K)"
			'(exp @ exp @ sylc ir_pairEq anlr @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll anr))
		(theorem F ad_kEffEq2 ((f k set) (F K class))
			#"f = F -> k = K -> ir_pair cz (ir_kEff f k) = ir_pair cz (ir_kEff F K)"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr))))
		(theorem F ad_rEff
			((bound y c m n d set) (V P F A K class) (G R wff) (p b g w q s o set) (hF #"ir_isSet F")
				(hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kEff F K) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_eff F A K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(with-dummies (aux1 aux2 aux3)
				(codePf 'ad_effEq 'ad_kEffEq 'ir_stepEff 'ir_termEff
					(pS 'ir_setIsSet (pS (nS 1) (pS 'ir_setIsSet 'ir_setIsSet))))))
		(theorem F ad_det2
			((bound y c d set) (X R wff) (A (wff y c)) (S (wff y c d)) (O (wff d))
				(h #"X /\ A -> S -> (O <-> R)") (hx #"X -> E. y E. c (A /\ E. d S)"))
			#"X -> (E. d (E. y E. c (A /\ S) /\ O) <-> R)"
			'(ibid
				(Lcom12 @ !! eex d @ imp @ !! eex y @ !! eex c @ exp @ exp @ mpbid
					(sylc h (iand anr (Lsyl anl anll)) (Lsyl anr anll)) anlr)
				(exp @ Lsyl (Lsyl den_pull1 (eximi den_pull1)) @ Lmpd (Lsyl hx anl) @ !! eximd y @ !! eximd c
					@ exp @ Lmpd anrr
					(Lsyl
						(!! eximd d @ exp @ iand (iand (Lsyl anr anl) anr)
							(mpbird (sylc h (iand (Lsyl anll anl) (Lsyl anr anl)) anr) (Lsyl anlr anl)))
						(iand anl anrl)))))
		(theorem F ad_rKEff
			((bound u z n d f bb set) (V P F K class) (G G0 Gs wff) (Rs R (wff u)) (p b g w q s o set)
				(hF #"ir_isSet F") (hK #"ir_isSet K") (hg #"G -> f = F -> (ir_effG V P f q <-> Gs)")
				(hr #"G -> f = F -> (ir_effR V f q u <-> Rs)") (hG #"G -> G0")
				(hn #"G0 /\ Rs -> zEmpty z -> bb = K -> ir_state z bb g u n d -> (ir_out V P d o <-> R)"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kEff F K) -> ir_state p b g w q s -> (ir_out V P s o <-> yRes o Gs u Rs R)"
			(begin (define XH '(Lsyl anl anl)) (define Xf '(Lsyl anr anl)) (define Xk 'anr)
				(define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH))
				(define Hs (pth 'anr XH)) (define bop (list 'sylc 'den_eqR Hb (mp2 'ad_kEffEq2 Xf Xk)))
				(define hgX (list 'sylc 'hg HG Xf)) (define hrX (list 'sylc 'hr HG Xf))
				(define hdet
					(list 'Lmpd (pth Xk 'anll)
						(list 'Lmpd '(Lsyl anl anr)
							(list 'Lsyl 'hn (list 'iand (list 'Lsyl 'hG (pth HG 'anll)) '(Lsyl anr anl))))))
				`(exp
					(exp
						(exp
							(den_use hF (exp (den_use hK (exp (bitrd (La1i ir_outUnfold) (Lsyl (Lcom12 bitr orcomb) (oreqd (bitrd ,(mp3 'ir_termKEff Hs Hp bop) (aneq1d (noteqd (aneqd ,hgX (exeqd ,hrX))))) (bitrd (exeqd (aneq1d ,(mp3 'ir_stepKEff Hs Hp bop))) (bitrd (exeqd (aneq1d (aneqd ,hgX (exeqd (aneq1d ,hrX))))) (bitrd (La1i den_kpull) (aneq2d (rexeqda (ad_det2 ,hdet (mpi emptySet (!! eximd z (exp (mpi emptySet (!! eximd n (exp (iand (iand (Lsyl anr anl) anr) (La1i ir_stateExists))))))))))))))))))))))))))
		(theorem F ad_l4 ((n w a b c m0 m1 m2 m3 set))
			#"zEmpty n -> zOp w n m0 -> zOp a m0 m1 -> zOp b m1 m2 -> zOp c m2 m3 -> m3 = ir_pair c (ir_l3 b a w)"
			'(exp @ exp @ exp @ exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr)
				(sylc ir_pairEq (La1i mEqId)
					(Lmpd anlr @ Lmpd (Lsyl anlr anl) @ Lmpd an3lr @ Lsyl den_l3 an4l))))
		(define (ad-ql4 L) (define E (pth (prj 1 L) 'anl)) (define Z (pth (prj 2 L) 'anl))
			(list 'Lmpd (pth (prj 5 L) 'anl)
				(list 'Lmpd (pth (prj 4 L) 'anl) (mp3 'ad_l4 E Z (pth (prj 3 L) 'anl)))))
		(define (ad-semE L) (list 'Lmpd (ad-ql4 L) '(Lsyl ad_semSet anr)))
		(define ad-hgE (lambda (L) (list 'exp (list 'Lsyl 'anl (ad-semE L)))))
		(define ad-hrE (lambda (L) (list 'exp (list 'Lmpd (ad-ql4 L) '(Lsyl ad_semSetR anr)))))
		# a `set` level: no result, the environment stays, the world becomes the update's
		(define (ad-lvE S env args next nextArgs)
			(define e2 (map (lambda (e) (list (nth 0 e) (nth 1 e) (list 'Lsyl (nth 2 e) 'anl))) env))
			(define Kk (pS (nS 1) (pS (nth 0 S) (nth 2 S))))
			(list 'ad_rEff (nth 0 S) (nth 1 S) (nth 2 S)
				(argsPf (nth 1 S) Kk (map (lambda (a) (getE env a)) args) 3
					(lambda (L)
						(list 'ad_rKEff (nth 0 S) (nth 2 S) (ad-hgE L) (ad-hrE L) (pre 1 L)
							(cons next (map (lambda (a) (if (equal? a 'hL) 'hL (getE e2 a))) nextArgs)))))))
		(define (ad-hrAddr sigT gateT)
			(lambda (L)
				(begin (define S (pth 'anr (semP (list 'ir_semAddr sigT) L 0) 'anl))
					(list 'exp
						(list 'ibid (list 'exp (list 'mpbid S 'anrl))
							(list 'exp
								(list 'iand (list 'mpbird S 'anr) (list 'mpbird (list 'Lsyl (list 'ir_gateAddr sigT) '(Lsyl anr anl)) (list 'a1d (list 'Lsyl gateT 'anr))))))))))
		(define (ad-hrToAny tcS opq anyU)
			(lambda (L)
				(list 'exp
					(list 'bitrd
						(list 'aneqd (list 'Lsyl 'anr (semP (list 'ir_semToAnyOpq tcS opq) L 1))
							(list 'Lsyl (list 'ir_gateToAny tcS) 'anr))
						(list 'La1i (list 'bian2a (list 'Lsyl 'ax_1 anyU)))))))
		(define ad-hrTab
			(lambda (L)
				(list 'exp
					(list 'bitrd '(Lsyl bian2 (Lsyl ad_gateTable anr))
						(list 'Lsyl 'anr (semP '(ir_semTable ad_tAnyS) L 0))))))
		(define ad-gIs
			(gE
				(list 'eor (list 'Lsyl (list 'eal (list 'anr (law 15))) 'anr)
					(list 'Lsyl (list 'eal (list 'anr (law 14))) 'anr))))
		# The body of `main`, one instruction per lemma, from the last one
		(theorem F ad_L13
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o k c set)
				(hk #"G -> i = cz -> (ir_look g i y <-> y =s k)")
				(hc #"G -> i = ir_n1 -> (ir_look g i y <-> y =s c)"))
			#"G -> zEmpty ph -> b = ir_jmp cz (ir_l1 ir_n1) -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_jmp o st c k)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				(list 'den_rJmp 'ir_czIsSet (lS (nS 1))
					(argsPf (lS (nS 1)) (pS (nS 2) 'ir_czIsSet) '(hc) 3
						(lambda (L)
							(list 'den_tr4 (list 'den_rKJmp 'ir_czIsSet (list 'Lsyl 'hk (pre 1 L)))
								(list 'bicomd (list 'den_mk0 (prj 1 L) (mkChain L 2)))))))))
		(theorem F ad_L12
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o c xv set)
				(hc #"G -> i = cz -> (ir_look g i y <-> y =s c)")
				(hx #"G -> i = ir_n1 -> (ir_look g i y <-> y =s xv)"))
			#"G -> zEmpty ph -> b = any_c12 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_arm (any_prog th a0 a1 a2) o xv c st)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m L12S '((c 0 hc) (xv 1 hx)) '(xv) (hgW '(ir_semCast ad_tc1S) 1)
						(hrG '(ir_semCast ad_tc1S) 'ad_gateCast1 1) '(La1i biid) pushE 'k 'ad_L13 '(k c)))))
		(theorem F ad_L11
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o c xv set)
				(hc #"G -> i = cz -> (ir_look g i y <-> y =s c)")
				(hx #"G -> i = ir_n1 -> (ir_look g i y <-> y =s xv)"))
			#"G -> zEmpty ph -> b = any_c11 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> yBr V o c (any_arm (any_prog th a0 a1 a2) o xv c st) (yExit V o c))"
			(list '!! 'den_rBr 'aux3 '_ '_ 'aux1 'aux2 'ir_czIsSet (mm1-apply-spread opS L12S) (pS (nS 4) czS) 'hc '(ad_L12 hc hx)
				'(den_rExit ir_czIsSet hc)))
		(theorem F ad_L10
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o xv set) (hL #"sumLaws V")
				(hx #"G -> i = cz -> (ir_look g i y <-> y =s xv)"))
			#"G -> zEmpty ph -> b = any_c10 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_tst V (any_prog th a0 a1 a2) o xv st)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m L10S '((xv 0 hx)) '(xv) (hgT '(ir_semIs ad_tc1S) 1)
						(hrG '(ir_semIs ad_tc1S) 'ad_gateIs1 1) ad-gIs pushE 'c 'ad_L11 '(c xv)))))
		(theorem F ad_L9
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv set) (hL #"sumLaws V")
				(hh #"G -> i = ir_n6 -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n7 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_check -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_rd V (any_prog th a0 a1 a2) o iv st th)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
					(lv%m L9S '((th 6 hh) (iv 7 hx)) '(th iv) (hgW '(ir_semGet ad_tAnyS) 2)
						(hrG '(ir_semGet ad_tAnyS) 'ad_gateGet 2) '(La1i biid) pushE 'xv 'ad_L10 '(hL xv)))))
		(theorem F ad_L8
			((bound i y d2 set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv one u2 set)
				(hL #"sumLaws V") (hn #"G -> i = cz -> (ir_look g i y <-> y =s one)")
				(hu #"G -> i = ir_n1 -> (ir_look g i y <-> y =s u2)")
				(hh #"G -> i = ir_n6 -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n7 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_c8 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> table_set V c64 (any_T (any_prog th a0 a1 a2)) o st th one u2 d2 (any_rd V (any_prog th a0 a1 a2) o iv d2 th))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21) (ad-lvE L8S '((one 0 hn) (u2 1 hu) (th 6 hh) (iv 7 hx)) '(th one u2) 'ad_L9 '(hL th iv))))
		(theorem F ad_L7
			((bound i y one d2 set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv u2 set)
				(hL #"sumLaws V") (hu #"G -> i = cz -> (ir_look g i y <-> y =s u2)")
				(hh #"G -> i = ir_n5 -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n6 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_c7 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> yConst V c64 c1 o one (table_set V c64 (any_T (any_prog th a0 a1 a2)) o st th one u2 d2 (any_rd V (any_prog th a0 a1 a2) o iv d2 th)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(lv%m L7S '((u2 0 hu) (th 5 hh) (iv 6 hx)) '() (hgT '(ir_semConst64 ir_c1IsSet) 0)
						(hrG '(ir_semConst64 ir_c1IsSet) '(ir_gateConst64 ir_c1IsSet) 0)
						(gE (list 'eal (list 'anr (law 5)))) pushE 'one 'ad_L8 '(hL one u2 th iv)))))
		(theorem F ad_L6
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv set) (hL #"sumLaws V")
				(ha #"G -> i = cz -> (ir_look g i y <-> y =s a2)")
				(hh #"G -> i = ir_n4 -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n5 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_c6 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_st2 V (any_prog th a0 a1 a2) o iv st th a2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m L6S '((a2 0 ha) (th 4 hh) (iv 5 hx)) '(a2) (hgT '(ir_semToAny ad_tc2S) 1)
						(ad-hrToAny 'ad_tc2S 'ad_opq2 'ad_anyU2) '(La1i biid) pushE 'u2 'ad_L7 '(hL u2 th iv)))))
		(theorem F ad_L5
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv set) (hL #"sumLaws V")
				(hh #"G -> i = ir_n3 -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n4 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_c5 a2 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_st2 V (any_prog th a0 a1 a2) o iv st th a2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(lv%m L5S '((th 3 hh) (iv 4 hx)) '() (hgT '(ir_semAddr ad_sig2S) 0)
						(ad-hrAddr 'ad_sig2S 'ad_addr2) '(La1i den_resEq) pushEe 'a2 'ad_L6 '(hL a2 th iv)))))
		(theorem F ad_L4
			((bound i y d1 set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv z u1 set)
				(hL #"sumLaws V") (hz #"G -> i = cz -> (ir_look g i y <-> y =s z)")
				(hu #"G -> i = ir_n1 -> (ir_look g i y <-> y =s u1)")
				(hh #"G -> i = ir_n3 -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n4 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_c4 a2 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> table_set V c64 (any_T (any_prog th a0 a1 a2)) o st th z u1 d1 (any_st2 V (any_prog th a0 a1 a2) o iv d1 th a2))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21) (ad-lvE L4S '((z 0 hz) (u1 1 hu) (th 3 hh) (iv 4 hx)) '(th z u1) 'ad_L5 '(hL th iv))))
		(theorem F ad_L3
			((bound i y z d1 set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv u1 set)
				(hL #"sumLaws V") (hu #"G -> i = cz -> (ir_look g i y <-> y =s u1)")
				(hh #"G -> i = ir_n2 -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n3 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_c3 a2 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> yConst V c64 cz o z (table_set V c64 (any_T (any_prog th a0 a1 a2)) o st th z u1 d1 (any_st2 V (any_prog th a0 a1 a2) o iv d1 th a2)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(lv%m L3S '((u1 0 hu) (th 2 hh) (iv 3 hx)) '() (hgT '(ir_semConst64 ir_czIsSet) 0)
						(hrG '(ir_semConst64 ir_czIsSet) '(ir_gateConst64 ir_czIsSet) 0)
						(gE (list 'eal (list 'anr (law 4)))) pushE 'z 'ad_L4 '(hL z u1 th iv)))))
		(theorem F ad_L2
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv set) (hL #"sumLaws V")
				(ha #"G -> i = cz -> (ir_look g i y <-> y =s a1)")
				(hh #"G -> i = ir_n1 -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n2 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_c2 a2 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_out V th a0 a1 a2 o iv st)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(lv%m L2S '((a1 0 ha) (th 1 hh) (iv 2 hx)) '(a1) (hgT '(ir_semToAny ad_tc1S) 1)
						(ad-hrToAny 'ad_tc1S 'ad_opq1 'ad_anyU1) '(La1i biid) pushE 'u1 'ad_L3 '(hL u1 th iv)))))
		(theorem F ad_L1
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv set) (hL #"sumLaws V")
				(hh #"G -> i = cz -> (ir_look g i y <-> y =s th)")
				(hx #"G -> i = ir_n1 -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_c1 a1 a2 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_out V th a0 a1 a2 o iv st)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(lv%m L1S '((th 0 hh) (iv 1 hx)) '() (hgT '(ir_semAddr ad_sig1S) 0)
						(ad-hrAddr 'ad_sig1S 'ad_addr1) '(La1i den_resEq) pushEe 'a1 'ad_L2 '(hL a1 th iv)))))
		(theorem F ad_L0
			((bound i y set) (V class) (th a0 a1 a2 set) (G wff) (ph b g st q s o iv set) (hL #"sumLaws V")
				(hx #"G -> i = cz -> (ir_look g i y <-> y =s iv)"))
			#"G -> zEmpty ph -> b = any_mainBody th a1 a2 -> ir_state ph b g st q s -> (ir_out V (any_prog th a0 a1 a2) s o <-> any_out V th a0 a1 a2 o iv st)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(lv%m L0S '((iv 0 hx)) '() (hgT '(ir_semTable ad_tAnyS) 0) ad-hrTab '(La1i den_resEq)
						pushEe 'th 'ad_L1 '(hL th iv)))))
		# Entries of `main`
		(theorem F ad_sA
			((bound s set) (V class) (th a0 a1 a2 set) (G wff) (e b o iv st b1 b2 set) (hL #"sumLaws V")
				(h1 #"G -> zOp iv b1 e") (h2 #"G -> zOp st b2 b1") (h3 #"G -> zEmpty b2")
				(hb #"G -> b = any_mainBody th a1 a2"))
			#"G -> (E. s (ir_start b e s /\ ir_out V (any_prog th a0 a1 a2) s o) <-> any_out V th a0 a1 a2 o iv st)"
			(with-dummies (aux1 aux2) (startPf (lastPf '(h1 h2) 'h2 'h3) (list 'ad_L0 'hL (lkPf 0 '((Lsyl h1 anl)))))))
		(theorem F ad_entA ((bound s set) (V class) (th a0 a1 a2 e o q b set) (hL #"sumLaws V"))
			#"q = any_sigMain -> b = any_mainBody th a1 a2 -> (ir_typed V (any_prog th a0 a1 a2) e q /\ E. s (ir_start b e s /\ ir_out V (any_prog th a0 a1 a2) s o) <-> any_body V th a0 a1 a2 e o)"
			(list 'exp
				(list '!! 'den_peelC 'aux5 'aux3 'aux1 'aux4 tW64S 'ir_czIsSet 'anl hv64
					(list '!! 'den_peelEnd 'aux6 'aux2 hz0 (list 'ad_sA 'hL (prj 2 6) (prj 4 6) (prj 5 6) (prj 1 6))))))
		(theorem F ad_dec1
			((bound x r set) (G Z wff) (W class) (e a b set) (K (wff x r)) (hab #"G -> zOp a b e")
				(ha #"G -> a ec. W") (hk #"G /\ x =s a /\ r =s b -> (K <-> Z)"))
			#"G -> (yDec e W x r K <-> Z)"
			'(ibid
				(Lcom12 @ !! eex x @ !! eex r @ Lcom12 @ exp @ mpbid
					(Lsyl hk @ iand (iand anl (Lsyl anl (sylc opInject (Lsyl anll anr) (Lsyl hab anl))))
						(Lsyl anr (sylc opInject (Lsyl anll anr) (Lsyl hab anl)))) (Lsyl anr anr))
				(exp @ !! put x @ exp @ !! put r @ exp @ iand
					(iand
						(mpbird (bitrd (Lsyl opCongA (Lsyl anl anr)) (Lsyl opCongB anl))
							(Lsyl hab (Lsyl anl (Lsyl anr anr))))
						(mpbird (Lsyl clCong (Lsyl anl anr)) (Lsyl ha (Lsyl anl (Lsyl anr anr)))))
					(mpbird (Lsyl hk (iand (iand (Lsyl anl (Lsyl anr anr)) (Lsyl anl anr)) anl))
						(Lsyl anr (Lsyl anr anr))))))
		(theorem F ad_outCong ((V class) (th a0 a1 a2 o i st i2 st2 set))
			#"i =s i2 /\ st =s st2 -> (any_out V th a0 a1 a2 o i st <-> any_out V th a0 a1 a2 o i2 st2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27) (tac-bind (sem-body 'any_out) (lambda (%v19) (ad-sem-cong %v19 '((i anl) (st anr))))))))
		(theorem F ad_bodyIff ((V class) (th a0 a1 a2 e o i r st n set))
			#"zOp i r e /\ zOp st n r /\ zEmpty n /\ wW V c64 i -> (any_body V th a0 a1 a2 e o <-> any_out V th a0 a1 a2 o i st)"
			'(!! ad_dec1 aux3 aux1 an3l (Lsyl (bi2i den_sWMem) anr)
				(bitrd (Lsyl den_decCong anr) @ !! ad_dec1 aux4 aux2 (Lsyl anllr (Lsyl anl anl)) (La1i den_anyIn)
					(bitrd
						(Lsyl bian1 @ mpbird (Lsyl emptyCong anr)
							(Lsyl anlr (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
						(Lsyl ad_outCong (iand (Lsyl anr (Lsyl anl (Lsyl anl anl))) (Lsyl anr anl)))))))
		(theorem F ad_pick2
			((bound q b set) (G Z wff) (Q B class) (Y (wff q b)) (hQ #"ir_isSet Q") (hB #"ir_isSet B")
				(h #"G -> q = Q -> b = B -> (Y <-> Z)"))
			#"G -> (E. q E. b ((q = Q /\ b = B) /\ Y) <-> Z)"
			'(ibid
				(Lcom12 @ !! eex q @ !! eex b @ Lcom12 @ exp @ mpbid
					(Lmpd (Lsyl anlr anr) @ sylc h anl (Lsyl anll anr)) (Lsyl anr anr))
				(exp @ mpi hQ @ !! eximd q @ exp @ mpi hB @ !! eximd b @ exp @ iand (iand anlr anr)
					(mpbird (Lmpd anr @ sylc h (Lsyl anl anll) anlr) (Lsyl anr anll)))))
		(theorem F ad_exOp
			((bound v e set) (G Z wff) (X (wff v e)) (c a e0 set) (hc #"G -> zOp a e0 c")
				(h #"G /\ zOp v e c -> (X <-> Z)"))
			#"G -> (E. v E. e (zOp v e c /\ X) <-> Z)"
			'(ibid (Lcom12 @ !! eex v @ !! eex e @ Lcom12 @ exp @ mpbid (Lsyl h @ iand anl anrl) anrr)
				(exp @ !! put v @ exp @ !! put e @ exp @ Lmpd
					(mpbird (bitrd (Lsyl opCongA (Lsyl anl anr)) (Lsyl opCongB anl))
						(Lsyl hc (Lsyl anl (Lsyl anr anr))))
					(exp @ iand anr
						(mpbird (Lsyl h @ iand (Lsyl anl (Lsyl anr (Lsyl anr anl))) anr)
							(Lsyl anr (Lsyl anr (Lsyl anr anl))))))))
		(theorem F ad_run1 ((bound q b s set) (V class) (th a0 a1 a2 v e o i r st n set) (hL #"sumLaws V"))
			#"v =s a0 /\ ~ a0 =s a1 /\ ~ a0 =s a2 /\ (zOp i r e /\ zOp st n r /\ zEmpty n /\ wW V c64 i) -> (E. q E. b (ir_block v q b e. any_prog th a0 a1 a2 /\ ir_typed V (any_prog th a0 a1 a2) e q /\ E. s (ir_start b e s /\ ir_out V (any_prog th a0 a1 a2) s o)) <-> any_out V th a0 a1 a2 o i st)"
			'(bitrd (exeqd @ exeqd @ bitrd (aneq1d @ aneq1d @ Lsyl ad_blkA0 anl) (La1i anass))
				(ad_pick2 ad_sigMS ad_bodyS
					(exp @ exp @ bitrd (sylc (ad_entA hL) anlr anr) (Lsyl ad_bodyIff (Lsyl anr anll))))))
		(theorem F ad_run2
			((V class) (th a0 a1 a2 c o e i r st n set) (hL #"sumLaws V")
				(hv #"ir_valid (any_prog th a0 a1 a2)"))
			#"~ a0 =s a1 /\ ~ a0 =s a2 /\ (zOp a0 e c /\ zOp i r e /\ zOp st n r /\ zEmpty n) /\ wW V c64 i -> (yRun (ir_machine V (any_prog th a0 a1 a2)) c o <-> any_out V th a0 a1 a2 o i st)"
			'(bitrd (La1i @ bitr (bitr ir_machineRun (ax_mp hv bian1)) ir_denRun)
				(!! ad_exOp aux4 aux5 (Lsyl an3l anlr) @ Lsyl (!! ad_run1 aux1 aux2 aux3 hL) @ iand
					(iand
						(iand (Lsyl anl (sylc opInject anr (Lsyl (Lsyl an3l anlr) anl))) (Lsyl an3l anl))
						(Lsyl anllr anl))
					(iand
						(iand
							(iand (mpbird (Lsyl opCongP (Lsyl anr (sylc opInject anr (Lsyl (Lsyl an3l anlr) anl)))) (Lsyl anllr (Lsyl anlr anl))) (Lsyl anlr (Lsyl anlr anl)))
							(Lsyl anr (Lsyl anlr anl))) (Lsyl anr anl)))))
		# On an entry `<a0, [i, st]>` of `main` with `i` a 64-bit word, the executed `any` example runs exactly to the
		# outcomes of `any_out`, provided `a0` is apart from `a1` and `a2`
		(theorem F pub any_runEnt
			((V class) (th a0 a1 a2 c o i st set) (hL #"sumLaws V") (hv #"ir_valid (any_prog th a0 a1 a2)"))
			#"~ a0 =s a1 -> ~ a0 =s a2 -> any_entry a0 c i st -> wW V c64 i -> (yRun (ir_machine V (any_prog th a0 a1 a2)) c o <-> any_out V th a0 a1 a2 o i st)"
			'(exp @ Lcom12 @ !! eex e @ !! eex r @ !! eex n @ Lcom12 @ exp @ exp (ad_run2 hL hv)))))
