(define-library (R3.1.3 top tmpl)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top templates) F) R3.1.3/top/templates:)
		(prefix (only (R3.1.3 top main) F) R3.1.3/top/main:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.3 top tmplLib) tm-proj))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/tmpl"))
		(import-unit F R3.1.3/top/templates:F)
		(import-unit F R3.1.3/top/main:F)
		# Word literals of the 4 call constants of function `F`
		(def F tm_fnLit ((F class)) wff
			#"((tm_lit (fe_set (ws_len (ws_params F))) /\ tm_lit (fe_set (ws_len (ws_locals F)))) /\ tm_lit (fe_set (ws_len (ws_results F)))) /\ tm_lit (fe_set (ws_cost F))")
		# The literal operands the template of a nonempty code `C` of `M` emits are words
		(def F r34_cimm ((M C class)) wff
			#"(((((( (fe_op C = ws_tC32 -> tm_lit (fe_set (fe_l32 (fe_imm C)))) /\ (fe_op C = ws_tC64 -> tm_lit (fe_set (fe_imm C)))) /\ (fe_op C = ws_tGet -> tm_lit (fe_set (fe_imm C)))) /\ (fe_op C = ws_tSet -> tm_lit (fe_set (fe_imm C)))) /\ (fe_op C = ws_tBlock -> tm_lit (fe_set (ws_len (ws_fst (fe_imm C)))))) /\ (fe_op C = ws_tLoop -> tm_lit (fe_set (ws_len (ws_fst (fe_imm C)))))) /\ (fe_op C = ws_tCall -> ~ fe_fn M (fe_set (fe_imm C)) = mz -> tm_fnLit (fe_fn M (fe_set (fe_imm C))))) /\ (fe_op C = ws_tSize -> tm_lit (fe_set (fe_l32 (ws_pages M))))")
		# Resource premise: every reachable nonempty code of `M` emits word literals only
		(def F r34_imms ((M class) (dummy c set)) wff #"A. c (c ec. fe_sub M -> ~ c = mz -> r34_cimm M c)")
		(theorem F tm_sC1 () #"ir_isSet c1" '(ax_mp word_tag1Nat r34h_natSet))
		(theorem F tm_litW ((V class)) #"tm_lit (fe_lit V)"
			'(cases (sylc fem_w64Eq (Lsyl Teqcom ws_ifT) Lid)
				(sylc fem_w64Eq (Lsyl Teqcom ws_ifF) (La1i (ax_mp fer_w64z (ax_mp fe_czMz fem_w64Eq))))))
		(theorem F tm_litWS ((V class)) #"ir_isSet (fe_lit V)" '(ax_mp tm_litW tm_litSet))
		(def F local tm_good ((L D J class)) wff #"p4c_blockOk L D J /\ tm_small L J")
		(theorem F tm_blockCong ((W wff) (M R S R2 S2 class) (bound b set) (hR #"W -> R = R2") (hS #"W -> S = S2"))
			#"W -> (E. b ir_block R S b e. fe_prog M <-> E. b ir_block R2 S2 b e. fe_prog M)" (proof (by cong)))
		# `ir_fAddr` lookups of `r34_blocks M` from blocks of `fe_prog M`
		(theorem F tm_lookP ((bound b set) (M H R S class) (sR #"ir_isSet R") (sS #"ir_isSet S"))
			#"ws_valid M -> fg_deep M H -> E. b ir_block R S b e. fe_prog M -> tm_look (r34_blocks M) R S"
			(with-dummies (aux1) '(exp @ !! opsUse v (La1i sR) @ !! opsUse s (La1i sS) @
				mpbid (imeqd (tm_blockCong anlr anr) (tm_lookCong anlr anr)) (sylc r34_lookup (Lsyl anl anll) (Lsyl anr anll)))))
		# A conditional template: the block is one of the two arms
		(theorem F tm_ifD
			((G p wff) (L D J V S A B class) (h1 #"G -> p -> bk_at L J = ir_block V S A -> tm_good L D J")
				(h2 #"G -> ~ p -> bk_at L J = ir_block V S B -> tm_good L D J"))
			#"G -> bk_at L J = ir_block V S (ws_if p A B) -> tm_good L D J"
			'(casesd
				(exp @ exp @ Lmpd
					(mEqTrd anr (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl ws_ifT anlr))))
					(sylc h1 anll anlr))
				(exp @ exp @ Lmpd
					(mEqTrd anr (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl ws_ifF anlr))))
					(sylc h2 anll anlr))))
		(define (tmd-n k p) (if (= k 0) p (list 'Lsyl 'anl (tmd-n (- k 1) p))))
		(define (tmd-sub g) (list 'Lsyl 'anr g))
		(define (tmd-decl g) (list 'Lsyl 'anr (tmd-n 1 g)))
		(define (tmd-imms g) (list 'Lsyl 'anr (tmd-n 2 g)))
		(define (tmd-deep g) (list 'Lsyl 'anr (tmd-n 3 g)))
		(define (tmd-valid g) (tmd-n 4 g))
		(define (tmd-look g blk sR sS)
			(list 'Lmpd blk (list 'sylc (list 'tm_lookP sR sS) (tmd-valid g) (tmd-deep g))))
		(define (tmd-succ g h) (list '!! 'fev_bSucc 'b 'c 'd 'fev_setS h (tmd-sub g)))
		(define tmd-rest '(La1i (Lsyl orl (Lsyl orl orl))))
		(define (tmd-cimm g1)
			(list 'Lmpd (list 'Lsyl 'anr g1)
				(list 'Lmpd (tmd-sub (list 'Lsyl 'anl g1)) (list 'Lsyl 'eal (tmd-imms (list 'Lsyl 'anl g1))))))
		(define (tmd-lit g1 i op) (list 'Lmpd op (list 'Lsyl (tm-proj 8 i) (tmd-cimm g1))))
		(define (tmd-leaf W ants)
			(list 'exp (list 'exp (foldl ants (list 'Lsyl W 'anr) (lambda (acc a) (list 'Lmpd a acc))))))
		(define (tmd-top W f) (let* ((g1 'anll) (op 'anlr)) (tmd-leaf W (f g1 (list 'Lsyl 'anl g1) op))))
		(define (tmd-top%m W f)
			(mm1-lazy
				(let* ((g1 'anll) (op 'anlr))
					(tac-bind (mm1-call f g1 (list 'Lsyl 'anl g1) op)
						(lambda (%v4) (tac-return (tmd-leaf W %v4)))))))
		(define (tmd-R g) (tmd-look g (tmd-succ g tmd-rest) 'fev_setS 'r34h_S0S))
		(define (tmd-const i)
			(tmd-top '(r34_tOkConst ir_setIsSet fev_setS fev_setS)
				(lambda (g1 g op) (list (tmd-lit g1 i op) (tmd-R g) (tmd-decl g)))))
		(define (tmd-r1 W) (tmd-top W (lambda (g1 g op) (list (tmd-R g) (tmd-decl g)))))
		(define (tmd-block W i side)
			(tmd-top W
				(lambda (g1 g op)
					(list (if (mm1-equal? side 'orl) '(La1i tm_litCz) '(La1i tm_litC1)) (tmd-lit g1 i op)
						(tmd-look g
							(tmd-succ g
								(list 'exp (list 'Lsyl '(Lsyl orl (Lsyl orl orr)) (list 'iand (list 'Lsyl side (list 'Lsyl op 'anl)) 'anr))))
							'fev_setS 'r34h_S0S) (tmd-R g) (tmd-decl g)))))
		(define (tmd-in W f)
			(let* ((g1 '(Lsyl anl anll)) (op '(Lsyl anr anll)))
				(tmd-leaf W (f g1 (list 'Lsyl 'anl g1) op 'anlr))))
		(define (tmd-in%m W f)
			(mm1-lazy
				(let* ((g1 '(Lsyl anl anll)) (op '(Lsyl anr anll)))
					(tac-bind (mm1-call f g1 (list 'Lsyl 'anl g1) op 'anlr)
						(lambda (%v5) (tac-return (tmd-leaf W %v5)))))))
		(define tmd-br
			(list 'exp
				(list 'tm_ifD
					(tmd-in '(r34_tOkBr0 ir_setIsSet)
						(lambda (g1 g op q)
							(list (tmd-look g '(La1i fev_bARet) 'r34t_aRetS 'r34h_S0S)
								(tmd-look g '(La1i fev_bCp) 'r34t_aCpS 'r34t_sCpS) (tmd-decl g))))
					(tmd-in '(r34_tOkBrUp ir_setIsSet fev_setS)
						(lambda (g1 g op q)
							(list
								(tmd-look g (tmd-succ g (list 'exp (list 'Lsyl 'orr (list 'iand (list 'iand (list 'Lsyl op 'anl) (list 'Lsyl q 'anl)) 'anr)))) 'fev_setS 'r34h_S0S)))))))
		(define tmd-brif
			(tmd-top '(r34_tOkBrIf ir_setIsSet fev_setS fev_setS)
				(lambda (g1 g op)
					(list (tmd-R g)
						(tmd-look g
							(tmd-succ g
								(list 'exp (list 'Lsyl '(Lsyl orl orr) (list 'iand (list 'Lsyl op 'anl) 'anr))))
							'fev_setS 'r34h_S0S) (tmd-decl g)))))
		(define (tmd-fn g1 op q) (list 'Lmpd q (list 'Lmpd op (list 'Lsyl (tm-proj 8 7) (tmd-cimm g1)))))
		(define tmd-call
			(list 'exp
				(list 'tm_ifD (tmd-in '(r34_tOkTrap ir_setIsSet) (lambda (g1 g op q) '()))
					(tmd-in '(r34_tOkCall ir_setIsSet fev_setS fev_setS fev_setS fev_setS fev_setS fev_setS)
						(lambda (g1 g op q)
							(list (list 'Lsyl (tm-proj 4 1) (tmd-fn g1 op q))
								(list 'Lsyl (tm-proj 4 2) (tmd-fn g1 op q))
								(list 'Lsyl (tm-proj 4 3) (tmd-fn g1 op q))
								(list 'Lsyl (tm-proj 4 4) (tmd-fn g1 op q)) (tmd-R g)
								(tmd-look g '(!! fev_bRoot b d fev_setS (La1i (!! fev_rootCall d fev_setS))) 'fev_setS 'r34h_S0S)
								(tmd-look g '(La1i fev_bZf) 'r34t_aZfS 'r34t_sZfS) (tmd-decl g)))))))
		(define tmd-ret
			(tmd-top '(r34_tOkRet ir_setIsSet)
				(lambda (g1 g op)
					(list (tmd-look g '(La1i fev_bARet) 'r34t_aRetS 'r34h_S0S)
						(tmd-look g '(La1i fev_bCRet) 'fev_cRetS 'r34h_S0S) (tmd-decl g)))))
		(define (tmd-byte W)
			(tmd-top (list W 'ir_setIsSet 'tm_litWS 'tm_litWS 'fev_setS)
				(lambda (g1 g op) (list '(La1i tm_litW) '(La1i tm_litW) (tmd-R g) (tmd-decl g)))))
		(define tmd-leaves
			(list (tmd-const 1) (tmd-const 2) (tmd-r1 '(r34_tOkAdd ir_setIsSet fev_setS))
				(tmd-r1 '(r34_tOkSub ir_setIsSet fev_setS)) (tmd-r1 '(r34_tOkEq ir_setIsSet fev_setS))
				(tmd-r1 '(r34_tOkEq ir_setIsSet fev_setS)) (tmd-r1 '(r34_tOkEqz ir_setIsSet fev_setS))
				(tmd-r1 '(r34_tOkEqz ir_setIsSet fev_setS))
				(tmd-top '(r34_tOkGet ir_setIsSet fev_setS fev_setS)
					(lambda (g1 g op) (list (tmd-lit g1 3 op) (tmd-R g) (tmd-decl g))))
				(tmd-top '(r34_tOkSet ir_setIsSet fev_setS fev_setS)
					(lambda (g1 g op) (list (tmd-lit g1 4 op) (tmd-R g) (tmd-decl g))))
				(tmd-block '(r34_tOkBlock ir_setIsSet ir_czIsSet fev_setS fev_setS fev_setS) 5 'orl)
				(tmd-block '(r34_tOkBlock ir_setIsSet tm_sC1 fev_setS fev_setS fev_setS) 6 'orr) tmd-br
				tmd-brif tmd-call tmd-ret (tmd-byte 'r34_tOkLoad) (tmd-byte 'r34_tOkStore) (tmd-const 8)))
		(define tmd-trap '(exp (Lsyl (r34_tOkTrap ir_setIsSet) anr)))
		(define (tmd-chain ls)
			(if (mm1-null? ls) tmd-trap (list 'tm_ifD (car ls) (list 'a1d (tmd-chain (cdr ls))))))
		(define tmd-end
			(tmd-leaf '(r34_tOkEnd ir_setIsSet)
				(list (tmd-look 'anll '(La1i fev_bARet) 'r34t_aRetS 'r34h_S0S) (tmd-decl 'anll))))
		# The block of every reachable code is supported
		(theorem F tm_codeOk ((M H D J class) (bound c set))
			#"((((ws_valid M /\ fg_deep M H) /\ r34_imms M) /\ tm_declared D) /\ c ec. fe_sub M) -> bk_at (r34_blocks M) J = ir_block c fe_S0 (fe_tmpl M c) -> tm_good (r34_blocks M) D J"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (list 'tm_ifD tmd-end (list 'exp (tmd-chain tmd-leaves)))))
		(define tmf-g '(Lsyl anl (Lsyl anl anl)))
		(define tmf-ha '(mEqTrd (Lsyl ir_eqcom (Lsyl anl (Lsyl anr anl))) anr))
		(define (tmf-look blk sR sS)
			(list 'Lmpd blk
				(list 'sylc (list 'tm_lookP sR sS) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl tmf-g)))
					(list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl tmf-g))))))
		(define tmf-decl (list 'Lsyl 'anr tmf-g))
		(define (tmf-helper W blk sR sS)
			(list 'exp
				(list 'Lmpd tmf-decl (list 'Lmpd (tmf-look blk sR sS) (list 'Lmpd tmf-ha (list 'La1i W))))))
		(define tmf-entry
			(list 'exp
				(list 'Lmpd tmf-ha
					(list 'tm_ifD
						(tmd-leaf '(r34_tOkInvoke r34t_aEntS)
							(list
								(list 'Lmpd '(La1i fev_bInv) (list 'sylc '(tm_lookP fev_cInvS r34h_S0S) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl tmf-g 'anll)))) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl tmf-g 'anll))))))))
						(tmd-leaf '(r34_tOkTrap r34t_aEntS) '())))))
		(define tmf-code
			(list 'Lcom12
				(list '!! 'eex 'c
					(list 'Lcom12
						(list 'exp
							(list 'Lmpd '(mEqTrd (Lsyl ir_eqcom (Lsyl anl (Lsyl anr anl))) (Lsyl anr anr))
								(list 'Lsyl 'tm_codeOk (list 'iand tmf-g '(Lsyl anl anr)))))))))
		# Template acceptance: every block of `r34_blocks M` is supported, for data declaring the tables and the heap of the frontend
		(theorem F pub r34_templateOk ((M H D class) (bound j set))
			#"ws_valid M -> fg_deep M H -> r34_imms M -> tm_declared D -> A. j (word_below (bk_nb (r34_blocks M)) j -> p4c_blockOk (r34_blocks M) D j /\ tm_small (r34_blocks M) j)"
			(with-dummies (aux1 aux2 aux3 aux4)
				(list 'exp
					(list 'exp
						(list 'exp
							(list '!! 'iald 'j
								(list 'exp (list 'Lmpd '(Lmpd anr (sylc r34_atProg (Lsyl anl (Lsyl anl (Lsyl anl anl))) (Lsyl anr (Lsyl anl (Lsyl anl anl))))) (list 'Lcom12 (list '!! 'eex 'y (list 'Lcom12 (list 'exp (list 'Lmpd '(Lsyl (bi1i fev_progAt) (Lsyl anr anr)) (list 'eord (list 'eord (list 'eord (list 'eord tmf-code tmf-entry) (tmf-helper '(r34_tOkZf r34t_aZfS) '(La1i fev_bZf) 'r34t_aZfS 'r34t_sZfS)) (tmf-helper '(r34_tOkCp r34t_aCpS) '(La1i fev_bCp) 'r34t_aCpS 'r34t_sCpS)) (tmf-helper '(r34_tOkHRet r34t_aRetS) '(La1i fev_bCp) 'r34t_aCpS 'r34t_sCpS)))))))))))))))
		# The source fragment of `r34_blocks M` is accepted once the data are: P1's list facts, the templates, `fe_validProg`
		(theorem F pub r34_srcOk ((M H D class))
			#"ws_valid M -> fg_deep M H -> r34_imms M -> p4c_dataOk (r34_blocks M) D -> tm_declared D -> p4c_src (r34_blocks M) D"
			(with-dummies () '(exp @ exp @ exp @ exp @ iand
				(sylc r34_list (Lsyl anl (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))) @ iand
				(Lsyl (!! alimi j (syl6 anl Lid)) (Lmpd anr
					(bkS_Tsyl3 r34_templateOk (Lsyl anl (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll)) (Lsyl anr anll)))) @
				iand (iand (sylc (!! r34_distinct i j) (Lsyl anl (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))) anlr)
				(mpbird
					(Lsyl fev_validP (sylc r34_prog (Lsyl anl (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))))
					(La1i fe_validProg)))))))
