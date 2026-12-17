# Transpiled once from R3.4a/tmpl.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a tmpl)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a tmplGen) F) R3.4a/tmplGen:)
		(prefix (only (R3.4a main) F) R3.4a/main:)
		(prefix (only (R3.4a tmplLib) xic-tab) tmplLib:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.3 x xiLib) xic-w)
		(only (R3.2.3 x xsLib) xs-pf)
		(only (R3.4a tmplLib) tm-proj))
	(export F tmd-n tmd-sub tmd-decl tmd-imms tmd-deep tmd-valid tmd-look tmd-succ tmd-rest tmd-cimm tmd-lit tmd-leaf tmd-top tmd-top%m tmd-R tmd-const tmd-r1 tmd-block tmd-in tmd-in%m tmd-br tmd-brif tmd-fn tmd-call tmd-ret tmd-leaves tmd-trap tmd-chain tmd-end tmf-g tmf-ha tmf-look tmf-decl tmf-helper tmf-entry tmf-code)
	(begin
		(define F (unit "R3.4a/tmpl"))
		(import-unit F R3.4a/tmplGen:F)
		(import-unit F R3.4a/main:F)
		# Word literals of the 4 call constants of function `F`
		(def F tm_fnLit ((F class)) wff
			#"((tm_lit (fe_set (ws_len (ws_params F))) /\ tm_lit (fe_set (ws_len (ws_locals F)))) /\ tm_lit (fe_set (ws_len (ws_results F)))) /\ tm_lit (fe_set (ws_cost F))")
		# The literal operands the template of a nonempty code `C` of `M` emits are words
		(def F r34_cimm ((M C class)) wff
			#"(((((( (fe_op C = ws_tC32 -> tm_lit (fe_set (fe_l32 (fe_imm C)))) /\ (fe_op C = ws_tC64 -> tm_lit (fe_set (fe_imm C)))) /\ (fe_op C = ws_tGet -> tm_lit (fe_set (fe_imm C)))) /\ (fe_op C = ws_tSet -> tm_lit (fe_set (fe_imm C)))) /\ (fe_op C = ws_tBlock -> tm_lit (fe_set (ws_len (ws_fst (fe_imm C)))))) /\ (fe_op C = ws_tLoop -> tm_lit (fe_set (ws_len (ws_fst (fe_imm C)))))) /\ (fe_op C = ws_tCall -> ~ fe_fn M (fe_set (fe_imm C)) = mz -> tm_fnLit (fe_fn M (fe_set (fe_imm C))))) /\ (fe_op C = ws_tSize -> tm_lit (fe_set (fe_l32 (ws_pages M))))")
		# Resource premise: every reachable nonempty code of `M` emits word literals only
		(def F r34_imms ((M class) (dummy c set)) wff #"A. c (c ec. fe_sub M -> ~ c = mz -> r34_cimm M c)")
		(theorem F tm_litCz () #"tm_lit cz"
			(mm1-proof (xs-pf '(iani (CNAT (cz)) (CLT (cz) 18446744073709551616)))))
		(theorem F tm_litC1 () #"tm_lit c1"
			(mm1-proof (xs-pf '(iani (CNAT (c1)) (CLT (c1) 18446744073709551616)))))
		(theorem F tm_sC1 () #"ir_isSet c1"
			(mm1-proof (xs-pf '(ISS (c1)))))
		# `ir_fAddr` lookups of `r34_blocks M` from blocks of `fe_prog M`
		(theorem F tm_lookP ((bound b set) (M H R S class) (sR #"ir_isSet R") (sS #"ir_isSet S"))
			#"ws_valid M -> fg_deep M H -> E. b ir_block R S b e. fe_prog M -> tm_look (r34_blocks M) R S"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(xic-w tmplLib:xic-tab '(wex b (wcel (ir_block (cv v) (cv s) (cv b)) (fe_prog M))) '((v anlr) (s anr)))
						(lambda (%u1)
							(tac-bind (xic-w tmplLib:xic-tab '(tm_look (r34_blocks M) (cv v) (cv s)) '((v anlr) (s anr)))
								(lambda (%u2) (tac-return `(exp @ !! opsUse v (La1i (!! sv_isE v sR)) @ !! opsUse s (La1i (!! sv_isE s sS)) @ mpbid (imeqd ,%u1 ,%u2) (sylc r34_lookup (Lsyl anl anll) (Lsyl anr anll)))))))))))
		# A conditional template: the block is one of the two arms
		(theorem F tm_ifD
			((G p wff) (L D J V S A B class) (h1 #"G -> p -> bk_at L J = ir_block V S A -> bk_blockOk L D J")
				(h2 #"G -> ~ p -> bk_at L J = ir_block V S B -> bk_blockOk L D J"))
			#"G -> bk_at L J = ir_block V S (ws_if p A B) -> bk_blockOk L D J"
			'(casesd
				(exp @ exp @ Lmpd
					(mEqTrd anr (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl ws_ifT anlr))))
					(sylc h1 anll anlr))
				(exp @ exp @ Lmpd
					(mEqTrd anr (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl ws_ifF anlr))))
					(sylc h2 anll anlr))))
		(theorem F tm_sS0 () #"ir_isSet fe_S0"
			(mm1-proof (xs-pf '(ISS (fe_S0)))))
		(theorem F tm_sZf () #"ir_isSet fe_sZf"
			(mm1-proof (xs-pf '(ISS (fe_sZf)))))
		(theorem F tm_sCp () #"ir_isSet fe_sCp"
			(mm1-proof (xs-pf '(ISS (fe_sCp)))))
		(theorem F tm_sAEntry () #"ir_isSet fe_aEntry"
			(mm1-proof (xs-pf '(ISS (fe_aEntry)))))
		(theorem F tm_sAZf () #"ir_isSet fe_aZf"
			(mm1-proof (xs-pf '(ISS (fe_aZf)))))
		(theorem F tm_sACp () #"ir_isSet fe_aCp"
			(mm1-proof (xs-pf '(ISS (fe_aCp)))))
		(theorem F tm_sARet () #"ir_isSet fe_aRet"
			(mm1-proof (xs-pf '(ISS (fe_aRet)))))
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
		(define (tmd-R g) (tmd-look g (tmd-succ g tmd-rest) 'fev_setS 'tm_sS0))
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
							'fev_setS 'tm_sS0) (tmd-R g) (tmd-decl g)))))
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
							(list (tmd-look g '(La1i fev_bARet) 'tm_sARet 'tm_sS0)
								(tmd-look g '(La1i fev_bCp) 'tm_sACp 'tm_sCp) (tmd-decl g))))
					(tmd-in '(r34_tOkBrUp ir_setIsSet fev_setS)
						(lambda (g1 g op q)
							(list
								(tmd-look g (tmd-succ g (list 'exp (list 'Lsyl 'orr (list 'iand (list 'iand (list 'Lsyl op 'anl) (list 'Lsyl q 'anl)) 'anr)))) 'fev_setS 'tm_sS0)))))))
		(define tmd-brif
			(tmd-top '(r34_tOkBrIf ir_setIsSet fev_setS fev_setS)
				(lambda (g1 g op)
					(list (tmd-R g)
						(tmd-look g
							(tmd-succ g
								(list 'exp (list 'Lsyl '(Lsyl orl orr) (list 'iand (list 'Lsyl op 'anl) 'anr))))
							'fev_setS 'tm_sS0) (tmd-decl g)))))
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
								(tmd-look g '(!! fev_bRoot b d fev_setS (La1i (!! fev_rootCall d fev_setS))) 'fev_setS 'tm_sS0)
								(tmd-look g '(La1i fev_bZf) 'tm_sAZf 'tm_sZf) (tmd-decl g)))))))
		(define tmd-ret
			(tmd-top '(r34_tOkRet ir_setIsSet)
				(lambda (g1 g op)
					(list (tmd-look g '(La1i fev_bARet) 'tm_sARet 'tm_sS0)
						(tmd-look g '(La1i fev_bCRet) 'fev_cRetS 'tm_sS0) (tmd-decl g)))))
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
				tmd-brif tmd-call tmd-ret (tmd-const 8)))
		(define tmd-trap '(exp (Lsyl (r34_tOkTrap ir_setIsSet) anr)))
		(define (tmd-chain ls)
			(if (mm1-null? ls) tmd-trap (list 'tm_ifD (car ls) (list 'a1d (tmd-chain (cdr ls))))))
		(define tmd-end
			(tmd-leaf '(r34_tOkEnd ir_setIsSet)
				(list (tmd-look 'anll '(La1i fev_bARet) 'tm_sARet 'tm_sS0) (tmd-decl 'anll))))
		# The block of every reachable code is supported
		(theorem F tm_codeOk ((M H D J class) (bound c set))
			#"((((ws_valid M /\ fg_deep M H) /\ r34_imms M) /\ r34_decls D) /\ c ec. fe_sub M) -> bk_at (r34_blocks M) J = ir_block c fe_S0 (fe_tmpl M c) -> bk_blockOk (r34_blocks M) D J"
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
						(tmd-leaf '(r34_tOkInvoke tm_sAEntry)
							(list
								(list 'Lmpd '(La1i fev_bInv) (list 'sylc '(tm_lookP fev_cInvS tm_sS0) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl tmf-g 'anll)))) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl tmf-g 'anll))))))))
						(tmd-leaf '(r34_tOkTrap tm_sAEntry) '())))))
		(define tmf-code
			(list 'Lcom12
				(list '!! 'eex 'c
					(list 'Lcom12
						(list 'exp
							(list 'Lmpd '(mEqTrd (Lsyl ir_eqcom (Lsyl anl (Lsyl anr anl))) (Lsyl anr anr))
								(list 'Lsyl 'tm_codeOk (list 'iand tmf-g '(Lsyl anl anr)))))))))
		# Template acceptance: every block of `r34_blocks M` is supported, for data declaring the 9 frontend tables
		(theorem F pub r34_templateOk ((M H D class) (bound j set))
			#"ws_valid M -> fg_deep M H -> r34_imms M -> r34_decls D -> A. j (word_below (bk_nb (r34_blocks M)) j -> bk_blockOk (r34_blocks M) D j)"
			(with-dummies (aux1 aux2 aux3 aux4)
				(list 'exp
					(list 'exp
						(list 'exp
							(list '!! 'iald 'j
								(list 'exp (list 'Lmpd '(Lmpd anr (sylc r34_atProg (Lsyl anl (Lsyl anl (Lsyl anl anl))) (Lsyl anr (Lsyl anl (Lsyl anl anl))))) (list 'Lcom12 (list '!! 'eex 'y (list 'Lcom12 (list 'exp (list 'Lmpd '(Lsyl (bi1i fev_progAt) (Lsyl anr anr)) (list 'eord (list 'eord (list 'eord (list 'eord tmf-code tmf-entry) (tmf-helper '(r34_tOkZf tm_sAZf) '(La1i fev_bZf) 'tm_sAZf 'tm_sZf)) (tmf-helper '(r34_tOkCp tm_sACp) '(La1i fev_bCp) 'tm_sACp 'tm_sCp)) (tmf-helper '(r34_tOkHRet tm_sARet) '(La1i fev_bCp) 'tm_sACp 'tm_sCp)))))))))))))))
		# The source fragment of `r34_blocks M` is accepted once the data are: P1's list facts, the templates, `fe_validProg`
		(theorem F pub r34_srcOk ((M H D class))
			#"ws_valid M -> fg_deep M H -> r34_imms M -> bk_dataOk (r34_blocks M) D -> r34_decls D -> bk_src (r34_blocks M) D"
			'(exp @ exp @ exp @ exp @ iand
				(sylc r34_list (Lsyl anl (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))) @ iand
				(Lmpd anr
					(Lmpd (Lsyl anr anll)
						(sylc r34_templateOk (Lsyl anl (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))))) @
				iand (iand (sylc (!! r34_distinct aux1 aux2) (Lsyl anl (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))) anlr)
				(mpbird
					(Lsyl fev_validP (sylc r34_prog (Lsyl anl (Lsyl anl anll)) (Lsyl anr (Lsyl anl anll))))
					(La1i fe_validProg))))))
