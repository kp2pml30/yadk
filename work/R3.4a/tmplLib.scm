# Transpiled once from R3.4a/tmplLib.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a tmplLib)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 x xsLib) F) R3.2.3/x/xsLib:)
		(prefix (only (R3.1.2 fe valid) F) R3.1.2/fe/valid:)
		(prefix (only (R3.2.3 x xsLib) xic-tab) xsLib:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 x xiLib) xic-c xic-cong xic-lemma xic-w)
		(only (R3.2.3 x xsLib) xs-cnat xs-ex xs-isNum xs-mem xs-opOk xs-pf xs-wb))
	(export F xic-tab tm-proj tm-par tm-is)
	(begin
		(define F (unit "R3.4a/tmplLib"))
		# xsLib's table
		(define xic-tab xsLib:xic-tab)
		(import-unit F R3.2.3/x/xsLib:F)
		(import-unit F R3.1.2/fe/valid:F)
		# `X` is a word literal: a natural below `2^64`
		(def F tm_lit ((X class)) wff #"pNat X /\ paLT X word_mod64")
		# Some block of the list `L` has code value `R` and signature `S`: the `ir_fAddr` clause of `bk_opOk`
		(def F tm_look ((L R S class) (dummy b j set)) wff
			#"E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block R S b)")
		# The data `D` declare handle `H` with element type `E`: the `ir_fTable` clause of `bk_opOk`
		(def F tm_decl ((D H E class) (dummy r set)) wff
			#"E. r (word_below (bk_nt D) r /\ (bk_th D r = H /\ bk_te D r = E))")
		# The data `D` declare the 9 tables of the frontend instance with their element types
		(def F r34_decls ((D class)) wff
			#"((((((((tm_decl D fe_hOS (ir_tWord ir_w64) /\ tm_decl D fe_hK (ir_tWord ir_w64)) /\ tm_decl D fe_hN (ir_tWord ir_w64)) /\ tm_decl D fe_hB (ir_tWord ir_w64)) /\ tm_decl D fe_hF (ir_tWord ir_w64)) /\ tm_decl D fe_hU (ir_tWord ir_w64)) /\ tm_decl D fe_hC1 (ir_tCode fe_S0)) /\ tm_decl D fe_hC2 (ir_tCode fe_S0)) /\ tm_decl D fe_hBT (ir_tWord ir_w64))")
		(define (tm-proj n i) (if (= n 1) 'Lid (if (= i n) 'anr (list 'Lsyl (tm-proj (- n 1) i) 'anl))))
		(theorem F tm_litN ((X class)) #"tm_lit X -> pNat X"
			'anl)
		(theorem F tm_litL ((X class)) #"tm_lit X -> paLT X word_mod64"
			'anr)
		(theorem F tm_dOS ((D class)) #"r34_decls D -> tm_decl D fe_hOS (ir_tWord ir_w64)"
			(tm-proj 9 1))
		(theorem F tm_dK ((D class)) #"r34_decls D -> tm_decl D fe_hK (ir_tWord ir_w64)"
			(tm-proj 9 2))
		(theorem F tm_dN ((D class)) #"r34_decls D -> tm_decl D fe_hN (ir_tWord ir_w64)"
			(tm-proj 9 3))
		(theorem F tm_dB ((D class)) #"r34_decls D -> tm_decl D fe_hB (ir_tWord ir_w64)"
			(tm-proj 9 4))
		(theorem F tm_dF ((D class)) #"r34_decls D -> tm_decl D fe_hF (ir_tWord ir_w64)"
			(tm-proj 9 5))
		(theorem F tm_dU ((D class)) #"r34_decls D -> tm_decl D fe_hU (ir_tWord ir_w64)"
			(tm-proj 9 6))
		(theorem F tm_dC1 ((D class)) #"r34_decls D -> tm_decl D fe_hC1 (ir_tCode fe_S0)"
			(tm-proj 9 7))
		(theorem F tm_dC2 ((D class)) #"r34_decls D -> tm_decl D fe_hC2 (ir_tCode fe_S0)"
			(tm-proj 9 8))
		(theorem F tm_dBT ((D class)) #"r34_decls D -> tm_decl D fe_hBT (ir_tWord ir_w64)"
			(tm-proj 9 9))
		# Supported `addr` and `table` operations from a lookup and a declaration
		(theorem F tm_opAddr
			((L D J M T V S K class) (sV #"ir_isSet V") (sS #"ir_isSet S") (sK #"ir_isSet K")
				(hk #"tm_look L V S") (hn #"bk_node L J M T = ir_op (ir_fAddr V S) cz K")
				(hl #"paLT (bk_en L J M T) bk_fs"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-opOk xic-tab '(ir_fAddr V S) '(cz) '(ir_pairIsSet ir_n8IsSet (ir_pairIsSet sV sS)) 'ir_czIsSet 4
						(mm1-efn (lambda (d) (mm1-lazy (xs-ex xic-tab d '(V S) '(sV sS) '(iani (iani mEqId mEqId) hk)))))))))
		(theorem F tm_opTab
			((L D J M T H E K class) (sH #"ir_isSet H") (sE #"ir_isSet E") (sK #"ir_isSet K")
				(hd #"tm_decl D H E") (hn #"bk_node L J M T = ir_op (ir_fTable H E) cz K")
				(hl #"paLT (bk_en L J M T) bk_fs"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-opOk xic-tab '(ir_fTable H E) '(cz) '(ir_pairIsSet ir_n10IsSet (ir_pairIsSet sH sE)) 'ir_czIsSet 5
						(mm1-efn (lambda (d) (mm1-lazy (xs-ex xic-tab d '(H E) '(sH sE) '(iani (iani mEqId mEqId) hd)))))))))
		# A lookup from a listed block
		(theorem F tm_lookI
			((L J V S B class) (nJ #"pNat J") (lJ #"paLT J (bk_nb L)") (sB #"ir_isSet B")
				(h #"bk_at L J = ir_block V S B"))
			#"tm_look L V S"
			(mm1-proof
				(tac-bind
					(tac-bind (xic-w xic-tab '(wceq (bk_at L J) (ir_block V S (cv b))) '((b Lid)))
						(lambda (%v1) (tac-return (list 'xs_ex1 'sB %v1 'h))))
					(lambda (eb)
						(mm1-with-dummies (aux1 aux2)
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xic-c xic-tab '(bk_at L (cv j)) '((j anr))) (lambda (%v2) (tac-return (list 'Lsyl %v2 'anl)))) (lambda (%v3) (tac-return (list 'mEqTrd %v3 'anr)))) (lambda (%v4) (tac-return (list 'iand (list 'Lsyl (xs-wb 'lJ) 'anl) %v4)))) (lambda (%v5) (tac-return (list 'exp %v5)))) (lambda (%v6) (tac-return (list 'eximd %v6)))) (lambda (%v7) (tac-return (list 'Lmpd (list 'La1i eb) %v7))))
								(lambda (%v8) (tac-return (list 'xs_exN 'nJ %v8)))))))))
		(theorem F tm_lit0 () #"tm_lit mz"
			(mm1-proof (xs-pf '(iani (NAT 0) (LT 0 18446744073709551616)))))
		# Congruences used to move the template theorems between the actual and the default instance
		(theorem F tm_litC ((Xc Yc class)) #"Xc = Yc -> (tm_lit Xc <-> tm_lit Yc)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'tm_lit 0))))
		(theorem F tm_lookC ((R S Xc Yc class)) #"Xc = Yc -> (tm_look Xc R S <-> tm_look Yc R S)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'tm_look 0))))
		(theorem F tm_declsC ((Xc Yc class)) #"Xc = Yc -> (r34_decls Xc <-> r34_decls Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (xic-cong xic-tab 'r34_decls 0))))
		(define xic-tab (xic-lemma xic-tab 'tm_lit 'tm_litC))
		(define xic-tab (xic-lemma xic-tab 'tm_look 'tm_lookC mm1-undef mm1-undef))
		(define xic-tab (xic-lemma xic-tab 'r34_decls 'tm_declsC))
		# Congruence of `bk_blockOk` in the list and the data, inner definitions first (`bk_blockOk` whole exceeds 55 binders)
		(theorem F tm_kBody0 ((J Xc Yc class)) #"Xc = Yc -> bk_body Xc J = bk_body Yc J"
			(mm1-proof (xic-cong xic-tab 'bk_body 0)))
		(theorem F tm_kSig0 ((J Xc Yc class)) #"Xc = Yc -> bk_sig Xc J = bk_sig Yc J"
			(mm1-proof (xic-cong xic-tab 'bk_sig 0)))
		(define xic-tab (xic-lemma xic-tab 'bk_body 'tm_kBody0 'xi_k_bk_body_1))
		(define xic-tab (xic-lemma xic-tab 'bk_sig 'tm_kSig0 'xi_k_bk_sig_1))
		(theorem F tm_kK0 ((J Xc Yc class)) #"Xc = Yc -> bk_k Xc J = bk_k Yc J"
			(mm1-proof (xic-cong xic-tab 'bk_k 0)))
		(theorem F tm_kNode0 ((J M T Xc Yc class)) #"Xc = Yc -> bk_node Xc J M T = bk_node Yc J M T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (xic-cong xic-tab 'bk_node 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_k 'tm_kK0 'xi_k_bk_k_1))
		(define xic-tab (xic-lemma xic-tab 'bk_node 'tm_kNode0 'xi_k_bk_node_1 'xi_k_bk_node_2 'xi_k_bk_node_3))
		(theorem F tm_kSop0 ((J Xc Yc class)) #"Xc = Yc -> bk_sopG Xc J = bk_sopG Yc J"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_sopG 0))))
		(theorem F tm_kTop0 ((J M Xc Yc class)) #"Xc = Yc -> bk_topG Xc J M = bk_topG Yc J M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'bk_topG 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_sopG 'tm_kSop0 'xi_k_bk_sopG_1))
		(define xic-tab (xic-lemma xic-tab 'bk_topG 'tm_kTop0 'xi_k_bk_topG_1 'xi_k_bk_topG_2))
		(theorem F tm_kEn0 ((J M T Xc Yc class)) #"Xc = Yc -> bk_en Xc J M T = bk_en Yc J M T"
			(mm1-proof (xic-cong xic-tab 'bk_en 0)))
		(define xic-tab (xic-lemma xic-tab 'bk_en 'tm_kEn0 'xi_k_bk_en_1 'xi_k_bk_en_2 'xi_k_bk_en_3))
		(theorem F tm_kTy0 ((J M T N Y Xc Yc class)) #"Xc = Yc -> (bk_ty Xc J M T N Y <-> bk_ty Yc J M T N Y)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(xic-cong xic-tab 'bk_ty 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_ty 'tm_kTy0 mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef))
		(theorem F tm_kArg0 ((J M T X Y Xc Yc class))
			#"Xc = Yc -> (bk_arg Xc J M T X Y <-> bk_arg Yc J M T X Y)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_arg 0))))
		(define xic-tab (xic-lemma xic-tab 'bk_arg 'tm_kArg0 mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef))
		(theorem F tm_kTh0 ((R Xc Yc class)) #"Xc = Yc -> bk_th Xc R = bk_th Yc R"
			(mm1-proof (xic-cong xic-tab 'bk_th 0)))
		(theorem F tm_kTe0 ((R Xc Yc class)) #"Xc = Yc -> bk_te Xc R = bk_te Yc R"
			(mm1-proof (xic-cong xic-tab 'bk_te 0)))
		(define xic-tab (xic-lemma xic-tab 'bk_th 'tm_kTh0 'xs_thC))
		(define xic-tab (xic-lemma xic-tab 'bk_te 'tm_kTe0 'xs_teC))
		(theorem F tm_kOp0 ((D J M T Xc Yc class)) #"Xc = Yc -> (bk_opOk Xc D J M T <-> bk_opOk Yc D J M T)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xic-cong xic-tab 'bk_opOk 0))))
		(theorem F tm_kOp1 ((L J M T Xc Yc class)) #"Xc = Yc -> (bk_opOk L Xc J M T <-> bk_opOk L Yc J M T)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xic-cong xic-tab 'bk_opOk 1))))
		(theorem F tm_kEff0 ((J M T Xc Yc class)) #"Xc = Yc -> (bk_effOk Xc J M T <-> bk_effOk Yc J M T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xic-cong xic-tab 'bk_effOk 0))))
		(theorem F tm_kEnd0 ((J M T Xc Yc class)) #"Xc = Yc -> (bk_endOk Xc J M T <-> bk_endOk Yc J M T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xic-cong xic-tab 'bk_endOk 0))))
		(define xic-tab
			(xic-lemma xic-tab 'bk_opOk 'tm_kOp0 'tm_kOp1 'bkLc_k_bk_opOk_2 'bkLc_k_bk_opOk_3 'bkLc_k_bk_opOk_4))
		(define xic-tab (xic-lemma xic-tab 'bk_effOk 'tm_kEff0 'bkLc_k_bk_effOk_1 'bkLc_k_bk_effOk_2 'bkLc_k_bk_effOk_3))
		(define xic-tab (xic-lemma xic-tab 'bk_endOk 'tm_kEnd0 'bkLc_k_bk_endOk_1 'bkLc_k_bk_endOk_2 'bkLc_k_bk_endOk_3))
		(theorem F tm_kMid0 ((D J M T Xc Yc class))
			#"Xc = Yc -> (bk_midOk Xc D J M T <-> bk_midOk Yc D J M T)"
			(mm1-proof (xic-cong xic-tab 'bk_midOk 0)))
		(theorem F tm_kMid1 ((L J M T Xc Yc class))
			#"Xc = Yc -> (bk_midOk L Xc J M T <-> bk_midOk L Yc J M T)"
			(mm1-proof (xic-cong xic-tab 'bk_midOk 1)))
		(theorem F tm_kGlen0 ((J M G Xc Yc class)) #"Xc = Yc -> (bk_glen Xc J M G <-> bk_glen Yc J M G)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_glen 0))))
		(theorem F tm_kChain0 ((J N Xc Yc class)) #"Xc = Yc -> (bk_chain Xc J N <-> bk_chain Yc J N)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_chain 0))))
		(define xic-tab
			(xic-lemma xic-tab 'bk_midOk 'tm_kMid0 'tm_kMid1 'bkLc_k_bk_midOk_2 'bkLc_k_bk_midOk_3 'bkLc_k_bk_midOk_4))
		(define xic-tab (xic-lemma xic-tab 'bk_glen 'tm_kGlen0 'xi_k_bk_glen_1 'xi_k_bk_glen_2 'xi_k_bk_glen_3))
		(define xic-tab (xic-lemma xic-tab 'bk_chain 'tm_kChain0 'xi_k_bk_chain_1 'xi_k_bk_chain_2))
		(theorem F tm_kN0 ((J Xc Yc class)) #"Xc = Yc -> bk_n Xc J = bk_n Yc J"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_n 0))))
		(theorem F tm_kGrp0 ((D J M Xc Yc class)) #"Xc = Yc -> (bk_grpOk Xc D J M <-> bk_grpOk Yc D J M)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xic-cong xic-tab 'bk_grpOk 0))))
		(theorem F tm_kGrp1 ((L J M Xc Yc class)) #"Xc = Yc -> (bk_grpOk L Xc J M <-> bk_grpOk L Yc J M)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (xic-cong xic-tab 'bk_grpOk 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_n 'tm_kN0 'xi_k_bk_n_1))
		(define xic-tab (xic-lemma xic-tab 'bk_grpOk 'tm_kGrp0 'tm_kGrp1 'bkLc_k_bk_grpOk_2 'bkLc_k_bk_grpOk_3))
		(theorem F tm_blockOkC0 ((D J Xc Yc class)) #"Xc = Yc -> (bk_blockOk Xc D J <-> bk_blockOk Yc D J)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xic-cong xic-tab 'bk_blockOk 0))))
		(theorem F tm_blockOkC1 ((L J Xc Yc class)) #"Xc = Yc -> (bk_blockOk L Xc J <-> bk_blockOk L Yc J)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (xic-cong xic-tab 'bk_blockOk 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_blockOk 'tm_blockOkC0 'tm_blockOkC1 'bkLc_k_bk_blockOk_2))
		# Setness proofs of the parameters, extended by tmplGen: `(tm-is par e)` proves `ir_isSet e` on table `par`
		(define tm-par (put (put empty 'fe_cRet 'fev_cRetS) 'fe_cInvoke 'fev_cInvS))
		(define (tm-is par e)
			(mm1-lazy
				(let* ((e (if (mm1-atom? e) (list e) e)))
					(let* ((f (car e)) (p (get par f mm1-undef)))
						(if (mm1-def? p) (tac-return p) (if (mm1-equal? f 'ir_pair) (tac-bind (tm-is par (nth 1 e)) (lambda (%v14) (tac-bind (tm-is par (nth 2 e)) (lambda (%v15) (tac-return (list 'ir_pairIsSet %v14 %v15)))))) (if (mm1-truthy (xs-mem f xs-isNum)) (tac-bind (xs-cnat e) (lambda (%v16) (tac-return (list 'xi_natSet %v16)))) (tac-bind (sem-unfold f (cdr e)) (lambda (%v17) (tm-is par %v17))))))))))))
