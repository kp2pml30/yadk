(define-library (R3.1.3 top tmplLib)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top block) F) R3.1.3/top/block:))
	(export F tm-proj)
	(begin
		(define F (unit "R3.1.3/top/tmplLib"))
		(import-unit F R3.1.3/top/block:F)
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
			(tm-proj 9 9))))
