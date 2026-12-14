# Transpiled once from R3.1.3/stage/R3.1.2/fe/vocab.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fe vocab)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fe xprog) F) R3.1.3/stage/R3.1.2/fe/xprog:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fe/vocab"))
		(import-unit F R3.1.3/stage/R3.1.2/fe/xprog:F)
		# Vocabulary of the block-run lemmas: class-level cells, updates and jumps
		# The blocks of `P` at code `C` are exactly one, of signature `S` and body `B`
		(def F fe_blk ((P C S B class) (dummy b q set)) wff
			#"A. q A. b (ir_block C q b e. P <-> q = S /\ b = B)")
		(def F fe_has ((P C S class) (dummy b set)) wff #"E. b ir_block C S b e. P")
		# Outcome `o` jumps to configuration `C`
		(def F fe_go ((o set) (C class) (dummy c set)) wff #"E. c (c = C /\ yJc o c)")
		# Table `H` of world `w` holds `X` at index `I`; `d` is `w` with that cell set to `X`
		(def F fe_cl ((w set) (H I X class) (dummy h i x set)) wff
			#"E. h E. i E. x (h = H /\ i = I /\ x = X /\ table_cell w h i x)")
		(def F fe_up ((w set) (H I X class) (d set) (dummy h i x set)) wff
			#"E. h E. i E. x (h = H /\ i = I /\ x = X /\ table_update w h i x d)")
		(def F fe_regs ((A B C D class)) wff #"ws_w64 A /\ ws_w64 B /\ ws_w64 C /\ ws_w64 D")
		# Entries of the zero-fill and copy helpers
		(def F fe_cfgZ ((v p n sp fp cp u k w class)) class
			#"ir_pair v (ir_pair p (ir_pair n (ir_pair sp (ir_pair fp (ir_pair cp (ir_pair u (ir_pair k (ir_pair w cz))))))))")
		(def F fe_cfgC ((v s t n sp fp cp u k w class)) class
			#"ir_pair v (ir_pair s (ir_pair t (ir_pair n (ir_pair sp (ir_pair fp (ir_pair cp (ir_pair u (ir_pair k (ir_pair w cz)))))))))")))
