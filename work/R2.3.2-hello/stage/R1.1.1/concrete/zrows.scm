# Transpiled once from R2.3.2-hello/stage/R1.1.1/concrete/zrows.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 concrete zrows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 concrete rows) F) R2.3.2-hello/stage/R1.1.1/concrete/rows:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/concrete/zrows"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/concrete/rows:F)
		(def F word_nested ((A B C class) (dummy k t set)) class
			#"word_graph k t (word_tagged c1 A k t \/ word_tagged c8 B k t \/ word_tagged c64 C k t)")
		(theorem F word_nestedAt ((A B C U N class) (u n k t set))
			#"(u = U /\ n = N /\ k = wKey U N) -> (yRun (word_nested A B C) k t <-> word_select U (yRun A n t) (yRun B n t) (yRun C n t))"
			(fresh
				'(bitrd (La1i (!! word_runEval i j @ oreqd (oreqd word_tagCong word_tagCong) word_tagCong)) @
					bitrd (oreqd (oreqd word_tagAt word_tagAt) word_tagAt)
					(word_selectCong anll biidd biidd biidd))))
		(def F word_zPayload ((M N class) (dummy a b set)) class #"word_graph a b (word_zextAt M N a b)")
		(theorem F word_zPayloadAt ((M N class) (a b set))
			#"yRun (word_zPayload M N) a b <-> word_zextAt M N a b"
			(fresh '(!! word_runEval i j @ word_zextAtCong anl anr)))
		(def F word_zRow1 () class
			#"word_row (word_zPayload word_mod1 word_mod1) (word_zPayload word_mod1 word_mod8) (word_zPayload word_mod1 word_mod64)")
		(def F word_zRow8 () class
			#"word_row cz (word_zPayload word_mod8 word_mod8) (word_zPayload word_mod8 word_mod64)")
		(def F word_zRow64 () class #"word_row cz cz (word_zPayload word_mod64 word_mod64)")
		(theorem F word_threeSets
			((bound i j k set) (A B C class) (P wff) (a #"E. i i = A") (b #"E. j j = B") (c #"E. k k = C")
				(h #"(i = A /\ j = B /\ k = C) -> P"))
			#"P"
			'(!! eex i (Lcom12 @ !! eex j @ Lcom12 @ exp @ !! eex k (Lcom12 @ exp h) c) a b))
		(def F word_zRows () class #"word_nested word_zRow1 word_zRow8 word_zRow64")))
