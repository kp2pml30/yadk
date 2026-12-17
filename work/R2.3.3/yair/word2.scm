# Transpiled once from R2.3.3/yair/word2.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair word2)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair word) F) R2.3.3/yair/word:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/word2"))
		(import-unit F R2.3.3/yair/word:F)
		# Set-sized universe of encoded address/octet pairs, independent of memories and machine states.
		(def F word_pairBound ((V N class) (d set) (dummy b q t set)) wff
			#"A. q A. b A. t (wW V N q -> wW V c8 b -> zOp q b t -> t es. d)")
		(def F word_pairSet ((V N class) (dummy d set)) wff #"E. d word_pairBound V N d")
		(def F word_byteTyped ((V W class) (dummy b i x set)) wff
			#"A. x A. i A. b (wByte V W x i b -> wW V c8 b)")
		(def F word_byteUnique ((V W class) (dummy b i u x set)) wff
			#"A. x A. i A. b A. u (wByte V W x i b -> wByte V W x i u -> b =s u)")
		(def F word_addZero ((V N class) (dummy a z set)) wff
			#"A. a A. z (wW V N a -> wNum V N cz z -> wAdd V N a z a)")
		(theorem F wAddCong3 ((a i q q2 set) (V N class)) #"q =s q2 -> (wAdd V N a i q <-> wAdd V N a i q2)"
			(with-dummies (aux1) '(!! exeqd s @ aneq1d opCongB)))
		(theorem F wByteCong2 ((V W class) (x i j b set)) #"i =s j -> (wByte V W x i b <-> wByte V W x j b)"
			(with-dummies (aux1) '(!! exeqd s @ aneq1d opCongA)))
		(theorem F wAddCong2 ((V N class) (a i j q set)) #"i =s j -> (wAdd V N a i q <-> wAdd V N a j q)"
			(with-dummies (aux1) '(!! exeqd s @ aneq1d opCongA)))
		(def F word_spanOne ((V N class) (dummy a d k q set)) wff
			#"A. k A. q A. a A. d (wNum V N c1 k -> wSub V N q a d -> wLt V N d k -> q =s a)")))
