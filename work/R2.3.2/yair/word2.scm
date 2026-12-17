# Transpiled once from R2.3.2/yair/word2.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair word2)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair word) F) R2.3.2/yair/word:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/word2"))
		(import-unit F R2.3.2/yair/word:F)
		# Set-sized universe of encoded address/octet pairs, independent of memories and machine states.
		(def F word_pairBound ((V N class) (d set) (dummy b q t set)) wff
			#"A. q A. b A. t (wW V N q -> wW V c8 b -> zOp q b t -> t es. d)")
		(def F word_pairSet ((V N class) (dummy d set)) wff #"E. d word_pairBound V N d")
		(def F word_byteTyped ((V W class) (dummy b i x set)) wff
			#"A. x A. i A. b (wByte V W x i b -> wW V c8 b)")
		(def F word_addInverse ((V N class) (dummy a i q set)) wff
			#"A. a A. i A. q (wAdd V N a i q -> wSub V N q a i)")
		# Finite little-endian assembly schema: each position supplies a nonempty choice of octets.
		# Required for K octets fitting exactly in W bits and K representable at address width N.
		(def F word_pack ((V N W K class) (bound i b set) (P (wff i b)) (dummy k x set)) wff
			#"A. k (wNum V N K k -> (A. i (wLt V N i k -> E. b (P /\ wW V c8 b))) -> E. x (wW V W x /\ A. i (wLt V N i k -> E. b (P /\ wByte V W x i b))))")
		(def F word_byteUnique ((V W class) (dummy b i u x set)) wff
			#"A. x A. i A. b A. u (wByte V W x i b -> wByte V W x i u -> b =s u)")
		(def F word_addZero ((V N class) (dummy a z set)) wff
			#"A. a A. z (wW V N a -> wNum V N cz z -> wAdd V N a z a)")
		(theorem F wAddCong3 ((a i q q2 set) (V N class)) #"q =s q2 -> (wAdd V N a i q <-> wAdd V N a i q2)"
			(with-dummies (aux1) '(!! exeqd s @ aneq1d opCongB)))
		(def F c16 () class #"cS (cS (cS (cS (cS (cS (cS (cS c8)))))))")
		# A low and high octet assemble to a word, independent of any source of those octets
		(def F word_packPair16 ((V N class) (dummy hi lo u x z set)) wff
			#"A. z A. u A. lo A. hi (wNum V N cz z -> wNum V N c1 u -> wW V c8 lo -> wW V c8 hi -> E. x (wW V c16 x /\ wByte V c16 x z lo /\ wByte V c16 x u hi))")
		(def F word_indices2 ((V N class) (dummy i k u z set)) wff
			#"A. z A. u A. k (wNum V N cz z -> wNum V N c1 u -> wNum V N c2 k -> wLt V N z k /\ wLt V N u k /\ A. i (wLt V N i k -> i =s z \/ i =s u))")
		(theorem F wByteCong2 ((V W class) (x i j b set)) #"i =s j -> (wByte V W x i b <-> wByte V W x j b)"
			(with-dummies (aux1) '(!! exeqd s @ aneq1d opCongA)))
		(theorem F wAddCong2 ((V N class) (a i j q set)) #"i =s j -> (wAdd V N a i q <-> wAdd V N a j q)"
			(with-dummies (aux1) '(!! exeqd s @ aneq1d opCongA)))
		(def F word_spanOne ((V N class) (dummy a d k q set)) wff
			#"A. k A. q A. a A. d (wNum V N c1 k -> wSub V N q a d -> wLt V N d k -> q =s a)")))
