# Transpiled once from R2.3.2/yair/mem.mm1 at 579be78a9941; this is the source
(define-library (example hello yair mem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello yair ops) F) example/hello/yair/ops:))
	(export F)
	(begin
		(define F (unit "example/hello/yair/mem"))
		(import-unit F example/hello/yair/ops:F)
		(theorem F byteCongQ ((h q q2 b set)) #"q =s q2 -> (yByte h q b <-> yByte h q2 b)"
			'(!! exeqd t @ aneq1d opCongA))
		(theorem F byteCongH ((h h2 q b set)) #"h =s h2 -> (yByte h q b <-> yByte h2 q b)"
			'(!! exeqd t @ aneq2d elemEq2))
		(theorem F byteValueCong ((h q b u set)) #"b =s u -> (yByte h q b <-> yByte h q u)"
			'(!! exeqd t @ aneq1d opCongB))
		(theorem F octetCongQ ((h q q2 b set)) #"q =s q2 -> (yOctet h q b <-> yOctet h q2 b)"
			'(aneqd byteCongQ @ !! aleqd u @ imeq1d byteCongQ))
		(theorem F octetCongH ((h h2 q b set)) #"h =s h2 -> (yOctet h q b <-> yOctet h2 q b)"
			'(aneqd byteCongH @ !! aleqd u @ imeq1d byteCongH))
		(theorem F octetCongB ((h q b b2 set)) #"b =s b2 -> (yOctet h q b <-> yOctet h q b2)"
			'(aneqd byteValueCong @ !! aleqd u @ imeq2d eqeq2))
		(theorem F pub octet_unique ((h q b u set)) #"yOctet h q b -> yOctet h q u -> b =s u"
			(with-dummies (aux1) '(Lcom12 @ syl5 anl @ Lsyl (!! get x @ bi1d @ imeqd byteValueCong eqeq1) anr)))
		(theorem F mappedCongQ ((V class) (h q q2 set)) #"q =s q2 -> (yMapped V h q <-> yMapped V h q2)"
			'(!! exeqd b @ aneq1d octetCongQ))
		(theorem F mappedCongH ((V class) (h h2 q set)) #"h =s h2 -> (yMapped V h q <-> yMapped V h2 q)"
			'(!! exeqd b @ aneq1d octetCongH))
		(theorem F spanCongQ ((V N class) (p n q q2 set))
			#"q =s q2 -> (yInSpan V N p n q <-> yInSpan V N p n q2)"
			'(aneqd wWCong @ !! exeqd d @ aneq1d wSubCong1))
		(theorem F spanCongP ((V N class) (p p2 n q set))
			#"p =s p2 -> (yInSpan V N p n q <-> yInSpan V N p2 n q)"
			'(aneq2d @ !! exeqd d @ aneq1d wSubCong2))
		(theorem F spanCongN ((V N class) (p n n2 q set))
			#"n =s n2 -> (yInSpan V N p n q <-> yInSpan V N p n2 q)"
			'(aneq2d @ !! exeqd d @ aneq2d wLtCong2))
		(theorem F readCong ((V N class) (h h2 p p2 n n2 set))
			#"h =s h2 -> p =s p2 -> n =s n2 -> (yReadable V N h p n <-> yReadable V N h2 p2 n2)"
			'(exp @ exp @ !! aleqd q @ imeqd (bitrd (Lsyl spanCongP anlr) (Lsyl spanCongN anr))
				(Lsyl mappedCongH anll)))
		(theorem F readAt ((V N class) (h p n y set))
			#"yReadable V N h p n -> yInSpan V N p n y -> yMapped V h y"
			'(!! get q @ bi1d @ imeqd spanCongQ mappedCongQ))
		(theorem F codeCong ((Pc D Q class) (a a2 set)) #"a =s a2 -> (yCode Pc D a Q <-> yCode Pc D a2 Q)"
			'(aneqd clCong @ !! aleqd x @ imeq2d @ !! aleqd c @ imeq1d opCongA))
		(theorem F codeAt ((Pc D Q class) (a y d set))
			#"yCode Pc D a Q -> y ec. Q -> zOp a y d -> ySafeAt Pc D d"
			'(syl6 (!! get c @ bi1d @ imeqd opCongP safeAtCong) @ Lsyl
				(!! get x @ bi1d @ imeqd clCong @ !! aleqd c @ imeq1d opCongB) anr))
		(theorem F byteCongB ((h q b b2 set)) #"b =s b2 -> (yByte h q b <-> yByte h q b2)"
			'(!! exeqd t @ aneq1d opCongB))
		(theorem F loadVCongK ((V N W class) (h a k k2 x set))
			#"k =s k2 -> (yLoadV V N W h a k x <-> yLoadV V N W h a k2 x)"
			(with-dummies (aux1 aux2) '(aneq2d @ !! aleqd i @ imeq1d wLtCong2)))))
