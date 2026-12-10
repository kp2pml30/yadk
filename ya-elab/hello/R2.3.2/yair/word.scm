# Transpiled from R2.3.2/yair/word.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.3.2 yair word)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.3.2 yair bridge) F) R2.3.2/yair/bridge:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/word.mm1"))
		(import-unit F R2.3.2/yair/bridge:F)
		# Word layer interface: words are read through a word structure `V` (any class); widths and literals are
		# von Neumann numerals as classes. Nothing below the laws depends on how `V` encodes a relation
		(def F cz ((dummy x set)) class #"{x | ~ x =s x}")
		(def F cS ((A class) (dummy x set)) class #"{x | x ec. A \/ x = A}")
		(def F c1 () class #"cS cz")
		(def F c2 () class #"cS c1")
		(def F c3 () class #"cS c2")
		(def F c4 () class #"cS c3")
		(def F c5 () class #"cS c4")
		(def F c6 () class #"cS c5")
		(def F c7 () class #"cS c6")
		(def F c8 () class #"(cS (cS (cS (cS (cS (cS (cS (cS cz))))))))")
		(def F c64 () class
			#"(cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS (cS cz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))")
		# Key of a relation of `V`: the class holding the pair of a tag and a width
		(def F wKey ((T N class) (dummy a b z set)) class #"{z | E. a E. b (a = T /\ b = N /\ zOp a b z)}")
		(def F wR ((V K class) (t set) (dummy k p set)) wff #"E. k (k = K /\ E. p (zOp k t p /\ p ec. V))")
		# `x` is a word of width `N`
		(def F wW ((V N class) (x set)) wff #"wR V (wKey cz N) x")
		# `x` is the word of width `N` with value `L`
		(def F wNum ((V N L class) (x set) (dummy l t set)) wff
			#"E. l (l = L /\ E. t (zOp l x t /\ wR V (wKey c1 N) t))")
		(def F wAdd ((V N class) (a b c set) (dummy s t set)) wff
			#"E. s (zOp b c s /\ E. t (zOp a s t /\ wR V (wKey c2 N) t))")
		(def F wSub ((V N class) (a b c set) (dummy s t set)) wff
			#"E. s (zOp b c s /\ E. t (zOp a s t /\ wR V (wKey c3 N) t))")
		# Unsigned order
		(def F wLt ((V N class) (a b set) (dummy t set)) wff #"E. t (zOp a b t /\ wR V (wKey c4 N) t)")
		(def F wZext ((V W N class) (a b set) (dummy t set)) wff
			#"E. t (zOp a b t /\ wR V (wKey c5 (wKey W N)) t)")
		# Octet `i` of the width-`N` word `x` is `b`
		(def F wByte ((V N class) (x i b set) (dummy s t set)) wff
			#"E. s (zOp i b s /\ E. t (zOp x s t /\ wR V (wKey c6 N) t))")
		# Any further binary operation of the int dialect, named by the tag `K`
		(def F wOp ((V N K class) (a b c set) (dummy s t set)) wff
			#"E. s (zOp b c s /\ E. t (zOp a s t /\ wR V (wKey c7 (wKey K N)) t))")
		(def F wWc ((V N class) (dummy x set)) class #"{x | wW V N x}")
		# Laws, each a closed statement about `V`; they hold for arithmetic modulo `2^N` with unsigned order
		(def F wLawAddT ((V N class) (dummy a b c set)) wff
			#"A. a A. b (wW V N a -> wW V N b -> E. c wAdd V N a b c)")
		(def F wLawAddW ((V N class) (dummy a b c set)) wff #"A. a A. b A. c (wAdd V N a b c -> wW V N c)")
		(def F wLawSubT ((V N class) (dummy a b c set)) wff
			#"A. a A. b (wW V N a -> wW V N b -> E. c wSub V N a b c)")
		(def F wLawSubW ((V N class) (dummy a b c set)) wff #"A. a A. b A. c (wSub V N a b c -> wW V N c)")
		(def F wLawNum ((V N L class) (dummy x set)) wff
			#"E. x wNum V N L x /\ A. x (wNum V N L x -> wW V N x)")
		(def F wLawLtW ((V N class) (dummy a b set)) wff #"A. a A. b (wLt V N a b -> wW V N a)")
		# `(q - (p + 1)) + 1 = q - p`
		(def F wLawSucc ((V N class) (dummy d d2 p p2 q u set)) wff
			#"A. u A. p A. p2 A. q A. d A. d2 (wNum V N c1 u -> wAdd V N p u p2 -> wSub V N q p2 d -> wAdd V N d u d2 -> wSub V N q p d2)")
		# `n /= 0 /\ d < n - 1 -> d + 1 < n`
		(def F wLawPred ((V N class) (dummy d d2 n n2 u z set)) wff
			#"A. u A. z A. n A. n2 A. d A. d2 (wNum V N c1 u -> wNum V N cz z -> ~ n =s z -> wSub V N n u n2 -> wLt V N d n2 -> wAdd V N d u d2 -> wLt V N d2 n)")
		# `n /= 0 /\ d < 1 -> d < n`
		(def F wLawLtOne ((V N class) (dummy d n u z set)) wff
			#"A. u A. z A. n A. d (wNum V N c1 u -> wNum V N cz z -> wW V N n -> ~ n =s z -> wLt V N d u -> wLt V N d n)")
		# Width 1: the literals 0 and 1 differ
		(def F wLawBool ((V class) (dummy x set)) wff #"A. x ~ (wNum V c1 c1 x /\ wNum V c1 cz x)")
		# Address `a + i = a` for `i < 1`
		(def F wLawOff0 ((V A class) (dummy a i q u set)) wff
			#"A. u A. i A. a A. q (wNum V A c1 u -> wLt V A i u -> wAdd V A a i q -> q =s a)")
		# An octet is its own octet 0
		(def F wLawByte0 ((V A W class) (dummy b i u set)) wff
			#"A. u A. i A. b (wNum V A c1 u -> wLt V A i u -> wW V W b -> wByte V W b i b)")
		(def F wLawZx ((V W N class) (dummy a b set)) wff
			#"A. a (wW V W a -> E. b wZext V W N a b) /\ A. a A. b (wZext V W N a b -> wW V N b)")
		(def F wLawSelf ((V N class) (dummy p z set)) wff
			#"A. p A. z (wW V N p -> wNum V N cz z -> wSub V N p p z)")
		(def F wLawZeroLtOne ((V N class) (dummy u z set)) wff
			#"A. z A. u (wNum V N cz z -> wNum V N c1 u -> wLt V N z u)")
		(theorem F wRCong ((V K class) (t t2 set)) #"t =s t2 -> (wR V K t <-> wR V K t2)"
			(fresh '(!! exeqd k @ aneq2d @ !! exeqd p @ aneq1d opCongB)))
		(theorem F wWCong ((V N class) (x y set)) #"x =s y -> (wW V N x <-> wW V N y)"
			'wRCong)
		(theorem F wSubCong1 ((V N class) (a a2 b c set)) #"a =s a2 -> (wSub V N a b c <-> wSub V N a2 b c)"
			(fresh '(!! exeqd s @ aneq2d @ !! exeqd t @ aneq1d opCongA)))
		(theorem F wSubCong2 ((V N class) (a b b2 c set)) #"b =s b2 -> (wSub V N a b c <-> wSub V N a b2 c)"
			(fresh '(!! exeqd s @ aneq1d opCongA)))
		(theorem F wLtCong2 ((V N class) (a b b2 set)) #"b =s b2 -> (wLt V N a b <-> wLt V N a b2)"
			(fresh '(!! exeqd t @ aneq1d opCongB)))
		(theorem F wSubCong3 ((V N class) (a b c c2 set)) #"c =s c2 -> (wSub V N a b c <-> wSub V N a b c2)"
			(fresh '(!! exeqd s @ aneq1d opCongB)))
		(theorem F wLtCong1 ((V N class) (a a2 b set)) #"a =s a2 -> (wLt V N a b <-> wLt V N a2 b)"
			(fresh '(!! exeqd t @ aneq1d opCongA)))
		(theorem F wNumCong ((V N L class) (x y set)) #"x =s y -> (wNum V N L x <-> wNum V N L y)"
			(fresh '(!! exeqd l @ aneq2d @ !! exeqd t @ aneq1d opCongB)))
		(theorem F wByteCong3 ((V N class) (x i b b2 set))
			#"b =s b2 -> (wByte V N x i b <-> wByte V N x i b2)"
			(fresh '(!! exeqd s @ aneq1d opCongB)))))
