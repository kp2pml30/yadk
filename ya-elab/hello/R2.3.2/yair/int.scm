# Transpiled from R2.3.2/yair/int.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.3.2 yair int)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.3.2 yair slots) F) R2.3.2/yair/slots:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/int.mm1"))
		(import-unit F R2.3.2/yair/slots:F)
		# The int dialect, every op in the declaration form of `yRes`: operand widths are obligations of the raw op
		(def F iAdd ((V N class) (o a b set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V N a /\ wW V N b) x (wAdd V N a b x) K")
		(def F iSub ((V N class) (o a b set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V N a /\ wW V N b) x (wSub V N a b x) K")
		# Comparisons give a `(bv 1)`: the literal 1 or 0
		(def F iEq ((V N class) (o a b set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V N a /\ wW V N b) x (a =s b /\ wNum V c1 c1 x \/ ~ a =s b /\ wNum V c1 cz x) K")
		(def F iLtU ((V N class) (o a b set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V N a /\ wW V N b) x (wLt V N a b /\ wNum V c1 c1 x \/ ~ wLt V N a b /\ wNum V c1 cz x) K")
		(def F iZext ((V W N class) (o a set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V W a) x (wZext V W N a x) K")
		# Other total binary ops, named by a tag of the word layer
		(def F iBin ((V N T class) (o a b set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V N a /\ wW V N b) x (wOp V N T a b x) K")
		(def F iMul ((V N class) (o a b set) (bound x set) (K (wff x))) wff #"iBin V N cz o a b x K")
		(def F iAnd ((V N class) (o a b set) (bound x set) (K (wff x))) wff #"iBin V N c1 o a b x K")
		(def F iOr ((V N class) (o a b set) (bound x set) (K (wff x))) wff #"iBin V N c2 o a b x K")
		(def F iXor ((V N class) (o a b set) (bound x set) (K (wff x))) wff #"iBin V N c3 o a b x K")
		(def F iShl ((V N class) (o a b set) (bound x set) (K (wff x))) wff #"iBin V N c4 o a b x K")
		(def F iLshr ((V N class) (o a b set) (bound x set) (K (wff x))) wff #"iBin V N c5 o a b x K")
		(def F iAshr ((V N class) (o a b set) (bound x set) (K (wff x))) wff #"iBin V N c6 o a b x K")
		# Division and remainder: obligation `b /= 0`
		(def F iDivU ((V N class) (o a b set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V N a /\ wW V N b /\ ~ wNum V N cz b) x (wOp V N c7 a b x) K")
		(def F iRemU ((V N class) (o a b set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V N a /\ wW V N b /\ ~ wNum V N cz b) x (wOp V N c8 a b x) K")
		# Width conversions other than zext, named by a tag
		(def F iConv ((V W N T class) (o a set) (bound x set) (K (wff x))) wff
			#"yRes o (wW V W a) x (wOp V N (wKey T W) a a x) K")
		(theorem F eqRelEx
			((bound x set) (V class) (a b set) (h1 #"E. x wNum V c1 c1 x") (h0 #"E. x wNum V c1 cz x"))
			#"E. x (a =s b /\ wNum V c1 c1 x \/ ~ a =s b /\ wNum V c1 cz x)"
			'(cases (mpi h1 @ eximd @ exp @ orld Lid) (mpi h0 @ eximd @ exp @ orrd Lid)))
		(theorem F eqRelBool ((bound x set) (V class) (a b set))
			#"a =s b /\ wNum V c1 c1 x \/ ~ a =s b /\ wNum V c1 cz x -> wNum V c1 c1 x \/ wNum V c1 cz x"
			'(eori (Lsyl orl anr) (Lsyl orr anr)))
		(theorem F eqRelNe ((bound x set) (V class) (a b set) (hb #"wLawBool V"))
			#"wNum V c1 cz x -> a =s b /\ wNum V c1 c1 x \/ ~ a =s b /\ wNum V c1 cz x -> ~ a =s b"
			'(eord (exp @ sylc absurd (La1i @ eal hb) (iand anrr anl)) (La1i anl)))
		# Surface operation names (ADR10)
		(def F int_add ((V W class) (o a b set) (bound x set) (K (wff x))) wff #"iAdd V W o a b x K")
		(def F int_sub ((V W class) (o a b set) (bound x set) (K (wff x))) wff #"iSub V W o a b x K")
		(def F int_eq ((V W class) (o a b set) (bound x set) (K (wff x))) wff #"iEq V W o a b x K")
		(def F int_zext ((V W N class) (o a set) (bound x set) (K (wff x))) wff #"iZext V W N o a x K")))
