# Transpiled once from R2.3.2/yair/typing.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair typing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair word) F) R2.3.2/yair/word:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/typing"))
		(import-unit F R2.3.2/yair/word:F)
		# Nonempty binary node: the two children occupy disjoint tagged paths, even for proper classes
		(def F tyNode ((A B class) (dummy p t x set)) class
			#"{p | zEmpty p \/ E. t E. x (zOp t x p /\ (zEmpty t /\ x ec. A \/ yT1 t /\ x ec. B))}")
		(def F tyNil () class #"cz")
		(def F tyCons ((A B class)) class #"tyNode A B")
		(def F tyWord ((W class)) class #"tyNode cz W")
		(def F tyOpaque ((E class)) class #"tyNode c1 E")
		(def F tyMemTag ((W class)) class #"tyNode c1 W")
		(def F tyMem ((W class)) class #"tyOpaque (tyMemTag W)")
		(def F tyCodeTag ((S class)) class #"tyNode c2 S")
		(def F tyCode ((S class)) class #"tyOpaque (tyCodeTag S)")
		(def F tyTable ((W E class)) class #"tyOpaque (tyNode c3 (tyNode W E))")
		# A failed producer has no possible type; all legal value types have a root marker
		(def F tyGate ((G wff) (T class) (dummy x set)) class #"{x | G /\ x ec. T}")
		(def F tyConst ((W class)) class #"tyWord W")
		(def F tyAddr ((S class)) class #"tyCode S")
		(def F tyAdd ((W A B class)) class #"tyGate (A = tyWord W /\ B = tyWord W) (tyWord W)")
		(def F tySub ((W A B class)) class #"tyGate (A = tyWord W /\ B = tyWord W) (tyWord W)")
		(def F tyEq ((W A B class)) class #"tyGate (A = tyWord W /\ B = tyWord W) (tyWord c1)")
		(def F tyZext ((W N A class)) class #"tyGate (A = tyWord W) (tyWord N)")
		(def F tyLoad ((W N M I class)) class #"tyGate (M = tyMem W /\ I = tyWord W) (tyWord N)")
		(def F tyGet ((W E T I class)) class #"tyGate (T = tyTable W E /\ I = tyWord W) (tyOpaque E)")
		# A program term contains the empty marker exactly when its block tree passes validation
		(def F tyStmt ((G wff) (dummy x set)) class #"{x | zEmpty x /\ G}")
		(def F tyValidated ((P class) (dummy x set)) wff #"A. x (zEmpty x -> x ec. P)")
		(def F tyDirect ((Target Args class)) class #"tyStmt (Target = tyCode Args)")
		(def F tyIndirect ((Target Args class)) class #"tyStmt (Target = tyCode Args)")
		(def F tyExit ((A class)) class #"tyStmt (A = tyWord c1)")
		(def F tyBranch ((A P Q class)) class #"tyStmt (A = tyWord c1 /\ tyValidated P /\ tyValidated Q)")
		(def F tyBoth ((P Q class)) class #"tyStmt (tyValidated P /\ tyValidated Q)")
		(def F tyBind ((R P class)) class #"tyStmt (tyValidated R /\ tyValidated P)")
		(def F tyStore ((W N M I A P class)) class
			#"tyStmt (M = tyMem W /\ I = tyWord W /\ A = tyWord N /\ tyValidated P)")
		(def F tySet ((W E T I A P class)) class
			#"tyStmt (T = tyTable W E /\ I = tyWord W /\ A = tyOpaque E /\ tyValidated P)")
		(theorem F tyGateMem ((G wff) (T class) (x set)) #"x ec. tyGate G T <-> G /\ x ec. T"
			'(!! clabE aux1 @ aneq2d clCong))
		(theorem F tyGateI ((G wff) (T class) (h #"G")) #"tyGate G T = T"
			'(!! ax_gen aux1 @ bitr tyGateMem @ ibii anr (iand (La1i h) Lid)))
		(theorem F tyGetI ((W E T I class) (h #"T = tyTable W E") (i #"I = tyWord W"))
			#"tyGet W E T I = tyOpaque E"
			'(tyGateI (iani h i)))
		(theorem F tyStmtMem ((G wff) (x set)) #"x ec. tyStmt G <-> zEmpty x /\ G"
			'(!! clabE aux1 @ aneq1d emptyCong))
		(theorem F tyValidI ((G wff) (h #"G")) #"tyValidated (tyStmt G)"
			'(!! ax_gen aux1 @ sylibr tyStmtMem @ iand Lid (La1i h)))
		(theorem F tyValidE ((G wff)) #"tyValidated (tyStmt G) -> G"
			'(!! eex x
				(Lcom12 @ syl6 (Lsyl anr (bi1i tyStmtMem)) (!! get y @ bi1d @ imeqd emptyCong clCong))
				(!! emptySet x)))
		(theorem F tyNodeMem ((bound t x set) (A B class) (p set))
			#"p ec. tyNode A B <-> zEmpty p \/ E. t E. x (zOp t x p /\ (zEmpty t /\ x ec. A \/ yT1 t /\ x ec. B))"
			'(!! clabE aux1 @ bitrd (oreq1d emptyCong) (oreq2d @ !! exeqd t @ !! exeqd x @ aneq1d opCongP)))
		(theorem F tyAt ((A B class) (x set) (h #"A = B")) #"x ec. A <-> x ec. B"
			'(!! get y (bi1d @ bieqd clCong clCong) h))
		(theorem F tyProduced ((T A B class) (h #"T = tyNode A B")) #"tyValidated T"
			'(!! ax_gen aux3 @ sylibr (tyAt h) @ sylibr (!! tyNodeMem aux1 aux2) orl))
		(theorem F tyNodes ((A B C D class) (ha #"A = C") (hb #"B = D")) #"tyNode A B = tyNode C D"
			'(!! ax_gen aux1 @ bitr tyNodeMem @ bitr4
				(oreq2i @ !! exeqi t @ !! exeqi x @ aneq2i @ bitr (oreq1i @ aneq2i (tyAt ha))
					(oreq2i @ aneq2i (tyAt hb))) tyNodeMem))
		(theorem F tySym ((A B class) (h #"A = B")) #"B = A"
			'(!! ax_gen aux1 @ bicom (tyAt h)))
		(theorem F tyTrans ((A B C class) (h #"A = B") (k #"B = C")) #"A = C"
			'(!! ax_gen aux1 @ bitr (tyAt h) (tyAt k)))
		(theorem F tyJumpI ((Target Args S class) (h #"Target = tyCode S") (k #"Args = S"))
			#"tyValidated (tyIndirect Target Args)"
			'(tyValidI @ tyTrans h (tyNodes eqcid (tyNodes eqcid (tySym k)))))))
