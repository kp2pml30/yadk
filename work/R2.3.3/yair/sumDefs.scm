# Transpiled once from R2.3.3/yair/sumDefs.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair sumDefs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair int) F) R2.3.3/yair/int:)
		(prefix (only (R2.3.3 yair sumLaws) F) R2.3.3/yair/sumLaws:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/sumDefs"))
		(import-unit F R2.3.3/yair/int:F)
		(import-unit F R2.3.3/yair/sumLaws:F)
		# The `sum` example of YAIR.md with its `exit 0` continuation
		(def F sW ((V class)) class #"wWc V c64")
		# Entries of the continuation: one `(bv 64)` argument followed by the implicit world-state trailer
		(def F qRet ((V class) (dummy b1 b2 e r st set)) class
			#"{e | yDecA e (sW V) r b1 (yDecA b1 yAnyT st b2 (yNilA b2 T.))}")
		# `pre` of `sum`: parameters `p n acc ret`, module handle `heap`, and implicit state `st`
		(def F sumPre ((V Pc D R class) (heap e set) (dummy a1 a2 a3 a4 a5 acc n p ret st set)) wff
			#"yDecA e (sW V) p a1 (yDecA a1 (sW V) n a2 (yDecA a2 (sW V) acc a3 (yDecA a3 R ret a4 (yDecA a4 yAnyT st a5 (yNilA a5 (state_readable V c64 st heap p n /\ yCode Pc D ret (qRet V)))))))")
		(def F sumArm1 ((o ret acc st set) (dummy b0 b1 e3 set)) wff
			#"yMk0 b0 (yMk st b0 b1 (yMk acc b1 e3 (yJmp o ret e3)))")
		(def F sumArm2 ((V class) (heap asum o p n acc ret st set) (dummy acc2 e2 m1 m2 m3 m4 n2 one p2 wide x z0 set)) wff
			#"state_load V c64 c8 c1 o st heap p x (int_zext V c8 c64 o x wide (int_add V c64 o acc wide acc2 (yConst V c64 c1 o one (int_add V c64 o p one p2 (int_sub V c64 o n one n2 (yMk0 z0 (yMk st z0 m1 (yMk ret m1 m2 (yMk acc2 m2 m3 (yMk n2 m3 m4 (yMk p2 m4 e2 (yJmp o asum e2))))))))))))")
		(def F sumCore ((V class) (heap asum o p n acc ret st set) (dummy done zero set)) wff
			#"yConst V c64 cz o zero (int_eq V c64 o n zero done (yBr V o done (sumArm1 o ret acc st) (sumArm2 V heap asum o p n acc ret st)))")
		(def F sumBody ((V R class) (heap asum e o set) (dummy a1 a2 a3 a4 a5 acc n p ret st set)) wff
			#"yDec e (sW V) p a1 (yDec a1 (sW V) n a2 (yDec a2 (sW V) acc a3 (yDec a3 R ret a4 (yDec a4 yAnyT st a5 (yNil a5 (sumCore V heap asum o p n acc ret st))))))")
		(def F retBody ((V class) (e o set) (dummy b1 b2 r st z set)) wff
			#"yDec e (sW V) r b1 (yDec b1 yAnyT st b2 (yNil b2 (yConst V c1 cz o z (yExit V o z))))")
		(def F yAt1 ((a set) (dummy z set)) class #"{z | z =s a}")
		(def F sumPc ((V class) (heap asum aret set) (dummy e o v set)) class
			#"yProg v e o (v =s asum /\ sumBody V (yAt1 aret) heap asum e o \/ v =s aret /\ retBody V e o)")
		(def F sumD ((asum aret set) (dummy z set)) class #"{z | z =s asum \/ z =s aret}")
		(def F sumPA ((V R class) (heap asum set) (dummy e o v set)) class
			#"yProg v e o (v =s asum /\ sumBody V R heap asum e o)")
		(def F sumPB ((V class) (aret set) (dummy e o v set)) class
			#"yProg v e o (v =s aret /\ retBody V e o)")
		(def F sumCA ((V Pc D R class) (heap asum set) (dummy e v set)) class
			#"yCtr v e (v =s asum /\ sumPre V Pc D R heap e)")
		(def F sumCB ((V class) (aret set) (dummy e v set)) class #"yCtr v e (v =s aret /\ e ec. qRet V)")
		(def F sumC ((V class) (heap asum aret set) (dummy z set)) class
			#"{z | z ec. sumCA V (sumPc V heap asum aret) (sumD asum aret) (yAt1 aret) heap asum \/ z ec. sumCB V aret}")
		# Static entry layout alone: the last cell is the state, not a YAIR argument
		(def F sumArgs ((V R class) (e set) (dummy a1 a2 a3 a4 a5 acc n p ret st set)) wff
			#"yDecA e (sW V) p a1 (yDecA a1 (sW V) n a2 (yDecA a2 (sW V) acc a3 (yDecA a3 R ret a4 (yDecA a4 yAnyT st a5 (yNilA a5 T.)))))")
		(def F sumTA ((V R class) (asum set) (dummy e v set)) class #"yCtr v e (v =s asum /\ sumArgs V R e)")
		(def F sumTyped ((V class) (asum aret set) (dummy c set)) class
			#"{c | c ec. sumTA V (yAt1 aret) asum \/ c ec. sumCB V aret}")))
