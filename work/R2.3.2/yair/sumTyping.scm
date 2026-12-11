# Transpiled once from R2.3.2/yair/sumTyping.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair sumTyping)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair sumJumps) F) R2.3.2/yair/sumJumps:)
		(prefix (only (R2.3.2 yair typing) F) R2.3.2/yair/typing:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/sumTyping"))
		(import-unit F R2.3.2/yair/sumJumps:F)
		(import-unit F R2.3.2/yair/typing:F)
		(def F asum_zero () class #"(tyConst c64)")
		(theorem F asum_zeroType () #"asum_zero = (tyWord c64)"
			'eqcid)
		(def F asum_done () class #"(tyEq c64 (tyWord c64) asum_zero)")
		(theorem F asum_doneType () #"asum_done = (tyWord c1)"
			'(tyGateI (iani eqcid asum_zeroType)))
		(def F asum_x () class #"(tyLoad c64 c8 (tyMem c64) (tyWord c64))")
		(theorem F asum_xType () #"asum_x = (tyWord c8)"
			'(tyGateI (iani eqcid eqcid)))
		(def F asum_wide () class #"(tyZext c8 c64 asum_x)")
		(theorem F asum_wideType () #"asum_wide = (tyWord c64)"
			'(tyGateI asum_xType))
		(def F asum_acc2 () class #"(tyAdd c64 (tyWord c64) asum_wide)")
		(theorem F asum_acc2Type () #"asum_acc2 = (tyWord c64)"
			'(tyGateI (iani eqcid asum_wideType)))
		(def F asum_one () class #"(tyConst c64)")
		(theorem F asum_oneType () #"asum_one = (tyWord c64)"
			'eqcid)
		(def F asum_p2 () class #"(tyAdd c64 (tyWord c64) asum_one)")
		(theorem F asum_p2Type () #"asum_p2 = (tyWord c64)"
			'(tyGateI (iani eqcid asum_oneType)))
		(def F asum_n2 () class #"(tySub c64 (tyWord c64) asum_one)")
		(theorem F asum_n2Type () #"asum_n2 = (tyWord c64)"
			'(tyGateI (iani eqcid asum_oneType)))
		(def F asum_syntax () class
			#"(tyBind asum_zero (tyBind asum_done (tyBranch asum_done (tyIndirect (tyCode (tyCons (tyWord c64) tyNil)) (tyCons (tyWord c64) tyNil)) (tyBind asum_x (tyBind asum_wide (tyBind asum_acc2 (tyBind asum_one (tyBind asum_p2 (tyBind asum_n2 (tyDirect (tyAddr (tyCons (tyWord c64) (tyCons (tyWord c64) (tyCons (tyWord c64) (tyCons (tyCode (tyCons (tyWord c64) tyNil)) tyNil))))) (tyCons asum_p2 (tyCons asum_n2 (tyCons asum_acc2 (tyCons (tyCode (tyCons (tyWord c64) tyNil)) tyNil))))))))))))))")
		(theorem F asum_checks () #"tyValidated asum_syntax"
			'(tyValidI
				(iani (tyProduced asum_zeroType)
					(tyValidI
						(iani (tyProduced asum_doneType)
							(tyValidI
								(iani (iani asum_doneType (tyJumpI eqcid (tyNodes eqcid eqcid))) (tyValidI (iani (tyProduced asum_xType) (tyValidI (iani (tyProduced asum_wideType) (tyValidI (iani (tyProduced asum_acc2Type) (tyValidI (iani (tyProduced asum_oneType) (tyValidI (iani (tyProduced asum_p2Type) (tyValidI (iani (tyProduced asum_n2Type) (tyJumpI eqcid (tyNodes asum_p2Type (tyNodes asum_n2Type (tyNodes asum_acc2Type (tyNodes eqcid eqcid))))))))))))))))))))))))
		(def F asum_run ((V R class) (heap asum e o set) (dummy acc acc2 done n n2 one p p2 ret st tmp16 tmp17 tmp18 tmp19 tmp20 tmp21 tmp22 tmp23 tmp24 tmp25 tmp26 tmp7 tmp8 tmp9 wide x zero set)) wff
			#"(yDec e (wWc V c64) p tmp22 (yDec tmp22 (wWc V c64) n tmp23 (yDec tmp23 (wWc V c64) acc tmp24 (yDec tmp24 R ret tmp25 (yDec tmp25 yAnyT st tmp26 (yNil tmp26 (yConst V c64 cz o zero (int_eq V c64 o n zero done (yBr V o done (yMk0 tmp7 (yMk st tmp7 tmp8 (yMk acc tmp8 tmp9 (yJmp o ret tmp9)))) (state_load V c64 c8 c1 o st heap p x (int_zext V c8 c64 o x wide (int_add V c64 o acc wide acc2 (yConst V c64 c1 o one (int_add V c64 o p one p2 (int_sub V c64 o n one n2 (yMk0 tmp16 (yMk st tmp16 tmp17 (yMk ret tmp17 tmp18 (yMk acc2 tmp18 tmp19 (yMk n2 tmp19 tmp20 (yMk p2 tmp20 tmp21 (yJmp o asum tmp21))))))))))))))))))))))")
		(def F aret_z () class #"(tyConst c1)")
		(theorem F aret_zType () #"aret_z = (tyWord c1)"
			'eqcid)
		(def F aret_syntax () class #"(tyBind aret_z (tyExit aret_z))")
		(theorem F aret_checks () #"tyValidated aret_syntax"
			'(tyValidI (iani (tyProduced aret_zType) (tyValidI aret_zType))))
		(def F aret_run ((V class) (e o set) (dummy r st tmp3 tmp4 z set)) wff
			#"(yDec e (wWc V c64) r tmp3 (yDec tmp3 yAnyT st tmp4 (yNil tmp4 (yConst V c1 cz o z (yExit V o z)))))")
		(theorem F pub sum_syntax () #"tyValidated (tyBoth asum_syntax aret_syntax)"
			'(tyValidI (iani asum_checks aret_checks)))
		(theorem F pub sum_source ((V R class) (heap asum e o set))
			#"asum_run V R heap asum e o <-> sumBody V R heap asum e o"
			(fresh 'Lbiid))
		(theorem F pub sum_retSource ((V class) (e o set)) #"aret_run V e o <-> retBody V e o"
			(fresh 'Lbiid))
		(theorem F pub sum_validated ((V class) (heap asum aret set) (hL #"sumLaws V"))
			#"tyValidated (tyBoth asum_syntax aret_syntax) /\ yTypedJump (sumPc V heap asum aret) (sumTyped V asum aret)"
			'(iani sum_syntax (sum_jumps hL)))))
