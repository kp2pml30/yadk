# Transpiled once from R2.5.1/quote/env.mm1 at 484fc8db0e75; this is the source
(define-library (example hello quote env)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello quote denote) F) example/hello/quote/denote:))
	(export F)
	(begin
		(define F (unit "example/hello/quote/env"))
		(import-unit F example/hello/quote/denote:F)
		(theorem F quote_letAt ((G B class) (b set)) #"b ec. quote_let G B <-> b ec. G \/ b = B"
			'(!! clabE aux1 @ bitrd (oreq1d clCong) (oreq2d @ Lsyl Teqeq1 @ bi2i mSetEq)))
		(theorem F quote_noLetsAt ((b set)) #"~ b ec. quote_noLets"
			'(mtbir mEmptyBit (notnot1 tru)))
		(theorem F quote_typedCong ((T U V W class))
			#"T = U -> V = W -> (quote_typed T V <-> quote_typed U W)"
			'(exp @ aneqd (Lsyl bNatCong anr) @ bitrd
				(oreq1d @ aneqd (Lsyl Teqeq1 anl) @ bitrd (oreq1d @ Lsyl Teqeq1 anr)
					(oreq2d @ Lsyl Teqeq1 anr)) (oreq2d @ aneqd (Lsyl Teqeq1 anl) (Lsyl word_ltCongL anr))))
		# No binding in `G` is named `I`
		(def F quote_fresh ((G I class) (dummy b y set)) wff #"A. b A. y (b ec. G -> ~ b = quote_pair I y)")
		(theorem F quote_freshGet ((G I class) (bound b y set))
			#"quote_fresh G I -> b ec. G -> ~ b = quote_pair I y"
			'(Lsyl (!! eal y) @ !! eal b))
		(theorem F quote_freshNone ((I class)) #"quote_fresh quote_noLets I"
			'(!! ax_gen b @ !! ax_gen y @ absurd quote_noLetsAt))
		# Adding a binding named `J` keeps a name `I` other than `J` fresh
		(theorem F quote_freshAdd ((G I J Y class))
			#"quote_fresh G I -> quote_isSet I -> quote_isSet J -> quote_isSet Y -> ~ J = I -> quote_fresh (quote_let G (quote_pair J Y)) I"
			'(exp @ exp @ exp @ exp @ !! iald b @ !! iald y @ exp @ Lmpd (Lsyl (bi1i quote_letAt) anr) @
				eord (Lsyl quote_freshGet @ Lsyl an4l anl)
				(exp @ mtd (Lsyl anr @ Lsyl anl anl) @ exp @ Lsyl anl @ Lmpd
					(mEqTrd (Lsyl Teqcom @ Lsyl anr anl) anr) @ Lmpd (La1i @ ! quote_setIsSet y) @ Lmpd
					(Lsyl an3lr @ Lsyl anl @ Lsyl anl anl) @ Lmpd (Lsyl anlr @ Lsyl anl @ Lsyl anl anl) @
					Lsyl quote_pairInjC (Lsyl anllr @ Lsyl anl @ Lsyl anl anl))))
		(theorem F quote_letsNone () #"quote_letsOk quote_noLets"
			(with-dummies (aux1 aux2)
				'(iani (!! ax_gen b @ absurd quote_noLetsAt)
					(!! ax_gen b @ !! ax_gen c @ !! ax_gen i @ !! ax_gen y @ !! ax_gen z @ absurd
						quote_noLetsAt))))
		# A fresh, typed `let` keeps the bindings valid
		(theorem F quote_letsAdd ((G I T V class))
			#"quote_letsOk G -> quote_fresh G I -> quote_isSet I -> quote_isSet T -> quote_isSet V -> quote_typed T V -> quote_letsOk (quote_let G (quote_bind I T V))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(let*
					((c5 '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
						(bB5 '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (cD '(Lsyl an4l anl))
						(cDD '(Lsyl an4l (Lsyl anl anl)))
						(lg2
							`(Lsyl (!! eal z)
								(Lsyl (!! eal y) (Lsyl (!! eal i) (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl anr (Lsyl an5l ,cDD)))))))))
					`(exp
						(exp
							(exp
								(exp (exp (iand (!! iald b (exp (Lmpd (Lsyl (bi1i quote_letAt) anr) (eord (Lsyl (Lsyl (!! eal b) anl) (Lsyl an5l anl)) (exp (Lmpd (Lsyl an3lr (Lsyl anl anl)) (!! eximd i (exp (Lmpd (Lsyl anllr (Lsyl anl (Lsyl anl anl))) (!! eximd t (exp (Lmpd (Lsyl anlr (Lsyl anl (Lsyl anl (Lsyl anl anl)))) (!! eximd v (exp (iand (mEqTrd ,bB5 (sylc quote_pairEq (Lsyl Teqcom (Lsyl anr (Lsyl anl anl))) (sylc quote_pairEq (Lsyl Teqcom (Lsyl anr anl)) (Lsyl Teqcom anr)))) (mpbid (sylc quote_typedCong (Lsyl Teqcom (Lsyl anr anl)) (Lsyl Teqcom anr)) (Lsyl anr ,c5))))))))))))))))) (!! iald b (!! iald c (!! iald i (!! iald y (!! iald z (exp (exp (exp (exp (Lmpd (Lsyl (bi1i quote_letAt) an3lr) (eord (exp (Lmpd (Lsyl (bi1i quote_letAt) (Lsyl anllr anl)) (eord (exp (Lmpd (Lsyl anr (Lsyl anl anl)) (Lmpd (Lsyl anlr (Lsyl anl anl)) (Lmpd anr (Lmpd (Lsyl anr anl) ,lg2))))) (exp (sylc absurd (Lmpd (Lsyl anr anl) (Lsyl quote_freshGet (Lsyl an4lr ,cDD))) (mEqTrd (Lsyl anlr (Lsyl anl anl)) (sylc quote_pairEq (Lsyl anl (Lmpd (mEqTrd (Lsyl Teqcom (Lsyl anr (Lsyl anl anl))) anr) (Lmpd (sylc quote_pairIsSet (Lsyl anllr ,cDD) (Lsyl anlr ,cDD)) (Lsyl quote_pairInjR (Lsyl an3lr ,cDD))))) (La1i mEqId)))))))) (exp (Lmpd (Lsyl (bi1i quote_letAt) (Lsyl anllr anl)) (eord (exp (sylc absurd (Lmpd anr (Lsyl quote_freshGet (Lsyl an4lr ,cDD))) (mEqTrd (Lsyl anr (Lsyl anl anl)) (sylc quote_pairEq (Lsyl anl (Lmpd (mEqTrd (Lsyl Teqcom (Lsyl anlr (Lsyl anl anl))) (Lsyl anr anl)) (Lmpd (sylc quote_pairIsSet (Lsyl anllr ,cDD) (Lsyl anlr ,cDD)) (Lsyl quote_pairInjR (Lsyl an3lr ,cDD))))) (La1i mEqId))))) (exp (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr anl) (Lsyl Teqcom anr)))))))))))))))))))))))))))
		(theorem F quote_oneIsSet () #"quote_isSet (Tb1 mz)"
			'(quote_natIsSet (gd1 pZeroNat)))
		(theorem F quote_zeroNeOne () #"~ mz = Tb1 mz"
			'(lit_lessNe pZeroNat quote_lt0w1))
		(theorem F quote_inCong ((A B C class)) #"A = B -> (A e. C <-> B e. C)"
			'(!! exeqd x @ aneq1d Teqeq2))
		(theorem F quote_letIn ((G B class)) #"quote_isSet B -> B e. quote_let G B"
			'(!! eximi aux1 @ iand Lid @ Lsyl (bi2i quote_letAt) orr))
		(theorem F quote_letUp ((G B A class)) #"A e. G -> A e. quote_let G B"
			'(!! eximi aux1 @ iand anl @ Lsyl (bi2i quote_letAt) @ Lsyl orl anr))
		# A literal operand reads as its value
		(theorem F quote_valLit ((G T V class) (v set))
			#"quote_typed T V -> (quote_val G (quote_lit V) T v <-> v = V)"
			(with-dummies (aux1)
				'(ibid
					(exp @ Lmpd (Lsyl anr anr) @ eord
						(exp @ Lsyl Teqcom @ Lsyl anr @ Lmpd anr @ Lmpd (La1i @ ! quote_setIsSet v) @ Lmpd
							(La1i quote_zeroIsSet) @ Lmpd (Lsyl quote_natIsSet @ Lsyl anl @ Lsyl anl anl) @
							La1i @ quote_pairInjC quote_zeroIsSet)
						(Lcom12 @ !! eex i @ Lcom12 @ exp @ Lsyl (absurd quote_zeroNeOne) @ Lsyl anl @ Lmpd
							anrl @ Lmpd (La1i @ ! quote_setIsSet i) @ Lmpd (La1i quote_oneIsSet) @ Lmpd
							(Lsyl quote_natIsSet @ Lsyl anl @ Lsyl anl anl) @ La1i @ quote_pairInjC
							quote_zeroIsSet))
					(exp @ iand (mpbird (sylc quote_typedCong (La1i mEqId) anr) anl) @ Lsyl orl @ sylc
						quote_pairEq (La1i mEqId) (Lsyl Teqcom anr)))))
		# A reference operand reads as its binding's value
		(theorem F quote_valRef ((G I T V class) (v set))
			#"quote_letsOk G -> quote_isSet I -> quote_isSet T -> quote_typed T V -> quote_bind I T V e. G -> (quote_val G (quote_ref I) T v <-> v = V)"
			(with-dummies (aux1 aux2)
				(let*
					((cD '(Lsyl anl anl))
						(iI
							`(Lsyl anr
								(Lmpd (Lsyl anl anr) (Lmpd (La1i (! quote_setIsSet i)) (Lmpd (La1i quote_oneIsSet) (Lmpd (Lsyl an3lr ,cD) (La1i (quote_pairInjC quote_oneIsSet))))))))
						(d5 '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (c5 `(Lsyl anl (Lsyl anl ,d5)))
						(bE '(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anl anl)))))
						(bG '(Lsyl anr (Lsyl anr (Lsyl anl (Lsyl anl anl)))))
						(cE '(Lsyl anl (Lsyl anr (Lsyl anl anl)))) (cG '(Lsyl anr (Lsyl anr (Lsyl anl anl))))
						(yE '(Lsyl anr anl)) (zE 'anr) (lg `(Lsyl an4l ,c5)) (sT `(Lsyl anllr ,c5))
						(pV `(Lsyl anl (Lsyl anlr ,c5)))
						(biy `(mEqTrd ,bE (sylc quote_pairEq (La1i mEqId) (Lsyl Teqcom ,yE))))
						(ciz `(mEqTrd ,cE (sylc quote_pairEq (Lsyl ,iI ,d5) (Lsyl Teqcom ,zE))))
						(bc
							`(Lmpd ,ciz
								(Lmpd ,biy (Lmpd ,cG (Lmpd ,bG (Lsyl (!! eal z) (Lsyl (!! eal y) (Lsyl (!! eal i) (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl anr ,lg)))))))))))
						(yz
							`(Lsyl anr
								(Lsyl quote_pairInj (mEqTrd (Lsyl Teqcom ,biy) (mEqTrd (Lsyl (bi2i mSetEq) ,bc) ,ciz)))))
						(tv `(mEqTrd (Lsyl Teqcom ,yE) (mEqTrd (Lsyl (bi2i mSetEq) ,yz) ,zE))))
					`(exp
						(exp
							(exp
								(exp (ibid (exp (Lmpd (Lsyl anr anr) (eord (exp (Lsyl (absurd quote_zeroNeOne) (Lsyl Teqcom (Lsyl anl (Lmpd anr (Lmpd (La1i (! quote_setIsSet v)) (Lmpd (La1i quote_zeroIsSet) (Lmpd (Lsyl an3lr (Lsyl anl anl)) (La1i (quote_pairInjC quote_oneIsSet)))))))))) (Lcom12 (!! eex i (Lcom12 (exp (!! opsUse b (Lsyl anr anr) (!! opsUse c (Lsyl anr (Lsyl anl (Lsyl anl anl))) (!! opsUse y (sylc quote_pairIsSet (Lsyl anllr (Lsyl anl (Lsyl anl (Lsyl anl anl)))) (La1i (! quote_setIsSet v))) (!! opsUse z (sylc quote_pairIsSet (Lsyl anllr (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl))))) (Lsyl quote_natIsSet (Lsyl anl (Lsyl anlr (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))))))) (Lsyl anr (Lmpd ,tv (Lmpd (Lsyl quote_natIsSet ,pV) (Lmpd ,sT (Lmpd (La1i (! quote_setIsSet v)) (Lsyl quote_pairInjC ,sT))))))))))))))))) (exp (iand (mpbird (sylc quote_typedCong (La1i mEqId) anr) (Lsyl anlr anl)) (Lsyl orr (Lmpd (Lsyl an3lr anl) (!! eximd i (exp (iand (sylc quote_pairEq (La1i mEqId) (Lsyl Teqcom anr)) (mpbid (Lsyl quote_inCong (sylc quote_pairEq (Lsyl Teqcom anr) (sylc quote_pairEq (La1i mEqId) (Lsyl Teqcom (Lsyl anr anl))))) (Lsyl anr (Lsyl anl anl))))))))))))))))))
		# A concrete statement list: its first statement `W` runs, then the rest `L`
		(theorem F quote_listCons
			((P wff) (Hc M G class) (s h d o b set) (W L class) (bound l w l2 tr t2 set)
				(hW #"P -> quote_isSet W") (hL #"P -> quote_isSet L"))
			#"P -> (E. l (l = quote_cons W L /\ quote_runList Hc M G s h d l tr o b) <-> E. w (w = W /\ E. l2 (l2 = L /\ E. t2 (quote_exec Hc M G s h d w tr t2 /\ quote_runList Hc M G s h d l2 t2 o b))))"
			'(quote_onePtD
				(bicomd @ quote_onePtD
					(quote_onePtD
						(bicomd @ Lsyl quote_runCons @ Lsyl (bi2i quote_pairOp) @ mEqTrd
							(Lsyl anr @ Lsyl anl anl) @ sylc quote_pairEq (Lsyl Teqcom @ Lsyl anr anl)
							(Lsyl Teqcom anr)) (Lsyl hL @ Lsyl anl anl)) (Lsyl hW anl))
				(sylc quote_pairIsSet hW hL)))
		(theorem F quote_listNil ((Hc M G class) (s h d o b set) (bound w l2 tr t2 set))
			#"E. l2 (l2 = quote_nil /\ E. t2 (quote_exec Hc M G s h d w tr t2 /\ quote_runList Hc M G s h d l2 t2 o b)) <-> E. t2 (quote_exec Hc M G s h d w tr t2 /\ src_exit o b t2)"
			'(ax_mp tru @ quote_onePtD (!! exeqd t2 @ aneq2d @ Lsyl quote_runNil @ Lsyl quote_eqNil anr)
				(La1i quote_zeroIsSet)))
		# A concrete `sys_write1(H, A, N)` with known operand values is a returning `src_write` of that slice
		(theorem F quote_writeStep
			((P wff) (M G class) (s h d w tr set) (H A N Va Vn class) (bound t a n r l x set) (K (wff t))
				(hw #"P -> w = quote_write1 H A N") (hH #"P -> quote_isSet H") (hA #"P -> quote_isSet A")
				(hN #"P -> quote_isSet N") (hM #"P -> H = M")
				(ha #"P -> (quote_val G A quote_tyWord a <-> a = Va)")
				(hn #"P -> (quote_val G N quote_tyWord n <-> n = Vn)"))
			#"P -> (E. t (quote_exec quote_anyHost M G s h d w tr t /\ K) <-> E. a (a = Va /\ E. n (n = Vn /\ E. r E. l src_write s h a n tr (bytes_slice d a n) r l x t K)))"
			'(bitrd
				(!! exeqd t @ aneq1d @ bitrd (!! quote_execAt _ _ _ _ aux1 hw hH hA hN) @ bitrd (Lsyl bian1 hM) @ !! exeqd
					a @ aneqd ha @ !! exeqd n @ aneq1d hn)
				(La1i @ bitr quote_pushA @ exeqi @ aneq2i @ bitr quote_pushA @ exeqi @ aneq2i
					quote_srcWrite)))))
