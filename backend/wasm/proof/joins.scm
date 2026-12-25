# The join of the parts of the simulation
(define-library (backend wasm proof joins)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) named)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym)
		(prefix (only (backend wasm proof sound) F) backend/wasm/proof/sound:)
		(prefix (only (backend wasm proof related) F) backend/wasm/proof/related:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/joins"))
		(import-unit F backend/wasm/proof/sound:F)
		(import-unit F backend/wasm/proof/related:F)
		(define (s . xs) (string-concatenate xs))

		(define (related a b) (s "(" a #" = mz \/ (bwd_atJump F " a " " b #" \/ bwd_atExit F " a " " b #") \/ (bwd_atCall P F " a " " b #" \/ bwd_atGrow P F " a " " b "))"))
		(theorem F bwd_relE ((P F class) (a b set) (bound x y set)) (s "pr a b e. bwd_rel P F -> " (related "a" "b"))
			'(Lsyl (!! eex x (!! eex y (mpbid (Lsyl bwd_relC anl) anr))) (!! xRelE x y xSetS xSetS)))
		(define start #"E. b (b ec. yb_start (sxd_prog P) /\ abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b)")
		(theorem F bwd_simIs ((M P F class) (bound a b set))
			(s #"bwd_simOk M P F <-> A. a A. b (pr a b e. bwd_rel P F -> a = mz \/ bwd_stepOk M P F a b) /\ A. a (a ec. wasip1_starts (bwd_module M F) -> " start ")") 'biid)
		(theorem F pub bwd_simBy ((M P F class) (bound a b set)
				(hj #"bwd_ofImage M P F /\ bwd_bodiesOk M P F -> bwd_atJump F a b -> bwd_stepOk M P F a b")
				(he "bwd_ofImage M P F -> bwd_atExit F a b -> bwd_stepOk M P F a b")
				(hc #"bwd_ofImage M P F /\ bwd_bodiesOk M P F -> bwd_atCall P F a b -> bwd_stepOk M P F a b")
				(hg #"bwd_ofImage M P F /\ bwd_bodiesOk M P F -> bwd_atGrow P F a b -> bwd_stepOk M P F a b")
				(hb #"bwd_ofImage M P F /\ bwd_bodiesOk M P F -> a ec. wasip1_starts (bwd_module M F) -> E. b (b ec. yb_start (sxd_prog P) /\ abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b)"))
			#"bwd_ofImage M P F /\ bwd_bodiesOk M P F -> bwd_simOk M P F"
			'(Lsyl (bi2i (!! bwd_simIs a b)) (iand
				(!! iald a (!! iald b (exp (Lmpd (Lsyl (!! bwd_relE x y) anr) (Lsyl
					(eord (orimd (a1i Lid) (eord hj (Lsyl he anl))) (exp (orrd (Lmpd anr (Lsyl (eord hc hg) anl))))) anl)))))
				(!! iald a hb))))

		(theorem F bwd_memSet ((X T class) (bound x set)) "X e. T -> ws_isSet X" '(!! eximi x anl))
		(theorem F bwd_memberC ((X Y T class)) "X = Y -> (X e. T <-> Y e. T)" (proof (by congr)))
		(theorem F bwd_someIn ((T O class) (bound x set)) "sx_isOption T (sx_Some O) -> ws_isSet O"
			`(Lsyl (!! bwd_memSet x) (Lsyl (ax_mp tru (eord
				(La1i (sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) ,(tr (sym '(La1i sx_headNode)) '(Lsyl sx_headEq (opsSym Lid)) '(La1i sx_headNode))))
				(La1i (Lsyl (bi1i (ax_mp sx_arg1Node bwd_memberC)) anr)))) sx_isOptionInv)))
		(theorem F bwd_imageC ((X Y T class)) "X = Y -> (sx_isOption T X <-> sx_isOption T Y)" (proof (by congr)))
		(theorem F bwd_ofImageIs ((M P F class) (bound o set))
			#"bwd_ofImage M P F <-> (sx_isList sxt_BBlock P /\ (M = nat_inc (bw_most P) /\ F = bw_compile P)) /\ E. o bw_image P = sx_Some o" 'biid)
		(theorem F pub bwd_imageOf ((B O class)) #"sx_isList sxt_BBlock B /\ bw_image B = sx_Some O -> bwd_ofImage (nat_inc (bw_most B)) B (bw_compile B)"
			(named '(Lsyl (bi2i (!! bwd_ofImageIs o)) (iand (iand anl (La1i (iani mEqId mEqId)))
				(!! bwd_putD o (Lsyl (!! bwd_someIn x) (mpbid (Lsyl bwd_imageC anr) (Lsyl bw_imageTy anl))) (mEqTrd anlr (Lsyl sx_Some_eq (opsSym anr))))))))
	))
