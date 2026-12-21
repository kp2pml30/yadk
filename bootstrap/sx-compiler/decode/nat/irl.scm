# IrLists (sx_pair, sx_nil) for (bootstrap sx-compiler decode nat lsum): induction for every Nat, sizedness, length and nth typing
(define-library (bootstrap sx-compiler decode nat irl)
	(import (owl toplevel)
		(core file)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode nat lsum) k-all-pf k-sized-ind-pf k-cons-sized-pf k-nil-sized-pf k-len-ty-pf k-nth-ty-pf k-nil-lt-pf)
		(prefix (only (bootstrap sx-compiler decode nat lsum) F) bootstrap/sx-compiler/decode/nat/lsum:))
	(export F KI)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/nat/irl"))
		(import-unit F bootstrap/sx-compiler/decode/nat/lsum:F)
		(define KI
			'((is . sx_isc_IrList) (nil . sx_nil) (cons . sx_pair) (ind . sx_isc_IrListInd) (nil-set . sx_nil_set) (cons-set . sx_pair_set)
				(sym-nat . sym_pair_nat) (nil-sym-nat . sym_nil_nat) (qL . sxa_iqL) (qcL . sxa_iqcL) (all . sxa_irlAll) (lsized . sxa_irlSized)
				(cons-sized . sxa_pairSized) (nil-sized . sxa_irNilSized) (len . c_irl_len) (len-n . sxa_irlLenN) (len-c . sxa_irlLenC)
				(len-ty . sxa_irlLenTy) (nth . c_irl_nth_or) (nth-z . sxa_irlNthZ) (nth-s . sxa_irlNthS) (nth-ty . sxa_irlNthTy) (nil-lt . sxa_irlNilLt)))
		(theorem F sxa_iqcL ((P A class) (bound x y set))
			#"x = A -> (A. y (sx_isNat y -> ws_pr x y e. P) <-> A. y (sx_isNat y -> ws_pr A y e. P))"
			'(!! aleqd y (imeqd (La1i biid) (Lsyl sxx_elEq (sylc ws_prEq Lid (La1i mEqId))))))
		(def F local sxa_iqL ((P class) (dummy q y set)) class #"{q | A. y (sx_isNat y -> ws_pr q y e. P)}")
		(theorem F pub sxa_irlAll ((T P L Y class) (bound x l y u set)
				(hN #"sx_isNat y -> ws_pr sx_nil y e. P")
				(hC #"x ec. T -> sx_isc_IrList T l -> A. u (sx_isNat u -> ws_pr l u e. P) -> sx_isNat y -> ws_pr (sx_pair x l) y e. P"))
			#"sx_isc_IrList T L -> sx_isNat Y -> ws_pr L Y e. P"
			(k-all-pf KI))
		(theorem F pub sxa_irNilSized () #"sx_sized sx_nil" (k-nil-sized-pf KI))
		(theorem F pub sxa_pairSized ((H L class)) #"ws_isSet H -> ws_isSet L -> sx_sized H -> sx_sized L -> sx_sized (sx_pair H L)"
			(k-cons-sized-pf KI))
		(theorem F pub sxa_irlSized ((T L class) (bound x set) (hT #"x ec. T -> sx_sized x")) #"sx_isc_IrList T L -> sx_sized L"
			(k-sized-ind-pf KI))
		(theorem F pub sxa_irlNilLt ((K class)) #"sx_isNat K -> ~ paLT (natv K) (natv (c_irl_len sx_nil))" (k-nil-lt-pf KI))
		(theorem F pub sxa_irlLenTy ((T L class) (bound x set) (hT #"x ec. T -> sx_sized x")) #"sx_isc_IrList T L -> sx_isNat (c_irl_len L)"
			(k-len-ty-pf KI))
		(theorem F pub sxa_irlNthTy ((T L K class) (bound x set) (hT #"x ec. T -> sx_sized x"))
			#"sx_isc_IrList T L -> sx_isNat K -> paLT (natv K) (natv (c_irl_len L)) -> c_irl_nth_or L K sx_Z e. T"
			(k-nth-ty-pf KI))))
