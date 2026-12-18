# The YAIR terms the frontend produces (R3.1.3 `yair/irDefs`) and the de Bruijn indices `ir_n*`

(define-library (SX cc fe yair)
	(import (owl toplevel) (SX lisp sx) (SX lisp nat) (SX cc fe wasm))
	(export sx-fe-yair ir-n1 ir-n2 ir-n3 ir-n4 ir-n5 ir-n6 ir-n7 ir-n8 ir-n9 ir-n10 ir-n11 ir-n12 ir-n13 ir-n14)
	(begin
		(define-sx sx-fe-yair (sx-fe-wasm)
			# `cz`, `ir_s I`
			(define-type Idx (or 'cz ('s Idx)))
			# `ir_pair X L`, `cz`
			(define-type (IrList t) (or ('pair t (IrList t)) 'nil))
			# `ir_w1`, `ir_w8`, `ir_w64`
			(define-type Width (or 'w1 'w8 'w64))
			# `ir_tWord W`, `ir_tCode S`, `ir_tMem W`, `ir_tTable W E`
			(define-type Ty (or ('tWord Width) ('tCode (IrList Ty)) ('tMem Width) ('tTable Width Ty)))
			# a WASM code list is its own code value; a helper's is `ir_pair cz I`
			(define-type CodeVal (or ('vCode Code) ('vHelper Idx)))
			# `ir_fConst1 L` .. `ir_fShl32`, literals as `natv`
			(define-type Op
				(or ('fConst1 Nat) ('fConst64 Nat) 'fEq64 'fAdd64 'fSub64 'fZext8 'fLoad8 ('fGet Ty)
					('fAddr CodeVal (IrList Ty)) ('fMem Idx) ('fTable Idx Ty) 'fLtU64 'fTrunc8 'fShr32 'fShl32))
			# `ir_eStore8`, `ir_eSet E`
			(define-type Eff (or 'eStore8 ('eSet Ty)))
			# `ir_op F A K`, `ir_eff F A K`, `ir_br I B C`, `ir_jmp I A`, `ir_exit I`
			(define-type Term
				(or ('op Op (IrList Idx) Term) ('eff Eff (IrList Idx) Term) ('br Idx Term Term) ('jmp Idx (IrList Idx))
					('exit Idx)))
			# `ir_block v S B`
			(define-type Block (or ('block CodeVal (IrList Ty) Term)))
			(define-fn (ir-n1) Idx '(s cz))
			(define-fn (ir-n2) Idx `(s ,(ir-n1)))
			(define-fn (ir-n3) Idx `(s ,(ir-n2)))
			(define-fn (ir-n4) Idx `(s ,(ir-n3)))
			(define-fn (ir-n5) Idx `(s ,(ir-n4)))
			(define-fn (ir-n6) Idx `(s ,(ir-n5)))
			(define-fn (ir-n7) Idx `(s ,(ir-n6)))
			(define-fn (ir-n8) Idx `(s ,(ir-n7)))
			(define-fn (ir-n9) Idx `(s ,(ir-n8)))
			(define-fn (ir-n10) Idx `(s ,(ir-n9)))
			(define-fn (ir-n11) Idx `(s ,(ir-n10)))
			(define-fn (ir-n12) Idx `(s ,(ir-n11)))
			(define-fn (ir-n13) Idx `(s ,(ir-n12)))
			(define-fn (ir-n14) Idx `(s ,(ir-n13))))))
