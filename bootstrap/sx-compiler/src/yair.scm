# YAIR terms and the backend's data (R3.1.3 `yair/irDefs`, `bk_d*`, `p4_*`), shared by the frontend
# and the backend; `c` is the type of code values, compared by an equality the caller passes

(define-library (bootstrap sx-compiler src yair)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base))
	(export sx-cc-yair idx-nat irl-len irl-nth-or ir-n1 ir-n2 ir-n3 ir-n4 ir-n5 ir-n6 ir-n7 ir-n8 ir-n9 ir-n10 ir-n11 ir-n12
		ir-n13 ir-n14)
	(begin
		(define-sx sx-cc-yair (sx-cc-base)
			# `cz`, `ir_s I`: de Bruijn indices and handles, unary; `ir_n1` .. `ir_n14` below
			(define-type Idx (or 'cz ('s Idx)))
			# `ir_pair X L`, `cz`
			(define-type (IrList t) (or ('pair t (IrList t)) 'nil))
			# `ir_w1`, `ir_w8`, `ir_w64`
			(define-type Width (or 'w1 'w8 'w64))
			# `ir_tWord W`, `ir_tCode S`, `ir_tMem W`, `ir_tTable W E`
			(define-type Ty (or ('tWord Width) ('tCode (IrList Ty)) ('tMem Width) ('tTable Width Ty)))
			# `ir_fConst1 L` .. `ir_fLoad64` (`ir_pair ir_nK X`), literals as `natv`
			(define-type (Op c)
				(or ('fConst1 Nat) ('fConst64 Nat) 'fEq64 'fAdd64 'fSub64 'fZext8 'fLoad8 ('fGet Ty)
					('fAddr c (IrList Ty)) ('fMem Idx) ('fTable Idx Ty) 'fLtU64 'fTrunc8 'fShr32 'fShl32 'fLoad64))
			# `ir_eStore8`, `ir_eSet E`, `ir_eStore64`
			(define-type Eff (or 'eStore8 ('eSet Ty) 'eStore64))
			# `ir_op F A K`, `ir_eff F A K`, `ir_br I B C`, `ir_jmp I A`, `ir_exit I`
			(define-type (Term c)
				(or ('op (Op c) (IrList Idx) (Term c)) ('eff Eff (IrList Idx) (Term c)) ('br Idx (Term c) (Term c))
					('jmp Idx (IrList Idx)) ('exit Idx)))
			# `ir_block v S B`
			(define-type (Block c) (or ('block c (IrList Ty) (Term c))))
			# a cell or entry value, read by its type: a word `natv n`, a code value, a handle `ir_s^k cz`
			(define-type (Val c) (or ('wordV Nat) ('codeV c) ('handleV Idx)))
			# `ir_pair H (ir_pair E Cells)`
			(define-type (Tab c) (or ('tab Idx Ty (IrList (Val c)))))
			# `ir_pair K (ir_pair P Tb)`: cells per table `2^K`, entry values of block 0, tables
			(define-type (Old c) (or ('old Nat (IrList (Val c)) (IrList (Tab c)))))
			# `ir_pair h (ir_pair Len (ir_pair Max Bytes))`, Bytes the octets the image keeps, a prefix of the heap
			(define-type Heap (or ('heap Idx Nat Nat (List Nat))))
			# `ir_pair Old Heaps`
			(define-type (Data c) (or ('data (Old c) (IrList Heap))))
			# `bk_okv Y` (`ir_pair u1 Y`), `bk_error` (`ir_pair mz mz`)
			(define-type Out (or ('ok (List Nat)) 'err))
			(define-fn (idx-nat (i Idx)) Nat (match i ('cz 0) (('s j) (nat-inc (idx-nat j)))))
			(define-fn (irl-len (l (IrList t))) Nat (match l ('nil 0) (('pair _ r) (nat-inc (irl-len r)))))
			# `bk_at`; d where it is the empty class
			(define-fn (irl-nth-or (l (IrList t)) (i Nat) (d t)) t
				(match l
					('nil d)
					(('pair x r) (match i ('Z x) ((or ('B0 _) ('B1 _)) (irl-nth-or r (nat-pred i) d))))))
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
