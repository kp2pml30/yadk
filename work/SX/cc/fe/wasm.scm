# The WASM syntax the frontend reads (R2.2-zf.1b `core/syntax`), its accessors and the helpers of `fe_tmpl`

(define-library (SX cc fe wasm)
	(import (owl toplevel) (SX lisp sx) (SX lisp nat))
	(export sx-fe-wasm nat-lt nat-pred seq-len seq-at mod-funcs mod-pages mod-data fn-params fn-results fn-locals
		fn-body fn-peak w64? mem-size fits func-cost)
	(begin
		(define-sx sx-fe-wasm (sx-nat)
			(define-type (Option t) (or ('Some t) 'None))
			# 0 = i32 `mz`, 1 = i64 `ms mz`
			(define-type ValTy (or 'I32 'I64))
			# a sequence (R2.2-zf.1a): `seq_cons X L`, `bytes_empty`
			(define-type (Seq t) (or ('SCons t (Seq t)) 'SNil))
			# `ws_inst ws_tX Imm`: a `Nat` immediate as `natv`, none as `mz`, Block/Loop `ws_pr Rs Body`, Load/Store
			# `ws_pr Align Off`
			(define-type Instr
				(or ('C32 Nat) ('C64 Nat) 'A32 'A64 'S32 'S64 'E32 'E64 'Z32 'Z64 ('Get Nat) ('Set Nat)
					('Block (Seq ValTy) Code) ('Loop (Seq ValTy) Code) ('Br Nat) ('BrIf Nat) ('Call Nat) 'Ret
					('Load Nat Nat) ('Store Nat Nat) 'Size))
			# `ws_cons I C`, `mz`
			(define-type Code (or ('CCons Instr Code) 'CNil))
			# `ws_func Ps Rs Vs Body Peak`
			(define-type Func (or ('Func (Seq ValTy) (Seq ValTy) (Seq ValTy) Code Nat)))
			# `ws_module Fs Pages Data`, data octets as `natv`
			(define-type Module (or ('Module (Seq Func) Nat (Seq Nat))))
			# `paLT`
			(define-fn (nat-lt (x Nat) (y Nat)) Bool
				(match (nat-cmp x y) ('Lt 'True) ((or 'Eq 'Gt) 'False)))
			# `ws_pred`: `mz` has none, so `Z` gives `Z`
			(define-fn (nat-pred (x Nat)) Nat
				(match x
					((or 'Z ('B1 'Z)) 'Z)
					(('B1 n) `(B0 ,n))
					(('B0 n) `(B1 ,(nat-pred n)))))
			(define-fn (seq-len (s (Seq t))) Nat
				(match s
					('SNil 0)
					(('SCons _ r) (nat-inc (seq-len r)))))
			# `ws_at`; `None` where it is the empty class
			(define-fn (seq-at (s (Seq t)) (i Nat)) (Option t)
				(match s
					('SNil 'None)
					(('SCons x r) (match i ('Z `(Some ,x)) (_ (seq-at r (nat-pred i)))))))
			(define-fn (mod-funcs (m Module)) (Seq Func) (match m (('Module fs _ _) fs)))
			(define-fn (mod-pages (m Module)) Nat (match m (('Module _ p _) p)))
			(define-fn (mod-data (m Module)) (Seq Nat) (match m (('Module _ _ d) d)))
			(define-fn (fn-params (f Func)) (Seq ValTy) (match f (('Func ps _ _ _ _) ps)))
			(define-fn (fn-results (f Func)) (Seq ValTy) (match f (('Func _ rs _ _ _) rs)))
			(define-fn (fn-locals (f Func)) (Seq ValTy) (match f (('Func _ _ vs _ _) vs)))
			(define-fn (fn-body (f Func)) Code (match f (('Func _ _ _ b _) b)))
			(define-fn (fn-peak (f Func)) Nat (match f (('Func _ _ _ _ k) k)))
			# `ws_w64`: below `word_mod64`
			(define-fn (w64? (v Nat)) Bool (nat-lt v 18446744073709551616))
			# `ws_memSize`: pages of `ws_page` octets
			(define-fn (mem-size (m Module)) Nat (nat-mul (mod-pages m) 65536))
			# `ws_fits`: `ws_le` is `paLT A (ms B)`
			(define-fn (fits (m Module)) Bool (nat-lt (seq-len (mod-data m)) (nat-inc (mem-size m))))
			# `ws_cost`
			(define-fn (func-cost (f Func)) Nat
				(nat-add (nat-add (nat-add (seq-len (fn-params f)) (seq-len (fn-locals f))) (fn-peak f)) 2)))))
