# `fe_tmpl` of `frontend/wasm/instr/defs`: the block body of a code list, and its helpers; `fe_hval` of `frontend/wasm/instr/mem`

(define-library (bootstrap sx-compiler src fe front)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src fe wasm) (bootstrap sx-compiler src fe tmpl))
	(export sx-fe-front fe-l32 fe-lit fe-hz fe-fn fe-tCallOf fe-tmpl fe-hval)
	(begin
		(define-sx sx-fe-front (sx-fe-tmpl)
			# an i32 `v` is the 64-bit word `v * 2^32`
			(define-fn (fe-l32 (v Nat)) Nat (nat-mul v 4294967296))
			# `v` as a 64-bit literal, 0 if it is not one
			(define-fn (fe-lit (v Nat)) Nat (if (w64? v) v 0))
			(define-fn (fe-hz (m Module)) Nat (fe-lit (mem-size m)))
			# function `i` of `m`; `None` where the old def gives `mz`
			(define-fn (fe-fn (m Module) (i Nat)) (Option Func) (seq-at (mod-funcs m) i))
			(define-fn (fe-tCallOf (m Module) (i Nat) (r Code)) (Term CodeVal)
				(match (fe-fn m i)
					('None (fe-tTrap))
					(('Some f)
						(fe-tCall (seq-len (fn-params f)) (seq-len (fn-locals f)) (seq-len (fn-results f)) (func-cost f)
							(fn-body f) r))))
			# the arms in the order of the old `ws_if` chain; every instruction has one, so no `fe_tTrap` default
			(define-fn (fe-tmpl (m Module) (c Code)) (Term CodeVal)
				(match c
					('CNil (fe-tEnd))
					(('CCons ins rest)
						(match ins
							(('C32 v) (fe-tConst (fe-l32 v) rest))
							(('C64 v) (fe-tConst v rest))
							((or 'A32 'A64) (fe-tAdd rest))
							((or 'S32 'S64) (fe-tSub rest))
							('E32 (fe-tEq 4294967296 rest))
							('E64 (fe-tEq 4294967296 rest))
							('Z32 (fe-tEqz 4294967296 rest))
							('Z64 (fe-tEqz 4294967296 rest))
							(('Get i) (fe-tGet i rest))
							(('Set i) (fe-tSet i rest))
							(('Block rs body) (fe-tBlock 0 (seq-len rs) body rest))
							(('Loop rs body) (fe-tBlock 1 (seq-len rs) body rest))
							(('Br d) (match d ('Z (fe-tBr0)) (_ (fe-tBrUp (fe-brCode (nat-pred d) 'CNil)))))
							(('BrIf d) (fe-tBrIf rest (fe-brCode d rest)))
							(('Call i) (fe-tCallOf m i rest))
							('Ret (fe-tRet))
							(('Load _ off) (fe-tLoad (fe-lit off) (fe-hz m) rest))
							(('Store _ off) (fe-tStore (fe-lit off) (fe-hz m) rest))
							('Size (fe-tConst (fe-l32 (mod-pages m)) rest))))))
			# octet `i` of the memory at boot; `ws_image` unfolded: past the data it is 0, as is `ws_at` out of range
			(define-fn (fe-hval (m Module) (i Nat)) Nat
				(if (fits m) (match (seq-at (mod-data m) i) (('Some b) b) ('None 0)) 0)))))
