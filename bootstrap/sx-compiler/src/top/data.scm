# The data of an invocation, `e2e/dataDefs` (`r34_tab` .. `r34_data`) and `fg_word` of `frontend/wasm/module/defs`

(define-library (bootstrap sx-compiler src top data)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src fe wasm) (bootstrap sx-compiler src fe tmpl)
		(bootstrap sx-compiler src fe front))
	(export sx-top-data seq-list list-irl fg-word r34-tab r34-p0 r34-arg r34-row r34-tabs r34-mem r34-hmax r34-data)
	(begin
		(define-sx sx-top-data (sx-fe-front)
			(define-fn (seq-list (s (Seq t))) (List t) (match s ('SNil 'Nil) (('SCons x r) `(Cons ,x ,(seq-list r)))))
			(define-fn (list-irl (l (List t))) (IrList t) (match l ('Nil 'nil) (('Cons x r) `(pair ,x ,(list-irl r)))))
			# an i32 `x` (`T = mz`) shifted by 32 bits, an i64 as itself
			(define-fn (fg-word (t ValTy) (x Nat)) Nat (match t ('I32 (nat-mul x 4294967296)) ('I64 x)))
			# DESC the unique list of `r34_tabP`: `N` cells, `X` below `T`, `Y` from `T` on
			(define-fn (r34-tab (t Nat) (x v) (y v) (n Nat)) (IrList v)
				(let ((m (if (nat-lt t n) t n)))
					(list-irl (list-append (list-rep m x) (list-rep (nat-sub n m) y)))))
			# `ws_at (ws_params (fe_fn M mz)) mz`: `I32` (`mz`) where there is no function 0 or it has no parameter
			(define-fn (r34-p0 (m Module)) ValTy
				(match (fe-fn m 0)
					('None 'I32)
					(('Some f) (match (seq-at (fn-params f) 0) ('None 'I32) (('Some p) p)))))
			# the sole host argument as the stack table holds it; `ws_at Args mz` is 0 where `Args` is empty
			(define-fn (r34-arg (m Module) (args (Seq Nat))) Nat
				(fg-word (r34-p0 m) (match (seq-at args 0) ('None 0) (('Some a) a))))
			(define-fn (r34-row (h Idx) (e Ty) (t Nat) (x (Val c)) (y (Val c)) (k Nat)) (Tab c)
				`(tab ,h ,e ,(r34-tab t x y (nat-pow2 k))))
			# the code tables hold the end code `mz`
			(define-fn (r34-tabs (m Module) (args (Seq Nat)) (b Nat) (k Nat)) (Old CodeVal)
				(let* ((sp (seq-len args)) (w '(tWord w64)) (c `(tCode ,(fe-S0))) (z '(wordV 0)) (e '(codeV (vCode CNil))))
					`(old ,k (pair (wordV ,sp) (pair (wordV 0) (pair (wordV 0) (pair (wordV 0) nil))))
						(pair ,(r34-row (fe-hOS) w sp `(wordV ,(r34-arg m args)) z k)
							(pair ,(r34-row (fe-hK) w 0 z z k)
								(pair ,(r34-row (fe-hN) w 0 z z k)
									(pair ,(r34-row (fe-hB) w 0 z z k)
										(pair ,(r34-row (fe-hF) w 0 z z k)
											(pair ,(r34-row (fe-hU) w 0 z z k)
												(pair ,(r34-row (fe-hC1) c 0 e e k)
													(pair ,(r34-row (fe-hC2) c 0 e e k)
														(pair ,(r34-row (fe-hBT) w 1 `(wordV ,b) z k) nil))))))))))))
			# the data if it fits, else none: `to_bytes (r34-mem M) = r34_mem M`
			(define-fn (r34-mem (m Module)) (List Nat) (if (fits m) (seq-list (mod-data m)) 'Nil))
			# `u100000000`, 65536 pages
			(define-fn (r34-hmax) Nat 4294967296)
			(define-fn (r34-data (m Module) (args (Seq Nat)) (b Nat) (k Nat)) (Data CodeVal)
				`(data ,(r34-tabs m args b k) (pair (heap ,(fe-hM) ,(fe-hz m) ,(r34-hmax) ,(r34-mem m)) nil))))))
