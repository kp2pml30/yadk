# The compiler end to end: `p4c_compile (r34_blocks M) (r34_data M Args B K)`, frontend, data and backend

(define-library (SX cc top compile)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (SX cc base) (SX cc yair) (SX cc fe wasm) (SX cc fe tmpl)
		(SX cc fe front) (SX cc fe walk) (SX cc top data) (SX cc bk image) (SX cc bk cv))
	(export sx-top-compile cv-eq r34-compile)
	(begin
		(define-sx sx-top-compile (sx-fe-walk sx-top-data sx-cc-bk-cv)
			# `err` also where the worklist's fuel runs out, which its bound rules out
			(define-fn (r34-compile (m Module) (args (Seq Nat)) (b Nat) (k Nat)) Out
				(match (r34-blocks m)
					(('Some l) (c-p4c-compile cv-eq l (r34-data m args b k)))
					('None 'err))))))
