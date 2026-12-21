# The compiler end to end: `p4c_compile (r34_blocks M) (r34_data M Args B K)`, frontend, data and backend

(define-library (bootstrap sx-compiler src top compile)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src fe wasm) (bootstrap sx-compiler src fe tmpl)
		(bootstrap sx-compiler src fe front) (bootstrap sx-compiler src fe walk) (bootstrap sx-compiler src top data) (bootstrap sx-compiler src bk image) (bootstrap sx-compiler src bk cv))
	(export sx-top-compile cv-eq r34-compile)
	(begin
		(define-sx sx-top-compile (sx-fe-walk sx-top-data sx-cc-bk-cv)
			# `err` also where the worklist's fuel runs out, which its bound rules out
			(define-fn (r34-compile (m Module) (args (Seq Nat)) (b Nat) (k Nat)) Out
				(match (r34-blocks m)
					(('Some l) (c-p4c-compile cv-eq l (r34-data m args b k)))
					('None 'err))))))
