# The backend for big programs (`fast.scm`) at the code values' equality, which `bridge/fast` proves equal to `p4c-compile-cv`.
# `ya-prove sx` runs the latter: its evaluator proves each call once, so there the old functions are the faster ones

(define-library (bootstrap sx-compiler src bk fastcv)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx-compiler src fe tmpl) (bootstrap sx-compiler src bk cv) (bootstrap sx-compiler src bk fast))
	(export sx-cc-bk-fastcv p4f-compile-cv)
	(begin
		(define-sx sx-cc-bk-fastcv (sx-cc-bk-cv sx-cc-bk-fast)
			(define-fn (p4f-compile-cv (l (IrList (Block CodeVal))) (d (Data CodeVal))) Out
				(c-p4f-compile cv-eq l d)))))
