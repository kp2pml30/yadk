# Transpiled once from R2.3.2-hello/source/runStdout.mm1 at ef2e09789300; this is the source
(define-library (example hello source runStdout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello source fullReturn) F) example/hello/source/fullReturn:)
		(prefix (only (example hello source hello) F) example/hello/source/hello:))
	(export F)
	(begin
		(define F (unit "example/hello/source/runStdout"))
		(import-unit F example/hello/source/fullReturn:F)
		(import-unit F example/hello/source/hello:F)
		(theorem F pub out_callResponse ((bound x t set) (s h a n tr set) (B R D class) (K (wff x t)))
			#"src_write s h a n tr B R D x t K -> sys_response B n R D"
			'(!! src_writeElim e x t @ Lsyl anllr an3l))
		(theorem F pub out_helloCountStdout ((s h z n o tr set) (D class))
			#"n = img_12 -> fix_helloRun s h z n o tr img_12 D -> D = img_hello"
			'(exp @ sylc out_helloFullReturn anl (Lsyl (!! out_callResponse x t) anr)))
		(theorem F out_returns ((G wff) (D F H J L class) (hd #"G -> D = H") (hf #"G -> F = J"))
			#"G -> (D = H /\ F = J /\ out_join D L F = bytes_cat H L J)"
			'(iand (iand hd hf) (out_joinCong hd (La1i mEqId) hf)))
		(theorem F pub out_twoCountsStdout ((s h z f u o tr set) (D F class))
			#"f = img_5 -> fix_twoRun s h z f u o tr img_5 D img_5 F -> (D = img_head /\ F = img_tail /\ out_join D img_5 F = bytes_cat img_head img_5 img_tail)"
			(with-dummies (aux1 aux2)
				'(exp @ out_returns (sylc out_headFullReturn anl (Lsyl (!! out_callResponse x t) anr))
					(sylc out_tailFullReturn anl (Lsyl (!! fix_cont x t (!! out_callResponse y q)) anr)))))))
