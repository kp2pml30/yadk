# The pass to the bottom: a program without objects is one as it is, of the others the theorem of the lowering says it
(define-library (bootstrap yair-compiler lower)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx-compiler top result) tr sym mp*)
		(prefix (only (bootstrap yair-compiler export-bottom) F) bootstrap/yair-compiler/export-bottom:)
		(prefix (only (frontend yair text means) F) frontend/yair/text/means:)
		(prefix (only (backend object proof correct) F) backend/object/proof/correct:)
		(prefix (only (bootstrap sx-compiler top result) F) bootstrap/sx-compiler/top/result:))
	(export F)
	(begin
		(define F (unit "bootstrap/yair-compiler/lower"))
		(import-unit F bootstrap/yair-compiler/export-bottom:F)
		(import-unit F frontend/yair/text/means:F)
		(import-unit F backend/object/proof/correct:F)
		(import-unit F bootstrap/sx-compiler/top/result:F)

		(theorem F local ycl_bottomEq ((A B class)) #"A = B -> yb_traces A = yb_traces B" '(:steps (by congr)))
		(theorem F local ycl_objectEq ((A B class)) #"A = B -> yo_traces A = yo_traces B" '(:steps (by congr)))
		(theorem F local ycl_someEq ((A B class)) #"A = B -> (sx_head A = sym_Some <-> sx_head B = sym_Some)" '(Lsyl Teqeq1 sx_headEq))
		(theorem F local ycl_argEq ((A B class)) #"A = B -> sx_arg1 A = sx_arg1 B" '(:steps (by congr)))
		(theorem F local ycl_tracesEq ((P Q class)) #"P = Q -> yt_traces P = yt_traces Q"
			'(Lmpd (Lsyl ycl_objectEq sxb_spEq)
				(sylc ws_ifEq (Lsyl ycl_someEq yt_bottomEq) (Lsyl ycl_bottomEq (Lsyl sxb_spEq (Lsyl ycl_argEq yt_bottomEq))))))
		(theorem F local ycl_refCg ((T A B class)) #"A = B -> (refines T A <-> refines T B)" '(:steps (by congr)))
		(theorem F pub ycl_lower ((P Q class))
			#"sx_isList sxt_OBlock P -> yc_lower P = sx_Some Q -> sx_isList sxt_BBlock Q /\ refines (yb_traces (sxd_prog Q)) (yt_traces P)"
			(lets ((typed '(Lsyl anl anl)) (out (λ (branch) (tr (sym branch) '(Lsyl anr anl))))
					(same `(Lsyl sx_Some_inj1 ,(out '(Lsyl ws_ifT anr)))) (lowered (mp* 'obl_lower typed (out '(Lsyl ws_ifF anr)))))
				`(exp (casesd
					(exp (iand (mpbid (Lsyl sx_indCong ,same) (Lsyl sx_isList_elE (sylc sxce_someTy (Lsyl yt_bottomTy ,typed) anr)))
						(mpbid (Lsyl ycl_refCg ,(tr `(Lsyl ycl_bottomEq (Lsyl sxb_spEq ,(sym same))) (sym '(Lsyl ws_ifT anr)))) (La1i refines_id))))
					(exp (iand (Lsyl anl ,lowered) (mpbid (Lsyl ycl_refCg ,(sym '(Lsyl ws_ifF anr))) (Lsyl anr ,lowered))))))))))
