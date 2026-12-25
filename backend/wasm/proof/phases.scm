# The end of the boot: without data and without a start function, the request for `_start` enters function 3
(define-library (backend wasm proof phases)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at pth pS named)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (model wasm wasm32 example hi_program) hi-exports)
		(only (backend wasm proof exports) export-sets)
		(only (backend wasm proof valtac) puts)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof segments) F) backend/wasm/proof/segments:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/phases"))
		(import-unit F backend/wasm/proof/segments:F)
		(define start (cadr (cadr hi-exports)))
		(define three (w32ex-nset 3))

		# -- The request

		(theorem F bwd_startAt ((i j set)) "w32_hasAt bwd_exports j (w32_export wp1_start mz i) -> i = wb_3"
			(let ((both `(Lsyl bwd_hasOne (iand (La1i (w32ex_vecOf ,(w32ex-vecSeq export-sets)))
					(iand (mpbid (Lsyl congr_w32_hasAt ,(eqs same 'bwv_onlyStart same)) Lid) (La1i bwv_expStart))))))
				(nth (parts-eq both (list start Z V) (list start Z three)) 2)))
		(theorem F bwd_requestIs ((r set)) "w32_resolveRequest bwd_exports wp1_request r -> r = w32_request wb_3 mz"
			(named `(ax_mp tru (exp ,(alts
				`(sylc absurd (La1i (xPairNe ,Z)) ,(pth 'anr 'anl))
				(ex '(n1 a1 i1 j1)
					(let ((parts (parts-eq (item 'anr 0 3) (list Z start Z) (list Z V V))))
						`(mEqTrd ,(item 'anr 2 3) ,(tuple-eq same
							`(Lsyl bwd_startAt (mpbird (Lsyl congr_w32_hasAt ,(eqs same same (tuple-eq (nth parts 1) same same))) ,(item 'anr 1 3)))
							`(opsSym ,(nth parts 2)))))))))))

		# -- The invocation

		(define absent `(La1i (xPairNe ,Z)))
		(theorem F bwd_startIs ((M G T class)) "w32_bootInvoke M bwd_exports mz wp1_request G T -> w32_invoke M wb_3 mz G w32_afterRequest u1 T"
			(named `(ax_mp tru (exp ,(ex '(r1)
				(let ((is `(mEqTrd (opsSym anl) ,(pth 'anr 'anl))))
					# with only the equation of r1 in the context
					`(Lmpd ,rest (Lsyl (eord
						(!! opsElim i1 (!! opsElim f1 (exp (sylc absurd ,absent (opsSym ,(pth 'anr 'anl 'anl))))))
						(exp (Lmpd ,(pth 'anr 'anr) (Lsyl (eord
							(exp (sylc absurd ,absent ,is))
							(!! opsElim i1 (!! opsElim a2 (exp
								,(let ((parts (parts-eq is (list Z three Z) (list Z V V))))
									`(mpbird (Lsyl congr_w32_invoke ,(eqs same (nth parts 1) (nth parts 2) same same same same)) ,(pth 'anr 'anr))))))) anl)))) (Lsyl bwd_requestIs ,first)))))))))
		(theorem F bwd_startI ((M G T class)) "w32_invoke M wb_3 mz G w32_afterRequest u1 T -> w32_bootInvoke M bwd_exports mz wp1_request G T"
			(named (puts `((r1 (La1i (ax_mp ,three bwv_requestSet))))
				(λ (lf _) `(iand ,(lf '(w32_resolveRequest V V r1) `(La1i (ax_mp (iani ,three bwv_expStart) bwv_modResolve)))
					(orrd (iand ,same (orrd ,(puts `((i1 (La1i ,three)) (a1 (La1i ,Z)))
						(λ (lf _) (lf '(and (= V (w32_request i1 a1)) (w32_invoke V i1 a1 V V V V)) `(iand anr anl))))))))))))

		# -- The data phase

		(define module "M = w32_module y f t m v l d x mz")
		(define nine (list V V V V V V V V V))
		(theorem F bwd_dataEnds ((M E T class) (q g y f t m v l d x set))
			(string-append module #" /\ w32_bootDataStep M q g mz E T -> E = mz /\ w32_bootInvoke M x mz q g T")
			(named (alts
				(ex '(y1 f1 t1 m1 v1 l1 d1 x1 a1)
					(let ((parts (parts-eq `(mEqTrd (opsSym ,(item 'anr 2 4)) anl) nine (list V V V V V V V V Z))))
						`(iand ,(item 'anr 1 4) (mpbid (Lsyl congr_w32_bootInvoke ,(eqs same (nth parts 7) (nth parts 8) same same same)) ,(item 'anr 3 4)))))
				(ex '(b1 t1 v1 i1 n1 h1 c1) `(Lsyl (!! bwd_noHead k1 k2) ,(item 'anr 2 5))))))
		(theorem F bwd_dataEndsI ((M T class) (q g y f t m v l d x set))
			(string-append module #" /\ w32_bootInvoke M x mz q g T -> w32_bootDataStep M q g mz mz T")
			(named `(orld ,(puts `((y1 (La1i ,V)) (f1 (La1i ,V)) (t1 (La1i ,V)) (m1 (La1i ,V)) (v1 (La1i ,V)) (l1 (La1i ,V)) (d1 (La1i ,V)) (x1 (La1i ,V)) (a1 (La1i ,Z)))
				(λ (lf _) (lf '(and (and V (= V (w32_module y1 f1 t1 m1 v1 l1 d1 x1 a1))) (w32_bootInvoke V x1 a1 V V V))
					`(iand (iand (iand ,same ,same) anl) anr)))))))
	))
