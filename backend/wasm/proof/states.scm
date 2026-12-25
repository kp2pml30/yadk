# What the relation says of a state of the module
(define-library (backend wasm proof states)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) pth named)
		(prefix (only (backend wasm proof goals) F) backend/wasm/proof/goals:)
		(prefix (only (backend wasm proof blocks) F) backend/wasm/proof/blocks:)
		(prefix (only (backend wasm proof does) F) backend/wasm/proof/does:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/states"))
		(import-unit F backend/wasm/proof/goals:F)
		(import-unit F backend/wasm/proof/blocks:F)
		(import-unit F backend/wasm/proof/does:F)

		(theorem F bwd_nextBit ((A class) (x set)) #"x ec. ms A <-> x ec. A \/ x = A" (named '(!! mBeta y (oreqd ws_elCong bEqSet1))))
		(theorem F bwd_inNext ((A class) (x set)) #"x = A -> x ec. ms A" '(mpbird (La1i bwd_nextBit) (orrd Lid)))
		(theorem F bwd_lenVec ((R class) (x set) (bound n set)) "x ec. w32_len R -> w32_vec R"
			'(!! opsUse n (bi1i (!! ws_lenAt n)) (Lsyl w32ex_vecOf (Lsyl anl anr))))
		(theorem F pub bwd_labelsAre ((R class)) "bwd_labels R -> w32_vec R"
			(named `(!! eex j (Lsyl (!! bwd_lenVec n) (mpbid (Lsyl tagElt ,(pth 'anl 'anr)) (La1i (ax_mp mEqId bwd_inNext)))))))
		(theorem F pub bwd_goodOf ((M P F B S L G R class))
			#"bwd_ofImage M P F /\ ((bwd_mem B S /\ bwd_locals L G) /\ bwd_labels R) -> bwd_good M F B L R"
			(named `(iand (iand (Lsyl bwd_imageSmall anl) ,(pth 'anr 'anl 'anl 'anl 'anl))
				(iand ,(pth 'anr 'anl 'anr 'anl 'anl) (Lsyl bwd_labelsAre ,(pth 'anr 'anr))))))
	))
