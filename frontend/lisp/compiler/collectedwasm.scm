# The compiler of the Lisp to WASM files with a collector
(define-library (frontend lisp compiler collectedwasm)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp compiler wasm) F) frontend/lisp/compiler/wasm:)
		(prefix (only (backend collector proof wasmroom) F) backend/collector/proof/wasmroom:)
		(prefix (only (backend wasm proof export image) F) backend/wasm/proof/export/image:)
		(prefix (only (model yair bottom low) F) model/yair/bottom/low:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/collectedwasm"))
		(import-unit F frontend/lisp/compiler/wasm:F)
		(import-unit F backend/collector/proof/wasmroom:F)
		(import-unit F backend/wasm/proof/export/image:F)
		(import-unit F model/yair/bottom/low:F)

		(def F lcc_collectedWasm ((dummy p o b set)) class
			#"relationClass p o (sx_isList sxt_OBlock p /\ E. b (cg_program cgc_wasm p = sx_Some b /\ bw_image b = sx_Some o))")
		(def F lcc_wasmLow ((dummy b o set)) wff
			#"A. b A. o (sx_isList sxt_BBlock b /\ bw_image b = sx_Some o -> refines (wasm_traces (sxd_bytes o)) (yb_lowTraces u100000 (sxd_prog b)))")
		(theorem F lcvLowAt ((bound b o set))
			#"lcc_wasmLow -> sx_isList sxt_BBlock b /\ bw_image b = sx_Some o -> refines (wasm_traces (sxd_bytes o)) (yb_lowTraces u100000 (sxd_prog b))"
			'(Lsyl (!! eal o) (!! eal b)))
		(def F local lcvCollected ((P O class) (dummy b set)) wff #"sx_isList sxt_OBlock P /\ E. b (cg_program cgc_wasm P = sx_Some b /\ bw_image b = sx_Some O)")
		(theorem F lcvCollectedOf ((P O class) (bound b set))
			#"lcvCollected P O -> sx_isList sxt_OBlock P /\ E. b (cg_program cgc_wasm P = sx_Some b /\ bw_image b = sx_Some O)" 'Lid)
		(theorem F lcvDoes ((P class) (bound o set))
			#"lcvCollected P o /\ lcc_wasmLow -> refines (wasm_traces (sxd_bytes o)) (yo_traces (yod_prog P))"
			(open '(Lsyl anr (Lsyl (!! lcvCollectedOf b) anl))
				(list '(b)
					(let ((lowered `(Lsyl cgc_lowerWasm (iand (Lsyl (Lsyl anl (!! lcvCollectedOf b)) (Lsyl anl anl)) ,(fst 'anr)))))
						`(sylc refines_trans
							(Lmpd (iand ,(fst lowered) ,(snd 'anr)) (Lsyl (!! lcvLowAt b o) (Lsyl anr anl)))
							,(snd lowered))))))
		# `cg_program` has too many dummies for a congruence, so what a pair of the relation has is about sets that are equal to its own
		(theorem F lcvRelated ((n v set) (bound a b p set) (P (wff a b)) (q wff) (h #"a =s n -> b =s v -> P -> q"))
			#"iterEdge n v (relationClass a b P) -> q"
			'(!! eex p @ Lmpd (Lsyl (bi1i relationBit) anr) @ Lsyl
				(Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ Lmpd anrr @ Lmpd
					(anrd @ sylc opInject anrl anl) (Lsyl h (anld @ sylc opInject anrl anl)))
				anl))
		(theorem F lcvPairC ((A B C D class))
			#"A = B /\ C = D -> (refines (wasm_traces (sxd_bytes A)) (yo_traces (yod_prog C)) <-> refines (wasm_traces (sxd_bytes B)) (yo_traces (yod_prog D)))" (proof (by congr)))
		(theorem F lcvPair ((n v set))
			#"pr n v e. lcc_collectedWasm -> lcc_wasmLow -> refines (wasm_traces (sxd_bytes v)) (yo_traces (yod_prog n))"
			`(Lsyl
				(!! lcvRelated p o p1
					(exp (exp (exp (mpbid (Lsyl lcvPairC (iand (Lsyl ,(eqs 'anr) (Lsyl anl anl)) (Lsyl ,(eqs 'anl) (Lsyl anl anl))))
						(Lsyl (!! lcvDoes o) (iand (Lsyl anr anl) anr)))))))
				(bi1i (ax_mp xEdge bicom))))
		(theorem F pub lcc_collectedMakesWasm () #"lcc_wasmLow -> lcc_makesWasm lcc_collectedWasm" '(!! iald p (!! iald o (Lcom12 lcvPair))))
		(theorem F pub lcc_collectedWasmBy ((L class)) #"lcc_lowersWasip1 L -> lcc_wasmLow -> lm_wasmCorrect (lcc_compiler L lcc_collectedWasm)"
			'(exp (Lmpd (Lsyl lcc_collectedMakesWasm anr) (Lsyl lcc_wasmCorrect anl))))))
