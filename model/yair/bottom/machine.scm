(define-library (model yair bottom machine)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom int) F) model/yair/bottom/int:)
		(prefix (only (model yair bottom code_ptr) F) model/yair/bottom/code_ptr:)
		(prefix (only (model yair bottom linux_amd64) F) model/yair/bottom/linux_amd64:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/machine"))
		(import-unit F model/yair/bottom/int:F)
		(import-unit F model/yair/bottom/code_ptr:F)
		(import-unit F model/yair/bottom/linux_amd64:F)
		(def F yb_const ((N X class)) class #"pr mz (pr mz (pr N X))")
		(def F yb_addr ((B class)) class #"pr mz (pr u1 B)")
		(def F yb_let ((X F K class)) class #"pr (Tb1 u2) (pr X (pr F K))")
		(def F yb_do ((F K class)) class #"pr (Tb0 (Tb1 u1)) (pr F K)")
		(def F yb_branch ((C K J class)) class #"pr (Tb1 (Tb1 u1)) (pr C (pr K J))")
		(def F yb_jump ((B A class)) class #"pr u8 (pr B A)")
		(def F yb_jumpInd ((V A class)) class #"pr (Tb1 u4) (pr V A)")
		(def F yb_core ((P L F G V class) (dummy n x b s k w set)) wff
			#"E. n E. x (F = yb_const n x /\ (yb_bits n x /\ V = pr (yb_bv n) x)) \/ E. b E. s E. k E. w (F = yb_addr b /\ ((pr b (pr s k) e. P /\ pr b w e. L) /\ V = pr (yb_code s) w))")
		(def F yb_op ((P L F G M V M2 E class)) wff
			#"(yb_core P L F G V \/ yb_int F G V \/ code_ptr_op P L F G V) /\ (M2 = M /\ E = mz) \/ mem_raw_op F G M V M2 /\ E = mz \/ linux_amd64_op F G M V M2 E")
		(def F yb_args ((G A class) (dummy i v x set)) class #"relationClass i v (E. x (pr i x e. A /\ pr x v e. G))")
		(def F yb_argsOk ((G A class) (dummy i x y v set)) wff
			#"A. i A. x (pr i x e. A -> E. v pr x v e. G) /\ A. i A. x A. y (pr i x e. A -> pr i y e. A -> x = y)")
		(def F yb_types ((G class) (dummy i t x set)) class #"relationClass i t (E. x yb_at G i t x)")
		(def F yb_state ((M G K class)) class #"pr M (pr G K)")
		(def F yb_step ((P L class) (dummy s t m g k e r x f j i v n c a b w set)) class
			#"relationClass s t (E. m E. g E. k E. e E. r ((s = yb_state m g k /\ t = pr e r) /\ (E. x E. f E. j E. v E. n (yb_op P L f g m v n e /\ (k = yb_let x f j /\ (~ v = mz /\ r = yb_state n (yb_set g x v) j) \/ k = yb_do f j /\ (v = mz /\ r = yb_state n g j))) \/ E. c E. w (k = linux_amd64_exit c /\ (yb_at g c (yb_bv u40) w /\ (e = linux_amd64_exitEvent w /\ r = mz))) \/ e = mz /\ (E. c E. i E. j (k = yb_branch c i j /\ (yb_at g c (yb_bv u1) u1 /\ r = yb_state m g i \/ yb_at g c (yb_bv u1) mz /\ r = yb_state m g j)) \/ E. a E. j ((yb_argsOk g a /\ r = yb_state m (yb_args g a) j) /\ (E. b (k = yb_jump b a /\ pr b (pr (yb_types (yb_args g a)) j) e. P) \/ E. c E. w (k = yb_jumpInd c a /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j))))))))")
		(def F yb_start ((P class) (dummy s k set)) class #"{s | E. k (pr mz (pr mz k) e. P /\ s = yb_state mz mz k)}")
		(def F yb_traces ((P class) (dummy h l set)) class
			#"{h | E. l (yb_layout P l /\ h ec. traces (yb_start P) (yb_step P l))}")))
