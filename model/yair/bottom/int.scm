(define-library (model yair bottom int)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom value) F) model/yair/bottom/value:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/int"))
		(import-unit F model/yair/bottom/value:F)
		(def F yb_add ((A B class)) class #"pr u1 (pr mz (pr A B))")
		(def F yb_sub ((A B class)) class #"pr u1 (pr u1 (pr A B))")
		(def F yb_eq ((A B class)) class #"pr u1 (pr u2 (pr A B))")
		(def F yb_ltu ((A B class)) class #"pr u1 (pr (Tb1 u1) (pr A B))")
		(def F yb_zext ((N A class)) class #"pr u1 (pr u4 (pr N A))")
		(def F yb_trunc ((N A class)) class #"pr u1 (pr (Tb1 u2) (pr N A))")
		(def F yb_shl ((K A class)) class #"pr u1 (pr (Tb0 (Tb1 u1)) (pr K A))")
		(def F yb_lshr ((K A class)) class #"pr u1 (pr (Tb1 (Tb1 u1)) (pr K A))")
		(def F yb_int2 ((F G N Z class) (dummy a b w x y set)) wff
			#"E. a E. b E. w E. x E. y ((yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ (F = yb_add a b /\ (N = w /\ paRem (pAdd x y) (pow2 w) Z) \/ F = yb_sub a b /\ (N = w /\ paRem (pAdd Z y) (pow2 w) x) \/ F = yb_eq a b /\ (N = u1 /\ (x = y /\ Z = u1 \/ ~ x = y /\ Z = mz)) \/ F = yb_ltu a b /\ (N = u1 /\ (paLT x y /\ Z = u1 \/ ~ paLT x y /\ Z = mz))))")
		(def F yb_int1 ((F G N Z class) (dummy a k w x set)) wff
			#"E. a E. k E. w E. x (yb_at G a (yb_bv w) x /\ (F = yb_zext k a /\ (N = k /\ ~ paLT k w /\ Z = x) \/ F = yb_trunc k a /\ (N = k /\ ~ paLT w k /\ paRem x (pow2 k) Z) \/ F = yb_shl k a /\ (N = w /\ paRem (pMul x (pow2 k)) (pow2 w) Z) \/ F = yb_lshr k a /\ (N = w /\ word_div x (pow2 k) Z)))")
		(def F yb_int ((F G V class) (dummy n z set)) wff
			#"E. n E. z (V = pr (yb_bv n) z /\ yb_bits n z /\ (yb_int2 F G n z \/ yb_int1 F G n z))")))
