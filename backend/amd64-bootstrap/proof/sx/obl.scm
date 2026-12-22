# The code obligation's objects for an image of `ab_image`: the backend relation, the layout, the code map, the types at a site
(define-library (backend amd64-bootstrap proof sx obl)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64-bootstrap proof sx oat) F) backend/amd64-bootstrap/proof/sx/oat:)
		(prefix (only (backend amd64-bootstrap proof export sites) F) backend/amd64-bootstrap/proof/export/sites:)
		(prefix (only (backend amd64-bootstrap proof sx split) F) backend/amd64-bootstrap/proof/sx/split:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/obl"))
		(import-unit F backend/amd64-bootstrap/proof/sx/oat:F)
		(import-unit F backend/amd64-bootstrap/proof/export/sites:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/split:F)
		(def F pub abs_B ((dummy p x b o set)) class
			#"relationClass p x (E. b E. o ((sx_isList sxt_BBlock b /\ ab_image b = sx_Some o) /\ (p = sxd_prog b /\ x = sxd_bytes o)))")
		(def F pub abs_tyOf ((E class) (dummy y v x set)) class
			#"relationClass y v (E. x ((sx_isNat x /\ ab_has E x = sx_True) /\ (y = natv x /\ v = sxd_ty (ab_tlook E x))))")
		(def F pub abs_Lof ((B class) (dummy i w k h set)) class
			#"relationClass i w (E. k E. h ((sx_isNat k /\ natv k = i) /\ (pr i h e. sxd_elems B /\ w = x_addr (pAdd (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))) (natv (list_len (ab_blocks (list_take B k) sx_noLabel)))))))")
		(def F pub abs_Cof ((B class) (dummy j r s a z set)) class
			#"relationClass j r (E. s E. a E. z (ab_all_sites B B (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))))))))))))))))) = list_append a (sx_Cons s z) /\ (j = sxd_term (sx_arg1 s) /\ r = pr (abs_tyOf (sx_arg3 s)) (pr (natv (sx_arg2 s)) (natv (ab_first_len (sx_arg1 s)))))))")))
