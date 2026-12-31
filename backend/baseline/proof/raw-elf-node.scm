(define-library (backend baseline proof raw-elf-node)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-code) F) backend/baseline/proof/raw-elf-code:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-node"))
		(import-unit F backend/baseline/proof/raw-elf-code:F)

		(theorem F pub rbe_nodeSet ((K S D I class) (k #"is_set K") (s #"is_set S") (d #"is_set D") (i #"is_set I"))
			#"is_set (rbe_node K S D I)" '(xSetP k (xSetP s (xSetP d i))))
		(theorem F pub rbe_nodeInj ((K S D I class) (a b c j set) (k #"is_set K") (s #"is_set S") (d #"is_set D") (i #"is_set I"))
			#"rbe_node a b c j = rbe_node K S D I → (a = K ∧ b = S) ∧ (c = D ∧ j = I)"
			(let* ((p '(xInjD xSetS (xSetP xSetS (xSetP xSetS xSetS)) k (xSetP s (xSetP d i)) Lid))
					(q `(xInjD xSetS (xSetP xSetS xSetS) s (xSetP d i) (Lsyl anr ,p))))
				`(iand (iand (Lsyl anl ,p) (Lsyl anl ,q)) (xInjD xSetS xSetS d i (Lsyl anr ,q)))))

		(def F rbe_Derived ((W E L Ls Z class) (dummy x set)) class #"{x | sx_ind (rbe_Rules W E L Ls Z) x}")
		(theorem F pub rbe_derivedAt ((W E L Ls Z K S D I class))
			#"rbe_node K S D I ∈ rbe_Derived W E L Ls Z ↔ rbe_Code W E L Ls Z K S D I"
			'(ibii (!! sx_abE x v sx_indCong) (sylc (!! sx_abI x v sx_indCong) sx_indSet Lid)))
	))
