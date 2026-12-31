(define-library (backend baseline proof raw-elf-alu)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair raw bodies) stated)
		(prefix (only (backend baseline proof raw-elf-intlet) F) backend/baseline/proof/raw-elf-intlet:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-alu"))
		(import-unit F backend/baseline/proof/raw-elf-intlet:F)
		(define cat string-append)
		(define (sym prefix name) (string->symbol (cat prefix name)))

		# The four inner tags that admit a wrong integer successor
		(define (exclude tag n bad)
			(let ((eq (cat tag " = " bad)) (clash (sym "eq" n)))
				(list (list clash (cat eq #" → ¬ T.") '(by cases))
					(list (sym "ne" n) (cat #"¬ " eq) `(by taut ,clash)))))

		(define (row F name raw tag set)
			(define op (cat "(sx_b" name " H Y B)"))
			(define places (cat "(bl_after S X " op ")"))
			(define widths (cat "(sx_Cons (sx_bind X (ab_ty " op " D)) D)"))
			(define body (cat "i = yb_let (natv X) (sxd_op " op ") b"))
			(define code (cat "rbe_Code W V L Ls Z b " places " " widths " J"))
			(define child
				(cat #"(G ∧ (((related (ym_step W L M) s u ∧ ((s = ym_state g d c e t n i ∧ " body
					#") ∧ rbe_intFx (yb_" raw #" (natv Y) (natv B)) g d v h)) ∧ "
					#"(u = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) h) c e t n b ∧ " code
					#")) ∧ (abl_regsOk " places #" ∧ (sx_isList sxt_Bind " widths #" ∧ abl_widths " widths
					#" (yb_set g (natv X) v))))) ∧ (abl_now N V Ls (sx_arg1 " places #") (yb_set g (natv X) v) M r k ∧ "
					#"(abl_set N V Ls sx_Nil k ∧ (pNat p ∧ p = x_addr J))) → abl_go N C p r k"))
			(stated F 'pub (sym "rbe_cut" name)
				(list '(G wff) '(W L M N C V Ls Z I J S D X H Y B class) '(s u g d c e t n i b R K set) '(bound x v h r k p q y set)
					'(hs #"G → s = ym_state g d c e t n i ∧ related (ym_step W L M) s u")
					(list 'hi (cat #"G → " body #" ∧ rbe_name X"))
					'(hty #"G → sx_isNat H ∧ (sx_isNat Y ∧ sx_isNat B)")
					(list 'hfit (cat #"G → ab_fits_op " op " Z D = sx_True"))
					(list 'hc (cat #"G → rbe_Chunk V Ls I (bl_op S " op #") J ∧ " code))
					'(hr #"G → abl_regsOk S ∧ abl_now N V Ls (sx_arg1 S) g M R K")
					'(hw #"G → sx_isList sxt_Bind D ∧ abl_widths D g")
					'(hf #"G → abl_set N V Ls sx_Nil K") (list 'hchild child))
				#"G → abl_go N C (x_addr I) R K"
				(append (exclude tag "9" "Tb1 u4") (exclude tag "10" "Tb0 (Tb1 u2)")
					(exclude tag "18" "Tb0 (Tb1 u4)") (exclude tag "19" "Tb1 (Tb1 u4)")
					(list (list 'decode (cat "sxd_op " op " = pr u1 (pr " tag " (pr (natv Y) (natv B)))") (sym "sxd_op" name))
						`(!! rbe_cutInt x v h r k p q y ,set ne9 ne10 ne18 ne19 decode
							(sxn_syl3 ,(sym "sx_isBOp_b" name) anl anrl anrr) hs hi hty hfit hc hr hw hf
							,(sym "abl_named" name) ,(sym "abl_let" name) hchild)))))
		(define F (fold (λ (F args) (apply row (cons F args))) F
			'(("Add" "add" "mz" yi_set0) ("Sub" "sub" "u1" yi_set1) ("Mul" "mul" "u8" (yc_nat_set tu8)))))
	))
