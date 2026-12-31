(define-library (backend baseline proof raw-elf-partial)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair raw bodies) stated)
		(prefix (only (backend amd64-baseline proof letwide) F) backend/amd64-baseline/proof/letwide:)
		(prefix (only (backend baseline proof raw-elf-partiallet) F) backend/baseline/proof/raw-elf-partiallet:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-partial"))
		(import-unit F backend/baseline/proof/raw-elf-partiallet:F)
		(import-unit F backend/amd64-baseline/proof/letwide:F)
		(define cat string-append)
		(define (sym prefix name) (string->symbol (cat prefix name)))

		# The signed instructions take the width H before the two names. The raw op uses just the names
		(define (row F name raw three tag)
			(define op (cat "(sx_b" name (if three " H Y B)" " Y B)")))
			(define syntax (if three `(sxn_syl3 ,(sym "sx_isBOp_b" name) anl anrl anrr) `(sylc ,(sym "sx_isBOp_b" name) anl anr)))
			(define places (cat "(bl_after S X " op ")"))
			(define widths (cat "(sx_Cons (sx_bind X (ab_ty " op " D)) D)"))
			(define body (cat "i = yb_let (natv X) (sxd_op " op ") b"))
			(define code (cat "rbe_Code W V L Ls Z b " places " " widths " J"))
			(define safety
				(cat #"G ∧ (related (ym_step W L M) s u ∧ (rbe_falseFx W L (yb_" raw #" (natv Y) (natv B)) g d v h ∧ "
					#"u = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) h) c u1 t n b)) → ¬ ym_wrong u"))
			(define child
				(cat #"(G ∧ (((related (ym_step W L M) s u ∧ ((s = ym_state g d c e t n i ∧ " body
					#") ∧ rbe_intFx (yb_" raw #" (natv Y) (natv B)) g d v h)) ∧ "
					#"(u = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) h) c e t n b ∧ " code
					#")) ∧ (abl_regsOk " places #" ∧ (sx_isList sxt_Bind " widths #" ∧ abl_widths " widths
					#" (yb_set g (natv X) v))))) ∧ (abl_now N V Ls (sx_arg1 " places #") (yb_set g (natv X) v) M r k ∧ "
					#"(abl_set N V Ls sx_Nil k ∧ (pNat p ∧ p = x_addr J))) → abl_go N C p r k"))
			(stated F 'pub (sym "rbe_cut" name)
				(list '(G wff) (if three '(W L M N C V Ls Z I J S D X H Y B class) '(W L M N C V Ls Z I J S D X Y B class))
					'(s u g d c e t n i b R K set) '(bound x v h r k p q y set)
					'(hs #"G → s = ym_state g d c e t n i ∧ related (ym_step W L M) s u")
					(list 'hi (cat #"G → " body #" ∧ rbe_name X"))
					(if three '(hty #"G → sx_isNat H ∧ (sx_isNat Y ∧ sx_isNat B)") '(hty #"G → sx_isNat Y ∧ sx_isNat B"))
					(list 'hfit (cat #"G → ab_fits_op " op " Z D = sx_True"))
					(list 'hc (cat #"G → rbe_Chunk V Ls I (bl_op S " op #") J ∧ " code))
					'(hr #"G → abl_regsOk S ∧ abl_now N V Ls (sx_arg1 S) g M R K")
					'(hw #"G → sx_isList sxt_Bind D ∧ abl_widths D g")
					'(hf #"G → abl_set N V Ls sx_Nil K") (list 'hsafe safety) (list 'hchild child))
				#"G → abl_go N C (x_addr I) R K"
				(list (list 'decode (cat "sxd_op " op " = pr u1 (pr " tag " (pr (natv Y) (natv B)))") (sym "sxd_op" name))
					`(!! rbe_cutPartial x v h r k p q y decode ,syntax hs hi hty hfit hc hr hw hf hsafe
						,(sym "abl_named" name) ,(sym "abl_let" name) hchild))))
		(define F (fold (λ (F args) (apply row (cons F args))) F
			'(("Divu" "divu" #f "(Tb1 u4)")
				("Remu" "remu" #f "(Tb0 (Tb1 u2))")
				("Divs" "divs" #t "(Tb0 (Tb1 u4))")
				("Rems" "rems" #t "(Tb1 (Tb1 u4))"))))
	))
