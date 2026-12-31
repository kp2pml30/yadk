(define-library (backend baseline proof raw-elf-total)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair raw bodies) stated)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-baseline proof letwide) F) backend/amd64-baseline/proof/letwide:)
		(prefix (only (backend baseline proof raw-elf-intlet) F) backend/baseline/proof/raw-elf-intlet:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-total"))
		(import-unit F backend/baseline/proof/raw-elf-intlet:F)
		(import-unit F backend/amd64-baseline/proof/letwide:F)
		(define cat string-append)
		(define (sym prefix name) (string->symbol (cat prefix name)))

		# The four inner tags that admit a wrong integer successor
		(define (exclude tag n bad)
			(let ((eq (cat tag " = " bad)) (clash (sym "eq" n)))
				(list (list clash (cat eq #" → ¬ T.") '(by cases))
					(list (sym "ne" n) (cat #"¬ " eq) `(by taut ,clash)))))

		# The decoder drops H on three-argument ops. Y is the width or count on unary ops
		(define (row F name raw arity n tag)
			(define three (= arity 3))
			(define op (cat "(sx_b" name (if three " H Y B)" " Y B)")))
			(define syntax (if three `(sxn_syl3 ,(sym "sx_isBOp_b" name) anl anrl anrr) `(sylc ,(sym "sx_isBOp_b" name) anl anr)))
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
				(list '(G wff) (if three '(W L M N C V Ls Z I J S D X H Y B class) '(W L M N C V Ls Z I J S D X Y B class))
					'(s u g d c e t n i b R K set) '(bound x v h r k p q y set)
					'(hs #"G → s = ym_state g d c e t n i ∧ related (ym_step W L M) s u")
					(list 'hi (cat #"G → " body #" ∧ rbe_name X"))
					(if three '(hty #"G → sx_isNat H ∧ (sx_isNat Y ∧ sx_isNat B)") '(hty #"G → sx_isNat Y ∧ sx_isNat B"))
					(list 'hfit (cat #"G → ab_fits_op " op " Z D = sx_True"))
					(list 'hc (cat #"G → rbe_Chunk V Ls I (bl_op S " op #") J ∧ " code))
					'(hr #"G → abl_regsOk S ∧ abl_now N V Ls (sx_arg1 S) g M R K")
					'(hw #"G → sx_isList sxt_Bind D ∧ abl_widths D g")
					'(hf #"G → abl_set N V Ls sx_Nil K") (list 'hchild child))
				#"G → abl_go N C (x_addr I) R K"
				(append (exclude tag "9" "Tb1 u4") (exclude tag "10" "Tb0 (Tb1 u2)")
					(exclude tag "18" "Tb0 (Tb1 u4)") (exclude tag "19" "Tb1 (Tb1 u4)")
					(list (list 'decode (cat "sxd_op " op " = pr u1 (pr " tag " (pr (natv Y) (natv B)))") (sym "sxd_op" name))
						`(!! rbe_cutInt x v h r k p q y (yc_nat_set ,(bkM-nat n)) ne9 ne10 ne18 ne19 decode
							,syntax hs hi hty hfit hc hr hw hf
							,(sym "abl_named" name) ,(sym "abl_let" name) hchild)))))
		(define F (fold (λ (F args) (apply row (cons F args))) F
			'(("Eq" "eq" 2 2 "u2")
				("Ltu" "ltu" 2 3 "(Tb1 u1)")
				("Lts" "lts" 3 17 "(Tb1 u8)")
				("And" "and" 2 11 "(Tb1 (Tb1 u2))")
				("Or" "or" 2 12 "(Tb0 (Tb0 (Tb1 u1)))")
				("Xor" "xor" 2 13 "(Tb1 (Tb0 (Tb1 u1)))")
				("Shl" "shl" 3 6 "(Tb0 (Tb1 u1))")
				("Lshr" "lshr" 2 7 "(Tb1 (Tb1 u1))")
				("Ashr" "ashr" 3 20 "(Tb0 (Tb0 (Tb1 u2)))")
				("ShlBy" "shlBy" 3 14 "(Tb0 (Tb1 (Tb1 u1)))")
				("LshrBy" "lshrBy" 3 15 "(Tb1 (Tb1 (Tb1 u1)))")
				("AshrBy" "ashrBy" 3 16 "u10")
				("Zext" "zext" 2 4 "u4")
				("Sext" "sext" 2 21 "(Tb1 (Tb0 (Tb1 u2)))")
				("Trunc" "trunc" 2 5 "(Tb1 u2)"))))
	))
