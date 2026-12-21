(import (core file) (core main) (core mm1) (core word-norm)
	(prefix (only (e2e forward det) F) det:)
	(only (model amd64 mem sem) bkM-nat bkM-add bkM-mul bkM-lt))

(define F (proof-file "wrap.mm0"))
(import-unit F det:F)

(def F wn_16ones () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))))))")
(def F wn_32ones () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 wn_16ones)))))))))))))))")
(def F wn_48ones () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 wn_32ones)))))))))))))))")
(def F wn_max () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 wn_48ones)))))))))))))))")

(theorem F pub wn_small_sum ((G wff)) #"G -> a64_wrap (pAdd u1 u1) = u2"
	(wn-wrap-add 1 1 bkM-nat bkM-add bkM-mul bkM-lt))

(theorem F pub wn_carry ((G wff)) #"G -> a64_wrap (pAdd wn_max u1) = mz"
	(wn-wrap-add 18446744073709551615 1 bkM-nat bkM-add bkM-mul bkM-lt))

(theorem F pub wn_carry_nonzero ((G wff)) #"G -> a64_wrap (pAdd wn_max u2) = u1"
	(wn-wrap-add 18446744073709551615 2 bkM-nat bkM-add bkM-mul bkM-lt))

(theorem F pub wn_cancel_zero
	((G wff) (M V class) (nb #"G -> pNat M") (wv #"G -> x_word V")
		(e #"G -> a64_wrap (pAdd M V) = a64_wrap M"))
	#"G -> V = mz"
	(with-dummies (r s t) (wn-cancel64-zero 'nb 'wv 'e)))

(theorem F pub wn_cancel_prefix
	((G wff) (B S T class) (nb #"G -> pNat B") (ws #"G -> x_word S") (wt #"G -> x_word T")
		(e #"G -> a64_wrap (pAdd B S) = a64_wrap (pAdd B T)"))
	#"G -> S = T"
	(wn-cancel64 'nb 'ws 'wt 'e 'nl_wrapRem '(La1i nl_wrapNat)))

(theorem F pub wn_cancel_suffix
	((G wff) (B S T class) (nb #"G -> pNat B") (ws #"G -> x_word S") (wt #"G -> x_word T")
		(e #"G -> a64_wrap (pAdd S B) = a64_wrap (pAdd T B)"))
	#"G -> S = T"
	(with-dummies (r s t) (wn-cancel64-suffix 'nb 'ws 'wt 'e)))

(define main (proof-main F))
