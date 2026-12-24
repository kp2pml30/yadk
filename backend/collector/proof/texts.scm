# What the collector's blocks decode to
(define-library (backend collector proof texts)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (backend collector proof walktac) text-of)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:)
		(prefix (only (backend collector proof export lower) F) backend/collector/proof/export/lower:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/texts"))
		(import-unit F backend/collector/proof/walk:F)
		(import-unit F backend/collector/proof/export/lower:F)
		(define (sx n) (cond ((= n 0) '(sx_Z)) ((= 1 (remainder n 2)) `(sx_B1 ,(sx (quotient n 2)))) (else `(sx_B0 ,(sx (quotient n 2))))))
		# the blocks after the block N
		(define blocks (map (λ (k) (cons `(nat_add N ,(sx k)) `(sylc nat_addTy Lid (La1i ,(sxb-isnat k))))) '(1 2 3 4 5 6)))
		(generate F (λ (env mutation)
			(list
				(text-of env 'cgr_octetsText '(N) '((sx_isNat N)) '(cg_octets N) blocks '())
				(text-of env 'cgr_clearText '(N) '((sx_isNat N)) '(cg_clear N) blocks '())
				(text-of env 'cgr_scanText '(N) '((sx_isNat N)) '(cg_scan N) blocks '()))))
		# in the context sx_isNat C /\ sx_isNat N
		(generate F (λ (env mutation)
			(list
				(text-of env 'cgr_slotsText '(C N) '((wa (sx_isNat C) (sx_isNat N))) '(cg_slots C N)
					(cons '(C . anl) (map (λ (b) (cons (car b) `(Lsyl ,(cdr b) anr))) blocks)) '()))))))
