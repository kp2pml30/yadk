# What the collector's blocks decode to
(define-library (backend collector proof texts)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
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
		(define roots '(((cg_roots) . (La1i cg_rootsTy))))
		(define at-roots `(((cg_roots) 88 . ,(sxb-natv 88))))
		(generate F (λ (env mutation)
			(list
				(text-of env 'cgr_octetsText '(N) '((sx_isNat N)) '(cg_octets N) blocks '())
				(text-of env 'cgr_clearText '(N) '((sx_isNat N)) '(cg_clear N) blocks '())
				(text-of env 'cgr_scanText '(N) '((sx_isNat N)) '(cg_scan N) blocks '())
				(text-of env 'cgr_makeText '(N) '((sx_isNat N)) '(cg_make) roots at-roots))))
		# in the context sx_isNat S /\ sx_isNat N
		(define (sum s) (cons '(nat_add (nat_dbl (cg_halves)) S) `(sylc nat_addTy (La1i (ax_mp cg_halvesTy nat_dblTy)) ,s)))
		(generate F (λ (env mutation)
			(list
				(text-of env 'cgr_beginText '(S N) '((wa (sx_isNat S) (sx_isNat N))) '(cg_begin S N)
					(append roots (cons (sum 'anl) (map (λ (b) (cons (car b) `(Lsyl ,(cdr b) anr))) blocks))) at-roots))))
		# in the context ((sx_isNat S /\ sx_isNat C) /\ sx_isNat H) /\ sx_isNat N
		(generate F (λ (env mutation)
			(list
				(text-of env 'cgr_endText '(S C H N) '((wa (wa (wa (sx_isNat S) (sx_isNat C)) (sx_isNat H)) (sx_isNat N))) '(cg_end S C H N)
					(append roots `((S . (Lsyl anll anl)) (C . (Lsyl anlr anl)) (H . anlr) ,(sum '(Lsyl anll anl)))
						(map (λ (b) (cons (car b) `(Lsyl ,(cdr b) anr))) blocks)) at-roots))))
		# in the context sx_isNat C /\ sx_isNat N
		(generate F (λ (env mutation)
			(list
				(text-of env 'cgr_slotsText '(C N) '((wa (sx_isNat C) (sx_isNat N))) '(cg_slots C N)
					(cons '(C . anl) (map (λ (b) (cons (car b) `(Lsyl ,(cdr b) anr))) blocks)) '()))))))
