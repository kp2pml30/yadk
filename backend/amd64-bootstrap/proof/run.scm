# The ELF within the code of an op: its steps by `abp_go`
(define-library (backend amd64-bootstrap proof run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof rel) F) backend/amd64-bootstrap/proof/rel:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/run"))
		(import-unit F backend/amd64-bootstrap/proof/rel:F)
		(define (p steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(theorem F pub abp_goE ((N Q D class) (v w set) (bound s h e p r k set))
			#"iterEdge v w (abp_go N Q D) -> E. s E. h E. e E. p E. r E. k ((v = pr s h /\ pr s (pr e (elf_state p r k)) e. elf_step N) /\ ((paLT Q p /\ paLT p (pAdd Q D)) /\ (e = mz /\ w = pr (elf_state p r k) h \/ ~ e = mz /\ w = pr (elf_state p r k) (pr e h))))"
			(let* ((y-is `(iand ,(p '(anr anl)) (mEqTrd (opsSym ,(p '(anl anl anr))) ,(p '(anr anr)))))
					(fix `(iand (iand (mEqTrd (opsSym ,(p '(anl anl))) ,(p '(anr anl anl))) ,(p '(anr anl anr)))
						(iand ,(p '(anr anr anl))
							(Lmpd ,(p '(anr anr anr)) (eord (exp (orld ,y-is)) (exp (orrd ,y-is))))))))
				`(Lsyl (!! eex x (!! eex y (imp (!! eximd s (!! eximd h (!! eximd e (!! eximd p (!! eximd r (!! eximd k (exp ,fix))))))))))
					(Lsyl (!! xRelE x y xSetS xSetS) (bi1i xEdge)))))))
