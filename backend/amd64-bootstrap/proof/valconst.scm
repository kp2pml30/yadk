# The value of the bottom's constant is the immediate that the ELF puts in the cell
(define-library (backend amd64-bootstrap proof valconst)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof opadd) F) backend/amd64-bootstrap/proof/opadd:)
		(prefix (only (backend amd64-bootstrap proof inv) F) backend/amd64-bootstrap/proof/inv:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/valconst"))
		(import-unit F backend/amd64-bootstrap/proof/opadd:F)
		(import-unit F backend/amd64-bootstrap/proof/inv:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		# a number `c` is a value `v` and loaded from a cell as some `s`
		(theorem F abp_constEx ((K A class) (w v c set) (bound s set))
			#"pNat c -> v = pr (yb_bv w) c -> mem_raw_loadRel K A u8 c -> E. s (v = pr (yb_bv w) s /\ mem_raw_loadRel K A u8 s)"
			(let ((k `(iand (mEqTrd ,(at 3 1) (Lsyl congr_pr (iand ,same (opsSym ,(at 3 3)))))
					(mpbid (Lsyl congr_mem_raw_loadRel (iand ,same (iand ,same (iand ,same (opsSym ,(at 3 3)))))) ,(at 3 2)))))
				`(exp @ exp @ Lmpd (Lsyl (!! abp_natEx s) ,(up 2)) (!! eximd s @ exp ,k))))
		(theorem F pub abp_constOut ((P L G M K2 X class) (w c set) (bound v n e s set))
			#"mem_raw_loadRel K2 (abp_cell X) u8 c -> A. v A. n A. e (yb_op P L (yb_const w c) G M v n e -> (n = M /\ e = mz) /\ E. s (v = pr (yb_bv w) s /\ mem_raw_loadRel K2 (abp_cell X) u8 s))"
			(let* ((ope '(Lsyl abp_opConstE anr)) (bits (fst (snd ope))) (val (snd (snd ope))))
				`(!! iald v @ !! iald n @ !! iald e @ exp @
					iand ,(fst ope) (Lmpd anl (Lmpd ,val (Lsyl (!! abp_constEx s) ,(fst (snd bits))))))))))
