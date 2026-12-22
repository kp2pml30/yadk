# What `ab_fits_op` tests for each op form: the names it reads are below 4096, a constant below 2^64, an address a label
(define-library (backend amd64-bootstrap proof sx fop)
	(import (owl toplevel)
		(core file)
		(only (backend amd64-bootstrap proof sx sym) abs-sym abs-unfolds abs-unfold-name abs-mm0)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/fop"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(generate F (λ (env mutation) (abs-unfolds env '(ab_fits_op))))
		# by hand, as the evaluator would compute 2^64 and open nat_lt at it
		(theorem F pub abs_fopConst ((N W C class))
			#"ab_fits_op (sx_bConst W C) N = nat_lt C (nat_pow2 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))"
			'(ax_mp sx_Z_set (mEqTrd (Lsyl ws_ifT (La1i sx_headNode)) (sylc nat_ltEq (La1i sx_arg2Node) (La1i mEqId)))))
		(define options
			(list
				'(intros sx_Z_set sx_B0_set sx_B1_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet)
				(cons 'rules (list (abs-unfold-name 'ab_fits_op)))
				'(equations)
				'(congs sx_indCong)
				'(ctors ws_pr)))
		(define (op name vars f) (list (string->symbol (string-append "abs_fop" name)) (cons 'N vars) '() `(ab_fits_op ,f N)))
		(define goals
			(list
				(op "Addr" '(B) '(sx_bAddr B))
				(op "Add" '(W Y Z) '(sx_bAdd W Y Z))
				(op "Sub" '(W Y Z) '(sx_bSub W Y Z))
				(op "Eq" '(Y Z) '(sx_bEq Y Z))
				(op "Ltu" '(Y Z) '(sx_bLtu Y Z))
				(op "Zext" '(W Y) '(sx_bZext W Y))
				(op "Trunc" '(W Y) '(sx_bTrunc W Y))
				(op "Shl" '(W K Y) '(sx_bShl W K Y))
				(op "Lshr" '(K Y) '(sx_bLshr K Y))
				(op "Word" '(Y) '(sx_bWord Y))
				(op "Code" '(S Y) '(sx_bCode S Y))
				(op "Load" '(Y K) '(sx_bLoad Y K))
				(op "Store" '(Y K V) '(sx_bStore Y K V))
				(op "Forget" '(Y W) '(sx_bForget Y W))
				(op "Read" '(D P W) '(sx_bRead D P W))
				(op "Write" '(D P W) '(sx_bWrite D P W))
				(op "Mmap" '(W) '(sx_bMmap W))))
		(define print? #f)
		(generate F
			(λ (env mutation)
				(let ((ds (abs-sym env 'absf options goals))) (if print? (error (abs-mm0 ds)) ds))))))
