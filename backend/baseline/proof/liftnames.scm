# The pairs of the rows of rank 2 that stay in their block have their lifts with `blp_lo`: `constant`, `variable`, `is-false`, `lisp-branch` and `return`
(define-library (backend baseline proof liftnames)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend baseline proof made) on)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof liftlo) lo-lift cnd base work was plain counted no-an with-set names-next)
		(prefix (only (backend baseline proof liftlo) F) backend/baseline/proof/liftlo:)
		(prefix (only (backend baseline proof lispnames) F) backend/baseline/proof/lispnames:)
		(prefix (only (backend baseline proof stagelo) F) backend/baseline/proof/stagelo:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/liftnames"))
		(import-unit F backend/baseline/proof/liftlo:F)
		(import-unit F backend/baseline/proof/lispnames:F)
		(import-unit F backend/baseline/proof/stagelo:F)
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define free 'blm_addSet)
		(define grows "(blr_lispGrows A)")
		(define any (num (offset "blc_any-type")))
		(define (typed x k t) `(blz_typedSet ,x ,k ,t))
		# the item of the op with these words, and the items behind it
		(define (put op-name words rest) `(xSetP (xSetP ,(apply pS (cons (num (offset (string-append "blc_" op-name))) words)) (xSetP ,(num 0) ,(num 0))) ,rest))
		(define zero (num 0))
		(define words-e (list "E" 'hE same))

		# what the row wants of `Lo`, behind C choices, the 1st of which is the count: its items have the set JS and the names behind it NX and TX
		(define (stays C op-name fs js nx tx goes goes-more)
			(let ((D (+ C 1)))
				`(Lsyl (blp_namesOn hM ,free hUn ,(with-set op-name fs words-e) hIs ,js ,nx ,tx ,V ,zero)
					(iand (iand (iand ,(base D 'anl) (La1i (ax_mp tru (,goes hIs ,@(map cadr fs) hE hX ,V ,@goes-more)))) (iand (orld ,same) ,(was C D 0))) ,(work C D)))))

		# --Those that name a value: the condition starts with what is known, and has N parts
		(define naming (append no-an (list (cons 'Xt V) (cons 'Bc V))))
		(define ending (list (cons 'Nn V) (cons 'Xt V) (cons 'Bc V)))
		(define (names F name lift op-name n choices counts? type js goes goes-more given)
			(let* ((c (cnd n)) (C (length choices)) (fs (if counts? (counted (c 0 1)) plain)) (yn (on 'anr 'anr 'anr 'anr 'anl)))
				(lo-lift F name lift '() op-name grows fs words-e (if counts? naming ending) choices (if type (names-next yn (c 0 0 'anr 'anl)) yn)
					`(iand ,(c C 0 'anl) (iand ,(given (λ (i . steps) (apply c (cons C (cons i steps)))))
						(exp ,(let ((shown (stays C op-name fs js (if type free V) (if type (typed V free type) V) goes goes-more)))
							(if (= C 1) shown `(iand ,shown (iand ,(fst (was C 3 1)) (Lmpd ,same ,(snd (was C 3 1)))))))))))))
		(define F
			(names F "Constant" 'bpl_liftConstant "op-constant" 3 '(count slots) #true any
				(put "any-const" (list (num 64) free zero zero zero 'hBx) (put "op-get" (list zero free (num 2) free zero zero) 'hIs))
				'blp_constantGoes '() (λ (c) `(iand ,(c 0 'anr) ,(c 2)))))
		(define F
			(names F "Variable" 'bpl_liftVariable "op-variable" 5 '(count) #true any
				`(xSetP (xSetP ,(pS (num (offset "blc_op-outwards")) zero free free 'hCx free zero) (xSetP hE hX)) hIs)
				'blp_variableGoes '() (λ (c) `(iand (iand ,(c 0 'anr) (iand ,(c 2) ,(c 3))) ,(c 4)))))
		(define F
			(names F "IsFalse" 'bpl_liftIsFalse "op-is-false" 3 '(count) #true (num 1)
				(put "any-const" (list (num 64) free zero zero zero zero) (put "op-get-octets" (list (num 8) free free free zero zero)
					(put "any-const" (list (num 64) free zero zero zero (num 13)) (put "any-eq" (list zero free free free zero zero) 'hIs))))
				'blp_isFalseGoes '() (λ (c) `(iand ,(c 0 'anr) ,(c 2)))))
		(define F
			(names F "LispBranch" 'bpl_liftLispBranch "op-lisp-branch" 2 '(count) #false #false
				(put "any-branch" (list zero zero free zero zero zero) 'hIs) 'blp_branchGoes '() (λ (c) `(iand ,(c 0 'anr) ,(c 1)))))
		(define returned (typed (typed (typed zero zero free) (num 1) free) (num 2) (num 2)))
		(define F
			(names F "Return" 'bpl_liftReturn "op-return" 3 '(count) #false #false
				`(xSetP (xSetP ,(pS (num (offset "blc_any-jump")) zero zero (num 26) zero zero zero) (xSetP ,(num 3) ,returned)) hIs)
				'blp_returnGoes (list returned) (λ (c) `(iand ,(c 0 'anr) (iand ,(c 1) ,(c 2))))))
	))
