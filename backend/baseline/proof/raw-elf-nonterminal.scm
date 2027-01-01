(define-library (backend baseline proof raw-elf-nonterminal)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (backend object proof tac) up)
		(prefix (only (backend baseline proof raw-elf-elim) F) backend/baseline/proof/raw-elf-elim:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-nonterminal"))
		(import-unit F backend/baseline/proof/raw-elf-elim:F)

		(define (under names p) (foldr (λ (x p) `(!! eex ,x ,p)) p names))
		(define (tag n depth)
			`(mpbird (noteqd (Lsyl Teqeq1 ,(up depth))) (La1i (xPairNe (xSetN ,(nat n))))))
		(theorem F pub rbe_nonterminalCases ((W E L Ls Z R K S D I class))
			#"rbe_cases W E L Ls Z R K S D I → ¬ K = mz"
			`(eori (eori
				(eori ,(under '(x f g b j) (tag 5 3)) ,(under '(f g b j) (tag 6 2)))
				(eori ,(under '(x u v) (tag 7 2)) ,(under '(x f g o u v) (tag 5 4))))
				(eori ,(under '(xs x j) `(Lsyl (eori (!! eex t ,(tag 8 2)) ,(tag 9 3)) anr))
					,(under '(x j) (tag 4 2)))))
		(theorem F pub rbe_nonterminal ((W E L Ls Z class) (k s d i set))
			#"rbe_Code W E L Ls Z k s d i → ¬ k = mz"
			'(Lsyl rbe_nonterminalCases (Lsyl anr (rbe_CodeE xSetS xSetS xSetS xSetS))))
	))
