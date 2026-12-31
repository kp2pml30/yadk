(define-library (backend baseline proof raw-elf-intro)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-elim) F) backend/baseline/proof/raw-elf-elim:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-intro"))
		(import-unit F backend/baseline/proof/raw-elf-elim:F)

		# Each rule needs at most two premises in the current set
		(theorem F rbe_premise ((r x set) (X class)) #"x = X → x ∈_set r → X ∈ r"
			'(syl5 (bi2i (!! mem_set u)) xElL))
		(theorem F rbe_edge ((W E L Ls Z class) (r y set) (bound k s d i set))
			#"(y = rbe_node k s d i ∧ rbe_head E s d i) ∧ rbe_cases W E L Ls Z r k s d i → iterEdge r y (rbe_Rules W E L Ls Z)"
			'(Lsyl (bi2i (!! rbe_ruleAt k s d i)) @ Lsyl (!! iex k) @ Lsyl (!! iex s) @ Lsyl (!! iex d) (!! iex i)))
		(define parent '(La1i (rbe_nodeSet xSetS xSetS xSetS xSetS)))
		(theorem F rbe_fold0 ((W E L Ls Z class) (bound k s d i r set) (G (wff k s d i))
				(h #"G → rbe_head E s d i") (c #"G → rbe_cases W E L Ls Z r k s d i"))
			#"G → rbe_Code W E L Ls Z k s d i"
			`(Lmpd ,parent (!! sx_indI0c y @ exp @ !! iald r @ Lsyl (!! rbe_edge k s d i) (iand (iand anr (anwl h)) (anwl c)))))
		(theorem F rbe_fold1 ((W E L Ls Z class) (bound k s d i r set) (G (wff k s d i)) (X (class k s d i))
				(h #"G → rbe_head E s d i") (a #"G → X ∈ rbe_Derived W E L Ls Z")
				(c #"G ∧ X ∈ r → rbe_cases W E L Ls Z r k s d i"))
			#"G → rbe_Code W E L Ls Z k s d i"
			`(Lmpd ,parent (Lmpd (Lsyl (!! sx_abE v w sx_indCong) a)
				(!! sx_indI1c x y @ exp @ exp @ !! iald r @ exp @ Lsyl (!! rbe_edge k s d i)
					(iand (iand anlr (anw3l h)) (Lsyl c (iand an3l (sylc rbe_premise anllr anr))))))))
		(theorem F rbe_fold2 ((W E L Ls Z class) (bound k s d i r set) (G (wff k s d i)) (X Y (class k s d i))
				(h #"G → rbe_head E s d i") (a #"G → X ∈ rbe_Derived W E L Ls Z") (b #"G → Y ∈ rbe_Derived W E L Ls Z")
				(c #"G ∧ (X ∈ r ∧ Y ∈ r) → rbe_cases W E L Ls Z r k s d i"))
			#"G → rbe_Code W E L Ls Z k s d i"
			`(Lmpd ,parent (Lmpd (Lsyl (!! sx_abE v w sx_indCong) b) (Lmpd (Lsyl (!! sx_abE v w sx_indCong) a)
				(!! sx_indI2c x z y @ exp @ exp @ exp @ !! iald r @ exp @ exp @ Lsyl (!! rbe_edge k s d i)
					(iand (iand anllr (anw5l h)) (Lsyl c (iand an5l (iand (sylc rbe_premise an4lr anlr) (sylc rbe_premise an3lr anr))))))))))

		# Keep the witnesses of each clause when changing its support
		(define (take-case names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (put-case names p) (foldr (λ (x p) `(Lsyl (!! iex ,x) ,p)) p names))
		(define (next names side)
			(take-case names `(exp (!! rbe_fold1 k s d i r anl (Lsyl anr anrr)
				(orld (orld (,side ,(put-case names '(iand (Lsyl anrl anl) (iand (Lsyl anl (Lsyl anrr anl)) anr))))))))))
		(define (fork names side)
			(take-case names `(exp (Lmpd anrr ,(take-case '(j n)
				`(exp (!! rbe_fold2 k s d i r anll (Lsyl anl anrr) (Lsyl anr anrr)
					(orld (orrd (,side ,(put-case names `(iand (Lsyl anrl anll)
						,(put-case '(j n) '(iand (Lsyl anrl anl) anr))))))))))))))
		(theorem F rbe_fold ((W E L Ls Z class) (bound k s d i set))
			#"rbe_head E s d i ∧ rbe_cases W E L Ls Z (rbe_Derived W E L Ls Z) k s d i → rbe_Code W E L Ls Z k s d i"
			`(imp (eord (eord (eord ,(next '(x f g b j) 'orld) ,(next '(f g b j) 'orrd))
				(eord ,(fork '(x u v) 'orld) ,(fork '(x f g o u v) 'orrd))) (exp (!! rbe_fold0 k s d i r anl (orrd anr))))))

		(theorem F pub rbe_CodeI ((W E L Ls Z K S D I class) (k #"is_set K") (s #"is_set S") (d #"is_set D") (i #"is_set I"))
			#"rbe_head E S D I ∧ rbe_cases W E L Ls Z (rbe_Derived W E L Ls Z) K S D I → rbe_Code W E L Ls Z K S D I"
			'(!! opsUse a (La1i k) @ !! opsUse b (La1i s) @ !! opsUse c (La1i d) @ !! opsUse j (La1i i) @ mpbid
				(Lsyl sx_indCong (sylc pair_eq an3lr (sylc pair_eq anllr (sylc pair_eq anlr anr))))
				(Lsyl (!! rbe_fold a b c j) (mpbird (Lsyl rbe_stepEq (iand (iand an3lr anllr) (iand anlr anr))) an4l))))
	))
