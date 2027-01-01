(define-library (backend baseline proof loop-end-invert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(prefix (only (backend baseline proof loop-read) F) backend/baseline/proof/loop-read:)
		(prefix (only (backend baseline proof loop-end-nohead) F) backend/baseline/proof/loop-end-nohead:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-invert"))
		(import-unit F backend/baseline/proof/loop-read:F)
		(import-unit F backend/baseline/proof/loop-end-nohead:F)

		(define lce_one_set `(xSetN ,(bkM-nat 1)))
		(define lce_pair_set '(xSetP xSetS xSetS))
		(define lce_ends_set `(xSetP ,lce_pair_set ,lce_pair_set))
		(theorem F lce_not_body ((R T wff) (p d f a b c m n set) (K class) (hs #"is_set K"))
			#"R ∧ br_is_blocks p d p f = br_is_body a b c K m n → T"
			`(:steps
				(i #"br_is_blocks p d p f = br_is_body a b c K m n → u1 = mz"
					(Lsyl anl (xInjD ,lce_one_set ,lce_ends_set (xSetN pZeroNat) (xSetP ,lce_pair_set (xSetP (xSetP xSetS hs) ,lce_pair_set)) Lid)))
				(ne #"¬ u1 = mz" ,(bkM-ne 1 0))
				(by taut i ne)))
		(theorem F lce_blocks_eq ((p d f a b m n set))
			#"br_is_blocks p d p f = br_is_blocks a b m n → (p = a ∧ d = b) ∧ (p = m ∧ f = n)"
			(let* ((ends `(Lsyl anr (xInjD ,lce_one_set ,lce_ends_set ,lce_one_set ,lce_ends_set Lid)))
					(both `(xInjD ,lce_pair_set ,lce_pair_set ,lce_pair_set ,lce_pair_set ,ends)))
				`(iand (xInjD xSetS xSetS xSetS xSetS (Lsyl anl ,both)) (xInjD xSetS xSetS xSetS xSetS (Lsyl anr ,both)))))
		(theorem F lce_empty_blocks ((O Y class) (p d f a b set))
			#"br_is_blocks p d p f = br_is_blocks a b a b → bytes_seq O Y ∧ p = Y → d = f"
			'(exp (mEqTrd (Lsyl anlr (Lsyl lce_blocks_eq anl)) (opsSym (Lsyl anrr (Lsyl lce_blocks_eq anl))))))
		(theorem F lce_more_blocks ((R T wff) (O W Y class) (p d f a b m n w sg l u set))
			#"((R ∧ br_head O a W w sg l u) ∧ T) ∧ br_is_blocks p d p f = br_is_blocks a b m n → bytes_seq O Y ∧ p = Y → d = f"
			(proof
				(eq #"br_is_blocks p d p f = br_is_blocks a b m n → p = a" (Lsyl anll lce_blocks_eq))
				(ay #"p = a ∧ p = Y → a = Y" (mEqTrd (opsSym anl) anr))
				(no #"bytes_seq O Y ∧ a = Y → ¬ br_head O a W w sg l u" lce_no_head)
				(by taut eq ay no)))

		# Six alternatives of lc_unroll, in the order and with the binders of loop-read
		(define (lce_over names h) (foldr (λ (x p) `(!! eex ,x ,p)) h names))
		(theorem F lce_at_end ((O W Y class) (p d f set))
			#"lc_derives O W (br_is_blocks p d p f) → bytes_seq O Y ∧ p = Y → d = f"
			`(Lsyl (eori
				(eori (eori (eori
					,(lce_over '(a b c l m) '(lce_not_body xSetS))
					,(lce_over '(a b c x f1 l m n r t u) '(lce_not_body yz_set_let)))
					,(lce_over '(a b c f1 l m n r u) '(lce_not_body yz_set_do)))
					,(lce_over '(a b c x l j m n u v s h w) '(lce_not_body yz_set_branch)))
				(eori (!! eex a (!! eex b lce_empty_blocks))
					,(lce_over '(a b w sg l u v s m n) 'lce_more_blocks)))
				(!! lc_unroll i y a b c x f1 l m n r t u j v s h w sg o z k q)))
		(theorem F pub lce_invert ((O W Y class) (P D F set))
			#"(bytes_seq O Y ∧ P = Y) ∧ lc_derives O W (br_is_blocks P D Y F) → D = F"
			(proof
				(c #"P = Y → (lc_derives O W (br_is_blocks P D P F) ↔ lc_derives O W (br_is_blocks P D Y F))" (by congr))
				(sylc lce_at_end (mpbird (Lsyl c anlr) anr) anl)))
	))
