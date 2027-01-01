(define-library (backend baseline proof raw-elf-ready)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-live) F) backend/baseline/proof/raw-elf-live:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-ready"))
		(import-unit F backend/baseline/proof/raw-elf-live:F)

		(def F rbe_Reached ((W L class) (h set) (dummy s m set)) wff #"∃ s ∃ m yq_at W L mz empty_class s m h")
		(theorem F pub rbe_reachedI ((W L class) (s m h set)) #"yq_at W L mz empty_class s m h → rbe_Reached W L h"
			(proof (by builds (open rbe_Reached))))
		(theorem F pub rbe_reachedAt ((W L class) (h set) (bound s m set))
			#"rbe_Reached W L h → ∃ s ∃ m yq_at W L mz empty_class s m h" 'Lid)

		(def F rbe_Ended ((W L class) (h set) (dummy s m g d c e t n set)) wff
			#"∃ s ∃ m ∃ g ∃ d ∃ c ∃ e ∃ t ∃ n (yq_at W L mz empty_class s m h ∧ s = ym_state g d c e t n mz)")
		(theorem F pub rbe_endedI ((W L class) (s m h g d c e t n set))
			#"yq_at W L mz empty_class s m h ∧ s = ym_state g d c e t n mz → rbe_Ended W L h"
			(proof (by builds (open rbe_Ended))))
		(define (elim xs p) (foldr (λ (x p) `(!! eex ,x ,p)) p xs))
		(theorem F pub rbe_endedReached ((W L class) (h set)) #"rbe_Ended W L h → rbe_Reached W L h"
			(elim '(s m g d c e t n) '(Lsyl rbe_reachedI anl)))

		(def F rbe_Ready ((W E L Ls Z class) (h set) (dummy a s g d c t n k m S D I R K set)) class
			#"{a | (a = mz ∧ rbe_Ended W L h) ∨ ∃ s ∃ g ∃ d ∃ c ∃ t ∃ n ∃ k ∃ m ∃ S ∃ D ∃ I ∃ R ∃ K rbe_Live W E L Ls Z s g d c t n k m h S D I a R K}")
		(define live '(s g d c t n k m S D I R K))
		(theorem F pub rbe_readyIs ((W E L Ls Z class) (h a set) (bound s g d c t n k m S D I R K set))
			#"a ∈ rbe_Ready W E L Ls Z h ↔ (a = mz ∧ rbe_Ended W L h) ∨ ∃ s ∃ g ∃ d ∃ c ∃ t ∃ n ∃ k ∃ m ∃ S ∃ D ∃ I ∃ R ∃ K rbe_Live W E L Ls Z s g d c t n k m h S D I a R K"
			(let* ((eq '(Lsyl Teqeq1 (bi2i mSetEq)))
					(head `(aneq2d @ aneq1d @ aneq1d @ aneq1d ,eq))
					(body (foldr (λ (x p) `(!! exeqd ,x ,p)) head live)))
				`(bitr (!! mem_class x) @ !! mBeta b @ bitrd (oreq1d (aneq1d ,eq)) (oreq2d ,body))))
		(theorem F pub rbe_endedReady ((W E L Ls Z class) (h a set))
			#"a = mz ∧ rbe_Ended W L h → a ∈ rbe_Ready W E L Ls Z h"
			`(Lsyl (bi2i (!! rbe_readyIs ,@live)) orl))
		(theorem F pub rbe_liveReady ((W E L Ls Z class) (s g d c t n k m h S D I a R K set))
			#"rbe_Live W E L Ls Z s g d c t n k m h S D I a R K → a ∈ rbe_Ready W E L Ls Z h"
			(proof
				(i #"a ∈ rbe_Ready W E L Ls Z h ↔ (a = mz ∧ rbe_Ended W L h) ∨ ∃ u ∃ b ∃ e ∃ f ∃ i1 ∃ j ∃ l ∃ o ∃ p ∃ q ∃ r ∃ v ∃ w rbe_Live W E L Ls Z u b e f i1 j l o h p q r a v w" (!! rbe_readyIs u b e f i1 j l o p q r v w))
				(x #"rbe_Live W E L Ls Z s g d c t n k m h S D I a R K → ∃ u ∃ b ∃ e ∃ f ∃ i1 ∃ j ∃ l ∃ o ∃ p ∃ q ∃ r ∃ v ∃ w rbe_Live W E L Ls Z u b e f i1 j l o h p q r a v w" (by builds))
				(Lsyl (bi2i i) (orrd x))))
		(theorem F pub rbe_readyReached ((W E L Ls Z class) (h a set))
			#"a ∈ rbe_Ready W E L Ls Z h → rbe_Reached W L h"
			(let ((reached '(Lsyl rbe_reachedI (anld (Lsyl rbe_rawReached (anld rbe_liveRaw))))))
				`(Lsyl (eor (Lsyl rbe_endedReached anr) ,(elim live reached)) (bi1i (!! rbe_readyIs ,@live)))))
	))
