(define-library (backend baseline proof loop-end-pack)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-transport) F) backend/baseline/proof/loop-end-transport:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-pack"))
		(import-unit F backend/baseline/proof/loop-end-transport:F)

		(def F local lce_bundle ((W E L Ls Z class)) wff
			#"((yb_layout W L ∧ sx_isNat Z) ∧ (sx_isLabels Ls ∧ abs_lb Ls)) ∧ (rbe_rows W E L Ls Z ∧ rbe_entry W E L)")
		(theorem F lce_bundle_eq ((W E L T Ls Z N class))
			#"L = T ∧ Z = N → (lce_bundle W E L Ls Z ↔ lce_bundle W E T Ls N)"
			(proof
				(a #"L = T → (yb_layout W L ↔ yb_layout W T)" (by congr))
				(b #"Z = N → (sx_isNat Z ↔ sx_isNat N)" sx_indCong)
				(c #"L = T → (rbe_entry W E L ↔ rbe_entry W E T)" (by congr))
				(aneqd (aneq1d (aneqd (Lsyl a anl) (Lsyl b anr))) (aneqd (Lsyl lce_transport (iand (La1i mEqId) Lid)) (Lsyl c anl)))))
		(theorem F lce_pack_sets ((W E class) (bound l ls z set))
			#"elf_file E ∧ lce_bundle W E l ls z → rawFile W E"
			'(iand anl (Lsyl (!! iex l) (Lsyl (!! iex ls) (Lsyl (!! iex z) anr)))))
		(theorem F pub lce_pack ((W E L Z class) (bound ls set))
			#"(elf_file E ∧ is_set L) ∧ (((yb_layout W L ∧ sx_isNat Z) ∧ (sx_isLabels ls ∧ abs_lb ls)) ∧ (rbe_rows W E L ls Z ∧ rbe_entry W E L)) → rawFile W E"
			(proof
				(s #"lce_bundle W E L ls Z → is_set Z" (Lsyl sx_indSet (Lsyl anlr anl)))
				(h #"(((elf_file E ∧ is_set L) ∧ lce_bundle W E L ls Z) ∧ l = L) ∧ z = Z → rawFile W E"
					(Lsyl (!! lce_pack_sets l ls z) (iand (Lsyl anll anll) (mpbird (Lsyl lce_bundle_eq (iand anlr anr)) (Lsyl anr anll)))))
				(!! opsUse l anlr (!! opsUse z (Lsyl s anlr) h))))
	))
