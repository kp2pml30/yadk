(define-library (backend baseline proof elf-finish-get)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-ne)
		(only (backend baseline proof words) is-one)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof state) F) backend/baseline/proof/state:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-get"))
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/state:F)

		(define F
			(is-one F 'pub "ef_get_nonzero" '((M R class)) "¬ yw_get M R = mz"
				(λ (z) (string-append "ya_word M R u8 " z)) "(yw_get M R)"
				'((m #"t ∈ yw_the {v | ya_word M R u8 v} ↔ ∃ z (z ∈ {v | ya_word M R u8 v} ∧ t ∈ z)" (by member))
					(w #"z ∈ {v | ya_word M R u8 v} ↔ ya_word M R u8 z" (by member))
					(s #"t ∈ yw_get M R ↔ t ∈_class yw_get M R" set_mem)
					(e #"t ∈ yw_get M R → ∃ z ya_word M R u8 z" (Lsyl (!! eximi z (Lsyl (bi1i w) anl)) (bi1i m)))
					(n #"¬ t ∈_class mz" mNoBits)
					(b #"¬ (∃ z ya_word M R u8 z) → (t ∈_class yw_get M R ↔ t ∈_class mz)" (by taut s e n))
					(k #"¬ (∃ z ya_word M R u8 z) → yw_get M R = mz" (!! iald t b))
					(by taut k))
				`((n #"pNat u8" ,(bkM-nat 8))
					(j #"pNat u8 → yb_bits (pMul u8 u8) z → yb_bits (pMul u8 u8) u → mem_raw_le u8 z = mem_raw_le u8 u → z = u" yo_leInj)
					(t #"bytes_slice M R u8 = mem_raw_le u8 z ∧ bytes_slice M R u8 = mem_raw_le u8 u → mem_raw_le u8 z = mem_raw_le u8 u" (mEqTrd (opsSym anl) anr))
					(by taut n j t (ya_word M R u8 z) (ya_word M R u8 u)))))

		(theorem F pub ef_low_tail ((M R class))
			#"yw_get M R = Tb1 u10 → yw_low M R u2 (Tb1 u10)"
			(let* ((two (bkM-nat 2)) (small `(mt (ax_mp ,(bkM-lt 2 8) (ax_mp ,two ordTrans)) (ordIrrefl ,two)))
					(nonzero `(mtbird (Lsyl Teqeq1 Lid) (La1i ,(bkM-ne 33 0)))))
				`(yz_low ,two ,small (yv_word_is Lid (Lsyl ef_get_nonzero_is ,nonzero)))))
	))
