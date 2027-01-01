(define-library (backend baseline proof elf-finish-digits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(prefix (only (logic relation tactic) F) logic/relation/tactic:)
		(prefix (only (backend object proof leword) F) backend/object/proof/leword:))
	(export F ef-digit)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-digits"))
		(import-unit F logic/relation/tactic:F)
		(import-unit F backend/object/proof/leword:F)

		(theorem F pub ef_digit_step ((Q wff) (K L W D R class) (k #"pNat K") (s #"ms K = L")
				(d #"Q → pNat D") (r #"Q → pNat R ∧ paLT R u100")
				(e #"Q → pAdd (pMul D u100) R = W"))
			#"Q → mem_raw_le L W = seq_cons R (mem_raw_le K D)"
			`(mEqTrd (opsSym (Lsyl obl_leLen (La1i s)))
				(Lsyl obl_leWord (iand (iand (La1i k) d) (iand r
					(opsSym (mEqTrd (Lsyl Taddeq1 (Dmulcom (La1i ,(bkM-nat 256)) d)) e)))))))
		(theorem F ef_cons_first ((R T class)) #"pNat R → pr mz R ∈ seq_cons R T"
			(proof
				(a #"bytes_at (seq_cons R T) i b ↔ (bytes_at (bytes_one R) i b ∨ ∃ j (bytes_at T j b ∧ pAdd (ms mz) j = i))" (!! bytes_catAt j))
				(o #"bytes_at (bytes_one R) i b ↔ i = mz ∧ b = R" bytes_oneAt)
				(x #"bytes_at (seq_cons R T) i b ↔ pr i b ∈ seq_cons R T" xEdge)
				(c #"i = mz ∧ b = R → (pr i b ∈ seq_cons R T ↔ pr mz R ∈ seq_cons R T)" (by congr))
				(t #"(pNat R ∧ (finiteNat i ∧ i = mz)) ∧ (finiteNat b ∧ b = R) → pr mz R ∈ seq_cons R T" (by taut a o x c))
				(!! opsUseNat i (La1i pZeroNat) (!! opsUseNat b anl t))))
		(theorem F ef_one_more ((J class)) #"pNat J → pAdd (ms mz) J = ms J" (proof (by lia)))
		(theorem F ef_cons_rest ((R T J V class) (j #"pNat J"))
			#"pNat V ∧ pr J V ∈ T → pr (ms J) V ∈ seq_cons R T"
			(proof
				(a #"bytes_at (seq_cons R T) i b ↔ (bytes_at (bytes_one R) i b ∨ ∃ k (bytes_at T k b ∧ pAdd (ms mz) k = i))" (!! bytes_catAt k))
				(x #"bytes_at (seq_cons R T) i b ↔ pr i b ∈ seq_cons R T" xEdge)
				(y #"bytes_at T l b ↔ pr l b ∈ T" xEdge)
				(w #"bytes_at T l b ∧ pAdd (ms mz) l = i → bytes_at T l b ∧ pAdd (ms mz) l = i" Lid)
				(h #"bytes_at T l b ∧ pAdd (ms mz) l = i → ∃ k (bytes_at T k b ∧ pAdd (ms mz) k = i)" (by exi w l))
				(e #"l = J ∧ i = ms J → pAdd (ms mz) l = i" (mEqTrd (Lsyl Taddeq2 anl) (mEqTrd (La1i (ef_one_more j)) (opsSym anr))))
				(c #"l = J ∧ b = V → (pr l b ∈ T ↔ pr J V ∈ T)" (by congr))
				(d #"i = ms J ∧ b = V → (pr i b ∈ seq_cons R T ↔ pr (ms J) V ∈ seq_cons R T)" (by congr))
				(t #"(((pNat V ∧ pr J V ∈ T) ∧ (finiteNat b ∧ b = V)) ∧ (finiteNat l ∧ l = J)) ∧ (finiteNat i ∧ i = ms J) → pr (ms J) V ∈ seq_cons R T" (by taut a x y h e c d))
				(!! opsUseNat b anl (!! opsUseNat l (La1i j) (!! opsUseNat i (La1i (pSuccNat j)) t)))))
		(theorem F pub ef_digit_head ((Q wff) (S R T class)
				(e #"Q → S = seq_cons R T") (r #"Q → pNat R")) #"Q → pr mz R ∈ S"
			'(sylc xElR (opsSym e) (Lsyl ef_cons_first r)))
		(theorem F pub ef_digit_tail ((Q wff) (S R T J I V class) (j #"pNat J") (s #"ms J = I")
				(e #"Q → S = seq_cons R T") (v #"Q → pNat V") (h #"Q → pr J V ∈ T")) #"Q → pr I V ∈ S"
			'(sylc xElR (opsSym e) (sylc xElL (Lsyl xEq1 (La1i s)) (Lsyl (ef_cons_rest j) (iand v h)))))

		# The step at i exposes the octet after i shifts
		(define (ef-digit j step v)
			(let loop ((i 0))
				(if (= i j) `(ef_digit_head ,(step i) ,v)
					(let ((k (- j (+ i 1))))
						`(ef_digit_tail ,(bkM-nat k) ,(bkM-suc k) ,(step i) ,v ,(loop (+ i 1)))))))
	))
