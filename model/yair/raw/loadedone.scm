(define-library (model yair raw loadedone)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw speciallast) F) model/yair/raw/speciallast:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/loadedone"))
		(import-unit F model/yair/raw/speciallast:F)
		(theorem F yc_loaded_octet ((M H X class) (a set)) #"yc_loaded M H (ym_octet a) X → value M a = X"
			(proof
				(i #"ym_octet a = ym_octet p → a = p" yq_octet_inj)
				(c #"a = p → (value M a = X ↔ value M p = X)" (by congr))
				(!! yc_loaded_case p k (by taut i c) (yc_apart yq_octet_no_word) (yc_apart yq_octet_no_space) (yc_apart yq_octet_no_io))))
		(theorem F yc_loaded_word ((M H X class) (a k set)) #"yc_loaded M H (ym_word a k) X → bytes_slice M a k = mem_raw_le k X"
			(proof
				(i #"ym_word a k = ym_word p n → a = p ∧ k = n" yq_word_inj)
				(c #"a = p ∧ k = n → (bytes_slice M a k = mem_raw_le k X ↔ bytes_slice M p n = mem_raw_le n X)" (by congr))
				(!! yc_loaded_case p n (yc_other yq_octet_no_word) (by taut i c) (yc_apart yq_word_no_space) (yc_apart yq_word_no_io))))
		(theorem F yc_loaded_space ((M H X class)) #"yc_loaded M H ym_space X → X = ym_domain M"
			'(!! yc_loaded_case a k (yc_other yq_octet_no_space) (yc_other yq_word_no_space) anr (yc_apart yq_space_no_io)))
		(theorem F yc_loaded_io ((M H X class)) #"yc_loaded M H ym_io X → X = H"
			'(!! yc_loaded_case a k (yc_other yq_octet_no_io) (yc_other yq_word_no_io) (yc_other yq_space_no_io) anr))
		# The width bound makes the little-endian representation injective
		(theorem F yc_loaded_word_unique ((M H L X Y class) (a k set))
			#"L = ym_word a k ∧ (ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k X) → yc_loaded M H L Y → yc_typed L X → yc_typed L Y → X = Y"
			(proof
				(c #"L = ym_word a k → (yc_loaded M H L Y ∧ yc_typed L X ∧ yc_typed L Y ↔ yc_loaded M H (ym_word a k) Y ∧ yc_typed (ym_word a k) X ∧ yc_typed (ym_word a k) Y)" (by congr))
				(w #"yc_loaded M H (ym_word a k) Y → bytes_slice M a k = mem_raw_le k Y" yc_loaded_word)
				(t #"bytes_slice M a k = mem_raw_le k X → bytes_slice M a k = mem_raw_le k Y → mem_raw_le k X = mem_raw_le k Y" Teqtr3)
				(x #"yc_typed (ym_word a k) X → (pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) X" yc_word_typed)
				(y #"yc_typed (ym_word a k) Y → (pNat a ∧ pNat k) ∧ yb_bits (pMul u8 k) Y" yc_word_typed)
				(i #"pNat k → yb_bits (pMul u8 k) X → yb_bits (pMul u8 k) Y → mem_raw_le k X = mem_raw_le k Y → X = Y" yp_inj)
				(by taut c w t x y i)))
		(theorem F yc_loaded_unique ((M H L X Y class))
			#"yc_loaded M H L X → yc_loaded M H L Y → yc_typed L X → yc_typed L Y → X = Y"
			(proof
				(o #"L = ym_octet a → (yc_loaded M H L Y ↔ yc_loaded M H (ym_octet a) Y)" (by congr))
				(s #"L = ym_space → (yc_loaded M H L Y ↔ yc_loaded M H ym_space Y)" (by congr))
				(i #"L = ym_io → (yc_loaded M H L Y ↔ yc_loaded M H ym_io Y)" (by congr))
				(v #"yc_loaded M H (ym_octet a) Y → value M a = Y" yc_loaded_octet)
				(d #"yc_loaded M H ym_space Y → Y = ym_domain M" yc_loaded_space)
				(r #"yc_loaded M H ym_io Y → Y = H" yc_loaded_io)
				(e #"value M a = X → value M a = Y → X = Y" Teqtr3)
				(f #"X = ym_domain M → Y = ym_domain M → X = Y" Teqtr4)
				(g #"X = H → Y = H → X = Y" Teqtr4)
				(!! yc_loaded_case a k (by taut o v e) yc_loaded_word_unique (by taut s d f) (by taut i r g))))
	))
