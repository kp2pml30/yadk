(define-library (backend baseline proof raw-elf-write)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-window) F) backend/baseline/proof/raw-elf-window:)
		(prefix (only (model yair raw stored) F) model/yair/raw/stored:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-write"))
		(import-unit F backend/baseline/proof/raw-elf-window:F)
		(import-unit F model/yair/raw/stored:F)

		(theorem F rbe_putBound ((P Z K class) (a v set))
			#"pNat P ∧ (bytes_seq Z K ∧ ¬ paLT word_mod64 (pAdd P K)) → yi_put P Z K a v → word_below word_mod64 a ∧ word_below word_mod8 v"
			(proof
				(b #"bytes_seq Z K → bytes_at Z i v → word_below word_mod8 v" (Lsyl (syl6 (Lsyl (bi1i seq_octetsAt) anr) seq_bound) (bi1i seq_bytes)))
				(k #"bytes_seq Z K → pNat K" bytes_nat)
				(n #"word_below K i → pNat i ∧ paLT i K" (iand (word_belowNat Lid) anr))
				(l #"(pNat P ∧ pNat K ∧ pNat i) ∧ (paLT i K ∧ ¬ paLT word_mod64 (pAdd P K)) → paLT (pAdd P i) word_mod64" (by lia :cert ((0 1) (1 1))))
				(s #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(c #"pAdd P i = a → ((pNat (pAdd P i) ∧ paLT (pAdd P i) word_mod64) ↔ (pNat a ∧ paLT a word_mod64))" (by congr))
				(w #"pNat a ∧ paLT a word_mod64 → word_below word_mod64 a" (iand (Lsyl yi_fin anl) anr))
				(r #"pNat P ∧ (bytes_seq Z K ∧ ¬ paLT word_mod64 (pAdd P K)) → word_below K i ∧ (pAdd P i = a ∧ bytes_at Z i v) → word_below word_mod64 a ∧ word_below word_mod8 v" (by taut b k n l s c w))
				(!! opsElim i r)))
		(theorem F rbe_writeBound ((M P Z K class) (a v set))
			#"(rbe_Clean M ∧ pNat P) ∧ (bytes_seq Z K ∧ ¬ paLT word_mod64 (pAdd P K)) → bytes_at (seq_write M P Z K) a v → word_below word_mod64 a ∧ word_below word_mod8 v"
			(proof
				(e #"bytes_at (seq_write M P Z K) a v ↔ yi_put P Z K a v ∨ (¬ seq_win P K a ∧ bytes_at M a v)" yi_write_at)
				(o #"rbe_Clean M → bytes_at M a v → word_below word_mod64 a ∧ word_below word_mod8 v" rbe_cleanAt)
				(p #"pNat P ∧ (bytes_seq Z K ∧ ¬ paLT word_mod64 (pAdd P K)) → yi_put P Z K a v → word_below word_mod64 a ∧ word_below word_mod8 v" rbe_putBound)
				(by taut e o p)))
		(theorem F rbe_writeGrow ((M P Z K class))
			#"(yi_memory M ∧ seq_of Z K seq_octets) ∧ pNat P → ym_domain M ⊆ ym_domain (seq_write M P Z K)"
			'(!! iald a @ exp @ Lsyl (bi2i yq_domain_at) @ Lsyl yf_defined_at (iand anl (Lsyl (bi1i yq_domain_at) anr))))
		(theorem F pub rbe_cleanWrite ((M P Z K class))
			#"(rbe_Clean M ∧ pNat P) ∧ (bytes_seq Z K ∧ ¬ paLT word_mod64 (pAdd P K)) → rbe_Clean (seq_write M P Z K) ∧ ym_domain M ⊆ ym_domain (seq_write M P Z K)"
			(let ((mem '(Lsyl rbe_cleanMemory anll)) (octets '(Lsyl (bi1i seq_bytes) anrl)))
				`(iand (iand (Lsyl yi_write_memory (iand ,mem (iand ,octets anlr))) (!! iald a @ !! iald v rbe_writeBound))
					(Lsyl rbe_writeGrow (iand (iand ,mem ,octets) anlr)))))
	))
