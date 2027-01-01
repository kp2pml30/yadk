(define-library (backend baseline proof raw-elf-ioraw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-io) F) backend/baseline/proof/raw-elf-io:)
		(prefix (only (backend baseline proof raw-elf-accessraw) F) backend/baseline/proof/raw-elf-accessraw:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-ioraw"))
		(import-unit F backend/baseline/proof/raw-elf-io:F)
		(import-unit F backend/baseline/proof/raw-elf-accessraw:F)

		(theorem F rbe_ioEndpoint ((W I M H J V R N U E class))
			#"J = pAdd I N ∧ V = U ∧ R = pr E H → (rbe_Segment W I M H J V R ↔ rbe_Segment W I M H (pAdd I N) U (pr E H))"
			(proof (by congr)))
		(define (io-raw rule memory history)
			(let* ((part '(Lsyl rbe_rawPart (iand anll (anld anlr))))
					(log `(iand (Lsyl anll ,part) (iand (anrd ,part) (Lsyl anll anrl))))
					(clean '(anld (Lsyl rbe_rawMemory (Lsyl anll anll))))
					(buffer `(iand (iand ,log (iand ,clean (Lsyl anlr anrl))) (iand (Lsyl anlr ,part) (anrd anrl))))
					(end `(Lsyl rbe_ioEndpoint (iand (iand (anrd anlr) ,memory) (anld ,history)))))
				`(Lsyl rbe_rawAppend (iand anll (iand (mpbird ,end (Lsyl ,rule ,buffer)) (anrd ,history))))))
		(theorem F pub rbe_rawEmitFill ((P L E D A C S B K Z class) (q g d c t i k m h u f a b w j l v r set))
			#"((rbe_Raw P L q g d c t i k m h ∧ related (ym_step P L m) q u ∧ u = ym_state f a b mz w j l) ∧ (w = bytes_cat t i (bytes_cat (ym_emit h E D C) u2 S) ∧ j = pAdd i (pAdd u2 K))) ∧ ((pNat B ∧ ym_mapped m B K ∧ ym_fill B K Z A C S) ∧ (v = seq_write m B Z K ∧ (r = pr E h ∧ ym_running r))) → rbe_Raw P L u f a b w j l v r"
			(io-raw 'rbe_emitFill '(anld anrr) '(anrd anrr)))
		(theorem F pub rbe_rawTakeEmit ((P L E D A C S B K Z class) (q g d c t i k m h u f a b w j l r set))
			#"((rbe_Raw P L q g d c t i k m h ∧ related (ym_step P L m) q u ∧ u = ym_state f a b mz w j l) ∧ (w = bytes_cat t i (bytes_cat S K (ym_emit h E D C)) ∧ j = pAdd i (pAdd K u2))) ∧ ((pNat B ∧ Z = bytes_slice m B K ∧ ym_take B K Z A C S) ∧ (r = pr E h ∧ ym_running r)) → rbe_Raw P L u f a b w j l m r"
			(io-raw 'rbe_takeEmit '(La1i mEqId) 'anrr))
	))
