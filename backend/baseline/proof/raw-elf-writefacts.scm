(define-library (backend baseline proof raw-elf-writefacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd num ne)
		(prefix (only (backend baseline proof raw-elf-rweffect) F) backend/baseline/proof/raw-elf-rweffect:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-writefacts"))
		(import-unit F backend/baseline/proof/raw-elf-rweffect:F)

		(theorem F pub rbe_ioHistory ((T D class) (l h h2 set) (ht #"xSet T") (hn #"¬ T = Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))"))
			#"h2 = pr l h ∧ l = pr T D → ¬ l = mz ∧ ym_running h2"
			(let* ((nonzero '(mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i (xPairNe ht))))
					(event '(Lsyl (xFst xSetS ym_pair_set) (mEqTrd (opsSym anll) anr))))
				`(iand ,nonzero (mti hn @ !! opsElim c @ !! opsElim t @ exp
					@ Lsyl (xFst ht ,(num 60)) (mEqTrd (opsSym anlr) ,event)))))
		(theorem F pub rbe_writeHistory ((V Z R class) (l h h2 set))
			#"h2 = pr l h ∧ l = linux_amd64_writeEvent V Z R → ¬ l = mz ∧ (h2 = pr (linux_amd64_writeEvent V Z R) h ∧ ym_running h2)"
			(let ((io `(rbe_ioHistory ,(num 1) ,(ne 1 60))))
				`(iand ,(fst io) (iand (mEqTrd anl (Lsyl xEq1 anr)) ,(snd io)))))

		(theorem F pub rbe_writeFacts ((g d c e t n x j f v p k q y r l m z a w u class))
			#"rbe_writeEffect g d c e t n x j f v p k q y r l m z a w u → ((bytes_seq z k ∧ z = bytes_slice m p k) ∧ (ym_take p k z a c w ∧ l = linux_amd64_writeEvent v z r)) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new (pAdd n k) u1)) c e (bytes_cat t n (bytes_cat w k (ym_emit y (linux_amd64_writeEvent v z r) (union_class q (ym_new n k)) c))) (pAdd n (pAdd k u2)) j"
			(let ((event (fst 'anll)))
				`(iand (iand ,(fst event) (iand anlr ,(snd event))) anr)))
	))
