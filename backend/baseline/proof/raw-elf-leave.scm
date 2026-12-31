(define-library (backend baseline proof raw-elf-leave)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-leave"))
		(import-unit F model/yair/raw/bodies:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)

		(theorem F rbe_leaveUse ((Q wff) (u g d c e t n b set) (bound w y set)
				(h #"(yb_at g b (yb_bv u40) w ∧ ym_running y) ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent w) (ym_deps d b) c)) (pAdd n u2) mz → Q"))
			#"ym_exit_step g d c e t n (linux_amd64_exit b) u → Q"
			(proof (by cases (open ym_exit_step) h)))
		(define (rbe_leave b)
			(string-append "(s = ym_state g d c e t n k ∧ related (ym_step W L M) s u) ∧ k = linux_amd64_exit " b " → ∃ w ∃ y ((yb_at g " b " (yb_bv u40) w ∧ ym_running y) ∧ "
				"u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent w) (ym_deps d " b ") c)) (pAdd n u2) mz)"))
		(theorem F rbe_leaveAt ((W L M class) (s u g d c e t n k b set) (bound w y set))
			(rbe_leave "b")
			(proof
				(cc #"k = linux_amd64_exit b → (yi_step_case W L M g d c e t n k u ↔ yi_step_case W L M g d c e t n (linux_amd64_exit b) u)" (by congr))
				(p #"((yb_at g b (yb_bv u40) w1 ∧ ym_running y1) ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y1 (linux_amd64_exitEvent w1) (ym_deps d b) c)) (pAdd n u2) mz) → ∃ w ∃ y ((yb_at g b (yb_bv u40) w ∧ ym_running y) ∧ u = ym_state g d c e (bytes_cat t n (ym_emit y (linux_amd64_exitEvent w) (ym_deps d b) c)) (pAdd n u2) mz)" (by builds))
				(Lsyl (!! rbe_leaveUse w1 y1 p) (Lsyl yi_exit_of (mpbid (Lsyl cc anr) (Lsyl yi_case_of anl))))))

		# The name changes in the constructor, the binding and the dependencies together
		(theorem F rbe_leaveEq ((W L M B C class) (s u g d c e t n k set) (bound w y set))
			(string-append "B = C → ((" (rbe_leave "B") ") ↔ (" (rbe_leave "C") "))") (proof (by congr)))
		(theorem F pub rbe_invertExit ((W L M X class) (s u g d c e t n k set) (bound w y set))
			(rbe_leave "(natv X)")
			'(ax_mp (! sxd_natvSet X) (!! eex b (mpbii (!! rbe_leaveAt w y) (!! rbe_leaveEq w y)))))
	))
