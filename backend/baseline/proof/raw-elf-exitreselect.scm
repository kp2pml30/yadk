(define-library (backend baseline proof raw-elf-exitreselect)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-exithistory) F) backend/baseline/proof/raw-elf-exithistory:)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-exitreselect"))
		(import-unit F backend/baseline/proof/raw-elf-exithistory:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)

		(theorem F rbe_exitLift ((P L class) (s g d c e t n k m h w x u set))
			#"(s = ym_state g d c e t n k ∧ ym_running h) ∧ ((k = linux_amd64_exit x ∧ yb_at g x (yb_bv u40) w) ∧ u = ym_state g d c e (bytes_cat t n (ym_emit h (linux_amd64_exitEvent w) (ym_deps d x) c)) (pAdd n u2) mz) → related (ym_step P L m) s u"
			(proof
				(a #"ym_exit_step g d c e t n k u → yi_step_case P L m g d c e t n k u" (by taut (yi_step_case P L m g d c e t n k u)))
				(Lsyl yi_step_of (iand anll (Lsyl a (Lsyl yi_exit_make (iand (iand anrl anlr) anrr)))))))
		(theorem F rbe_exitActual ((P L X class) (s g d c t n k m h w u set))
			#"u = ym_state g d c mz (bytes_cat t n (ym_emit h (linux_amd64_exitEvent w) (ym_deps d (natv X)) c)) (pAdd n u2) mz ∧ (rbe_Raw P L s g d c t n k m h ∧ (k = linux_amd64_exit (natv X) ∧ yb_at g (natv X) (yb_bv u40) w)) → related (ym_step P L m) s u"
			(proof
				(b #"x = natv X → ((k = linux_amd64_exit x ∧ yb_at g x (yb_bv u40) w) ↔ (k = linux_amd64_exit (natv X) ∧ yb_at g (natv X) (yb_bv u40) w))" (by congr))
				(a #"e = mz ∧ x = natv X → (u = ym_state g d c e (bytes_cat t n (ym_emit h (linux_amd64_exitEvent w) (ym_deps d x) c)) (pAdd n u2) mz ↔ u = ym_state g d c mz (bytes_cat t n (ym_emit h (linux_amd64_exitEvent w) (ym_deps d (natv X)) c)) (pAdd n u2) mz)" (by congr))
				(!! opsUse e (La1i ym_no_set) @ !! opsUse x (La1i (! sxd_natvSet X)) @ Lsyl rbe_exitLift
					(iand (iand (mpbird (Lsyl rbe_setFlag anlr) (anld (Lsyl rbe_rawState (Lsyl anrl anll)))) (anrd (Lsyl rbe_rawReached (Lsyl anrl anll))))
						(iand (mpbird (Lsyl b anr) (Lsyl anrr anll)) (mpbird (Lsyl a (iand anlr anr)) an3l))))))
		(theorem F pub rbe_exitReselect ((P L X class) (s g d c t n k m h w set) (bound u r set))
			#"rbe_Raw P L s g d c t n k m h ∧ (k = linux_amd64_exit (natv X) ∧ yb_at g (natv X) (yb_bv u40) w) → ∃ u ∃ r ((related (ym_step P L m) s u ∧ u = ym_state g d c mz (bytes_cat t n (ym_emit h (linux_amd64_exitEvent w) (ym_deps d (natv X)) c)) (pAdd n u2) mz) ∧ (r = pr (linux_amd64_exitEvent w) h ∧ yq_at P L mz empty_class u m r))"
			'(!! yi_made u ym_pair_set @ exp @ !! yi_made r ym_pair_set @ exp
				@ iand (iand (Lsyl rbe_exitActual anr) anrl)
				(iand anl (Lsyl rbe_exitHistory (iand (iand (anld anrr) (Lsyl rbe_exitActual anr)) (iand anrl anl))))))
	))
