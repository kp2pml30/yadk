# Mutual recursion by (rec-group ...) of (bootstrap sx rec gen): even and odd of a natural; a wrapper calling its worker, by tag
(define-library (bootstrap sx rec group)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx rec gen) rec-group rec-cong-table)
		(prefix (only (bootstrap sx rec tag) F) bootstrap/sx/rec/tag:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/group"))
		(import-unit F bootstrap/sx/rec/tag:F)
		(theorem F pub rec_pdDecC ((X Z class)) #"pNat X /\ ~ X = mz -> Z = rec_pd X -> pNat Z /\ paLT Z X"
			'(exp (iand (mpbird (Lsyl bNatCong anr) (Lsyl anl (Lsyl (imp rec_pdLt) anl)))
				(mpbird (Lsyl word_ltCongL anr) (Lsyl anr (Lsyl (imp rec_pdLt) anl))))))
		(generate F
			(λ (env m)
				(rec-group env rec-cong-table 'eo
					'((ev (ws_if (pNat X) (ws_if (wceq X (mz)) (ms (mz)) (rec_app (R od) (rec_pd X))) (mz)))
						(od (ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (rec_app (R ev) (rec_pd X))) (mz))))
					'X
					'auto
					'(dec-lemmas rec_pdDecC))))
		(theorem F pub ev_zero () #"ev mz = ms mz"
			'(Teqtr (ev_eq rec_mzSet)
				(Teqtr (ws_ifT pZeroNat) (ws_ifT mEqId))))
		# the wrapper `top` calls `cnt` at its own argument: only the tag decreases
		(generate F
			(λ (env m)
				(rec-group env rec-cong-table 'wk
					'((cnt (ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (ms (rec_app (R cnt) (rec_pd X)))) (mz)))
						(top (rec_app (R cnt) X)))
					'X
					'auto
					'(dec-lemmas rec_pdDecC)
					'(tag))))
		(theorem F pub top_zero () #"top mz = mz"
			'(Teqtr (top_eq rec_mzSet) (Teqtr (cnt_eq rec_mzSet) (Teqtr (ws_ifT pZeroNat) (ws_ifT mEqId)))))))
