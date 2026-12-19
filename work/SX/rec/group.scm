# Mutual recursion by (rec-group ...) of (SX rec gen): even and odd of a natural
(define-library (SX rec group)
	(import (owl toplevel)
		(core file)
		(only (SX rec gen) rec-group rec-cong-table)
		(prefix (only (SX rec fn) F) SX/rec/fn:))
	(export F)
	(begin
		(define F (unit "SX/rec/group"))
		(import-unit F SX/rec/fn:F)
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
			'(Teqtr (ev_eq rec_mzSet (eo_stepSet (ws_prSet (ws_natSet pZeroNat) rec_mzSet)))
				(Teqtr (ws_ifT pZeroNat) (ws_ifT mEqId))))))
