# A complete node is the same datum in a memory that has the same nodes, but for what is next to it
(define-library (frontend lisp reader proof stays)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof nodes) F) frontend/lisp/reader/proof/nodes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/stays"))
		(import-unit F frontend/lisp/reader/proof/nodes:F)

		# -- A smaller range of nodes
		(theorem F lrnFrom ((I A L class)) #"((pNat I /\ pNat A) /\ pNat L) /\ (~ paLT I A /\ ~ paLT A L) -> ~ paLT I L" (proof (by lia)))
		(theorem F lrnBelow2 ((I C H class)) #"((pNat I /\ pNat C) /\ pNat H) /\ (paLT I C /\ ~ paLT H C) -> paLT I H" (proof (by lia)))
		(def F local lrnOut ((Z A C class)) wff #"paLT Z A \/ ~ paLT Z C")
		(theorem F lrnOutNo ((I Z A C class)) #"lrnOut Z A C /\ (~ paLT I A /\ paLT I C) -> ~ I = Z"
			(cases* 'anl
				`(mtand ,(fst (snd 'anl)) (mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl)))
				`(mtand anr (mpbid (Lsyl word_ltCongL anr) ,(snd (snd (up 2)))))))
		(def F local lrnWithin ((L H Z A C class)) wff #"((pNat L /\ pNat H) /\ (pNat A /\ pNat C)) /\ ((~ paLT A L /\ ~ paLT H C) /\ lrnOut Z A C)")
		(theorem F lrnNarrow ((M N B L H Z A C Y class)) #"lrn_kept M N B L H Z /\ lrnWithin L H Z A C -> lrn_kept M N B A C Y"
			(let* ((nats (fst (snd (up 2)))) (ends (snd (snd (up 2)))) (in (fst (fst 'anr))) (i (fst (fst in))))
				`(!! iald i1 (!! iald j1 (!! iald x1 (exp (orrd (Lmpd
					(Lsyl lrnKept (iand ,(fst (up 1)) (iand (iand (iand (iand
						,(fst (fst (fst (fst 'anr))))
						(Lsyl lrnFrom (iand (iand (iand ,(fst (fst (fst (fst 'anr)))) ,(fst (snd (fst (snd 'anl))))) ,(fst (fst (fst (snd 'anl)))))
							(iand ,(snd (fst (fst (fst 'anr)))) ,(fst (fst (snd (snd 'anl))))))))
						(Lsyl lrnBelow2 (iand (iand (iand ,(fst (fst (fst (fst 'anr)))) ,(snd (snd (fst (snd 'anl))))) ,(snd (fst (fst (snd 'anl)))))
							(iand ,(snd (fst (fst 'anr))) ,(snd (fst (snd (snd 'anl))))))))
						,(snd (fst 'anr))) ,(snd 'anr))))
					(eord
						(Lsyl absurd (Lsyl notand (orld (Lsyl lrnOutNo (iand ,(snd (snd (snd 'anl))) (iand ,(snd (fst (fst (fst 'anr)))) ,(snd (fst (fst 'anr)))))))))
						(La1i Lid))))))))))
))
