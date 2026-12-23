# What a store has stays as it is while a new object is made and filled: so do the stacks in it
(define-library (frontend sx baseline proof grows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof tail) F) frontend/sx/baseline/proof/tail:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/grows"))
		(import-unit F frontend/sx/baseline/proof/tail:F)
		(define V 'xSetS)

		(def F local skd_grows ((H G class) (dummy o v set)) wff #"A. o A. v (skv_is H o v -> skv_is G o v)")
		(theorem F skdGrowsIs ((H G class) (bound o v set)) #"skd_grows H G <-> A. o A. v (skv_is H o v -> skv_is G o v)" (named '(ibii Lid Lid)))
		(theorem F skdGrowsE1 ((H G O X class) (bound q1 q2 set)) #"skd_grows H G /\ skv_is H O X -> skv_is G O X"
			(with-sets '((q1 (Lsyl skv_name anr)) (q2 (Lsyl skv_set anr)))
				(λ (d lf rl eq) (lf '(skv_is G q1 q2) `(Lmpd ,(rl '(skv_is H q1 q2) `(Lsyl anr ,(up d)))
					,(all-of '(q1 q2) `(Lsyl (bi1i (!! skdGrowsIs q1 q2)) (Lsyl anl ,(up d)))))))))
		(theorem F skd_growsE ((H G O X class)) #"skd_grows H G /\ skv_is H O X -> skv_is G O X" (named 'skdGrowsE1))

		# a name that the store has is not that of a new object
		(theorem F skdNotNew1 ((H R N J O X class) (bound e f set)) #"yo_makes H R u8 N J /\ skv_is H O X -> ~ O = N"
			`(mtd ,(el2 'anl `(exp (sylc absurd (La1i sklSome8) ,(fst 'anr))) `(exp ,(pth 'anr 'anr 'anl 'anr)))
				(exp (Lsyl (!! sktSome e f) (mpbid (Lsyl sklPosC anr) ,(snd 'anl))))))
		(theorem F skdNotNew ((H R N J O X class)) #"yo_makes H R u8 N J /\ skv_is H O X -> ~ O = N" (named 'skdNotNew1))
		(theorem F skdMapC ((G K N X class)) #"G = K -> (skv_is G N X <-> skv_is K N X)" (proof (by congr)))
		(theorem F skdMadeIs1 ((H R N J class) (bound e set)) #"yo_makes H R u8 N J -> J = yb_set H N (yo_object yo_refKind R u8 (seq_rep (yo_ofObj mz) R) (seq_rep mz u8))"
			(el2 '(bi1i (!! skvMakes e)) `(exp (sylc absurd (La1i sklSome8) ,(fst 'anr))) `(exp ,(snd (snd 'anr)))))
		(theorem F skdMadeIs ((H R N J class)) #"yo_makes H R u8 N J -> J = yb_set H N (yo_object yo_refKind R u8 (seq_rep (yo_ofObj mz) R) (seq_rep mz u8))" (named 'skdMadeIs1))
		(theorem F skdGrowsNew1 ((H R N J class) (bound o v set)) #"yo_makes H R u8 N J -> skd_grows H J"
			`(Lsyl (bi2i (!! skdGrowsIs o v)) (!! iald o (!! iald v (exp (mpbird (Lsyl skdMapC (Lsyl skdMadeIs anl)) (Lsyl skv_there (iand (Lsyl skdNotNew Lid) anr))))))))
		(theorem F skd_growsNew ((H R N J class)) #"yo_makes H R u8 N J -> skd_grows H J" (named 'skdGrowsNew1))
		(theorem F skdGrowsSet1 ((H G R N J X class) (bound o v set)) #"yo_makes H R u8 N J /\ skd_grows H G -> skd_grows H (yb_set G N X)"
			`(Lsyl (bi2i (!! skdGrowsIs o v)) (!! iald o (!! iald v (exp (Lsyl skv_there (iand (Lsyl skdNotNew (iand (Lsyl anl anl) anr)) (Lsyl skd_growsE (iand (Lsyl anr anl) anr)))))))))
		(theorem F skd_growsSet ((H G R N J X class)) #"yo_makes H R u8 N J /\ skd_grows H G -> skd_grows H (yb_set G N X)" (named 'skdGrowsSet1))

		(theorem F skdSameRef ((S W class)) #"skd_same S S W" (named '(ax_mp (!! ax_gen q1 (!! ax_gen q2 anr)) (!! skdSameI q1 q2))))
		(theorem F skd_slotsGrow ((H G S class) (w r set)) #"skt_keeps H G /\ sx_ind (skd_slotsRule H S) (pr w r) -> sx_ind (skd_slotsRule G S) (pr w r)"
			(let ((nat '(Lsyl skdSlotsNat anr)))
				`(Lmpd (iand (iand (iand anl (La1i skdSameRef)) ,nat) (Lsyl skdLtSelf ,nat)) ,(snd '(Lsyl skd_slotsKeep anr)))))
		(theorem F skdStackGrow1 ((H G O class) (w z set) (bound s set)) #"(skd_grows H G /\ skt_keeps H G) /\ skd_stack H O w z -> skd_stack G O w z"
			(let ((is '(Lsyl (bi1i (!! skdStackIs s)) anr)))
				(uses '(s) (snd is) `(Lsyl skd_stackI (iand (Lsyl ,(fst is) anl) (iand
					(iand ,(pth 'anr 'anl 'anl) (Lsyl skd_growsE (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl 'anr))))
					(Lsyl skd_slotsGrow (iand ,(pth 'anl 'anl 'anr) ,(snd 'anr)))))))))
		(theorem F skd_stackGrow ((H G O class) (w z set)) #"(skd_grows H G /\ skt_keeps H G) /\ skd_stack H O w z -> skd_stack G O w z" (named 'skdStackGrow1))
))
