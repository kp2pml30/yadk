# The relation of a program and its ghost, from the ghost
(define-library (backend collector proof turn)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(prefix (only (backend collector proof envs) F) backend/collector/proof/envs:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/turn"))
		(import-unit F backend/collector/proof/envs:F)

		# --Objects, values and maps of them
		(def F cgf_turn ((A class) (dummy o v set)) class #"relationClass v o (pr o v e. A)")
		(theorem F cgf_turnC ((A class) (a b o v set)) #"a = v /\ b = o -> (pr b a e. A <-> pr o v e. A)" (proof (by congr)))
		(theorem F pub cgf_turnAt ((A class) (o v set)) #"pr v o e. cgf_turn A <-> pr o v e. A"
			`(ibii (Lsyl (!! eex a (!! eex b (mpbid (Lsyl cgf_turnC anl) anr))) (!! xRelE a b ,V ,V))
				(Lsyl (!! xRelI a b ,V ,V) (!! xPut a ,V (!! xPut b ,V (iand (iand anlr anr) (mpbird (Lsyl cgf_turnC (iand anlr anr)) anll)))))))
		# the 2 halves of an iff: from A to its turned map, and back by TO or FROM of `cgf_turnAt`
		(define (any-turn iff)
			`(Lmpd (!! cgf_anyE o v s b) (eord
				(La1i (!! eex o (!! eex v (Lsyl (!! cgf_anyObj v o) (iand (Lsyl (,iff cgf_turnAt) anl) (iand anrr anrl))))))
				(La1i (!! eex s (!! eex b (Lsyl (!! cgf_anyCode s b) (iand anr anl))))))))
		(theorem F cgf_anyTurn ((A class) (x y set)) #"cgf_any A x y <-> cgf_any (cgf_turn A) y x" `(ibii ,(any-turn 'bi2i) ,(any-turn 'bi1i)))
		(theorem F cgf_anyOf ((v w set) (bound x set)) #"w = v -> E. x w = pr yo_any x -> E. x v = pr yo_any x" `(!! eximd x (exp (mEqTrd ,(sym 'anl) anr))))
		(define (val-turn iff)
			`(Lmpd (!! cgf_valE x y) (eord
				(La1i (!! eex x (!! eex y (Lsyl (!! cgf_valAny y x) (iand (Lsyl (,iff cgf_anyTurn) anl) (iand anrr anrl))))))
				(exp (Lsyl (!! cgf_valSame x) (iand
					(mtd ,(fst 'anr) (Lsyl (!! cgf_anyOf x) ,(snd 'anr))) ,(sym (snd 'anr))))))))
		(theorem F pub cgf_valTurn ((A class) (v w set)) #"cgf_val A v w <-> cgf_val (cgf_turn A) w v" `(ibii ,(val-turn 'bi1i) ,(val-turn 'bi2i)))
		# a relation of maps is of 2 halves that change places, with REL turned
		(define (rel-turn z x turned)
			(let ((half (λ (a u w) `(La1i (!! aleqi ,a (!! aleqi ,u (imeqi Lbiid (!! exeqi ,w (aneq1i ,turned)))))))))
				`(bitr ancomb (ax_mp tru (aneqd ,(half 'a z x) ,(half 'a x z))))))
		(theorem F cgf_envTurnB ((A G T class)) #"cgf_env A G T <-> cgf_env (cgf_turn A) T G" (rel-turn 'w 'v 'cgf_valTurn))
		(theorem F pub cgf_envTurn ((A G T class)) #"cgf_env A G T -> cgf_env (cgf_turn A) T G" '(bi1i cgf_envTurnB))
		(theorem F pub cgf_slotsTurn ((A S T class)) #"cgf_slots A S T <-> cgf_slots (cgf_turn A) T S" (rel-turn 'y 'x 'cgf_anyTurn))
		(theorem F cgf_nullTurn ((A class)) #"pr mz mz e. A -> pr mz mz e. cgf_turn A"
			(of-names `((o ,(num 0)) (v ,(num 0))) '(imp (wcel (pr o v) A) (wcel (pr v o) (cgf_turn A))) '(bi2i cgf_turnAt)))
		(theorem F cgf_namesTurn ((A class)) #"cgf_names A -> cgf_names (cgf_turn A)"
			(let ((old (λ (p) `(Lsyl (bi1i cgf_turnAt) ,p))))
				`(iand (Lsyl cgf_nullTurn cgf_namesNull) (iand
					,(all '(v o p) `(exp (exp ,(mps '(!! cgf_namesInj o p v) 'anll (old 'anlr) (old 'anr)))))
					,(all '(v w o) `(exp (exp ,(mps '(!! cgf_namesFun o v w) 'anll (old 'anlr) (old 'anr)))))))))

		# --The stores
		(def F cgf_in ((A H I class) (dummy o v e set)) wff #"A. o A. v (pr o v e. A -> E. e pr o e e. H /\ E. e pr v e e. I)")
		(def F cgf_to ((A H I class) (dummy o v k r b s d t set)) wff
			#"A. o A. v A. k A. r A. b A. s A. d (pr o v e. A -> yo_has H o k r b s d -> E. t (cgf_slots A s t /\ yo_has I v k r b t d))")
		(def F cgf_sim ((A H I class)) wff #"(cgf_names A /\ cgf_in A H I) /\ (cgf_to A H I /\ cgf_to (cgf_turn A) I H)")
		(theorem F cgf_toAt ((A H I class) (bound o v k r b s d t set))
			#"cgf_to A H I -> pr o v e. A -> yo_has H o k r b s d -> E. t (cgf_slots A s t /\ yo_has I v k r b t d)" (inst '(o v k r b s d)))
		(theorem F cgf_inAt ((A H I class) (bound o v e set)) #"cgf_in A H I -> pr o v e. A -> E. e pr o e e. H /\ E. e pr v e e. I" (inst '(o v)))
		(theorem F cgf_toTurn ((A H I class)) #"cgf_to A H I -> cgf_to (cgf_turn (cgf_turn A)) H I"
			(all '(o v k r b s d) `(exp (syl6 (!! eximi t (anim1 (bi1i (bitr cgf_slotsTurn cgf_slotsTurn))))
				,(mps '(!! cgf_toAt o v k r b s d t) 'anl '(Lsyl (bi1i (bitr cgf_turnAt cgf_turnAt)) anr))))))
		(theorem F pub cgf_simTurn ((A H I class)) #"cgf_sim A H I -> cgf_sim (cgf_turn A) I H"
			(named `(iand
				(iand (Lsyl cgf_namesTurn anll)
					,(all '(v o) `(exp (Lsyl ancom ,(mps '(!! cgf_inAt o v e) '(Lsyl anlr anl) '(Lsyl (bi1i cgf_turnAt) anr))))))
				(iand anrr (Lsyl cgf_toTurn anrl)))))
		(theorem F pub cgf_simOf ((A H I class)) #"cgf_heap A H I -> cgf_sim A H I"
			`(iand (iand cgf_heapNames ,(all '(o v) '(!! cgf_heapIn o v e))) (iand ,(all '(o v k r b s d) '(!! cgf_heapTo o v k r b s d t))
				,(all '(v o k r b t d) `(syl5 (bi1i cgf_turnAt) (exp (syl6 (!! eximi s (anim1 (bi1i cgf_slotsTurn)))
					(imp (!! cgf_heapFrom o v k r b s d t)))))))))
		(def F cgf_only ((A I class) (dummy o v e set)) wff #"A. v A. e (pr v e e. I -> E. o pr o v e. A)")
		(theorem F cgf_onlyAt ((A I class) (bound o v e set)) #"cgf_only A I -> pr v e e. I -> E. o pr o v e. A" (inst '(v e)))
		(theorem F pub cgf_onlyOf ((A H I class)) #"cgf_heap A H I -> cgf_only A I" (all '(v e) '(!! cgf_heapOf o v e)))
		(theorem F pub cgf_heapI ((A H I class)) #"cgf_sim A H I /\ cgf_only A I -> cgf_heap A H I"
			(let ((to '(Lsyl anrl anl)) (from '(Lsyl anrr anl)))
				`(iand (Lsyl anll anl) (iand ,(all '(o v) '(Lsyl (!! cgf_inAt o v e) (Lsyl anlr anl))) (iand anr
					,(all '(o v k r b d) `(exp (iand
						,(all '(s) (mps '(!! cgf_toAt o v k r b s d t) `(Lsyl ,to anl) 'anr))
						,(all '(t) `(syl6 (!! eximi s (anim1 (bi2i cgf_slotsTurn)))
							,(mps '(!! cgf_toAt v o k r b t d s) `(Lsyl ,from anl) '(Lsyl (bi2i cgf_turnAt) anr))))))))))))))
