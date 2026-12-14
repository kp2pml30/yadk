# Transpiled once from R3.1.3/stage/R3.1.2/fg/topB.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg topB)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fg topA) F) R3.1.3/stage/R3.1.2/fg/topA:)
		(rename (only (R3.1.2 fg rules) next-cw top-cc top-cw) (top-cc ws-cc) (top-cw ws-cw))
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-pj))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/topB"))
		(import-unit F R3.1.3/stage/R3.1.2/fg/topA:F)
		# Tracked configurations meet their obligation
		(theorem F fgo_okIn ((M B D S class) (d set)) #"fg_hyp M B D -> fg_in M B D S d -> fg_ok M B D S d"
			'(exp @ Lmpd anr @ eord
				(eord (eord (exp @ sylc fg_okRel anll anr) (exp @ sylc fg_okZf anll anr))
					(exp @ sylc fg_okCpy anll anr)) (exp @ sylc fg_okAr anll anr)))
		# The state of a tracked configuration is a live set
		(theorem F fgo_runOk ((S L class) (c k v f u m set))
			#"ws_isSet L -> S = ws_run c k v L f u m -> ws_isSet S /\ ws_live S"
			'(exp @ iand
				(sylc fgl_fSetEq (opsSym anr)
					(Lmpd (La1i ws_setSet) @ Lmpd (La1i ws_setSet) @ Lmpd (La1i ws_setSet) @ Lmpd anl @ Lmpd
						(La1i ws_setSet) @ Lmpd (La1i ws_setSet) @ La1i @ ax_mp ws_setSet fgc_runSet))
				(mpbird (Lsyl fgc_liveC anr) (La1i ws_runLive))))
		(theorem F fgo_inLive ((M B D S class) (d set)) #"fg_in M B D S d -> ws_isSet S /\ ws_live S"
			(mm1-proof
				(let*
					((rel (list 'Lsyl '(ax_mp ws_setSet fgo_runOk) (irt-pj 5 1)))
						(ar (list 'Lsyl '(ax_mp (ws_natSet pZeroNat) fgo_runOk) (irt-pj 11 1))))
					(fresh
						(list 'eori
							(list 'eori
								(list 'eori (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex rel))))))))))) 'anl)
								'anl)
							(list 'eex
								(list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex (list 'eex ar)))))))))))))))))
		# Congruences of the YAIR judgments in the configuration
		(theorem F fgo_runC ((Pc class) (c d o set)) #"c =s d -> (yRun Pc c o <-> yRun Pc d o)"
			(fresh '(!! exeqd t @ aneq1d opCongA)))
		(theorem F fgo_stepC ((Pc class) (c d b set)) #"c =s d -> (yStep Pc c b <-> yStep Pc d b)"
			(fresh '(!! exeqd o @ aneq1d fgo_runC)))
		(theorem F fgo_badC ((Pc D class) (c d set)) #"c =s d -> (yBad Pc D c <-> yBad Pc D d)"
			(fresh
				'(oreqd
					(oreqd (noteqd (!! exeqd v @ !! exeqd e @ aneq1d opCongP)) (!! exeqd o @ aneq1d fgo_runC))
					(noteqd (!! exeqd o fgo_runC)))))
		(theorem F fgo_exJ ((V X class) (o e set)) #"fe_exit V X o -> ~ yJc o e"
			(fresh '(eex @ Lsyl fek_xNotJ anr)))
		(theorem F fgo_relS ((M B D S S2 C class)) #"S = S2 -> (fg_rel M B D S C <-> fg_rel M B D S2 C)"
			(mm1-proof (tac-bind (next-cw '(fg_rel M B D S C) 'S) (lambda (%v1) (fresh %v1)))))
		(theorem F fgo_zfS ((M B D S S2 C class)) #"S = S2 -> (fg_zf M B D S C <-> fg_zf M B D S2 C)"
			(mm1-proof (tac-bind (ws-cw '(fg_zf M B D S C) 'S) (lambda (%v2) (fresh %v2)))))
		(theorem F fgo_cpyS ((M B D S S2 C class)) #"S = S2 -> (fg_cpy M B D S C <-> fg_cpy M B D S2 C)"
			(mm1-proof (tac-bind (ws-cw '(fg_cpy M B D S C) 'S) (lambda (%v3) (fresh %v3)))))
		(theorem F fgo_arS ((M B D S S2 C class)) #"S = S2 -> (fg_ar M B D S C <-> fg_ar M B D S2 C)"
			(mm1-proof (tac-bind (ws-cw '(fg_ar M B D S C) 'S) (lambda (%v4) (fresh %v4)))))
		(theorem F fgo_inS ((M B D S S2 C class)) #"S = S2 -> (fg_in M B D S C <-> fg_in M B D S2 C)"
			'(oreqd (oreqd (oreqd fgo_relS fgo_zfS) fgo_cpyS) fgo_arS))
		(theorem F fgo_stepsT ((M B K S T T2 class)) #"T = T2 -> (ws_steps M B K S T <-> ws_steps M B K S T2)"
			(mm1-proof (tac-bind (ws-cw '(ws_steps M B K S T) 'T) (lambda (%v5) (fresh %v5)))))
		(theorem F fgo_boundsC ((A A2 class)) #"A = A2 -> ws_bounds A = ws_bounds A2"
			(mm1-proof (tac-bind (ws-cc '(ws_bounds A) 'A) (lambda (%v6) (fresh %v6)))))
		# A step of a tracked configuration stays tracked for its state or the successor
		(theorem F fgo_stepIn ((M B D S class) (a b set))
			#"fg_hyp M B D -> fg_in M B D S a -> yStep (ir_machine word_V (fe_prog M)) a b -> fg_in M B D S b \/ fg_in M B D (ws_next M B S) b"
			(mm1-proof
				(let* ((jcb '(Lsyl anr (Lsyl anr anl))))
					(fresh
						(list 'exp
							(list 'exp
								(list 'Lmpd 'anr (list 'sem_eexd (list 'exp (list 'Lmpd (list 'Lmpd '(Lsyl anl anr) '(Lsyl (!! eal o) (Lsyl anr (Lsyl (sylc fgo_okIn anll anlr) anl)))) (list 'eord (list 'eord (list 'sem_eexd (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'exp (list 'Lsyl 'orl (list 'mpbid (list 'Lsyl 'fgc_inCong (list 'anwl (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'yJcInj '(Lsyl anl anr) jcb)))) '(Lsyl anl anr)))) (list 'exp (list 'Lsyl 'orr (list 'mpbid (list 'Lsyl 'fgc_inCong (list 'anwl (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'yJcInj '(Lsyl anl anr) jcb)))) 'anr))))))) (list 'exp (list 'sylc 'absurd '(Lsyl fgo_exJ (Lsyl anl anr)) jcb))) (list 'exp (list 'sylc 'absurd '(Lsyl fgo_exJ (Lsyl anl anr)) jcb)))))))))))))))
