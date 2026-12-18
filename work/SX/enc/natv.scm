# `natv`: the ZF natural of an SX `Nat`, through the least graph closed under its 3 equations
(define-library (SX enc natv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX enc types) F) SX/enc/types:))
	(export F)
	(begin
		(define F (unit "SX/enc/natv"))
		(import-unit F SX/enc/types:F)
		(def F sxr_natv ((dummy i y p set)) class
			#"relationClass i y ((y = ws_pr sx_Z mz \/ E. p (p es. i /\ (~ ws_fst p = sx_Z /\ (~ ws_snd p = mz /\ (pNat (ws_snd p) /\ y = ws_pr (sx_B0 (ws_fst p)) (Tb0 (ws_snd p))))))) \/ E. p (p es. i /\ (pNat (ws_snd p) /\ y = ws_pr (sx_B1 (ws_fst p)) (Tb1 (ws_snd p)))))")
		(define eqy '(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))
		(define memi '(Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl))
		(theorem F sxr_natvAt ((i y set) (bound p set))
			#"iterEdge i y sxr_natv <-> (y = ws_pr sx_Z mz \/ E. p (p es. i /\ (~ ws_fst p = sx_Z /\ (~ ws_snd p = mz /\ (pNat (ws_snd p) /\ y = ws_pr (sx_B0 (ws_fst p)) (Tb0 (ws_snd p))))))) \/ E. p (p es. i /\ (pNat (ws_snd p) /\ y = ws_pr (sx_B1 (ws_fst p)) (Tb1 (ws_snd p))))"
			`(!! relationAt j k @ exp @ oreqd (oreqd ,eqy (!! exeqd p @ aneqd ,memi @ aneq2d @ aneq2d @ aneq2d ,eqy))
				(!! exeqd p @ aneqd ,memi @ aneq2d ,eqy)))
		(theorem F sxv_iZ ((bound y set)) #"y = ws_pr sx_Z mz -> sx_ind sxr_natv y"
			'(Lsyl sx_indI0 @ !! iald i @ Lsyl (bi2i (!! sxr_natvAt p)) @ Lsyl orl @ Lsyl orl Lid))
		(theorem F sxv_iB0 ((bound p y set))
			#"sx_ind sxr_natv p -> ~ ws_fst p = sx_Z -> ~ ws_snd p = mz -> pNat (ws_snd p) -> y = ws_pr (sx_B0 (ws_fst p)) (Tb0 (ws_snd p)) -> sx_ind sxr_natv y"
			'(exp @ exp @ exp @ exp @ sylc sx_indI1 an4l @ !! iald i @ exp @ Lsyl (bi2i (!! sxr_natvAt p)) @ Lsyl orl @
				Lsyl orr @ Lsyl (!! iex p) @ iand anr @ iand an4lr @ iand an3lr @ iand anllr anlr))
		(theorem F sxv_iB1 ((bound p y set))
			#"sx_ind sxr_natv p -> pNat (ws_snd p) -> y = ws_pr (sx_B1 (ws_fst p)) (Tb1 (ws_snd p)) -> sx_ind sxr_natv y"
			'(exp @ exp @ sylc sx_indI1 anll @ !! iald i @ exp @ Lsyl (bi2i (!! sxr_natvAt p)) @ Lsyl orr @
				Lsyl (!! iex p) @ iand anr @ iand anllr anlr))
		# inversion: a graph element comes from the equation of `Z`, `B0` or `B1`
		(def F local sxv_inv ((Q class) (dummy p set)) wff
			#"(Q = ws_pr sx_Z mz \/ E. p (sx_ind sxr_natv p /\ (~ ws_fst p = sx_Z /\ (~ ws_snd p = mz /\ (pNat (ws_snd p) /\ Q = ws_pr (sx_B0 (ws_fst p)) (Tb0 (ws_snd p))))))) \/ E. p (sx_ind sxr_natv p /\ (pNat (ws_snd p) /\ Q = ws_pr (sx_B1 (ws_fst p)) (Tb1 (ws_snd p))))")
		(theorem F sxv_invCong ((Q S class)) #"Q = S -> (sxv_inv Q <-> sxv_inv S)"
			'(oreqd (oreqd Teqeq1 (!! exeqd p @ aneq2d @ aneq2d @ aneq2d @ aneq2d Teqeq1)) (!! exeqd p @ aneq2d @ aneq2d Teqeq1)))
		(theorem F sxv_invPAt ((t set) (bound w set))
			#"t ec. {w | sx_ind sxr_natv w /\ sxv_inv w} <-> sx_ind sxr_natv t /\ sxv_inv t"
			'(!! mBeta w @ Lsyl (aneqd sx_indCong sxv_invCong) (bi2i mSetEq)))
		(define inv-step
			(lets ((indp '(Lsyl anl @ Lsyl (bi1i (!! sxv_invPAt w)) @ sylc sx_hypAt anll (Lsyl anl anr)))
					(b0 `(Lmpd (Lsyl anrr (Lsyl anrr anr)) (Lmpd (Lsyl anrl (Lsyl anrr anr)) (Lmpd (Lsyl anl (Lsyl anrr anr))
						(Lmpd (Lsyl anrl anr) (Lsyl sxv_iB0 ,indp)))))))
				`(exp @ Lsyl (bi2i (!! sxv_invPAt w)) @ Lmpd (Lsyl (bi1i (!! sxr_natvAt p)) anr) @ eord
					(eord (exp @ iand (Lsyl sxv_iZ anr) (Lsyl orl @ Lsyl orl anr))
						(Lcom12 @ !! eex p @ Lcom12 @ exp @ iand ,b0 (Lsyl orl @ Lsyl orr @ Lsyl (!! iex p) @ iand ,indp (Lsyl anr anr))))
					(Lcom12 @ !! eex p @ Lcom12 @ exp @ iand (Lmpd (Lsyl anrr anr) (Lmpd (Lsyl anrl anr) (Lsyl sxv_iB1 ,indp)))
						(Lsyl orr @ Lsyl (!! iex p) @ iand ,indp (Lsyl anr anr))))))
		(theorem F sxv_invI ((q set)) #"sx_ind sxr_natv q -> sxv_inv q"
			(with-dummies (u) `(Lsyl anr @ Lsyl (bi1i (!! sxv_invPAt w)) @ Lsyl sx_elAt @ !! sx_indInd2 i y z ,inv-step)))
		(theorem F sxv_b0inj ((A B class)) #"sx_B0 A = sx_B0 B -> A = B"
			'(Lsyl anl (Lsyl ws_prInj (Lsyl anr (bi1i sx_nodeInj)))))
		(theorem F sxv_b1inj ((A B class)) #"sx_B1 A = sx_B1 B -> A = B"
			'(Lsyl anl (Lsyl ws_prInj (Lsyl anr (bi1i sx_nodeInj)))))
		(theorem F sxv_b0z ((A class)) #"pNat A -> Tb0 A = mz -> A = mz"
			'(exp @ sylc (ax_mp pZeroNat (Lcom12 sxn_b0inj)) anl (Lsyl (ax_mp Tb00 (Lcom12 Teqtr4)) anr)))
		(theorem F sxv_b1z ((A class)) #"pNat A -> ~ Tb1 A = mz"
			'(Lsyl pPeano1 Tb0Nat))
		# `fn W`: every graph element with the first part of `W` has its second part; `in W`: conversely
		(def F local sxv_fn ((W class) (dummy r set)) wff #"A. r (sx_ind sxr_natv r -> ws_fst r = ws_fst W -> ws_snd r = ws_snd W)")
		(def F local sxv_in ((W class) (dummy r set)) wff #"A. r (sx_ind sxr_natv r -> ws_snd r = ws_snd W -> ws_fst r = ws_fst W)")
		(define (part-cong a b) `(imeqd sx_indCong @ imeqd (Lsyl Teqeq1 ,a) (Lsyl Teqeq1 ,b)))
		(theorem F sxv_fnCong ((W V class)) #"W = V -> (sxv_fn W <-> sxv_fn V)"
			'(!! aleqd r @ imeq2d @ imeqd (Lsyl Teqeq2 ws_fstEq) (Lsyl Teqeq2 ws_sndEq)))
		(theorem F sxv_inCong ((W V class)) #"W = V -> (sxv_in W <-> sxv_in V)"
			'(!! aleqd r @ imeq2d @ imeqd (Lsyl Teqeq2 ws_sndEq) (Lsyl Teqeq2 ws_fstEq)))
		(theorem F sxv_fnPAt ((t set) (bound w set)) #"t ec. {w | sxv_fn w} <-> sxv_fn t"
			'(!! mBeta w @ Lsyl sxv_fnCong (bi2i mSetEq)))
		(theorem F sxv_inPAt ((t set) (bound w set)) #"t ec. {w | sxv_in w} <-> sxv_in t"
			'(!! mBeta w @ Lsyl sxv_inCong (bi2i mSetEq)))
		(theorem F sxv_fnEs ((W class) (q set)) #"sxv_fn W -> sx_ind sxr_natv q -> ws_fst q = ws_fst W -> ws_snd q = ws_snd W"
			`(!! get r @ bi1d @ Lsyl ,(part-cong 'ws_fstEq 'ws_sndEq) (bi2i mSetEq)))
		(theorem F sxv_inEs ((W class) (q set)) #"sxv_in W -> sx_ind sxr_natv q -> ws_snd q = ws_snd W -> ws_fst q = ws_fst W"
			`(!! get r @ bi1d @ Lsyl ,(part-cong 'ws_sndEq 'ws_fstEq) (bi2i mSetEq)))
		(theorem F sxv_fnE ((W Q class)) #"sxv_fn W -> sx_ind sxr_natv Q -> ws_fst Q = ws_fst W -> ws_snd Q = ws_snd W"
			`(exp @ !! opsUse q (Lsyl sx_indSet anr) @ Lmpd (Lsyl anr anl) @
				mpbid (Lsyl ,(part-cong 'ws_fstEq 'ws_sndEq) anr) (Lsyl sxv_fnEs (Lsyl anl anl))))
		(theorem F sxv_inE ((W Q class)) #"sxv_in W -> sx_ind sxr_natv Q -> ws_snd Q = ws_snd W -> ws_fst Q = ws_fst W"
			`(exp @ !! opsUse q (Lsyl sx_indSet anr) @ Lmpd (Lsyl anr anl) @
				mpbid (Lsyl ,(part-cong 'ws_sndEq 'ws_fstEq) anr) (Lsyl sxv_inEs (Lsyl anl anl))))
		# proof terms over the 3 x 3 cases of a graph edge `y` and a graph element `r`
		(define (fst h) `(mEqTrd (Lsyl ws_fstEq ,h) (La1i ws_fstPr)))
		(define (snd h) `(mEqTrd (Lsyl ws_sndEq ,h) (La1i ws_sndPr)))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (contra ne eq) `(Lsyl (absurd ,ne) ,eq))
		(define (ex v body) `(Lcom12 @ !! eex ,v @ Lcom12 @ exp ,body))
		(define (b0 k pos)
			(list-ref (list `(Lsyl anl ,pos) `(Lsyl anrl ,pos) `(Lsyl anl (Lsyl anrr ,pos)) `(Lsyl anrl (Lsyl anrr ,pos))
				`(Lsyl anrr (Lsyl anrr ,pos))) k))
		(define (b1 k pos) (list-ref (list `(Lsyl anl ,pos) `(Lsyl anrl ,pos) `(Lsyl anrr ,pos)) k))
		(define rinv '(Lsyl sxv_invI (Lsyl anlr anl)))
		(define (cases3 z c0 c1) `(Lmpd ,rinv (eord (eord ,z ,c0) ,c1)))
		(define (pair-step pat cases)
			`(exp @ Lsyl (bi2i (!! ,pat w)) @ !! iald r @ exp @ exp @ Lmpd (Lsyl (bi1i (!! sxr_natvAt p)) (Lsyl anr anll)) @
				eord (eord ,(car cases) ,(cadr cases)) ,(caddr cases)))
		(define ne-z0 '(sx_nodeNeHead (sxn_necom sym_Z_ne_B0)))
		(define ne-z1 '(sx_nodeNeHead (sxn_necom sym_Z_ne_B1)))
		(define ne-10 '(sx_nodeNeHead (sxn_necom sym_B0_ne_B1)))
		(define ne-01 '(sx_nodeNeHead sym_B0_ne_B1))
		(define hyp-at (λ (pat) `(Lsyl (bi1i (!! ,pat w)) (sylc sx_hypAt an5l (Lsyl anl anlr)))))
		(define fun-step
			(lets ((y0 (b0 4 'anlr)) (y1 (b1 2 'anlr)) (r0 (b0 4 'anr)) (r1 (b1 2 'anr)) (ih (hyp-at 'sxv_fnPAt))
					(same (λ (inj eqf ry yy)
						(tr (snd ry) `(Lsyl ,eqf (sxn_syl3 sxv_fnE ,ih (Lsyl anl anr) (Lsyl ,inj ,(tr (sym (fst ry)) 'anllr (fst yy)))))
							(sym (snd yy))))))
				(pair-step 'sxv_fnPAt
					(list
						`(exp ,(cases3 `(exp ,(tr (snd 'anr) (sym (snd 'anlr))))
							(ex 'q (contra ne-z0 (tr (sym (fst r0)) 'anllr (fst 'anlr))))
							(ex 'q (contra ne-z1 (tr (sym (fst r1)) 'anllr (fst 'anlr))))))
						(ex 'p (cases3 `(exp ,(contra ne-z0 (tr (sym (fst y0)) (sym 'anllr) (fst 'anr))))
							(ex 'q (same 'sxv_b0inj 'Tb0eq r0 y0))
							(ex 'q (contra ne-10 (tr (sym (fst r1)) 'anllr (fst y0))))))
						(ex 'p (cases3 `(exp ,(contra ne-z1 (tr (sym (fst y1)) (sym 'anllr) (fst 'anr))))
							(ex 'q (contra ne-01 (tr (sym (fst r0)) 'anllr (fst y1))))
							(ex 'q (same 'sxv_b1inj 'Tb1eq r1 y1))))))))
		(define inj-step
			(lets ((y0 (b0 4 'anlr)) (y1 (b1 2 'anlr)) (r0 (b0 4 'anr)) (r1 (b1 2 'anr)) (ih (hyp-at 'sxv_inPAt))
					(same (λ (inj eqf ry yy rn yn)
						(tr (fst ry) `(Lsyl ,eqf (sxn_syl3 sxv_inE ,ih (Lsyl anl anr)
								(sxn_syl3 ,inj ,rn ,yn ,(tr (sym (snd ry)) 'anllr (snd yy)))))
							(sym (fst yy))))))
				(pair-step 'sxv_inPAt
					(list
						`(exp ,(cases3 `(exp ,(tr (fst 'anr) (sym (fst 'anlr))))
							(ex 'q `(sylc absurd ,(b0 2 'anr) (sylc sxv_b0z ,(b0 3 'anr) ,(tr (sym (snd r0)) 'anllr (snd 'anlr)))))
							(ex 'q `(sylc absurd (Lsyl sxv_b1z ,(b1 1 'anr)) ,(tr (sym (snd r1)) 'anllr (snd 'anlr))))))
						(ex 'p (cases3
							`(exp @ sylc absurd ,(b0 2 'anlr) (sylc sxv_b0z ,(b0 3 'anlr) ,(tr (sym (snd y0)) (sym 'anllr) (snd 'anr))))
							(ex 'q (same 'sxn_b0inj 'sx_B0_eq r0 y0 (b0 3 'anr) (b0 3 'anlr)))
							(ex 'q `(sylc absurd (sylc sxn_par ,(b1 1 'anr) ,(b0 3 'anlr)) ,(tr (sym (snd r1)) 'anllr (snd y0))))))
						(ex 'p (cases3 `(exp @ sylc absurd (Lsyl sxv_b1z ,(b1 1 'anlr)) ,(tr (sym (snd y1)) (sym 'anllr) (snd 'anr)))
							(ex 'q `(sylc absurd (sylc sxn_par ,(b1 1 'anlr) ,(b0 3 'anr))
								,(sym (tr (sym (snd r0)) 'anllr (snd y1)))))
							(ex 'q (same 'sxn_b1inj 'sx_B1_eq r1 y1 (b1 1 'anr) (b1 1 'anlr)))))))))
		(theorem F sxv_fun ((Q class)) #"sx_ind sxr_natv Q -> sxv_fn Q"
			`(Lsyl (!! eex v @ mpbid (Lsyl sxv_fnCong anl) (Lsyl (bi1i (!! sxv_fnPAt w)) anr)) @
				!! sx_indInd2 i y z ,fun-step))
		(theorem F sxv_inj ((Q class)) #"sx_ind sxr_natv Q -> sxv_in Q"
			`(Lsyl (!! eex v @ mpbid (Lsyl sxv_inCong anl) (Lsyl (bi1i (!! sxv_inPAt w)) anr)) @
				!! sx_indInd2 i y z ,inj-step))))
