# Transpiled once from R2.3.2/yair/sumJumps.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair sumJumps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair sum) F) R2.3.2/yair/sum:)
		(prefix (only (R2.3.2 yair progress) F) R2.3.2/yair/progress:)
		(only (R2.3.2 yair slots) ealN pj pjL)
		(only (R2.3.2 yair sum) conjL law))
	(export F tk tw tlayer tbody)
	(begin
		(define F (unit "R2.3.2/yair/sumJumps"))
		(import-unit F R2.3.2/yair/sum:F)
		(import-unit F R2.3.2/yair/progress:F)
		# Preservation rules do not ask that an instruction succeeds: UB is not a jump
		(theorem F jump_res
			((bound x set) (o d set) (G wff) (R K (wff x)) (F Z wff) (hk #"F -> R -> K -> yJc o d -> Z"))
			#"F -> yRes o G x R K -> yJc o d -> Z"
			'(eord (Lcom12 @ Lsyl (!! eex x @ Lcom12 @ impd hk) anr)
				(exp @ exp @ sylc absurd (Lsyl yJcNotU anr) (Lsyl anrr anl))))
		(theorem F jump_branch
			((V class) (o b d set) (K1 K2 F Z wff) (h1 #"F -> K1 -> yJc o d -> Z")
				(h2 #"F -> K2 -> yJc o d -> Z"))
			#"F -> yBr V o b K1 K2 -> yJc o d -> Z"
			'(eord (eord (syl5 anr h1) (syl5 anr h2))
				(exp @ exp @ sylc absurd (Lsyl yJcNotU anr) (Lsyl anrr anl))))
		(theorem F jump_dec
			((bound x r set) (e set) (W class) (K (wff x r)) (F Z wff) (hk #"F -> x ec. W -> K -> Z"))
			#"F -> yDec e W x r K -> Z"
			'(Lcom12 @ !! eex x @ !! eex r @ Lcom12 @ exp @ Lmpd anrr @ Lmpd (Lsyl anr anrl) @ Lsyl hk anl))
		(theorem F jump_target
			((bound c set) (o v e d set) (E class) (F wff) (hk #"F -> zOp v e c -> c ec. E"))
			#"F -> yJmp o v e -> yJc o d -> d ec. E"
			'(Lcom12 @ !! eex c @ Lcom12 @ exp @ exp @ mpbid (Lsyl clCong @ sylc yJcInj (Lsyl anrr anl) anr)
				(Lmpd (Lsyl anrl anl) (Lsyl hk anll))))
		(theorem F sum_doneTyped ((V class) (aret ret acc st z b e c set))
			#"wW V c64 acc /\ ret ec. yAt1 aret /\ zEmpty z /\ zOp st z b /\ zOp acc b e /\ zOp ret e c -> c ec. sumCB V aret"
			`(sylibr ctrMem @ iand (Lsyl ex2Of anr) @ !! iald v @ !! iald a @ exp @ iand
				(sylc eqtr (Lsyl anl @ sylc opInject anr (Lsyl anr anl))
					(Lsyl (bi1i at1Mem) (Lsyl ,(pj 4) anl)))
				(mpbird (Lsyl clCong @ Lsyl anr @ sylc opInject anr (Lsyl anr anl))
					(Lsyl retEntry @ Lsyl (iand (iand (iand ,(pjL 5) ,(pj 3)) ,(pj 2)) ,(pj 1)) anl))))
		(define (tk k j) (list 'Lsyl (if (= j 10) (pjL 10) (pj j)) (pjL (* 2 k))))
		(define (tw k)
			(if (< k 4) (list 'Lsyl '(bi2i sWMem) (tk (- k 1) (- 11 k))) (if (= k 4) (tk 3 7) '(La1i anyIn))))
		(define-values (tlayer tbody)
			(letrec
				((tlayer (lambda (k) (list 'Lmpd (tk (- k 1) k) (list 'decAOf (tw k) (tbody k)))))
					(tbody
						(lambda (k)
							(if (= k 5) `(exp (exp (iand (mpbird (Lsyl emptyCong anr) ,(tk 5 6)) (La1i tru))))
								(list 'exp (list 'exp (list 'mpbird '(Lsyl decACongE anr) (tlayer (+ k 1)))))))))
				(values tlayer tbody)))
		(theorem F sum_stepTyped ((bound p n acc ret st z0 m1 m2 m3 m4 e c set) (V R class) (asum set))
			#"wW V c64 p /\ wW V c64 n /\ wW V c64 acc /\ ret ec. R /\ zEmpty z0 /\ zOp st z0 m1 /\ zOp ret m1 m2 /\ zOp acc m2 m3 /\ zOp n m3 m4 /\ zOp p m4 e /\ zOp asum e c -> c ec. sumTA V R asum"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				`(sylibr ctrMem @ iand (Lsyl ex2Of anr) @ !! iald v @ !! iald a @ exp @ iand
					(Lsyl anl @ sylc opInject anr (Lsyl anr anl))
					(mpbird (Lsyl decACongE @ Lsyl anr @ sylc opInject anr (Lsyl anr anl))
						(Lsyl ,(tlayer 1) anl)))))
		(theorem F sum_armReturnTyped ((bound o d set) (V class) (asum aret acc ret st set))
			#"wW V c64 acc /\ ret ec. yAt1 aret -> sumArm1 o ret acc st -> yJc o d -> d ec. sumTyped V asum aret"
			'(!! wpMk0 aux2 @ exp @ !! wpMk aux3 @ exp @ !! wpMk aux4 @ exp @ !! jump_target c @ exp @ sylibr (!! uMem aux1) @ orrd
				sum_doneTyped))
		(theorem F sum_armStepTyped
			((bound o d p n acc ret st set) (V class) (heap asum aret set) (hL #"sumLaws V"))
			#"ret ec. yAt1 aret -> sumArm2 V heap asum o p n acc ret st -> yJc o d -> d ec. sumTyped V asum aret"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
				`(jump_res @ a1d @ jump_res @ a1d @ jump_res @ exp @ jump_res @ a1d @ jump_res @ exp @
					jump_res @ exp @ wpMk0 @ exp @ wpMk @ exp @ wpMk @ exp @ wpMk @ exp @ wpMk @ exp @ wpMk @
					exp @ !! jump_target c @ exp @ sylibr uMem @ orld @ Lsyl sum_stepTyped
					,(conjL
						(list (list 'Lsyl (ealN 3 (law 16)) (pj 8)) (list 'Lsyl (ealN 3 (law 14)) (pj 7))
							(list 'Lsyl (ealN 3 (law 16)) (pj 9)) (pjL 10) (pj 6) (pj 5) (pj 4) (pj 3) (pj 2)
							(pj 1) (pj 0))))))
		(theorem F sum_bodyTyped ((bound o d set) (V class) (heap asum aret e set) (hL #"sumLaws V"))
			#"sumBody V (yAt1 aret) heap asum e o -> yJc o d -> d ec. sumTyped V asum aret"
			'(ax_mp tru @ !! jump_dec aux8 aux1 @ a1d @ !! jump_dec aux9 aux2 @ a1d @ !! jump_dec aux10 aux3 @ exp @ !! jump_dec aux11 aux5 @ exp @ !! jump_dec aux12 aux4 @
				a1d @ syl5 anr @ !! jump_res aux6 @ a1d @ !! jump_res aux7 @ a1d @ jump_branch
				(Lsyl sum_armReturnTyped @ iand (Lsyl (bi1i sWMem) anlr) anr)
				(Lsyl (sum_armStepTyped hL) anr)))
		(theorem F sum_exitTyped ((bound o d set) (V class) (e set) (Z (wff d)))
			#"retBody V e o -> yJc o d -> Z"
			'(ax_mp tru @ !! jump_dec aux1 aux4 @ a1d @ !! jump_dec aux2 aux3 @ a1d @ syl5 anr @ !! jump_res aux5 @ a1d @ jump_branch
				(La1i @ Lsyl eal @ Lsyl anr @ !! yXGood d) (La1i @ Lsyl eal @ Lsyl anr @ !! yXGood d)))
		(theorem F jump_eval
			((bound v e o d set) (P (wff v e o)) (E class) (c t set) (h #"P -> yJc o d -> d ec. E"))
			#"E. v E. e zOp v e c -> (zOp c o t -> A. v A. e (zOp v e c -> P)) -> zOp c o t -> A. d (yJc o d -> d ec. E)"
			'(exp @ exp @ sylc ex2E (Lsyl (!! alimi v @ !! alimi e @ imim2i (!! iald d h)) (Lmpd anr anlr))
				anll))
		(theorem F pub jump_check
			((bound c v e o d set) (P (wff v e o)) (E class) (hs #"c ec. E -> E. v E. e zOp v e c")
				(h #"P -> yJc o d -> d ec. E"))
			#"yTypedJump (yProg v e o P) E"
			'(!! ax_gen c @ Lsyl
				(!! iald q @ Lcom12 @ !! eex t @ Lcom12 @ exp @ Lmpd anrl @ Lsyl
					(!! get o @ bi1d @ imeqd opCongB @ !! aleqd d @ imeq1d yJcCongO) @ Lmpd
					(Lsyl progAll anrr) (Lsyl (!! alimd o @ jump_eval h) anl)) hs))
		(theorem F pub sum_jumps ((V class) (heap asum aret set) (hL #"sumLaws V"))
			#"yTypedJump (sumPc V heap asum aret) (sumTyped V asum aret)"
			'(!! jump_check aux3 aux2 aux4 aux5 aux6 (sylbi (!! uMem aux1) @ eor (Lsyl anl (bi1i ctrMem)) (Lsyl anl (bi1i ctrMem)))
				(eor (Lsyl (sum_bodyTyped hL) anr) (Lsyl sum_exitTyped anr))))))
