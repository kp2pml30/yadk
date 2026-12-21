# Copied from R3.4b/r34bTerm.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd r34t)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd rangeD) F) R3.1.3/fwd/rangeD:)
		(prefix (only (R3.1.3 fwd term) F) R3.1.3/fwd/term:)
		(prefix (only (frontend wasm module term) F) frontend/wasm/module/term:)
		(prefix (only (R3.1.3 top r34) F) R3.1.3/top/r34:)
		(only (R3.1.3 top coverS) r34c-app)
		(only (backend amd64 block sNode) bkE)
		(only (R3.1.3 top e2e) r34p))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/r34t"))
		(import-unit F R3.1.3/fwd/rangeD:F)
		(import-unit F R3.1.3/fwd/term:F)
		(import-unit F frontend/wasm/module/term:F)
		(import-unit F R3.1.3/top/r34:F)
		# The image emitted for module `M`, arguments `Args`, budget `B` and table exponent `K`
		(def F r34b_y ((M Args B K class)) class #"p4c_image (r34_blocks M) (r34_data M Args B K)")
		# WASM returns (bit 0) or traps (bit 1) under budget `B` and arguments `Args`
		(def F r34b_srcExit ((M B Args class) (bit set) (dummy k set)) wff
			#"(bit = mz /\ E. k fe_wRet M B Args k) \/ (bit = u1 /\ fe_wTrap M B Args)")
		# One result witness for both cases (unconstrained on a trap)
		(theorem F r34b_srcK ((M B Args class) (bit set) (bound k set))
			#"r34b_srcExit M B Args bit -> E. k ((bit = mz /\ fe_wRet M B Args k) \/ (bit = u1 /\ fe_wTrap M B Args))"
			'(eori (imp @ !! eximd k @ exp orl) @ Lsyl (!! iex k) orr))
		# B1.C: for an accepted invocation within the static capacity, from every loaded start the emitted image has a run that
		# makes the Linux `exit` call with status `bit` and no event exactly when WASM returns (bit 0) or traps (bit 1)
		(theorem F pub r34b_terminates ((M Args B K class) (p r bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> (r34b_srcExit M B Args bit <-> p4t_nativeExit (r34b_y M Args B K) p r bit)"
			(let* ((inp (lambda (n j) (list 'Lsyl (r34p 5 j) (r34p n 1))))
					(init (list 'Lsyl 'anll (r34p 7 6))) (world (list 'Lsyl 'anlr (r34p 7 6)))
					(entry (list 'Lsyl 'anr (r34p 7 6)))
					(PEQ (list 'opsSym (list 'Lsyl 'r34_progV (inp 8 1))))
					(REACH (list 'sylc 'r34e_reach PEQ '(Lsyl anll (Lsyl anl anr))))
					(RUN (list 'sylc 'r34e_run PEQ '(Lsyl anlr (Lsyl anl anr))))
					(TERM
						(r34c-app 'fe_termGen (inp 7 1) (list 'Lsyl 'anr (list 'Lsyl 'r34_deep (inp 7 1))) (inp 7 2) (inp 7 3)
							world entry (r34p 7 7)))
					(EXITS
						(list 'Lmpd TERM
							(list '!! 'eximd 'c
								(list '!! 'eximd 'o (list 'exp (list 'iand (list 'iand REACH RUN) '(Lsyl anr (Lsyl anl anr))))))))
					(RANGE (r34c-app 'r34b_range (r34p 7 1) (r34p 7 2) init world entry))
					(COMP (list 'Lsyl 'anl (r34c-app 'r34_acceptR (inp 7 1) (inp 7 2) (inp 7 3) (inp 7 4) (inp 7 5))))
					(BIT
						(list 'Lmpd (r34p 7 7)
							'(eord (exp (Lsyl orl (Lsyl anl anr))) (exp (Lsyl orr (Lsyl anl anr))))))
					(NAT (r34c-app 'p4t_term COMP init (r34p 7 3) RANGE EXITS BIT))
					(SRC
						(list 'Lmpd (list 'Lsyl 'r34b_srcK (r34p 6 5))
							(list 'Lcom12 (list '!! 'eex 'k (list 'Lcom12 (list 'exp NAT))))))
					(START
						(r34c-app 'r34_start (inp 5 1) (inp 5 3) (list 'Lsyl 'r34_arity (inp 5 1)) (list 'Lsyl 'r34_expNat (inp 5 4))
							(list 'Lsyl 'fg_roomB64 (inp 5 2))))
					(FWD
						(list 'exp
							(list 'Lmpd START
								(list 'Lcom12 (list '!! 'eex 'c0 (list '!! 'eex 'w (list 'Lcom12 (list 'exp SRC))))))))
					(E2E
						(list 'Lsyl 'anr
							(r34c-app 'r34_e2e (inp 5 1) (inp 5 2) (inp 5 3) (inp 5 4) (inp 5 5) (r34p 5 3) (r34p 5 4)
								(list 'Lsyl 'anr (r34p 5 5)))))
					(REV (list 'Lcom12 (list '!! 'eex 'tr (list 'Lcom12 (list 'exp E2E))))))
				(with-dummies (aux1) (bkE 4 (list 'ibid FWD REV)))))
		# B1.C, unlabelled: the emitted image exits with some status exactly when WASM returns or traps
		(theorem F pub r34b_terminatesE ((M Args B K class) (p r set) (bound bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> (E. bit r34b_srcExit M B Args bit <-> E. bit p4t_nativeExit (r34b_y M Args B K) p r bit)"
			(bkE 4
				(list '!! 'exeqd 'bit
					(r34c-app 'r34b_terminates (r34p 4 1) (r34p 4 2) (r34p 4 3) (r34p 4 4)))))))
