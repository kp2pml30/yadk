# Transpiled once from R3.4a/r34.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a r34)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a e2e) F) R3.4a/e2e:)
		(only (R3.2.3 x xiLib) xiNat xiSuc)
		(only (R3.4a coverS) r34c-app)
		(only (R3.4a decls) r34c-exps)
		(only (R3.4a e2e) r34p))
	(export F)
	(begin
		(define F (unit "R3.4a/r34"))
		(import-unit F R3.4a/e2e:F)
		# Below 32 is at most 31: inversion at this successor gives a natural exponent
		(theorem F pub r34_expNat ((K class)) #"paLT K u20 -> pNat K"
			`(sylc fgt_leNat (bi2i (ordLtCongR ,(xiSuc 31))) (La1i ,(xiNat 31))))
		# Acceptance at the least depth: a valid module, typed arguments, budget room, a table exponent below 32 and the layout
		# bound; the word-literal and depth premises of `r34_accept` follow from validity and room
		(theorem F pub r34_acceptR ((M Args B K class))
			#"ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> paLT (bk_ca (r34_blocks M) (bk_ncells (r34_data M Args B K))) u80000000 -> bk_compile (r34_blocks M) (r34_data M Args B K) = bk_okv (bk_image (r34_blocks M) (r34_data M Args B K)) /\ (a64_elf (bk_image (r34_blocks M) (r34_data M Args B K)) /\ a64_start (bk_image (r34_blocks M) (r34_data M Args B K)) x_entry)"
			(r34c-exps 5
				(r34c-app 'r34_accept (r34p 5 1) (list 'Lsyl 'anr (list 'Lsyl 'r34_deep (r34p 5 1)))
					(list 'sylc 'r34_immsValid (r34p 5 1) (r34p 5 2)) (r34p 5 3)
					(list 'Lsyl 'r34_expNat (r34p 5 4)) (r34p 5 4) (list 'Lsyl 'fg_roomB64 (r34p 5 2))
					(r34p 5 5))))
		# R3.4a: a valid memory-free module, typed arguments, budget room, a table exponent below 32 and the layout bound.
		# Every run of the emitted ELF from a loaded start that ends in the Linux `exit` emits no event, and its start
		# configuration `c0` (the backend's initial state, the frontend's host entry) is safe in YAIR. From `c0` the program
		# reaches `c` with an outcome that exits with that bit: 0 only when WASM returns results `k` held at `c`, 1 only when it traps
		(theorem F pub r34_refines ((M Args B K class) (p r tr bit set) (bound c0 w c o k set))
			#"ws_valid M -> fe_noMem M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> paLT (bk_ca (r34_blocks M) (bk_ncells (r34_data M Args B K))) u80000000 -> a64_start (bk_image (r34_blocks M) (r34_data M Args B K)) p -> x_state (bk_image (r34_blocks M) (r34_data M Args B K)) p r -> a64_run (bk_image (r34_blocks M) (r34_data M Args B K)) p r tr bit -> zEmpty tr /\ E. c0 E. w ((bk_init (r34_blocks M) (r34_data M Args B K) c0 w /\ fe_entry M Args c0 w) /\ (ySafeAt (ir_machine word_V (fe_prog M)) (ir_dom (fe_prog M)) c0 /\ E. c E. o ((yReach (ir_machine word_V (fe_prog M)) c0 c /\ yRun (ir_machine word_V (fe_prog M)) c o /\ yExit word_V o bit) /\ ((bit = mz /\ E. k (fe_res M k c /\ fe_wRet M B Args k)) \/ (bit = u1 /\ fe_wTrap M B Args)))))"
			(mm1-proof
				(let*
					((G (lambda (i) (list 'Lsyl (r34p 9 i) 'anl)))
						(COMP
							(list 'Lsyl 'anl
								(list 'Lsyl (r34c-app 'r34_acceptR (r34p 9 1) (r34p 9 3) (r34p 9 4) (r34p 9 5) (r34p 9 6)) 'anl)))
						(REF (r34c-app 'bk_refines COMP '(Lsyl anll anr) (G 7) (G 8) (G 9)))
						(SIM (r34c-app 'r34_simGen (G 1) (G 2) (G 3) (G 4) '(Lsyl anlr anr) '(Lsyl anr anr)))
						(FIN (r34c-app 'r34e_fin SIM (list 'Lsyl 'r34_progV (G 1)) REF))
						(START
							(r34c-app 'r34_start (r34p 9 4) (list 'Lsyl 'r34_arity (r34p 9 1))
								(list 'Lsyl 'r34_expNat (r34p 9 5)) (list 'Lsyl 'fg_roomB64 (r34p 9 3))))
						(ZE
							(list 'Lmpd START
								(list 'Lcom12 (list '!! 'eex 'c0 (list '!! 'eex 'w (list 'Lcom12 (list 'exp (list 'Lsyl 'anl REF))))))))
						(EXS
							(list 'Lmpd START
								(list '!! 'eximd 'c0 (list '!! 'eximd 'w (list 'exp (list 'iand '(iand (Lsyl anll anr) (Lsyl anr anr)) FIN)))))))
					(with-dummies (aux1 aux2) (r34c-exps 9 (list 'iand ZE EXS))))))
		# R3.4a, observable form: an exiting run of the emitted ELF emits no event and exits 0 only when WASM returns, 1 only
		# when it traps, under the same budget and arguments
		(theorem F pub r34_e2e ((M Args B K class) (p r tr bit set) (bound k set))
			#"ws_valid M -> fe_noMem M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> paLT (bk_ca (r34_blocks M) (bk_ncells (r34_data M Args B K))) u80000000 -> a64_start (bk_image (r34_blocks M) (r34_data M Args B K)) p -> x_state (bk_image (r34_blocks M) (r34_data M Args B K)) p r -> a64_run (bk_image (r34_blocks M) (r34_data M Args B K)) p r tr bit -> zEmpty tr /\ ((bit = mz /\ E. k fe_wRet M B Args k) \/ (bit = u1 /\ fe_wTrap M B Args))"
			(r34c-exps 9
				(list 'Lsyl
					'(anim2
						(!! eex c0
							(!! eex w (Lsyl (!! eex c (!! eex o (Lsyl r34e_out anr))) (Lsyl anr anr)))))
					(mm1-apply-variadic r34c-app 'r34_refines
						(map (lambda (i) (r34p 9 i)) '(1 2 3 4 5 6 7 8 9))))))))
