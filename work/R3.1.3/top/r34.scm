(define-library (R3.1.3 top r34)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top e2e) F) R3.1.3/top/e2e:)
		(only (R3.1.3 stagebe R3.2.3 x xiLib) xiNat xiSuc)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkE)
		(only (R3.1.3 top e2e) r34p))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/r34"))
		(import-unit F R3.1.3/top/e2e:F)
		(define (app f h . hs) (fold (λ (acc h) (list 'Lmpd h acc)) (list 'Lsyl f h) hs))
		# Below 32 is at most 31: inversion at this successor gives a natural exponent
		(theorem F r34_expNat ((K class)) #"paLT K u20 -> pNat K"
			`(sylc fgt_leNat (bi2i (ordLtCongR ,(xiSuc 31))) (La1i ,(xiNat 31))))
		# Acceptance at the least depth: a valid module, typed arguments, budget room, a table exponent below 32 and the extent
		# bound; the word-literal and depth premises of `r34_accept` follow from validity and room
		(theorem F pub r34_acceptR ((M Args B K class))
			#"ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> paLT (x_addr (p4_extent (p4c_total (r34_blocks M)) (r34_data M Args B K))) u80000000 -> p4c_compile (r34_blocks M) (r34_data M Args B K) = bk_okv (p4c_image (r34_blocks M) (r34_data M Args B K)) /\ (a64_elf (p4c_image (r34_blocks M) (r34_data M Args B K)) /\ a64_start (p4c_image (r34_blocks M) (r34_data M Args B K)) x_entry)"
			(bkE 5
				(app 'r34_accept (r34p 5 1) (list 'Lsyl 'anr (list 'Lsyl 'r34_deep (r34p 5 1)))
					(list 'sylc 'r34_immsValid (r34p 5 1) (r34p 5 2)) (r34p 5 3)
					(list 'Lsyl 'r34_expNat (r34p 5 4)) (r34p 5 4) (list 'Lsyl 'fg_roomB64 (r34p 5 2))
					(r34p 5 5))))
		# The main theorem: every run of the emitted ELF that ends in the Linux `exit` is an outcome of WASM
		(theorem F pub r34_refines ((M Args B K class) (p r tr bit set) (bound c0 w c o k set))
			#"ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> paLT (x_addr (p4_extent (p4c_total (r34_blocks M)) (r34_data M Args B K))) u80000000 -> a64_start (p4c_image (r34_blocks M) (r34_data M Args B K)) p -> x_state (p4c_image (r34_blocks M) (r34_data M Args B K)) p r -> p4c_run (p4c_image (r34_blocks M) (r34_data M Args B K)) p r tr bit -> zEmpty tr /\ E. c0 E. w ((p4c_init (r34_blocks M) (r34_data M Args B K) c0 w /\ fe_mentry M Args c0 w) /\ (ySafeAt (ir_machine word_V (fe_prog M)) (ir_dom (fe_prog M)) c0 /\ E. c E. o ((yReach (ir_machine word_V (fe_prog M)) c0 c /\ yRun (ir_machine word_V (fe_prog M)) c o /\ yExit word_V o bit) /\ ((bit = mz /\ E. k (fe_res M k c /\ fe_wRet M B Args k)) \/ (bit = u1 /\ fe_wTrap M B Args)))))"
			(let*
				((p (λ (i) (r34p 8 i))) (g (λ (i) (list 'Lsyl (p i) 'anl)))
					(deep (λ (v) (list 'Lsyl 'anr (list 'Lsyl 'r34_deep v))))
					(compiled (list 'Lsyl 'anl (list 'Lsyl (app 'r34_acceptR (p 1) (p 2) (p 3) (p 4) (p 5)) 'anl)))
					(run (app 'p4c_refines compiled '(Lsyl anll anr) (g 6) (g 7) (g 8)))
					(sim (app 'fe_simGen2 (g 1) (deep (g 1)) (g 2) (g 3) '(Lsyl anlr anr) '(Lsyl anr anr)))
					(start
						(app 'r34_start (p 1) (p 3) (list 'Lsyl 'r34_arity (p 1)) (list 'Lsyl 'r34_expNat (p 4))
							(list 'Lsyl 'fg_roomB64 (p 2)))))
				(with-dummies (aux1 aux2)
					(bkE 8
						`(iand (Lmpd ,start (Lcom12 (!! eex c0 (!! eex w (Lcom12 (exp (Lsyl anl ,run)))))))
							(Lmpd ,start (!! eximd c0 (!! eximd w (exp (iand (iand (Lsyl anll anr) (Lsyl anr anr))
								,(app 'r34e_fin sim (list 'Lsyl 'r34_progV (g 1)) run)))))))))))
		# Observable form: an exiting run of the emitted ELF emits no event and exits 0 only when WASM returns, 1 only
		# when it traps, under the same budget and arguments
		(theorem F pub r34_e2e ((M Args B K class) (p r tr bit set) (bound k set))
			#"ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> paLT K u20 -> paLT (x_addr (p4_extent (p4c_total (r34_blocks M)) (r34_data M Args B K))) u80000000 -> a64_start (p4c_image (r34_blocks M) (r34_data M Args B K)) p -> x_state (p4c_image (r34_blocks M) (r34_data M Args B K)) p r -> p4c_run (p4c_image (r34_blocks M) (r34_data M Args B K)) p r tr bit -> zEmpty tr /\ ((bit = mz /\ E. k fe_wRet M B Args k) \/ (bit = u1 /\ fe_wTrap M B Args))"
			(bkE 8
				(list 'Lsyl
					'(anim2
						(!! eex c0
							(!! eex w (Lsyl (!! eex c (!! eex o (Lsyl r34e_out anr))) (Lsyl anr anr)))))
					(apply app (cons 'r34_refines (map (λ (i) (r34p 8 i)) (iota 1 1 9)))))))))
