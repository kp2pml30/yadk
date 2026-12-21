# Transpiled once from R3.1.3/fg/xmem.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xmem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module xmemDefs) F) frontend/wasm/module/xmemDefs:)
		(only (model wasm core cong) ws-cw)
		(only (model wasm validation example) ws-xlt ws-xnk)
		(only (frontend wasm module xmemDefs) fgxm-add fgxm-seq fgxm-set))
	(export F fgxm-entry fgxm-path)
	(begin
		(define F (unit "frontend/wasm/module/xmem"))
		(import-unit F frontend/wasm/module/xmemDefs:F)
		(theorem F fgxm_at0 () #"ws_at (ws_funcs fgxm_mod) mz = fgxm_f0"
			(mm1-proof
				(tac-bind
					(tac-bind (fgxm-set 'fgxm_f0)
						(lambda (%v1)
							(tac-bind (fgxm-seq '(seq_cons (fgxm_f1) (bytes_empty)))
								(lambda (%v2) (tac-return (list 'ws_atCons0 %v1 %v2))))))
					(lambda (%v3) (tac-return (list 'mEqTr '(ws_atEq ws_getFuncs mEqId) %v3))))))
		(theorem F fgxm_at1 () #"ws_at (ws_funcs fgxm_mod) fgxm_one = fgxm_f1"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind (fgxm-seq '(seq_cons (fgxm_f1) (bytes_empty)))
							(lambda (%v4) (tac-return (list 'ws_atConsS 'pZeroNat %v4))))
						(lambda (%v6)
							(tac-bind
								(tac-bind (fgxm-set 'fgxm_f1) (lambda (%v5) (tac-return (list 'ws_atCons0 %v5 '(! seq_emptySeq seq_univ)))))
								(lambda (%v7) (tac-return (list 'mEqTr %v6 %v7))))))
					(lambda (%v8) (tac-return (list 'mEqTr '(ws_atEq ws_getFuncs mEqId) %v8))))))
		(theorem F fgxm_args () #"seq_of ws_xArgs fgxm_one seq_univ"
			'(ws_xOneSeq (ws_natSet (pSuccNat pZeroNat))))
		(theorem F fgxm_roomArgs () #"ws_le (ws_len ws_xI32) (ws_len ws_xArgs)"
			'(mpbir (ws_leCong ws_xLenI (ws_lenOf fgxm_args)) (ordLtSuccSelf (pSuccNat pZeroNat))))
		(theorem F fgxm_in () #"ws_in (ws_pages fgxm_mod) (ws_ea fgxm_one ws_dtArg)"
			'(mpbir (bitr (ws_inCong ws_dtEa1) (ordLtCongR fgxm_size)) ws_oneLtPage))
		(theorem F fgxm_read () #"ws_at fgxm_post (ws_ea fgxm_one ws_dtArg) = u1"
			'(mEqTr (ws_atEq mEqId ws_dtEa1) (mEqTr (ws_readAfterWrite (pSuccNat pZeroNat) tu1) fgxm_rem)))
		(theorem F fgxm_end () #"pAdd fgxm_one fgxm_last = u10000"
			'(mEqTr (Teqcom (TaddSass (pSuccNat pZeroNat) ws_fillNat)) (mEqTr (Taddeq1 ws_two) ws_fillPage)))
		(theorem F fgxm_out () #"~ ws_in (ws_pages fgxm_mod) (ws_ea u1 (ws_pr mz fgxm_last))"
			'(mtbir (bitr (ws_inCong (mEqTr (pAddEq Tb10 ws_sndPr) fgxm_end)) (ordLtCongR fgxm_size))
				(ordIrrefl tu10000)))
		# With the old zero byte the same final access would be in bounds, at 65535 rather than 65536
		(theorem F pub fgxm_stale ()
			#"ws_at fgxm_mem fgxm_one = mz /\ ws_in (ws_pages fgxm_mod) (ws_ea mz (ws_pr mz fgxm_last))"
			'(iani (ws_repAt0 tu10000 (pSuccNat pZeroNat) ws_oneLtPage)
				(mpbir
					(bitr
						(ws_inCong (mEqTr (pAddEq mEqId ws_sndPr) (Dadd01 (La1i (pSuccNat ws_fillNat)) tru)))
						(ordLtCongR fgxm_size))
					(gLt pZeroNat
						(mEqTr (pAdd0 (pSuccNat (pSuccNat ws_fillNat)))
							(mEqTr (Teqcom (Dadd11 (La1i (pSuccNat ws_fillNat)) tru)) fgxm_end))))))
		(define (fgxm-entry lookupF cost add room)
			(list 'mEqTr '(ws_doCall ws_runLive ws_getCode)
				(list 'mEqTr
					(list 'ws_ruleCall lookupF 'fgxm_roomArgs
						(list 'mpbir (list 'ws_leCong (list 'mEqTr (list 'pAddEq 'mEqId cost) add) 'mEqId)
							room))
					(list 'ws_runEq 'mEqId 'mEqId
						'(mEqTr
							(ws_appEq
								(mEqTr (ws_revEq (mEqTr (ws_takeEq mEqId ws_xLenI) (ws_takeAll fgxm_args))) (ws_revOne (ws_natSet (pSuccNat pZeroNat))))
								(mEqTr (ws_repEq ws_lenEmpty) ws_repZero)) (ws_appEmptyR fgxm_args)) 'mEqId
						'(ws_prEq
							(ws_frameEq ws_xLenI mEqId
								(mEqTr (ws_dropEq mEqId ws_xLenI) (ws_dropAll fgxm_args)) mEqId mEqId mEqId)
							mEqId) (list 'mEqTr (list 'pAddEq 'mEqId cost) add) 'mEqId))))
		(theorem F fgxm_e1 () #"ws_next fgxm_mod fgxm_nine fgxm_start = fgxm_s1"
			(fgxm-entry 'fgxm_at0 'fgxm_cost0 (fgxm-add 0 5) (ws-xlt 5 10)))
		(theorem F fgxm_e2 () #"ws_next fgxm_mod fgxm_nine fgxm_s1 = fgxm_s2"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(theorem F fgxm_e3 () #"ws_next fgxm_mod fgxm_nine fgxm_s2 = fgxm_s3"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(theorem F fgxm_e4 () #"ws_next fgxm_mod fgxm_nine fgxm_s3 = fgxm_s4"
			'(mEqTr (ws_doStore ws_runLive ws_getCode) @ mEqTr
				(ws_ruleStoreHit (ws_natSet (pSuccNat pZeroNat)) (ws_natSet tu1) (! seq_emptySeq seq_univ)
					fgxm_in) (ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId (ws_store1Eq mEqId ws_dtEa1 mEqId))))
		(theorem F fgxm_e5 () #"ws_next fgxm_mod fgxm_nine fgxm_s4 = fgxm_s5"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(theorem F fgxm_e6 () #"ws_next fgxm_mod fgxm_nine fgxm_s5 = fgxm_s6"
			(fgxm-entry 'fgxm_at1 'fgxm_cost1 (fgxm-add 5 4) (ws-xlt 9 10)))
		(theorem F fgxm_e7 () #"ws_next fgxm_mod fgxm_nine fgxm_s6 = fgxm_s7"
			'(mEqTr (ws_doGet ws_runLive ws_getCode) @ mEqTr ws_ruleGet
				(ws_runEq mEqId
					(seq_consCongX (ws_atCons0 (ws_natSet (pSuccNat pZeroNat)) (! seq_emptySeq seq_univ)))
					mEqId mEqId mEqId mEqId mEqId)))
		(theorem F fgxm_e8 () #"ws_next fgxm_mod fgxm_nine fgxm_s7 = fgxm_s8"
			'(mEqTr (ws_doRet ws_runLive ws_getCode) @ mEqTr ws_ruleRetTop @ mEqTr
				(ws_ruleReturnFrame (ws_one1 (ws_natSet (pSuccNat pZeroNat))))
				(ws_runEq mEqId (mEqTr (ws_appEq (ws_takeAll fgxm_args) mEqId) (ws_appEmptyR fgxm_args)) mEqId
					mEqId mEqId mEqId mEqId)))
		(theorem F fgxm_e9 () #"ws_next fgxm_mod fgxm_nine fgxm_s8 = fgxm_s9"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoadHit (ws_natSet (pSuccNat pZeroNat)) (! seq_emptySeq seq_univ) fgxm_in)
				(ws_runEq mEqId (seq_consCongX fgxm_read) mEqId mEqId mEqId mEqId mEqId)))
		(theorem F fgxm_e10 () #"ws_next fgxm_mod fgxm_nine fgxm_s9 = ws_bounds fgxm_post"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode)
				(ws_ruleLoadMiss (ws_natSet tu1) (! seq_emptySeq seq_univ) fgxm_out)))
		(define (fgxm-path p es ts)
			(mm1-lazy
				(if (mm1-null? es) (tac-return p)
					(tac-bind
						(tac-bind (fgxm-set (car ts))
							(lambda (%v11)
								(tac-return (list 'ws_stepsNext p (list 'ws_runEdge (car es)) %v11))))
						(lambda (%v12) (fgxm-path %v12 (cdr es) (cdr ts)))))))
		# Ten live edges from host boot: the stored byte survives call and return and causes a bounds trap, not a budget trap
		(theorem F pub fgxm_trace ()
			#"ws_steps fgxm_mod fgxm_nine (ms fgxm_nine) (ws_boot fgxm_mod ws_xArgs) (ws_bounds fgxm_post)"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind (fgxm-set 'fgxm_start)
							(lambda (%v13) (tac-return (list 'ws_stepsRefl %v13))))
						(lambda (%v14)
							(fgxm-path %v14
								'(fgxm_e1 fgxm_e2 fgxm_e3 fgxm_e4 fgxm_e5 fgxm_e6 fgxm_e7 fgxm_e8 fgxm_e9 fgxm_e10)
								'(fgxm_s1 fgxm_s2 fgxm_s3 fgxm_s4 fgxm_s5 fgxm_s6 fgxm_s7 fgxm_s8 fgxm_s9 (ws_bounds (fgxm_post))))))
					(lambda (%v15) (tac-return (list 'mpbir '(ws_stepsCongS fgxm_boot) %v15))))))
		(theorem F fgxm_staleLast () #"paLT fgxm_last u10000"
			'(gLt pZeroNat
				(mEqTr (pAdd0 (pSuccNat (pSuccNat ws_fillNat)))
					(mEqTr (Teqcom (Dadd11 (La1i (pSuccNat ws_fillNat)) tru)) fgxm_end))))
		(theorem F fgxm_zeroEa () #"ws_ea mz (ws_pr mz fgxm_last) = fgxm_last"
			'(mEqTr (pAddEq mEqId ws_sndPr) (Dadd01 (La1i (pSuccNat ws_fillNat)) tru)))
		(theorem F fgxm_stale1 ()
			#"ws_next fgxm_mod fgxm_nine (fgxm_c fgxm_load ws_xArgs fgxm_mem) = fgxm_c fgxm_check ws_xZero fgxm_mem"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoadHit (ws_natSet (pSuccNat pZeroNat)) (! seq_emptySeq seq_univ) fgxm_in)
				(ws_runEq mEqId (seq_consCongX (mEqTr (ws_atEq mEqId ws_dtEa1) (anl fgxm_stale))) mEqId mEqId
					mEqId mEqId mEqId)))
		(theorem F fgxm_stale2 ()
			#"ws_next fgxm_mod fgxm_nine (fgxm_c fgxm_check ws_xZero fgxm_mem) = fgxm_c mz ws_xZero fgxm_mem"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoadHit (ws_natSet pZeroNat) (! seq_emptySeq seq_univ) (anr fgxm_stale))
				(ws_runEq mEqId
					(seq_consCongX
						(mEqTr (ws_atEq mEqId fgxm_zeroEa)
							(ws_repAt0 tu10000 (pSuccNat ws_fillNat) fgxm_staleLast))) mEqId mEqId mEqId mEqId
					mEqId)))
		(theorem F fgxm_stale3 ()
			#"ws_next fgxm_mod fgxm_nine (fgxm_c mz ws_xZero fgxm_mem) = ws_run mz ws_xZero bytes_empty mz mz mz fgxm_mem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr (ws_ruleEndFrame (ws_lenOf ws_xI32Seq)) @ mEqTr
				(ws_ruleReturnFrame (ws_one1 (ws_natSet pZeroNat)))
				(ws_runEq mEqId (mEqTr (ws_appEq (ws_takeAll ws_xI32Seq) mEqId) (ws_appEmptyR ws_xI32Seq))
					mEqId mEqId mEqId mEqId mEqId)))
		(theorem F fgxm_stale4 ()
			#"ws_next fgxm_mod fgxm_nine (ws_run mz ws_xZero bytes_empty mz mz mz fgxm_mem) = ws_ok ws_xZero fgxm_mem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot))
		# Replacing only the resumed heap by the original heap would return normally in four edges instead of trapping
		(theorem F pub fgxm_staleReturn ()
			#"ws_steps fgxm_mod fgxm_nine ws_n4 (fgxm_c fgxm_load ws_xArgs fgxm_mem) (ws_ok ws_xZero fgxm_mem)"
			(mm1-proof
				(tac-bind
					(tac-bind (fgxm-set '(fgxm_c (fgxm_load) (ws_xArgs) (fgxm_mem)))
						(lambda (%v16) (tac-return (list 'ws_stepsRefl %v16))))
					(lambda (%v17)
						(fgxm-path %v17 '(fgxm_stale1 fgxm_stale2 fgxm_stale3 fgxm_stale4)
							'((fgxm_c (fgxm_check) (ws_xZero) (fgxm_mem)) (fgxm_c (mz) (ws_xZero) (fgxm_mem))
								(ws_run (mz) (ws_xZero) (bytes_empty) (mz) (mz) (mz) (fgxm_mem))
								(ws_ok (ws_xZero) (fgxm_mem))))))))
		(theorem F fgxm_count ((K L M class))
			#"K = L -> (ws_steps fgxm_mod fgxm_nine K (ws_boot fgxm_mod ws_xArgs) (ws_bounds M) <-> ws_steps fgxm_mod fgxm_nine L (ws_boot fgxm_mod ws_xArgs) (ws_bounds M))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(ws-cw '(ws_steps (fgxm_mod) (fgxm_nine) K (ws_boot (fgxm_mod) (ws_xArgs)) (ws_bounds M))
						'K))))
		(theorem F fgxm_memory ((M N K class))
			#"M = N -> (ws_steps fgxm_mod fgxm_nine K (ws_boot fgxm_mod ws_xArgs) (ws_bounds M) <-> ws_steps fgxm_mod fgxm_nine K (ws_boot fgxm_mod ws_xArgs) (ws_bounds N))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(ws-cw '(ws_steps (fgxm_mod) (fgxm_nine) K (ws_boot (fgxm_mod) (ws_xArgs)) (ws_bounds M))
						'M))))
		(theorem F pub fgxm_trap () #"fe_wTrap fgxm_mod fgxm_nine ws_xArgs"
			`(ax_mp (ws_natSet ,(ws-xnk 10)) @ !! eximi n @ mpi fgxm_postSet @ !! eximd m @ exp @ Lsyl orr
				@ mpbird (Lsyl fgxm_memory anr) (mpbird (Lsyl fgxm_count anl) (La1i fgxm_trace))))))
