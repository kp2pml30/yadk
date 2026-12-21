# Transpiled once from R3.1.3/fg/xmem2Trace.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xmem2Trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module xmem2Defs) F) frontend/wasm/module/xmem2Defs:)
		(prefix (only (frontend wasm module ty) F) frontend/wasm/module/ty:)
		(only (model wasm core cong) ws-cw)
		(only (model wasm validation example) ws-xlt ws-xnk)
		(only (frontend wasm module xmem) fgxm-entry)
		(only (frontend wasm module xmem2Defs) fg2-set)
		(only (frontend wasm module xmemDefs) fgxm-add))
	(export F fg2-push fg2-load fg2-return fg2-path fg2-ok fg2-zero0 fg2-zeroLast)
	(begin
		(define F (unit "frontend/wasm/module/xmem2Trace"))
		(import-unit F frontend/wasm/module/xmem2Defs:F)
		(import-unit F frontend/wasm/module/ty:F)
		(theorem F fg2_in () #"ws_in (ws_pages fg2_mod) (ws_ea mz ws_dtArg)"
			'(mpbir (bitr (ws_inCong ws_dtEa0) (ordLtCongR fg2_size)) ws_zeroLtPage))
		(theorem F fg2_out () #"~ ws_in (ws_pages fg2_mod) (ws_ea u1 (ws_pr mz fgxm_last))"
			'(mtbir (bitr (ws_inCong (mEqTr (pAddEq Tb10 ws_sndPr) fgxm_end)) (ordLtCongR fg2_size))
				(ordIrrefl tu10000)))
		(theorem F fg2_checkIn () #"ws_in (ws_pages fg2_mod) (ws_ea mz (ws_pr mz fgxm_last))"
			'(mpbir (bitr (ws_inCong fgxm_zeroEa) (ordLtCongR fg2_size)) fgxm_staleLast))
		(define fg2-push '(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(define (fg2-load ea in read)
			`(mEqTr (ws_doLoad ws_runLive ws_getCode)
				(mEqTr (ws_ruleLoadHit (ws_natSet pZeroNat) (! seq_emptySeq seq_univ) ,in)
					(ws_runEq mEqId (seq_consCongX (mEqTr (ws_atEq mEqId ,ea) ,read)) mEqId mEqId mEqId mEqId
						mEqId))))
		(define fg2-return
			'(mEqTr (ws_doEnd ws_runLive ws_getCode)
				(mEqTr (ws_ruleEndFrame (ws_lenOf ws_xI32Seq))
					(mEqTr (ws_ruleReturnFrame (ws_one1 (ws_natSet pZeroNat)))
						(ws_runEq mEqId
							(mEqTr (ws_appEq (ws_takeAll ws_xI32Seq) mEqId) (ws_appEmptyR ws_xI32Seq)) mEqId
							mEqId mEqId mEqId mEqId)))))
		(define (fg2-path start es ts)
			(mm1-lazy
				(if (mm1-null? es) (tac-return start)
					(tac-bind
						(tac-bind (fg2-set (car ts))
							(lambda (%v3)
								(tac-return (list 'ws_stepsNext start (list 'ws_runEdge (car es)) %v3))))
						(lambda (%v4) (fg2-path %v4 (cdr es) (cdr ts)))))))
		(theorem F fg2_enter () #"ws_next fg2_mod fgxm_nine fgxm_start = fg2_c fgxm_addr bytes_empty fgxm_mem"
			(fgxm-entry 'fg2_at0 'fg2_cost0 (fgxm-add 0 4) (ws-xlt 4 10)))
		(theorem F fg2_call ()
			#"ws_next fg2_mod fgxm_nine (fg2_c fgxm_call ws_xArgs fgxm_mem) = fg2_h fg2_body bytes_empty fgxm_mem"
			(fgxm-entry 'fg2_at1 'fg2_cost1 (fgxm-add 4 5) (ws-xlt 9 10)))
		(theorem F fg2_write ()
			#"ws_next fg2_mod fgxm_nine (fg2_h fg2_store fg2_pair fgxm_mem) = fg2_h fg2_ret bytes_empty fg2_post"
			'(mEqTr (ws_doStore ws_runLive ws_getCode) @ mEqTr
				(ws_ruleStoreHit (ws_natSet pZeroNat) (ws_natSet tu1) (! seq_emptySeq seq_univ) fg2_in)
				(ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId (ws_store1Eq mEqId ws_dtEa0 mEqId))))
		(theorem F fg2_resume ((M class))
			#"ws_next fg2_mod fgxm_nine (fg2_h mz ws_xZero M) = fg2_c fgxm_load ws_xZero M"
			fg2-return)
		(theorem F fg2_reload ()
			#"ws_next fg2_mod fgxm_nine (fg2_c fgxm_load ws_xZero fg2_post) = fg2_c fgxm_check fg2_loaded fg2_post"
			(fg2-load 'ws_dtEa0 'fg2_in '(mEqTr (ws_readAfterWrite pZeroNat tu1) fgxm_rem)))
		(theorem F fg2_miss ()
			#"ws_next fg2_mod fgxm_nine (fg2_c fgxm_check fg2_loaded fg2_post) = ws_bounds fg2_post"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode)
				(ws_ruleLoadMiss (ws_natSet tu1) (! seq_emptySeq seq_univ) fg2_out)))
		# The helper changes the zero page during the call. After return the caller reads 1 and traps at address 65536
		(theorem F pub fg2_trace ()
			#"ws_steps fg2_mod fgxm_nine (ms fgxm_nine) (ws_boot fg2_mod ws_xArgs) (ws_bounds fg2_post)"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind (fg2-set 'fgxm_start) (lambda (%v5) (tac-return (list 'ws_stepsRefl %v5))))
						(lambda (%v6)
							(fg2-path %v6
								`(fg2_enter ,fg2-push fg2_call ,fg2-push ,fg2-push fg2_write ,fg2-push fg2_resume fg2_reload fg2_miss)
								'((fg2_c (fgxm_addr) (bytes_empty) (fgxm_mem)) (fg2_c (fgxm_call) (ws_xArgs) (fgxm_mem)) (fg2_h (fg2_body) (bytes_empty) (fgxm_mem)) (fg2_h (fg2_val) (ws_xZero) (fgxm_mem)) (fg2_h (fg2_store) (fg2_pair) (fgxm_mem)) (fg2_h (fg2_ret) (bytes_empty) (fg2_post)) (fg2_h (mz) (ws_xZero) (fg2_post)) (fg2_c (fgxm_load) (ws_xZero) (fg2_post)) (fg2_c (fgxm_check) (fg2_loaded) (fg2_post)) (ws_bounds (fg2_post))))))
					(lambda (%v7) (tac-return (list 'mpbir '(ws_stepsCongS fg2_boot) %v7))))))
		(define (fg2-ok mem read0 readLast)
			(mm1-lazy
				(let* ((resume `(fg2_c (fgxm_load) (ws_xZero) ,mem)))
					(tac-bind
						(tac-bind (fg2-set resume) (lambda (%v10) (tac-return (list 'ws_stepsRefl %v10))))
						(lambda (%v11)
							(fg2-path %v11
								(list (fg2-load 'ws_dtEa0 'fg2_in read0) (fg2-load 'fgxm_zeroEa 'fg2_checkIn readLast) fg2-return '(mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot))
								`((fg2_c (fgxm_check) (ws_xZero) ,mem) (fg2_c (mz) (ws_xZero) ,mem) (ws_run (mz) (ws_xZero) (bytes_empty) (mz) (mz) (mz) ,mem) (ws_ok (ws_xZero) ,mem))))))))
		(define fg2-zero0 '(ws_repAt0 tu10000 pZeroNat ws_zeroLtPage))
		(define fg2-zeroLast '(ws_repAt0 tu10000 (pSuccNat ws_fillNat) fgxm_staleLast))
		# Restoring the call-entry heap changes the caller's outcome to a normal return
		(theorem F pub fg2_staleReturn ()
			#"ws_steps fg2_mod fgxm_nine ws_n4 (fg2_c fgxm_load ws_xZero fgxm_mem) (ws_ok ws_xZero fgxm_mem)"
			(mm1-proof (fg2-ok '(fgxm_mem) fg2-zero0 fg2-zeroLast)))
		(theorem F fg2_far () #"~ fgxm_last = u1"
			'(mtbir (Teqeq2 Tb10)
				(mtbir (pPeano2 ws_fillNat pZeroNat)
					(mt (mpbid (Lsyl ordLtCongR Lid) (La1i ws_zeroLtFill)) (ordIrrefl pZeroNat)))))
		# Swapping the helper's store operands also leaves byte 0 unchanged, so the same caller returns normally
		(theorem F pub fg2_swapReturn ()
			#"ws_steps fg2_mod fgxm_nine ws_n4 (fg2_c fgxm_load ws_xZero fg2_swap) (ws_ok ws_xZero fg2_swap)"
			(mm1-proof
				(fg2-ok '(fg2_swap)
					`(mEqTr
						(fg_atWriteOther tu1 pZeroNat (mtbir (Teqeq2 Tb10) (mt Teqcom (pPeano1 pZeroNat))))
						,fg2-zero0) `(mEqTr (fg_atWriteOther tu1 (pSuccNat ws_fillNat) fg2_far) ,fg2-zeroLast))))
		(theorem F fg2_count ((K L M class))
			#"K = L -> (ws_steps fg2_mod fgxm_nine K (ws_boot fg2_mod ws_xArgs) (ws_bounds M) <-> ws_steps fg2_mod fgxm_nine L (ws_boot fg2_mod ws_xArgs) (ws_bounds M))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(ws-cw '(ws_steps (fg2_mod) (fgxm_nine) K (ws_boot (fg2_mod) (ws_xArgs)) (ws_bounds M)) 'K))))
		(theorem F fg2_memory ((M N K class))
			#"M = N -> (ws_steps fg2_mod fgxm_nine K (ws_boot fg2_mod ws_xArgs) (ws_bounds M) <-> ws_steps fg2_mod fgxm_nine K (ws_boot fg2_mod ws_xArgs) (ws_bounds N))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(ws-cw '(ws_steps (fg2_mod) (fgxm_nine) K (ws_boot (fg2_mod) (ws_xArgs)) (ws_bounds M)) 'M))))
		(theorem F pub fg2_trap () #"fe_wTrap fg2_mod fgxm_nine ws_xArgs"
			`(ax_mp (ws_natSet ,(ws-xnk 10)) @ !! eximi n @ mpi fg2_postSet @ !! eximd m @ exp @ Lsyl orr
				@ mpbird (Lsyl fg2_memory anr) (mpbird (Lsyl fg2_count anl) (La1i fg2_trace))))))
