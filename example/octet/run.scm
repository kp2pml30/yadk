(define-library (example octet run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example octet ty) F) example/octet/ty:)
		(only (example octet defs) ex-set)
		(only (model wasm validation example) ws-xlt)
		(only (frontend wasm module xmem) fgxm-entry)
		(only (frontend wasm module xmemDefs) fgxm-add)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-suc))
	(export F)
	(begin
		(define F (unit "example/octet/run"))
		(import-unit F example/octet/ty:F)
		(theorem F ex_seqOfN ((S N K V class)) #"N = K -> (seq_of S N V <-> seq_of S K V)" (proof (by cong)))
		(define page '(mEqTr (Taddeq1 ws_two) ws_fillPage))
		# The boot memory is the data segment followed by 65534 zero octets
		(theorem F ex_mem0Cat () #"ex_mem0 = bytes_cat ex_seg (ms (ms mz)) (seq_rep mz ws_fill)"
			`(ws_catEq mEqId (ws_lenOf ex_segSeq)
				(ws_repEq @ mEqTr (ws_minusEqN (ws_lenOf ex_segSeq)) @ ws_minusOf (pSuccNat (pSuccNat pZeroNat)) ws_fillNat ,page)))
		(theorem F ex_mem0Seq () #"seq_of ex_mem0 u10000 seq_univ"
			`(mpbir (seq_ofCong ex_mem0Cat) (mpbi (ex_seqOfN ,page) (seq_catSeq ex_segSeq (ws_repSeqZ ws_fillNat)))))
		(theorem F ex_tailSeq () #"seq_of (seq_cons u1 bytes_empty) (ms mz) seq_univ" (proof (by wseq)))
		(theorem F ex_at1 () #"ws_at ex_mem0 (ms mz) = u1"
			'(mEqTr (ws_atEq ex_mem0Cat mEqId) @ mEqTr
				(ws_atCatL ex_segSeq (ws_repSeqZ ws_fillNat) (pSuccNat pZeroNat) (ordLtSuccSelf (pSuccNat pZeroNat))) @ mEqTr
				(ws_atConsS pZeroNat ex_tailSeq) (ws_atCons0 (ws_natSet tu1) (! seq_emptySeq seq_univ))))
		(theorem F ex_rem () #"ws_rem ex_v word_mod8 = ex_ab"
			`(ws_remOf word_mod8Nat ,(bkM-nat 171)
				(gWrap mEqId (mEqTr (pAddEq ,(bkM-mul 2 256) mEqId) ,(bkM-add 512 171)) ,(bkM-lt 171 256) ,(bkM-nat 2))))
		(theorem F ex_mem0Set () #"ws_isSet ex_mem0" '(ws_seqSet ex_mem0Seq))
		(theorem F ex_memSet () #"ws_isSet ex_mem"
			`(ws_seqSet @ seq_writeSeq ex_mem0Seq (ws_oneSeqC (mpbir (ws_isSetCong ex_rem) (ws_natSet ,(bkM-nat 171))))
				pZeroNat (pSuccNat ws_fillNat) (mEqTr (Taddeq1 (Tadd01 (pSuccNat pZeroNat))) fgxm_end)))
		(theorem F ex_subSelf ((A class)) #"ws_w32 A -> ws_sub32 A A = mz"
			(let* ((nat '(Lsyl anl (Lsyl anl anll))) (lt '(Lsyl anr (Lsyl anl anll)))
					(fx '(Lsyl anl (Lsyl anr anll))) (hx '(Lsyl anr (Lsyl anr anll)))
					(fy '(Lsyl anl anlr)) (hy '(Lsyl anr anlr)) (z0 '(Lsyl mZeroBridge anr))
					(below (λ (f h) `(iand ,f (mpbird (Lsyl word_ltCongL ,h) ,lt)))))
				`(!! opsUseNat x anl @ !! opsUseNat y (Lsyl anl anl) @ !! opsUse z (La1i emptySet) @ mEqTrd
					(opsSym @ Lmpd
						(iand
							(iand
								(iand ,(below fy hy)
									(iand (Lsyl finiteZero anr) (mpbird (Lsyl word_ltCongL ,z0) (La1i wasm_zeroLt32))))
								,(below fx hx))
							(mpbird
								(bitrd
									(Lsyl word_remCongT (mEqTrd (sylc pAddEq ,hy ,z0) (Lsyl pAdd0 ,nat)))
									(Lsyl word_remCongR ,hx))
								(Lmpd ,lt (Lmpd ,nat (La1i (ax_mp wasm_mod32Nat word_remSmall))))))
						@ Lmpd ,hy @ Lsyl (!! fga_subRead x y z a b c wasm_mod32Nat) ,hx)
					,z0)))
		(theorem F ex_in0 () #"ws_in (ws_pages ex_mod) (ws_ea mz ws_dtArg)"
			'(mpbir (bitr (ws_inCong ws_dtEa0) (ordLtCongR ex_size)) ws_zeroLtPage))
		(theorem F ex_inLast () #"ws_in (ws_pages ex_mod) (ws_ea mz (ws_pr mz fgxm_last))"
			'(mpbir (bitr (ws_inCong fgxm_zeroEa) (ordLtCongR ex_size)) fgxm_staleLast))
		(theorem F ex_eaWide () #"ws_ea mz ws_dtWide = ms mz"
			'(mEqTr (pAddEq mEqId ws_sndPr) (mEqTr (Tadd01 tu1) Tb10)))
		(theorem F ex_inWide () #"ws_in (ws_pages ex_mod) (ws_ea mz ws_dtWide)"
			'(mpbir (bitr (ws_inCong ex_eaWide) (ordLtCongR ex_size)) ws_oneLtPage))
		# The octets the run reads: the stored one, then the last one of the page, then the data segment's second
		(theorem F ex_read0 () #"ws_at ex_mem mz = ex_ab"
			`(mEqTr (ws_readAfterWrite pZeroNat ,(bkM-nat 683)) ex_rem))
		(theorem F ex_readLast () #"ws_at ex_mem fgxm_last = mz"
			`(mEqTr (fg_atWriteOther pZeroNat (pSuccNat ws_fillNat) (pPeano1 ws_fillNat)) @ mEqTr (ws_atEq ex_mem0Cat mEqId) @ mEqTr
				(ws_atCatR ex_segSeq (ws_repSeqZ ws_fillNat) ,(bkM-nat 65533)
					(mEqTr (pAddEq ws_two mEqId) (mEqTr ,(bkM-add 2 65533) (Teqcom ,(bkM-suc 65534)))))
				(ws_repAt0 ws_fillNat ,(bkM-nat 65533) ,(bkM-lt 65533 65534))))
		(theorem F ex_read1 () #"ws_at ex_mem (ms mz) = u1"
			'(mEqTr (fg_atWriteOther pZeroNat (pSuccNat pZeroNat) (pPeano1 pZeroNat)) ex_at1))
		(define push '(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(define (load in ea read)
			`(mEqTr (ws_doLoad ws_runLive ws_getCode)
				(mEqTr (ws_ruleLoadHit (ws_natSet pZeroNat) (! seq_emptySeq seq_univ) ,in)
					(ws_runEq mEqId (seq_consCongX (mEqTr (ws_atEq mEqId ,ea) ,read)) mEqId mEqId mEqId mEqId mEqId))))
		(define (sub w v)
			`(mEqTr (ws_doS32 ws_runLive ws_getCode)
				(mEqTr (ws_ruleS32 (ws_natSet ,(bkM-nat v)) (ws_natSet ,(bkM-nat v)) (! seq_emptySeq seq_univ))
					(ws_runEq mEqId (seq_consCongX (ex_subSelf ,w)) mEqId mEqId mEqId mEqId mEqId))))
		(define store
			`(mEqTr (ws_doStore ws_runLive ws_getCode)
				(mEqTr (ws_ruleStoreHit (ws_natSet pZeroNat) (ws_natSet ,(bkM-nat 683)) (! seq_emptySeq seq_univ) ex_in0)
					(ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId (ws_store1Eq mEqId ws_dtEa0 mEqId)))))
		(define ret
			'(mEqTr (ws_doEnd ws_runLive ws_getCode)
				(mEqTr (ws_ruleEndFrame (ws_lenOf ws_xI32Seq))
					(mEqTr (ws_ruleReturnFrame (ws_one1 (ws_natSet pZeroNat)))
						(ws_runEq mEqId
							(mEqTr (ws_appEq (ws_takeAll ws_xI32Seq) mEqId) (ws_appEmptyR ws_xI32Seq)) mEqId
							mEqId mEqId mEqId mEqId)))))
		(define (c code stack mem) `(fgxm_c (,code) ,stack (,mem)))
		(define one '(seq_cons (u1) (bytes_empty)))
		(define ab '(seq_cons (ex_ab) (bytes_empty)))
		# The configurations after each edge, with the edge into each
		(define edges
			`((,(c 'ex_c1 '(bytes_empty) 'ex_mem0) ,(fgxm-entry 'ex_at0 'ex_cost (fgxm-add 0 5) (ws-xlt 5 10)))
				(,(c 'ex_c2 '(ws_xZero) 'ex_mem0) ,push)
				(,(c 'ex_c3 '(seq_cons (ex_v) (ws_xZero)) 'ex_mem0) ,push)
				(,(c 'ex_c4 '(bytes_empty) 'ex_mem) ,store)
				(,(c 'ex_c5 '(ws_xZero) 'ex_mem) ,push)
				(,(c 'ex_c6 ab 'ex_mem) ,(load 'ex_in0 'ws_dtEa0 'ex_read0))
				(,(c 'ex_c7 `(seq_cons (ex_ab) ,ab) 'ex_mem) ,push)
				(,(c 'ex_c8 '(ws_xZero) 'ex_mem) ,(sub `(iani ,(bkM-nat 171) ,(bkM-lt 171 4294967296)) 171))
				(,(c 'ex_c9 '(ws_xZero) 'ex_mem) ,(load 'ex_inLast 'fgxm_zeroEa 'ex_readLast))
				(,(c 'ex_c10 one 'ex_mem) ,(load 'ex_inWide 'ex_eaWide 'ex_read1))
				(,(c 'ex_c11 `(seq_cons (u1) ,one) 'ex_mem) ,push)
				(,(c 'ex_c12 '(ws_xZero) 'ex_mem) ,(sub '(iani tu1 ws_u1Lt32) 1))
				(,(c 'mz '(ws_xZero) 'ex_mem) ,(load 'ex_inLast 'fgxm_zeroEa 'ex_readLast))
				((ws_run (mz) (ws_xZero) (bytes_empty) (mz) (mz) (mz) (ex_mem)) ,ret)
				((ws_ok (ws_xZero) (ex_mem)) (mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot))))
		(define known '(((ex_mem0) ex_mem0Set) ((ex_mem) ex_memSet)))
		(tactic F ex-path
			(λ (goal ctx args cert)
				(let ((env (get ctx 'env #f)))
					(values
						(fold
							(λ (acc e) `(ws_stepsNext ,acc (ws_runEdge ,(cadr e)) ,(ex-set env known (car e))))
							`(ws_stepsRefl ,(ex-set env known '(ws_run (fe_cInvoke) (ws_xArgs) (bytes_empty) (mz) (mz) (mz) (ex_mem0))))
							edges)
						#f))))
		(theorem F ex_path ()
			#"ws_steps ex_mod fgxm_nine (ms (ms (ms (ms (ms (ms fgxm_nine)))))) (ws_run fe_cInvoke ws_xArgs bytes_empty mz mz mz ex_mem0) (ws_ok ws_xZero ex_mem)"
			(proof (by ex-path)))
		(theorem F pub ex_trace ()
			#"ws_steps ex_mod fgxm_nine (ms (ms (ms (ms (ms (ms fgxm_nine)))))) (ws_boot ex_mod ws_xArgs) (ws_ok ws_xZero ex_mem)"
			'(mpbir (ws_stepsCongS ex_boot) ex_path))
		(theorem F pub ex_ret () #"fe_wRet ex_mod fgxm_nine ws_xArgs ws_xZero" '(fes_wRetI ex_trace ex_memSet))))
