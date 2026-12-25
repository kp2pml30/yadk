# A tail call at the end of code, and the code of _start: it enters block 0 with the operand 0
(define-library (backend wasm proof starts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at pth pS named)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof entries) F) backend/wasm/proof/entries:)
		(prefix (only (backend wasm proof masks) F) backend/wasm/proof/masks:)
		(prefix (only (backend wasm proof lets) F) backend/wasm/proof/lets:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/starts"))
		(import-unit F backend/wasm/proof/entries:F)
		(import-unit F backend/wasm/proof/masks:F)
		(import-unit F backend/wasm/proof/lets:F)
		(define label "(bytes_one (w32_funcLabel mz))")

		# -- 1 more operand of 64 bits

		(define wide '(La1i (orr mEqId)))
		(define reps "(seq_rep u40 (w32_len V))")
		(theorem F bwd_valOf ((X class) (v set) (bound x set)) #"yb_bits u40 X /\ v = w32_val u40 X -> E. x w32_valRel v u40 x"
			`(!! bwv_put x (Lsyl ws_natSet ,(pth 'anl 'anr 'anl)) (iand (iand ,wide (mpbird (Lsyl xBits (iand ,same anr)) ,(pth 'anl 'anl)))
				(mEqTrd ,(pth 'anl 'anr) (Lsyl bwd_valX (opsSym anr))))))
		(theorem F bwd_moreTyped ((V X class) (bound i v j w x set))
			(string-append "w32_typed V " reps #" /\ yb_bits u40 X -> w32_typed (seq_cons (w32_val u40 X) V) (seq_rep u40 (w32_len (seq_cons (w32_val u40 X) V)))")
			`(Lsyl (!! bwd_typedI i v w x) (iand (Lsyl bwd_pushVec (iand (Lsyl bwd_typedVec anl) (iand ,wide anr)))
				(!! iald i (!! iald v (exp (Lmpd (Lsyl (!! bwv_consBack j) (iand (iand (Lsyl bwd_valSet ,(pth 'anl 'anr)) (Lsyl bwd_typedVec ,(pth 'anl 'anl))) anr)) (eord
					(exp (Lsyl (!! bwd_valOf x) (iand ,(pth 'anl 'anl 'anr) (Lsyl anr anr))))
					(!! opsElim j (exp (Lsyl (!! bwd_typedGet j v w x) (iand ,(pth 'anl 'anl 'anl) (Lsyl anr anr)))))))))))))
		(theorem F pub bwd_typedMore ((V X class))
			(string-append "w32_typed V " reps #" /\ yb_bits u40 X -> w32_typed (seq_cons (w32_val u40 X) V) (seq_rep u40 (w32_len (seq_cons (w32_val u40 X) V)))")
			(named 'bwd_moreTyped))

		# -- The tail call

		(define tail "(sx_wThen (sx_wTail N) sx_wEnd)")
		(theorem F bwd_onTail ((M F B N V L R class))
			(string-append #"(sx_isNat N /\ ws_isSet V) /\ bwd_good M F B L R -> bwd_on (bwd_run F B (bwd_code " tail ") V L R) (w32_returnCall (natv N)) mz (w32_store B (bwd_table F) mz) V L R w32_afterRequest")
			(lets ((ins `(Lsyl sx_isWIns_wTail ,(pth 'anl 'anl))) (small (pth 'anr 'anl 'anl))
					(is '(La1i (mEqTr bwv_iwTail (ax_mp (ax_mp sx_arg1Node natvEq) congr_w32_returnCall)))))
				`(iand (Lsyl congr_w32_run ,(eqs same `(mEqTrd (sylc bwd_codeThen ,ins (La1i sx_isWCode_wEnd)) (mEqTrd (Lsyl seq_consCongX ,is) (La1i (ax_mp bwd_codeEnd seq_consCong)))) same same same same))
					(iand (iand (iand (mpbid (Lsyl ws_isSetCong ,is) (La1i bwd_insSet)) (La1i bwd_vecNil))
							(iand (Lsyl bwd_storeSet (iand (Lsyl ws_seqSet (Lsyl (bi1i seq_bytes) ,(pth 'anr 'anl 'anr)))
								(iand (Lsyl ws_seqSet (Lsyl bwd_tableSeq (Lsyl seq_nat (Lsyl bwd_funcsVec (Lsyl ,(pth 'anl 'anr) ,small))))) (La1i ,Z)))) ,(pth 'anl 'anr)))
						(iand (iand (Lsyl ws_seqSet ,(pth 'anr 'anr 'anl)) (Lsyl ws_seqSet ,(pth 'anr 'anr 'anr))) (La1i ,(pS (set-of 'u2) Z)))))))
		(theorem F pub bwd_doesTail ((M F X B N V L R C D class))
			(string-append #"((sx_isNat N /\ ws_isSet V) /\ bwd_labels R) /\ (bwd_enters (bwd_module M F) (natv N) V C D /\ bwd_ok M F X (bwd_run F B C mz D " label ")) -> "
				"bwd_does M F X B " tail " V L R")
			`(Lsyl (bi2i bwd_doesIs) (exp (Lmpd ,(pth 'anl 'anr 'anr) (Lsyl bwd_okOnly (Lsyl bwd_onlyTail (iand
				(Lsyl bwd_onTail (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anr)))
				(iand ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anl 'anr)))))))))

		# -- The code of _start

		(define start-code (string-append "(bw_const sx_Z (sx_wThen (sx_wTail (sx_B1 (sx_B0 (sx_B1 sx_Z)))) sx_wEnd))"))
		(define operands "(seq_cons (w32_val u40 (natv sx_Z)) mz)")
		(theorem F bwd_fiveMore () "pAdd wb_5 mz = wb_5" (proof (by lia)))
		(theorem F bwd_startEntry ((i set)) "i = mz -> pAdd wb_5 i = natv (sx_B1 (sx_B0 (sx_B1 sx_Z)))"
			`(mEqTrd (sylc pAddEq (La1i mEqId) Lid) (mEqTrd (La1i bwd_fiveMore) (opsSym ,(sxb-natv 5)))))
		(theorem F bwd_zeroOperand () "yb_bits u40 (natv sx_Z)" '(mpbir (ax_mp (iani mEqId natv_Z) xBits) bwd_zeroBits))
		(theorem F pub bwd_startTyped () (string-append "w32_typed " operands " (seq_rep u40 (w32_len " operands "))")
			`(ax_mp (iani (mpbir (ax_mp (iani mEqId (mEqTr (ax_mp (iani mEqId ws_lenEmpty) congr_seq_rep) bwv_repNil)) congr_w32_typed) w32ex_emptyTyped) bwd_zeroOperand) bwd_typedMore))
		(theorem F bwd_startLen ((h set)) (string-append "sx_arg1 h = sx_Nil -> w32_len " operands " = ms (natv (list_len (sx_arg1 h)))")
			`(mEqTrd (La1i (ax_mp (ax_mp (! seq_emptySeq seq_univ) (ax_mp (ax_mp (ax_mp bwd_zeroOperand bwd_valSet) ws_univ) ws_consSeq)) w32ex_lenOf))
				(Lsyl Tsuceq (opsSym (mEqTrd (Lsyl natvEq list_lenEq) (La1i bwv_lenNil))))))
		(define entry #"((bwd_ofImage M P F /\ (i = mz /\ pr i h e. sxd_elems P)) /\ sx_arg1 h = sx_Nil)")
		(theorem F pub bwd_startBlock ((M P F class) (i h set))
			(string-append entry #" -> (bwd_ofImage M P F /\ (pNat i /\ pr i h e. sxd_elems P)) /\ (w32_typed " operands " (seq_rep u40 (w32_len " operands ")) /\\ w32_len " operands " = ms (natv (list_len (sx_arg1 h))))")
			`(iand (iand ,(pth 'anl 'anl) (iand (mpbird (Lsyl abj_natCg ,(pth 'anl 'anr 'anl)) (La1i pZeroNat)) ,(pth 'anl 'anr 'anr))) (iand (La1i bwd_startTyped) (Lsyl bwd_startLen anr))))
		(theorem F pub bwd_startRuns ((M P F X B L class) (i h set))
			(string-append entry #" /\ bwd_ok M F X (bwd_run F B (bwd_code (bw_body (sx_arg2 h))) mz (bwd_frame " operands " h) " label ") -> "
				"bwd_does M F X B " start-code " mz L " label)
			`(Lsyl bwd_doesConst (iand (La1i (iani ,(sxb-isnat 0) bwd_zeroOperand)) (iand (La1i bwd_vecNil)
				(Lsyl bwd_doesTail (iand (La1i (iani (iani ,(sxb-isnat 5) (ax_mp (ax_mp (iani bwd_vecNil (iani (orr mEqId) bwd_zeroOperand)) bwd_pushVec) ws_seqSet)) bwd_oneLabel))
					(iand (mpbid (Lsyl bwd_entersC (iand (Lsyl bwd_startEntry ,(pth 'anl 'anl 'anr 'anl)) ,same))
						(Lsyl bwd_blockEnters (Lsyl bwd_startBlock anl))) anr)))))))
	))
