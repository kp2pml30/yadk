# Transpiled once from R2.3.4/yair/verified.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any verified)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any sumTransfer) F) model/yair/any/sumTransfer:)
		(prefix (only (model yair any irReject) F) model/yair/any/irReject:)
		(prefix (only (model yair any irNegative) F) model/yair/any/irNegative:)
		(prefix (only (model yair any irTables) F) model/yair/any/irTables:)
		(prefix (only (model yair tableCall) F) model/yair/tableCall:)
		(prefix (only (model yair storeProgram) F) model/yair/storeProgram:)
		(prefix (only (model yair frame) F) model/yair/frame:)
		(prefix (only (model yair any irCmp) F) model/yair/any/irCmp:)
		(prefix (only (model yair any wordCmp) F) model/yair/any/wordCmp:)
		(prefix (only (model yair any cmpEval) F) model/yair/any/cmpEval:)
		(prefix (only (model yair any wordAny) F) model/yair/any/wordAny:)
		(prefix (only (model yair any anyValid) F) model/yair/any/anyValid:)
		(prefix (only (model yair any anyEval) F) model/yair/any/anyEval:)
		(prefix (only (model yair word-model laws laws) F) model/yair/word-model/laws/laws:)
		(only (model yair word-model laws laws) word_law))
	(export F)
	(begin
		(define F (unit "model/yair/any/verified"))
		(import-unit F model/yair/any/sumTransfer:F)
		(import-unit F model/yair/any/irReject:F)
		(import-unit F model/yair/any/irNegative:F)
		(import-unit F model/yair/any/irTables:F)
		(import-unit F model/yair/tableCall:F)
		(import-unit F model/yair/storeProgram:F)
		(import-unit F model/yair/frame:F)
		(import-unit F model/yair/any/irCmp:F)
		(import-unit F model/yair/any/wordCmp:F)
		(import-unit F model/yair/any/cmpEval:F)
		(import-unit F model/yair/any/wordAny:F)
		(import-unit F model/yair/any/anyValid:F)
		(import-unit F model/yair/any/anyEval:F)
		(import-unit F model/yair/word-model/laws/laws:F)
		# Validation alone types the jumps of the term's denotation, which has no validity guard of its own
		(theorem F ir_denTyped ((V P class) (hv #"ir_valid P")) #"yTypedJump (ir_den V P) (ir_ent V P)"
			'(!! ax_gen aux1 @ La1i @ !! ax_gen aux2 @ !! iald d @ ir_jumpTyped hv))
		# The program term of `sum` passes validation, every jump of the term's denotation enters a configuration
		# typed by the target's signature, and every admitted entry of the executed machine is safe: no UB and no
		# stuck configuration is reachable
		(theorem F pub sumVerified ((V class) (heap asum aret set) (hl #"sumLaws V"))
			#"ir_valid (sum_prog heap asum aret) /\ yTypedJump (ir_den V (sum_prog heap asum aret)) (ir_ent V (sum_prog heap asum aret)) /\ ySafe (ir_machine V (sum_prog heap asum aret)) (ir_dom (sum_prog heap asum aret)) (sum_contract V heap asum aret)"
			'(iani (iani sum_valid (ir_denTyped sum_valid)) (sum_machineSafe hl)))
		# The same in the R1.1.1 word model, without hypotheses
		(theorem F pub word_sumVerified ((heap asum aret set))
			#"ir_valid (sum_prog heap asum aret) /\ yTypedJump (ir_den word_V (sum_prog heap asum aret)) (ir_ent word_V (sum_prog heap asum aret)) /\ ySafe (ir_machine word_V (sum_prog heap asum aret)) (ir_dom (sum_prog heap asum aret)) (sum_contract word_V heap asum aret)"
			'(sumVerified word_sumLaws))
		# R1.1.1's proof that no 64-bit word is below zero
		(theorem F word_lawLtZero () #"wLawLtZero word_V c64"
			(mm1-proof
				(word_law '(d z)
					'(Lsyl inot
						(exp
							(sylc absurd (Lsyl ordZeroLeast (word_belowNat (Lsyl word_ltBound64 anr)))
								(mpbid (Lsyl ordLtCongR (Lsyl word_numValue64 anl)) (Lsyl word_ltValue64 anr))))))))
		# Non-vacuity in the word model: the `sum` part of the contract admits an entry
		(theorem F pub word_sumNonvac ((bound c set) (heap asum aret set))
			#"E. c c ec. sumCA word_V (ir_machine word_V (sum_prog heap asum aret)) (ir_dom (sum_prog heap asum aret)) (sum_codeOf word_V (sum_prog heap asum aret) sum_sigRet) heap asum"
			'(eximi (bi2i (!! tr_caEq aux1 @ !! tr_preEq aux2 tr_retEq (tr_codeEq word_sumLaws)))
				(sumNonvac word_sumLaws word_lawLtZero)))))
