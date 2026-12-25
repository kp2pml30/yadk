# Where the module comes from code, instruction by instruction
(define-library (backend wasm proof does)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at pth)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof facts) F) backend/wasm/proof/facts:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/does"))
		(import-unit F backend/wasm/proof/facts:F)

		(def F bwd_good ((M F B L R class)) wff #"(bwv_small M F /\ bytes_seq B (w32_len B)) /\ (seq_of L u1000 seq_univ /\ w32_vec R)")
		(define does-by #"sx_isWCode C /\ bwd_good M F B L R -> bwd_ok M F X (bwd_run F B (bwd_code C) V L R)")
		(def F bwd_does ((M F X B C V L R class)) wff does-by)
		(theorem F bwd_doesIs ((M F X B C V L R class)) (string-append "bwd_does M F X B C V L R <-> (" does-by ")") 'biid)
		(theorem F bwd_thenIs ((I K class)) #"sx_isWCode (sx_wThen I K) -> sx_isWIns I /\ sx_isWCode K"
			(lets ((head (λ (e) `(mEqTrd (La1i (Teqcom sx_headNode)) ,e)))
					(not (λ (n e) `(sylc absurd (La1i ,(sx-sym-ne 'wThen n)) ,(head e))))
					(other (λ (n) `(exp ,(not n '(Lsyl anl anr))))))
				`(Lmpd sx_isWCodeInv (eord (eord (eord
					(exp ,(not 'wEnd '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))
					(exp (mpbid (aneqd (Lsyl sx_indCong (La1i sx_arg1Node)) (Lsyl sx_indCong (La1i sx_arg2Node))) (Lsyl anr anr))))
					,(other 'wIf)) ,(other 'wFork)))))

		(define store "(w32_store B (bwd_table F) mz)")
		(define after-set `(La1i ,(pS (set-of 'u2) Z)))
		# From the only step by the instruction I, which is the one O of the model
		(theorem F bwd_doesBy ((G wff) (M F X B D I O K V W L U R class)
				(i #"G -> sx_isWIns I /\ bwd_ins I = O") (v "G -> ws_isSet V") (g #"G /\ bwd_good M F B L R -> bwd_good M F D U R")
				(one (string-append #"(G /\ bwd_good M F B L R) /\ bwd_on (bwd_run F B (bwd_code (sx_wThen I K)) V L R) O (bwd_code K) " store " V L R w32_afterRequest -> "
					"bwd_only (bwd_module M F) (bwd_run F B (bwd_code (sx_wThen I K)) V L R) (bwd_run F D (bwd_code K) W U R)"))
				(k "G -> bwd_does M F X D K W U R"))
			"G -> bwd_does M F X B (sx_wThen I K) V L R"
			(lets ((good rest) (code `(Lsyl anr (Lsyl bwd_thenIs ,first))) (small (pth good 'anl 'anl)) (ins '(Lsyl i anl))
					(table `(Lsyl ws_seqSet (Lsyl bwd_tableSeq (Lsyl seq_nat (Lsyl bwd_funcsVec (Lsyl ,(pth 'anl 'anr) ,small)))))))
				`(Lsyl (bi2i bwd_doesIs) (exp (Lmpd
					(Lmpd (iand ,code (Lsyl g (iand anl ,good))) (Lsyl (Lsyl (bi1i bwd_doesIs) k) anl))
					(Lsyl bwd_okOnly (Lsyl one (iand (iand anl ,good) (iand
						(Lsyl congr_w32_run ,(eqs same
							`(mEqTrd (sylc bwd_codeThen (Lsyl anl ,ins) ,code) (Lsyl seq_consCongX (Lsyl anr ,ins))) same same same same))
						(iand (iand (iand (mpbid (Lsyl ws_isSetCong (Lsyl anr ,ins)) (La1i bwd_insSet)) (Lsyl bwd_codeVec ,code))
								(iand (Lsyl bwd_storeSet (iand (Lsyl ws_seqSet (Lsyl (bi1i seq_bytes) ,(pth good 'anl 'anr))) (iand ,table (La1i ,Z)))) (Lsyl v anl)))
							(iand (iand (Lsyl ws_seqSet ,(pth good 'anr 'anl)) (Lsyl ws_seqSet ,(pth good 'anr 'anr))) ,after-set))))))))))
		(define names '(M F X B K V L R))
		# in the context (G /\ good) /\ on
		(define (old p) `(Lsyl ,p ,(up 2)))
		(define locals-seq (pth 'anl 'anr 'anr 'anl))
		(define vec-v (pth 'anr 'anl))
		(define after (pth 'anr 'anr))

		(theorem F pub bwd_doesGet ((M F X B K V L R J N Y class))
			(string-append #"(sx_isNat J /\ w32_numAt L (natv J) N Y) /\ (w32_vec V /\ bwd_does M F X B K (seq_cons (w32_val N Y) V) L R) -> "
				"bwd_does M F X B (sx_wThen (sx_wGet J) K) V L R")
			`(bwd_doesBy (iand (Lsyl sx_isWIns_wGet ,(pth 'anl 'anl)) (La1i bwv_iwGet)) (Lsyl ws_seqSet ,vec-v) anr
				(Lsyl bwd_onlyGet (iand (iand anr (iand ,(old vec-v) (Lsyl w32ex_vecOf ,locals-seq)))
					(iand (Lsyl natvNat ,(old (pth 'anl 'anl))) ,(old (pth 'anl 'anr)))))
				,after))
		(theorem F pub bwd_doesSet ((M F X B K V L R J N Y Z class))
			(string-append #"((sx_isNat J /\ paLT (natv J) u1000) /\ (yb_bits N Y /\ w32_numAt L (natv J) N Z)) /\ "
				#"(w32_vec V /\ bwd_does M F X B K V (w32_put L (natv J) (w32_val N Y)) R) -> bwd_does M F X B (sx_wThen (sx_wSet J) K) (seq_cons (w32_val N Y) V) L R")
			(lets ((j (pth 'anl 'anl 'anl)) (low (pth 'anl 'anl 'anr)) (bits (pth 'anl 'anr 'anl)) (has (pth 'anl 'anr 'anr))
					(place (λ (o) `(iand (Lsyl natvNat ,(o j)) ,(o low)))))
				`(bwd_doesBy (iand (Lsyl sx_isWIns_wSet ,j) (La1i bwv_iwSet)) (Lsyl ws_seqSet (Lsyl bwd_pushVec (iand ,vec-v (iand (Lsyl anl (Lsyl anl ,has)) ,bits))))
					(iand (Lsyl anl anr) (iand
						(Lsyl bwd_putSeq (iand (iand (Lsyl ,(pth 'anr 'anl) anr) (Lsyl bwd_valSet (Lsyl ,bits anl))) ,(place (λ (p) `(Lsyl ,p anl)))))
						(Lsyl ,(pth 'anr 'anr) anr)))
					(Lsyl bwd_onlySet (iand (iand anr (iand ,(old vec-v) ,locals-seq)) (iand (iand ,(place old) ,(old bits)) ,(old has))))
					,after)))
		(theorem F bwd_numPushed ((O V C N Z Q class)) #"bwd_num O V C N Z /\ (w32_vec Q /\ seq_drop V C = Q) -> w32_vec (seq_cons (w32_val N Z) Q)"
			`(Lsyl bwd_pushVec (iand ,(pth 'anr 'anl) (Lsyl ,(pth 'anr 'anr 'anl) (Lsyl bwd_numIs anl)))))
		(theorem F pub bwd_doesNum ((M F X B K V L R I O C N Z Q class))
			(string-append #"(sx_isWIns I /\ bwd_ins I = O) /\ ((w32_vec V /\ bwd_num O V C N Z) /\ ((w32_vec Q /\ seq_drop V C = Q) /\ bwd_does M F X B K (seq_cons (w32_val N Z) Q) L R)) -> "
				"bwd_does M F X B (sx_wThen I K) V L R")
			(let ((num (pth 'anr 'anl 'anr)) (left (pth 'anr 'anr 'anl)))
				`(bwd_doesBy anl (Lsyl ws_seqSet ,(pth 'anr 'anl 'anl)) anr
					(Lsyl bwd_onlyNum (iand (iand anr ,(old num)) (iand ,(old `(Lsyl ws_seqSet (Lsyl bwd_numPushed (iand ,num ,left))))
						(Lsyl seq_consCong (opsSym ,(old (pth left 'anr)))))))
					,(pth 'anr 'anr 'anr))))
		(theorem F bwd_seqLen ((S N K class)) "N = K -> (bytes_seq S N <-> bytes_seq S K)" (proof (by congr)))
		(theorem F bwd_writtenSeq ((B A K Y class))
			#"(bytes_seq B (w32_len B) /\ w32_fits B A K) /\ pNat Y -> bytes_seq (seq_write B A (mem_raw_le K Y) K) (w32_len (seq_write B A (mem_raw_le K Y) K)) /\ w32_len (seq_write B A (mem_raw_le K Y) K) = w32_len B"
			(let ((len '(Lsyl w32ex_lenOf (Lsyl (bi1i seq_bytes) bwd_writeSeq))))
				`(iand (mpbird (Lsyl bwd_seqLen ,len) bwd_writeSeq) ,len)))
		(define small-bytes (pth 'anl 'anr 'anl))
		(define machine `(Lsyl bwd_moduleMachine ,small-bytes))
		(theorem F pub bwd_doesLoad ((M F X B K V L R I N T O A Z class))
			(string-append #"(sx_isWIns I /\ bwd_ins I = bwd_ld N T O) /\ ((((w32_loadWidth N T mz /\ yb_bits N Z) /\ (yb_bits u20 O /\ yb_bits u20 A)) /\ "
				#"(w32_fits B (pAdd A O) T /\ w32_loadBits B (pAdd A O) T N mz Z)) /\ (w32_vec V /\ bwd_does M F X B K (seq_cons (w32_val N Z) V) L R)) -> "
				"bwd_does M F X B (sx_wThen I K) (seq_cons (w32_val u20 A) V) L R")
			`(bwd_doesBy anl (Lsyl ws_seqSet (Lsyl bwd_pushVec (iand ,(pth 'anr 'anr 'anl) (iand (La1i (orl mEqId)) ,(pth 'anr 'anl 'anl 'anr 'anr))))) anr
				(Lsyl bwd_onlyLoad (iand (iand (iand anr ,machine) ,(old (pth 'anr 'anr 'anl))) ,(old (pth 'anr 'anl))))
				,(pth 'anr 'anr 'anr)))
		(theorem F pub bwd_doesStore ((M F X B K V L R I N T O A Y class))
			(string-append #"(sx_isWIns I /\ bwd_ins I = bwd_st N T O) /\ ((((w32_accessWidth N T /\ yb_bits N Y) /\ (yb_bits u20 O /\ yb_bits u20 A)) /\ w32_fits B (pAdd A O) T) /\ "
				#"(w32_vec V /\ bwd_does M F X (seq_write B (pAdd A O) (mem_raw_le T Y) T) K V L R)) -> "
				"bwd_does M F X B (sx_wThen I K) (seq_cons (w32_val N Y) (seq_cons (w32_val u20 A) V)) L R")
			(lets ((facts (pth 'anr 'anl)) (value (pth facts 'anl 'anl 'anr)))
				`(bwd_doesBy anl
					(Lsyl ws_seqSet (Lsyl bwd_pushVec (iand (Lsyl bwd_pushVec (iand ,(pth 'anr 'anr 'anl) (iand (La1i (orl mEqId)) ,(pth facts 'anl 'anr 'anr))))
						(iand (Lsyl anl ,(pth facts 'anl 'anl 'anl)) ,value))))
					(iand (iand (Lsyl anl (Lsyl anl anr)) (Lsyl anl (Lsyl bwd_writtenSeq (iand (iand (Lsyl anr (Lsyl anl anr)) (Lsyl ,(pth facts 'anr) anl)) (Lsyl ,(pth value 'anr 'anl) anl)))))
						,(pth 'anr 'anr))
					(Lsyl bwd_onlyStore (iand (iand (iand anr ,machine) ,(old (pth 'anr 'anr 'anl))) ,(old facts)))
					,(pth 'anr 'anr 'anr))))
	))
