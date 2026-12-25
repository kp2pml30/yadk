# Code with 2 arms: into 1 of them, and out of it
(define-library (backend wasm proof forks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at pth pS named)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof masks) F) backend/wasm/proof/masks:)
		(prefix (only (backend wasm proof arms) F) backend/wasm/proof/arms:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/forks"))
		(import-unit F backend/wasm/proof/masks:F)
		(import-unit F backend/wasm/proof/arms:F)
		(define (label k) (string-append "(w32_label (w32_sig mz mz) mz " k " mz)"))
		(define after-set `(La1i ,(pS (set-of 'u2) Z)))

		(theorem F bwd_codeEq ((A B class)) "A = B -> bwd_code A = bwd_code B" (proof (by congr)))
		(theorem F bwd_ifSet ((A B class)) #"ws_isSet A /\ ws_isSet B -> ws_isSet (w32_if (w32_sig mz mz) A B)"
			`(!! opsUse a anl (!! opsUse b (Lsyl anr anl) (!! opsUse s (La1i ,(pS (set-of 'u2) (set-of 'u4) (pS Z Z) V V))
				(Lsyl (!! iex s) (mEqTrd anr ,(tuple-eq same same same (at 3 1) (at 3 2))))))))

		# the state at the code Y is a set, and the parts of its store and of its frame are
		(define good (pth 'anr 'anr))
		(define store-set `(Lsyl bwd_storeSet (iand (Lsyl ws_seqSet (Lsyl (bi1i seq_bytes) ,(pth good 'anl 'anr)))
			(iand (Lsyl ws_seqSet (Lsyl bwd_tableSeq (Lsyl seq_nat (Lsyl bwd_funcsVec (Lsyl ,(pth 'anl 'anr) ,(pth good 'anl 'anl)))))) (La1i ,Z)))))
		(define locals-set `(Lsyl ws_seqSet ,(pth good 'anr 'anl)))
		(define labels-vec (pth good 'anr 'anr))
		(define (does next is-code more only)
			`(Lsyl (bi2i bwd_doesIs) (exp (Lmpd (Lmpd (iand (Lsyl ,is-code anl) ,more) (Lsyl (Lsyl (bi1i bwd_doesIs) ,next) anl)) (Lsyl bwd_okOnly ,only)))))

		# Y starts with an `if` of the arms E and H, and K is behind it
		(theorem F bwd_doesArm ((M F X B Y E H K D L R S class))
			(string-append #"((bwd_code Y = seq_cons (w32_if (w32_sig mz mz) E H) K /\ (w32_vec K /\ (ws_isSet E /\ ws_isSet H))) /\ "
				#"((sx_isWCode D /\ yb_bits u20 S) /\ ((S = mz -> bwd_code D = H) /\ (~ S = mz -> bwd_code D = E)))) /\ "
				#"bwd_does M F X B D mz L (seq_cons " (label "K") " R) -> bwd_does M F X B Y (seq_cons (w32_val u20 S) mz) L R")
			(lets ((has (λ steps `(Lsyl ,(apply pth (append '(anl anl) steps)) anl))) (arms (has 'anr 'anr)) (bits (pth 'anl 'anr 'anl 'anr)))
				(does 'anr (pth 'anl 'anr 'anl 'anl)
					`(iand ,(pth good 'anl) (iand ,(pth good 'anr 'anl) (Lsyl bwd_labelsVec (iand (Lsyl ws_seqSet ,(has 'anr 'anl)) ,labels-vec))))
					`(Lsyl bwd_onlyIf (iand
						(iand
							(iand (Lsyl congr_w32_run ,(eqs same (has 'anl) same same same same))
								(iand
									(iand (iand (Lsyl bwd_ifSet ,arms) ,(has 'anr 'anl))
										(iand ,store-set (Lsyl ws_seqSet (Lsyl bwd_pushVec (iand (La1i bwd_vecNil) (iand (La1i (orl mEqId)) (Lsyl ,bits anl)))))))
									(iand (iand ,locals-set (Lsyl ws_seqSet ,labels-vec)) ,after-set)))
							(iand ,arms (iand (Lsyl ,bits anl) ,labels-vec)))
						(Lsyl ,(pth 'anl 'anr 'anr) anl))))))

		(define (set-of-code p) `(Lsyl ws_seqSet (Lsyl bwd_codeVec ,p)))
		(define (set-of-line p) `(Lsyl ws_seqSet (Lsyl bwd_lineVec ,p)))
		(theorem F pub bwd_doesFork ((M F X B U W D L R S class))
			(string-append #"((sx_isWCode U /\ sx_isWCode W) /\ yb_bits u20 S) /\ (((S = mz -> D = W) /\ (~ S = mz -> D = U)) /\ "
				"bwd_does M F X B D mz L (seq_cons " (label "mz") #" R)) -> bwd_does M F X B (sx_wFork U W) (seq_cons (w32_val u20 S) mz) L R")
			(lets ((u (pth 'anl 'anl 'anl)) (w (pth 'anl 'anl 'anr)) (zero (pth 'anr 'anl 'anl)) (more (pth 'anr 'anl 'anr))
					(is (λ (arm of) `(exp (mpbird (Lsyl sx_indCong (Lmpd anr (Lsyl ,arm anl))) (Lsyl ,of anl))))))
				`(Lsyl bwd_doesArm (iand
					(iand
						(iand (mEqTrd (sylc bwd_codeFork ,u ,w) (La1i (!! sxb_oneCons i b j))) (iand (La1i bwd_vecNil) (iand ,(set-of-code u) ,(set-of-code w))))
						(iand (iand (casesd ,(is zero w) ,(is more u)) ,(pth 'anl 'anr))
							(iand (Lsyl (imim2i bwd_codeEq) ,zero) (Lsyl (imim2i bwd_codeEq) ,more))))
					,(pth 'anr 'anr)))))
		(theorem F pub bwd_doesIf ((M F X B P Q K D L R S class))
			(string-append #"((((sx_isList sxt_WIns P /\ sx_isList sxt_WIns Q) /\ sx_isWCode K) /\ (sx_isWCode D /\ yb_bits u20 S)) /\ "
				#"((S = mz -> bwd_code D = bwd_line Q) /\ (~ S = mz -> bwd_code D = bwd_line P))) /\ bwd_does M F X B D mz L (seq_cons " (label "(bwd_code K)") " R) -> "
				"bwd_does M F X B (sx_wIf P Q K) (seq_cons (w32_val u20 S) mz) L R")
			(lets ((typed (pth 'anl 'anl 'anl)) (p (pth typed 'anl 'anl)) (q (pth typed 'anl 'anr)) (k (pth typed 'anr)))
				`(Lsyl bwd_doesArm (iand
					(iand
						(iand (Lmpd ,k (sylc bwd_codeIf ,p ,q)) (iand (Lsyl bwd_codeVec ,k) (iand ,(set-of-line p) ,(set-of-line q))))
						(iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anr)))
					anr))))
		(theorem F pub bwd_doesLeave ((M F X B K L R class))
			(string-append #"(sx_isWCode K /\ w32_vec R) /\ bwd_does M F X B K mz L R -> bwd_does M F X B sx_wEnd mz L (seq_cons " (label "(bwd_code K)") " R)")
			(let ((vec `(Lsyl ,(pth 'anl 'anr) anl)))
				(does 'anr (pth 'anl 'anl) `(iand ,(pth good 'anl) (iand ,(pth good 'anr 'anl) ,vec))
					`(Lsyl bwd_onlyLeave (iand (Lsyl congr_w32_run ,(eqs same '(La1i bwd_codeEnd) same same same same))
						(iand (iand (iand ,store-set ,(set-of-code `(Lsyl ,(pth 'anl 'anl) anl))) (iand ,locals-set ,vec)) ,after-set))))))

		(theorem F bwd_labelsBy ((R X class) (bound j m set)) #"(w32_vec R /\ ws_isSet X) /\ bwd_labels R -> bwd_labels (seq_cons X R)"
			(let ((vec `(Lsyl ,(pth 'anl 'anl) anl)))
				(named (ex '(j) `(!! opsUseNat m (Lsyl pSuccNat (Lsyl indNatCv ,(pth 'anr 'anl 'anl))) (Lsyl (!! iex m) (iand
					(iand (Lsyl anl anr) (mEqTrd (Lsyl Tsuceq (mEqTrd (Lsyl anr anr) (Lsyl ,(pth 'anr 'anl 'anr) anl)))
						(opsSym (Lsyl w32ex_lenOf (sylc ws_consSeq (Lsyl ws_univ (Lsyl ,(pth 'anl 'anr) anl)) ,vec)))))
					(mpbird (Lsyl bwd_hasIdx (Lsyl anr anr)) (sylc w32ex_consTail ,vec (Lsyl ,(pth 'anr 'anr) anl))))))))))
		(theorem F pub bwd_labelsMore ((R X class)) #"(bwd_labels R /\ w32_vec R) /\ ws_isSet X -> bwd_labels (seq_cons X R)"
			`(Lsyl (!! bwd_labelsBy j m) (iand (iand ,(pth 'anl 'anr) anr) ,(pth 'anl 'anl))))
	))
