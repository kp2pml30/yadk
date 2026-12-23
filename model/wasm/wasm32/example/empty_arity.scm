(define-library (model wasm wasm32 example empty_arity)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-up w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-refl w32ex-equal w32ex-nset)
		(prefix (only (model wasm wasm32 example body) F) body:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/empty_arity"))
		(import-unit F body:F)
		# The frame rule needs the earlier stacks themselves, not just equality of their lengths.
		(def F local w32ex_bal ((A Z class)) wff #"w32_stack A /\ w32_stack Z /\ w32_len A = w32_len Z")
		(def F local w32ex_below ((W B N class) (dummy a z set)) wff
			#"A. a A. z (w32_prior W N B mz a z -> w32ex_bal a z)")
		(define z w32ex-zero-set)
		(define same w32ex-refl)
		(define (left p) `(Lsyl anl ,p))
		(define (right p) `(Lsyl anr ,p))
		(theorem F w32ex_belowAt ((W B N class) (bound a z set))
			#"w32ex_below W B N -> w32_prior W N B mz a z -> w32ex_bal a z"
			'(Lsyl (!! eal z) (!! eal a)))
		(theorem F w32ex_balCat ((P Q K class))
			#"w32ex_bal P Q -> w32_stack K -> w32_len (w32_cat P K) = w32_len (w32_cat Q K)"
			(with-dummies (t u)
				'(exp @ mEqTrd (Lsyl ws_lenOf (sylc ws_appSeq (Lsyl anl (Lsyl anll anl)) (Lsyl anl anr)))
					(mEqTrd (Lsyl Taddeq1 anlr) (opsSym (Lsyl ws_lenOf (sylc ws_appSeq (Lsyl anl (Lsyl anlr anl)) (Lsyl anl anr))))))))
		(theorem F w32ex_frameLen ((W B H A Z class))
			#"w32ex_below W B H -> w32_frameOk W H B mz A Z -> w32_len A = w32_len Z"
			(with-dummies (i a b j x y)
				'(!! opsElim p @ !! opsElim q @ !! opsElim k @ exp @ mEqTrd (Lsyl anlr (Lsyl anlr anr))
					(mEqTrd (sylc w32ex_balCat (sylc w32ex_belowAt anl (Lsyl anllr anr)) (Lsyl an3l anr)) (Lsyl anlr anrr)))))
		(theorem F w32ex_noHead ((I class) (P wff)) #"w32_hasAt mz mz I -> P"
			'(!! eex k @ !! eex v @ Lsyl (absurd bytes_emptyAt) anr))

		# Project a checked row back onto the exact judgment that was looked up.
		(theorem F w32ex_jdgParts ((B class) (a z b c p q set) (sb #"xSet B"))
			#"w32_jdg B mz a z = w32_jdg b c p q -> B = b /\ mz = c /\ a = p /\ z = q"
			(let* ((pair '(xSetP xSetS xSetS))
					(bc `(xInjD sb (xSetP ,z ,pair) xSetS (xSetP xSetS ,pair) Lid))
					(c `(xInjD ,z ,pair xSetS ,pair ,(right bc)))
					(az `(xInjD xSetS xSetS xSetS xSetS ,(right c))))
				(w32ex-ands (left bc) (left c) (left az) (right az))))
		(theorem F w32ex_rowBal ((M L R W B H class) (a z set) (sb #"xSet B"))
			#"w32ex_below W B H -> w32_rowOk M L R W H (w32_jdg B mz a z) -> w32ex_bal a z"
			(with-dummies (ii aa bb)
				(let* ((piece `(Lsyl (w32ex_jdgParts sb) (Lsyl ,(w32ex-up 5) anr)))
						(sa `(mpbird (Lsyl w32ex_stackEq (Lsyl anlr ,piece)) (Lsyl anllr anr)))
						(sz `(mpbird (Lsyl w32ex_stackEq (Lsyl anr ,piece)) (Lsyl anlr anr))))
					`(!! opsElim b @ !! opsElim c @ !! opsElim p @ !! opsElim q @ exp @ iand (iand ,sa ,sz)
						(Lmpd (mpbird (Lsyl (!! w32ex_branchEq i) ,piece) anrr)
							(eord (eord (La1i (Lsyl anlr anr)) (Lsyl w32ex_frameLen anl))
								(La1i (!! eex i @ Lsyl w32ex_noHead anl))))))))
		(theorem F w32ex_checkedAt ((M L R W H J class))
			#"w32ex_rows M L R W -> w32_hasAt W H J -> w32_rowOk M L R W H J"
			`(!! opsElim i @ !! opsElim j @ exp @ mpbid
				,(w32ex-equal 'congr_w32_rowOk (same 'M) (same 'L) (same 'R) (same 'W) '(Lsyl anll anr) '(Lsyl anlr anr))
				(Lmpd anrr (Lsyl (!! eal j) (Lsyl (!! eal i) anl)))))
		(theorem F w32ex_belowCong ((W B N T class)) #"N = T -> (w32ex_below W B N <-> w32ex_below W B T)"
			`(!! aleqd a @ !! aleqd z @ imeq1d
				,(w32ex-equal 'congr_w32_prior (same 'W) 'Lid (same 'B) (same 'mz) (same '(cv a)) (same '(cv z)))))
		(theorem F w32ex_belowZero ((W B class)) #"w32ex_below W B mz"
			'(!! ax_gen a @ !! ax_gen z @ !! eex j @ sylc absurd (Lsyl ordZeroLeast anll) anlr))
		# A prior row under ms N is either the row at N or covered by the induction hypothesis.
		(theorem F w32ex_belowStep ((M L R W B N class) (sb #"xSet B"))
			#"w32ex_rows M L R W /\ pNat N -> w32ex_below W B N -> w32ex_below W B (ms N)"
			(let* ((finite '(Lsyl (!! eex n @ mpbid (Lsyl opsFiniteEq (Lsyl (bi1i mSetEq) anr)) anl) (Lsyl anll anr)))
					(last `(exp @ sylc (w32ex_rowBal sb) (Lsyl anlr anl)
						(sylc w32ex_checkedAt (Lsyl an3l anl)
							(mpbid ,(w32ex-equal 'congr_w32_hasAt (same 'W) 'anr (same '(w32_jdg B mz (cv a) (cv z)))) (Lsyl anrr anl)))))
					(prior '(exp @ sylc w32ex_belowAt (Lsyl anlr anl) (Lsyl (!! iex j) @ iand
						(iand (Lsyl anll anlr) anrr) (Lsyl anr anlr)))))
				`(exp @ !! iald a @ !! iald z @ !! opsElim j @ exp @ Lmpd
					(sylc w32ex_belowSucc anllr (iand ,finite (Lsyl anlr anr))) (eord ,last ,prior))))
		(theorem F w32ex_belowAll ((M L R W B N class) (sb #"xSet B"))
			#"w32ex_rows M L R W -> pNat N -> w32ex_below W B N"
			'(!! interpIndD x y w32ex_belowCong w32ex_belowCong w32ex_belowCong w32ex_belowCong
				(La1i w32ex_belowZero) (w32ex_belowStep sb)))
		# Use the actual root index as a witness below the length of the certificate.
		(theorem F w32ex_rootPrior ((W B A Z class) (bound i set))
			#"w32_vec W -> (E. i w32_hasAt W i (w32_jdg B mz A Z)) -> w32_prior W (w32_len W) B mz A Z"
			`(!! eximd i @ !! opsElim j @ !! opsElim v @ exp @ iand
				(Lsyl (iand (word_belowNat Lid) anr) @ mpbid (Lsyl seq_belowCong (Lsyl (bi1i mSetEq) (Lsyl anll anr))) (Lsyl anl (sylc seq_bound anl anrr)))
				(Lsyl (!! iex j) @ Lsyl (!! iex v) anr)))
		(theorem F w32ex_zeroArity ((W B N class) (r set))
			#"w32ex_below W B N -> w32_prior W N B mz mz r -> mz = w32_len r"
			# Use a fresh result binder: the label vector B can itself mention r.
			`(exp @ !! opsUse a (La1i ,z) @ !! opsUse b (La1i (! xSetS r)) @ mEqTrd
				(opsSym (mEqTrd (Lsyl ws_lenEq anlr) (La1i ws_lenEmpty)))
				(mEqTrd (Lsyl anr @ sylc w32ex_belowAt an3l
					(mpbird ,(w32ex-equal 'congr_w32_prior (same 'W) (same 'N) (same 'B) (same 'mz) 'anlr 'anr) anllr)) (Lsyl ws_lenEq anr))))
		(theorem F w32ex_emptyLen ((M class))
			#"w32_bodyOk M mz (bytes_one u20) mz mz -> mz = u1"
			(with-dummies (j)
				(let ((v 'anllr) (r (w32ex-up 4)) (t (w32ex-nset 32)))
					`(Lsyl (!! eex w @ !! eex r @ !! eex l @ mEqTrd
						(sylc w32ex_zeroArity (sylc (w32ex_belowAll (xOneSet (! xSetS r))) anr (Lsyl seq_nat ,v))
							(sylc (!! w32ex_rootPrior i) ,v anlr))
						(mEqTrd (Lsyl ws_lenEq (mEqTrd ,r (La1i (w32ex_revOne ,t)))) (La1i (ws_lenOf (w32ex_oneSeq ,t))))) anr))))
		(theorem F pub w32ex_emptyBodyBad ((M class)) #"~ w32_bodyOk M mz (bytes_one u20) mz mz"
			'(mt w32ex_emptyLen (xLtNe pZeroNat (mpbir (ordLtCongR Tb10) (ordLtSuccSelf pZeroNat)))))))
