# The test for `#f`
(define-library (frontend lisp lower proof asks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 ANY const-op)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof within) by-form step-of)
		(prefix (only (frontend lisp lower proof ends) F) frontend/lisp/lower/proof/ends:)
		(prefix (only (frontend lisp lower proof truth) F) frontend/lisp/lower/proof/truth:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/asks"))
		(import-unit F frontend/lisp/lower/proof/ends:F)
		(import-unit F frontend/lisp/lower/proof/truth:F)
		(define V 'xSetS)
		(define anyV (pS ANY V))
		(define BIT (pS (num 0) (num 1)))

		(define F (fold (over-classes '(A O W)) F
			(list (list 'lz_falseStep '(s e t d x v j) (step-of "yb_let x (ll_isFalse v) j" "lz_falseTo t d x v j")))))
		(theorem F lzFalseToE ((T D N X K class) (bound v1 b1 set))
			(flat #"lz_falseTo T D N X K -> E. v1 E. b1 ((yb_at D X ll_value v1 /\ (v1 = lm_false /\ b1 = u1 \/ ~ v1 = lm_false /\ b1 = mz)) /\
				T = ll_run (yb_set D N (pr (yb_bv u1) b1)) K)") 'Lid)
		(theorem F lzEither ((P Q R S wff)) #"(P /\ Q \/ ~ P /\ ~ Q) /\ (P /\ R \/ ~ P /\ S) -> Q /\ R \/ ~ Q /\ S"
			(split 'anl
				(split `(Lsyl anr anl)
					`(orld (iand ,(snd 'anlr) ,(snd 'anr)))
					`(sylc absurd ,(fst 'anr) ,(fst 'anlr)))
				(split `(Lsyl anr anl)
					`(sylc absurd ,(fst 'anlr) ,(fst 'anr))
					`(orrd (iand ,(snd 'anlr) ,(snd 'anr))))))
		(theorem F lzOverNot ((N class)) #"pNat N -> ~ ms (ms (lz_free N)) = ms (lz_free N)" (proof (by lia :cert (gt ()))))
		(theorem F lzRtNot ((N class)) #"pNat N -> ~ u2 = ms (ms (lz_free N))" (proof (by lia :cert (lt ()))))
		(theorem F lzOverOk ((N class)) #"pNat N -> ~ paLT (ms (ms (lz_free N))) (lz_free N)" (proof (by lia)))

		(define f0 'ldrAddSet)
		(define f1 '(ax_mp ldrAddSet skvSucSet))
		(define f2 '(ax_mp (ax_mp ldrAddSet skvSucSet) skvSucSet))
		(define (word n) (pS BV64 n))
		(define (set-of env n v) `(ax_mp (iani ,env (iani ,n ,v)) skvSetSet))
		(define (not-word t) `(La1i (xPairNe ,t)))
		(theorem F pub lz_falseRuns ((U I T A O W P R Y C L N S K J X class) (hN #"xSet N") (hK #"xSet K") (hJ #"xSet J") (hX #"xSet X"))
			(flat #"((lz_follows I T (ll_step A O W) /\ pNat N) /\ lz_oneName Y) /\ lz_runs U I T P R Y C L (ms N) (yb_set S N (yb_bv u1)) K J ->
				lz_runs U I T P R Y C L N S (yb_let N (ll_isFalse X) K)
					(yb_let (ms (lz_free N)) (yb_const u40 mz) (yb_let (ms (ms (lz_free N))) (yo_readOctets u8 (lz_free X) (ms (lz_free N)))
						(yb_let (ms (lz_free N)) (yb_const u40 (Tb1 (Tb0 (Tb1 u1)))) (yb_let (lz_free N) (yb_eq (ms (ms (lz_free N))) (ms (lz_free N))) J))))")
			(let* ((base (λ (d p) `(Lsyl ,p ,(up d)))) (nat (λ (d) (base d (pth 'anl 'anl 'anl 'anr)))) (one (λ (d) (base d (pth 'anl 'anl 'anr))))
					(world (λ (d) (base d (pth 'anr 'anl)))) (named (λ (d) (base d (pth 'anr 'anr 'anl)))) (rt (λ (d) (base d (pth 'anr 'anr 'anr 'anl))))
					(no (λ (thm) `(Lsyl ,thm ,(nat 7))))
					(at-x (fst (fst (at 7 4)))) (says (snd (fst (at 7 4)))) (store `(Lsyl ,(pth 'anl) (Lsyl lzWorldE ,(world 7))))
					(eq-op (pS (num 1) (num 2) f2 f1))
					(k3 (pS (num 5) f0 eq-op 'hJ)) (c13 (pS (num 0) (num 0) (num 64) (num 13))) (k2 (pS (num 5) f1 c13 k3))
					(rd (pS (num 10) (num 8) (num 8) f0 f1)) (k1 (pS (num 5) f2 rd k2)) (c0 (pS (num 0) (num 0) (num 64) (num 0)))
					(e1 (set-of V f1 (word (num 0)))) (e2 (set-of e1 f2 (word V))) (e3 (set-of e2 f1 (word (num 13)))) (e4 (set-of e3 f0 (pS BIT V)))
					(here (λ (n v) `(La1i (ax_mp (iani ,n ,v) skv_here))))
					(there (λ (ne p) `(Lsyl skv_there (iand ,ne ,p))))
					(keep (λ (ok p) `(Lsyl lz_keepsSet (iand (iand ,(nat 7) ,(no ok)) ,p)))) (keep1 (keep 'lzNextOk '(La1i lz_keepsAll)))
					(keep4 (keep 'lzFreeOk (keep 'lzNextOk (keep 'lzOverOk keep1)))))
				(by-form (pS (num 5) 'hN (pS (num 15) (num 5) 'hX) 'hK) (pth 'anl 'anl 'anl) `(lz_falseStepAt ,V ,V ,V ,V hN hX hK)
					(uses '(v1 b1) `(Lsyl (!! lzFalseToE v1 b1) ,(snd 'anr))
						(uses '(z1) `(Lsyl (!! lz_valueAt z1 hX ,V) (iand ,(named 4) ,(fst (fst 'anr))))
							(uses '(w1) `(Lsyl (!! lz_hasWord w1) ,(snd 'anr))
								`(mpbird (Lsyl lzRunC (Lsyl lzMidC ,(snd (at 3 1))))
									(skr_sets
										(skr_let ,f1 ,c0 ,k1 (iand ,(const-op 'anr 0) ,(not-word BV64))
											(skr_let ,f2 ,rd ,k2
												(iand
													(Lsyl (lz_opWord ,f0 ,f1 ,V)
														(iand (iand ,(at 7 7) ,store)
															(iand (iand (Lsyl (lz_keptAt hX ,(pS (num 3) (num 0)) ,V ,anyV)
																		(iand (iand ,(named 7) ,keep1) (iand ,at-x ,(fst (at 7 5)))))
																	,(here f1 (word (num 0))))
																,(at 7 6))))
													,(not-word BV64))
												(skr_let ,f1 ,c13 ,k3 (iand ,(const-op 'anr 13) ,(not-word BV64))
													(skr_let ,f0 ,eq-op hJ
														(iand
															(Lsyl (skv_opEq ,(num 64))
																(iand anr
																	(iand
																		(iand (iand ,(there (no 'lzOverNot) (here f2 (word V))) ,(here f1 (word (num 13))))
																			(iand (Lsyl lz_wordNat ,(at 7 6)) (La1i lz13Nat)))
																		(Lsyl lzEither (iand
																			(Lsyl lz_falseWord (iand (iand ,(one 7) (Lsyl anl ,store)) (iand ,(snd (at 7 5)) ,(at 7 6))))
																			,says)))))
															,(not-word BIT))
														(Lmpd
															(iand ,(world 7)
																(iand
																	(Lsyl (lz_namedMore ,BIT ,V)
																		(iand
																			(iand (iand ,(named 7) ,(nat 7)) ,keep4)
																			(Lsyl lz_nameOne ,(here f0 (pS BIT V)))))
																	(iand ,(there (no 'lzNotFree) (there (no 'lzNotNext) (there (no 'lzRtNot) (there (no 'lzNotNext) (rt 7)))))
																		(Lsyl (lz_typedMore ,BIT ,V)
																			(iand (iand ,(nat 7) ,keep4) (iand ,(base 7 (pth 'anr 'anr 'anr 'anr)) ,(here f0 (pS BIT V))))))))
															(Lsyl (lzRunsAt ,V ,V ,V ,e4 ,(set-of V 'hN (pS BIT V)) ,V) ,(base 7 (pth 'anl 'anr))))))))))))))))
		))
