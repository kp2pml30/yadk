# The blocks with their records, from the last one on, and the program that has them
(define-library (frontend lisp compiler frontblocks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-suc)
		(only (model yair link tac) note split uses)
		(only (frontend lisp source fine) add-theorem)
		(backend object proof tac)
		(prefix (only (frontend lisp compiler frontbodies) F) frontend/lisp/compiler/frontbodies:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/frontblocks"))
		(import-unit F frontend/lisp/compiler/frontbodies:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define by-congr '(:steps (by congr)))
		(define (all-of . ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #false ps))

		# -- `D` has the numbers from `B` on that are below `N`
		(def F local lct_span ((D B N class) (dummy k set)) wff #"A. k (pr k mz e. D <-> ~ paLT k B /\ paLT k N)")
		(theorem F lctSpanAt ((D B N class) (bound k set)) #"lct_span D B N -> (pr k mz e. D <-> ~ paLT k B /\ paLT k N)" '(!! eal k))
		(theorem F lctSpanNil ((N class) (hn "pNat N")) "lct_span mz N N"
			(named '(ax_mp tru (!! iald k (La1i (ibii (Lsyl xNone (iand (La1i mEqId) Lid)) (sylc absurd anl anr)))))))
		(theorem F lctSelfUnder ((B C class)) #"(pNat B /\ C = B) -> paLT C (ms B)" (proof (by lia :cert ((0 1)))))
		(theorem F lctSpanNot ((D B N class) (bound k set) (hb "pNat B")) "lct_span D (ms B) N -> ~ pr B mz e. D"
			`(!! opsUse k (La1i (xSetN hb)) (mtand (Lsyl notnot1 (Lsyl lctSelfUnder (iand (La1i hb) anr)))
				(Lsyl anl (mpbid (Lsyl (!! lctSpanAt k) (Lsyl anl anl)) (sylc xElL (sylc xPairEq (opsSym (Lsyl anr anl)) (La1i mEqId)) anr))))))
		(theorem F lctLastIs ((B K N class)) #"(pNat B /\ K = B) /\ paLT B N -> ~ paLT K B /\ paLT K N" (proof (by lia :cert (((0 -1)) ((0 1) (1 1))))))
		(theorem F lctNotLess ((B K class)) #"(pNat B /\ pNat K) /\ ~ paLT K (ms B) -> ~ paLT K B" (proof (by lia :cert ((0 1)))))
		(theorem F lctLastOr ((B K class)) #"(pNat B /\ pNat K) /\ paLT K (ms B) -> K = B \/ paLT K B" (proof (by lia :cert ((0 1)))))
		(theorem F lctNotMore ((B K class)) #"(pNat B /\ pNat K) /\ (~ paLT K B /\ ~ K = B) -> ~ paLT K (ms B)"
			`(casesd (exp ,(split '(Lsyl lctLastOr (iand (Lsyl anl anl) anr)) `(sylc absurd ,(on 'anl 'anl 'anr 'anr) anr) `(sylc absurd ,(on 'anl 'anl 'anr 'anl) anr))) (exp anr)))
		(theorem F lctSpanPut ((D B N class) (hb "pNat B") (hn "pNat N") (hl "paLT B N")) "lct_span D (ms B) N -> lct_span (yb_set D B mz) B N"
			(let ((set-at `(La1i (smSetAt xSetS ,(num 0)))))
				(named `(!! iald k (bitrd ,set-at (ibid
					(eord (exp (Lsyl lctLastIs (iand (iand (La1i hb) (Lsyl anl anr)) (La1i hl))))
						(exp ,(note '(mpbid (Lsyl (!! lctSpanAt k) anl) (Lsyl anr anr))
							'(iand (Lsyl lctNotLess (iand (iand (La1i hb) (Lsyl lctUnder (iand (La1i hn) (Lsyl anr anr)))) (Lsyl anl anr))) (Lsyl anr anr)))))
					(exp (casesd (exp (orld (iand anr (La1i mEqId)))) (exp (orrd (iand anr (mpbird (Lsyl (!! lctSpanAt k) (Lsyl anl anl))
						(iand (Lsyl lctNotMore (iand (iand (La1i hb) (Lsyl lctUnder (iand (La1i hn) (Lsyl anr (Lsyl anr anl))))) (iand (Lsyl anl (Lsyl anr anl)) anr)))
							(Lsyl anr (Lsyl anr anl)))))))))))))))

		# -- 1 block more in front of the others
		(define blocks-rule "(blv_blocksRule O P H)")
		(theorem F lctBlocksC ((A B C U V D class)) #"A = U /\ (B = D /\ C = V) -> pr (pr A B) C = pr (pr U D) V" by-congr)
		(theorem F lctBlocksPutC ((A B C E U V D J class)) #"A = U /\ (B = J /\ (C = D /\ E = V)) -> pr (pr A (yb_set C B mz)) E = pr (pr U (yb_set D J mz)) V" by-congr)
		(theorem F lctMoreRule ((O P H U B D V W class) (hU "xSet U") (hB "xSet B") (hV "xSet V") (hW "xSet W"))
			(str "(blsOneSide O P H U B D W /\\ sx_ind " blocks-rule #" (pr (pr W D) V)) /\ xSet D -> sx_ind " blocks-rule " (pr (pr U (yb_set D B mz)) V)")
			(let ((e (λ (k) (at 10 (+ 5 k)))) (put (λ (x h p) `(!! xPut ,x ,h ,p))))
				(named
					`(Lsyl
						(!! blsClose x1 z1 y1 i1 (Lsyl (bi2i blsBlocksAt) (orrd
							,(put 'u 'hU (put 'b 'hB `(!! sxrPut d (Lsyl anr ,(up 7)) ,(put 'v 'hV (put 'w 'hW
								`(iand
									(iand (mpbird (Lsyl blsOneC ,(all-of (e 1) (e 2) (e 3) (e 5))) (Lsyl anl (Lsyl anl ,(up 10))))
										(Lsyl smMem (iand (mEqTrd ,(at 10 1) (opsSym (Lsyl lctBlocksC ,(all-of (e 5) (e 3) (e 4))))) ,(at 10 4))))
									(mEqTrd ,(at 10 3) (opsSym (Lsyl lctBlocksPutC ,(all-of (e 1) (e 2) (e 3) (e 4))))))))))))))
						(iand (iand Lid (iand (Lsyl anr anl) (Lsyl anr anl)))
							(Lsyl lctPairSet (iand (Lsyl lctPairSet (iand (La1i hU) (Lsyl (lctPutSet hB ,(num 0)) anr))) (La1i hV))))))))

		# `lct_tells`: from the octets `R` at the place `Y`, behind `T` instructions, on there are the blocks of `P` from `B` on, and then `Q` at `X`, behind `U`
		(def F local lct_tells ((O P N B D Y T R X U Q class)) wff
			#"lct_at O Y mz R -> (((xSet D /\ lct_span D B N) /\ sx_ind (blv_blocksRule O P blv_up) (pr (pr (blv_at Y T) D) (blv_at X U))) /\ lct_at O X mz Q)")
		(theorem F lctTellsNone ((O P N Z S Q class) (hn "pNat N") (hz "pNat Z") (hs "pNat S")) "lct_tells O P N N mz Z S Q Z S Q"
			`(iand (iand (iand (La1i ,(num 0)) (La1i (lctSpanNil hn))) (La1i (blsNoBlocks (xSetP (xSetN hz) (xSetN hs))))) Lid))
		(theorem F lctNextC ((D B C N class)) "B = C -> (lct_span D B N <-> lct_span D C N)" by-congr)
		(theorem F lctFromPast ((M class) (j w set) (bound y set)) "pr (ms j) w e. sxd_from1 M -> pr j w e. M"
			'(!! opsUse y (La1i obl_msSet) (mpbid (Lsyl skvFromUp anr) (sylc xElL (sylc xPairEq (opsSym anr) (La1i mEqId)) anl))))
		# the types of the parameters are for the names from 1 on
		(theorem F lctKindsMore ((O P T L E class) (bound j t x set))
			#"(pNat P /\ pNat T) /\ lct_kinds O P u8 L E -> A. j A. t (paLT j E /\ pr (ms j) t e. sxd_from1 L -> E. x (blv_item O (blv_at P T) j x /\ blv_kind blv_up t x))"
			(named `(!! iald j (!! iald t (exp
				,(uses '(y) `(Lsyl (!! lctKindsEach j t) (iand ,(on 'anl 'anr) (iand ,(on 'anr 'anl) (Lsyl lctFromPast ,(on 'anr 'anr)))))
					'(!! xPut x xSetS (iand
						(Lsyl lctItem (iand (iand (Lsyl anl (Lsyl anl (Lsyl anl anl))) (mpbird (Lsyl blsWordC (iand (La1i mEqId) anr)) (Lsyl anl (Lsyl anr anl)))) (La1i mEqId)))
						(mpbird (Lsyl lctKindC anr) (Lsyl anr (Lsyl anr anl)))))))))))
		(theorem F lctBlockOf ((O P U B V L K E W class) (bound x j t y set) (hp "skv_is P B (pr (sxd_from1 L) K)") (hL "xSet L") (hK "xSet K")
				(hf #"blv_isFew E /\ blv_row (sxd_from1 L) u1 E") (hE "xSet E") (hW "xSet W"))
			(str #"blv_record O U (blv_put blv_up mz mz B mz mz mz) E W /\ (A. j A. t (paLT j E /\ pr (ms j) t e. sxd_from1 L -> E. y (blv_item O U j y /\ blv_kind blv_up t y)) /\ "
				"sx_ind (blv_bodyRule O P blv_up) (blv_isBody W (sxd_from1 L) K V)) -> blv_block O P blv_up U B V")
			(named `(!! xPut s (ax_mp hL sxd_from1Set) (!! xPut k hK (!! xPut e hE (!! xPut w hW
				(mpbird (Lsyl blsBlockC ,(all-of (at 4 1) (at 4 2) (at 4 3) (at 4 4)))
					(iand (iand (La1i (ax_mp hp anr)) (iand (Lsyl anl ,(up 4)) (La1i hf))) (Lsyl anr ,(up 4))))))))))
		(define F
			(add-theorem F 'lctTellsBlock
				`((O NO P N B C K L D Y T R E M R1 W S1 Q Z S2 X U V class) (bound i b m j k x t y set) (hO "bytes_seq O NO") (hp "skv_is P B (pr (sxd_from1 L) K)") (hL "xSet L") (hK "xSet K")
					(hf #"blv_isFew E /\ blv_row (sxd_from1 L) u1 E") (bB "yb_bits u40 B") (hN "pNat N") (hl "paLT B N") (hc "ms B = C")
					(bH "yb_bits u40 blv_up") (bE "yb_bits u40 E") (hY "pNat Y") (hT "pNat T") (hW "pNat W") (hS "pNat S1") (hZ "pNat Z") (hS2 "pNat S2") (hX "pNat X") (hU "pNat U")
					(hz "pAdd (pAdd Y u40) (pMul u8 E) = W") (hm "pAdd Y (pMul u8 M) = W") (hs "pAdd T (ms E) = S1")
					(ha "lct_params O Y u8 L R E M R1") (hb "lct_goes O P (sxd_from1 L) K W S1 R1 Z S2 Q") (h "lct_tells O P N C D Z S2 Q X U V"))
				"lct_tells O P N B (yb_set D B mz) Y T (lct_record blv_up mz E mz B mz mz mz R) X U V"
				(let ((b '(lctNatOf bB)) (l '(ax_mp hL sxd_from1Set)) (at (λ (p t) `(xSetP (xSetN ,p) (xSetN ,t)))))
					(note '(Lsyl (!! lctRecord i b m j k hO bH lctZeroBits bE lctZeroBits bB lctZeroBits lctZeroBits lctZeroBits hz hs) (iand Lid (La1i hT)))
						(note '(Lsyl ha (Lsyl anr anr))
							(note `(Lsyl hb (iand (La1i (iani ,l hS)) (Lsyl (!! lctMove i b k hm) (Lsyl anr anr))))
								(note '(Lsyl h (Lsyl anl (Lsyl anr anr)))
									(let ((span `(mpbird (La1i (ax_mp hc lctNextC)) ,(on 'anr 'anl 'anl 'anr))))
										`(iand (iand (iand (Lsyl (lctPutSet (xSetN ,b) ,(num 0)) ,(on 'anr 'anl 'anl 'anl)) (Lsyl (lctSpanPut ,b hN hl) ,span))
											(Lsyl (lctMoreRule ,(at 'hY 'hT) (xSetN ,b) ,(at 'hX 'hU) ,(at 'hZ 'hS2))
												(iand (iand (iand (Lsyl (!! lctSpanNot k ,b) ,span)
														(Lsyl (!! lctBlockOf x j t y hp hL hK hf (lctSetOf bE) ,(at 'hW 'hS))
															(iand ,(on 'anl 'anl 'anl 'anr 'anl) (iand (Lsyl (!! lctKindsMore j t y) (iand (La1i (iani hY hT)) ,(on 'anl 'anl 'anr 'anl))) ,(on 'anl 'anr 'anr 'anr)))))
													,(on 'anr 'anl 'anr)) ,(on 'anr 'anl 'anl 'anl)))) ,(on 'anr 'anr))))))))))
	))
