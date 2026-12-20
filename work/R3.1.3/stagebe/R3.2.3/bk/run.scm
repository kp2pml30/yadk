# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/run.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepOp) F) R3.1.3/stagebe/R3.2.3/bk/stepOp:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepMem) F) R3.1.3/stagebe/R3.2.3/bk/stepMem:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepCtl) F) R3.1.3/stagebe/R3.2.3/bk/stepCtl:)
		(only (R0.2b library logic) foldl))
	(export F bkR-ap bkR-anl bkR-h bkR-up)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/run"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/stepOp:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/stepMem:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/stepCtl:F)
		(define bkR-ap
			(mm1-fix-variadic
				(lambda (bkR-ap %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (bkR-anl k) (if (< k 0) (error "bkR-anl: negative depth" k) (if (= k 0) 'Lid (if (= k 1) 'anl (list 'Lsyl 'anl (bkR-anl (- k 1)))))))
		(define (bkR-h n i)
			(let* ((d (- (- n 1) i))) (if (= i 0) (bkR-anl d) (if (= d 0) 'anr (list 'Lsyl 'anr (bkR-anl d))))))
		(define (bkR-up k e) (if (= k 0) e (list 'Lsyl e (bkR-anl k))))
		# A slot start in a phase: dispatch on the node phase
		(theorem F bkR_slot ((L D class) (c0 w tr p r m t k set))
			#"bk_ph L D c0 k r m -> bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> bk_next L D c0 tr t"
			(let*
				((h (lambda (i) (bkR-h 7 i))) (b (list 'Lsyl 'anl (h 0))) (ke (list 'Lsyl 'anl b))
					(bj (list 'Lsyl 'anl (list 'Lsyl 'anr b))) (bt (list 'Lsyl 'anr (list 'Lsyl 'anr b)))
					(st
						(lambda (f)
							(list 'exp (bkR-ap f (bkR-up 1 (h 1)) (bkR-up 1 (h 2)) (bkR-up 1 (h 3)) (bkR-up 1 (h 4)) (bkR-up 1 (h 5)) (bkR-up 1 (h 6)) (bkR-up 1 ke) (bkR-up 1 bj) (bkR-up 1 bt) 'anr)))))
				`(!! eex j
					(!! eex M
						(!! eex T
							(!! eex q (exp (exp (exp (exp (exp (exp (Lmpd (Lsyl anr ,(h 0)) (eord (eord ,(st 'bk_stepImm) (eord ,(st 'bk_stepBin) ,(st 'bk_stepLt))) (eord ,(st 'bk_stepMem) (eord ,(st 'bk_stepExit) (eord ,(st 'bk_stepJmp) ,(st 'bk_stepBr))))))))))))))))))
		(theorem F bkR_case2 ((bound k set) (L D class) (c0 w tr p r m t set))
			#"E. k (p = bk_addr k /\ bk_ph L D c0 k r m) -> bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> bk_next L D c0 tr t"
			(let* ((h (lambda (i) (bkR-h 6 i))))
				`(!! eex k
					(exp
						(exp
							(exp (exp (exp ,(bkR-ap 'bkR_slot (list 'Lsyl 'anr (h 0)) (h 1) (h 2) (h 3) (h 4) (h 5) (list 'Lsyl 'anl (h 0)))))))))))
		(theorem F bkR_case3 ((bound k j i set) (L D class) (c0 w tr p r m t set))
			#"E. k E. j ((word_below (bk_total L) k /\ (pNat j /\ paLT j bk_ten)) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (bk_E L D) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (bk_E L D) k) i = bk_nopB) /\ bk_ph L D c0 (ms k) r m)))) -> bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> bk_next L D c0 tr t"
			(let*
				((h (lambda (i) (bkR-h 6 i))) (b (h 0)) (rr (list 'Lsyl 'anr b)) (y (list 'Lsyl 'anr rr)))
				`(!! eex k
					(!! eex j
						(exp
							(exp (exp (exp (exp ,(bkR-ap 'bk_stepPad (h 1) (h 2) (h 3) (h 4) (h 5) (list 'Lsyl 'anll b) (list 'Lsyl 'anl (list 'Lsyl 'anlr b)) (list 'Lsyl 'anr (list 'Lsyl 'anlr b)) (list 'Lsyl 'anl rr) (list 'Lsyl 'anl y) (list 'Lsyl 'anl (list 'Lsyl 'anr y)) (list 'Lsyl 'anr (list 'Lsyl 'anr y))))))))))))
		# Every invariant configuration: successors keep the invariant, an `exit` is a source `exit`
		(theorem F bk_invNext ((L D class) (c0 w tr t set))
			#"bk_ok L D -> bk_init L D c0 w -> bk_inv L D c0 tr t -> bk_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				(let*
					((h (lambda (i) (bkR-h 4 i))) (cf '(Lsyl anl anr)) (st '(Lsyl anll (Lsyl anr anr)))
						(mm '(Lsyl anlr (Lsyl anr anr))) (ok 'anll) (it 'anlr)
						(ctx (lambda (k e) (bkR-up k e))))
					`(exp
						(Lcom12
							(!! eex p
								(!! eex r (!! eex m (Lcom12 (exp (Lmpd (Lsyl anrr anr) (eord (eord (eord (exp ,(bkR-ap 'bk_stepEntry (ctx 1 ok) (ctx 1 it) (ctx 1 cf) (ctx 1 st) (ctx 1 mm) '(Lsyl anl anr) '(Lsyl anr anr))) (exp ,(bkR-ap 'bk_stepDead (ctx 1 ok) (ctx 1 it) (ctx 1 cf) (ctx 1 st) (ctx 1 mm) 'anr))) (exp ,(bkR-ap 'bkR_case2 'anr (ctx 1 ok) (ctx 1 it) (ctx 1 cf) (ctx 1 st) (ctx 1 mm)))) (exp ,(bkR-ap 'bkR_case3 'anr (ctx 1 ok) (ctx 1 it) (ctx 1 cf) (ctx 1 st) (ctx 1 mm)))))))))))))))
		(theorem F bkR_use2
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ Lcom12 @ exp h))
		(theorem F bkR_phCongK ((L D class) (c0 r m set) (A B class))
			#"A = B -> (bk_ph L D c0 A r m <-> bk_ph L D c0 B r m)"
			'(!! exeqd j @ !! exeqd M @ !! exeqd T @ !! exeqd q @ aneq1d @ aneq1d Teqeq1))
		# The loaded image is at slot 0 in the phase of node 0 of block 0
		(theorem F bkR_ph0 ((L D class) (c0 w m r set))
			#"bk_ok L D -> bk_init L D c0 w -> m = bk_image L D -> bk_ph L D c0 mz r m"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(let*
					((src '(Lsyl anl anll)) (nb (list 'Lsyl 'anlr src))
						(blk (bkR-ap 'bk_idxBlock src '(La1i pZeroNat) nb)))
					`(exp
						(exp
							(!! bkR_use2 g s ,(bkR-ap 'bk_hereInit 'anll 'anlr 'anr)
								(mpbid (Lsyl bkR_phCongK (mEqTrd ,(bkR-up 1 (list 'Lsyl 'anl blk)) (La1i bk_bsZero))) ,(bkR-ap 'bk_enterPh (bkR-up 1 'anll) '(La1i pZeroNat) (bkR-up 1 nb) '(La1i pZeroNat) (bkR-up 1 (list 'Lsyl 'anrl blk)) '(La1i pZeroNat) (bkR-up 1 (list 'Lsyl 'anrr blk)) 'anr))))))))
		(theorem F bkR_atCongM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! iald k @ bitr3g (bicom (!! xAtBit i b)) (bicom (!! xAtBit i b))
				(!! exeqd i @ !! exeqd b @ aneq1d @ aneq2d wrW_atCongM)))
		(theorem F bkR_wordCong ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F bkR_stateCong ((M P R P2 R2 class))
			#"P = P2 -> R = R2 -> (x_state M P R <-> x_state M P2 R2)"
			'(exp @ aneqd (aneq2d @ Lsyl bkR_wordCong anl)
				(!! aleqd j @ imeq2d @ Lsyl bkR_wordCong @ Lsyl bkR_atCongM anr)))
		(theorem F bkR_len ((M N class)) #"M = N -> x_len M = x_len N"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d wrW_seqCongM))
		(theorem F bkR_seq ((M N class)) #"M = N -> (x_seq M <-> x_seq N)"
			'(bitrd wrW_seqCongM @ Lsyl xSqCong bkR_len))
		(theorem F bkR_stateM ((M N P R class)) #"M = N -> (x_state M P R <-> x_state N P R)"
			(with-dummies (aux1) '(aneq1d @ aneq1d bkR_seq)))
		(theorem F bkR_cfgPRM ((p r m p2 r2 m2 tr t set))
			#"p =s p2 -> r =s r2 -> m =s m2 -> (a64_cfg p r m tr t <-> a64_cfg p2 r2 m2 tr t)"
			'(exp @ exp @ !! exeqd x @ !! exeqd y @ aneqd (Lsyl fOpL anr)
				(aneqd (Lsyl fOpL anlr) (Lsyl fOpL anll))))
		# The start configuration satisfies the invariant
		(theorem F bk_invInit ((L D class) (c0 w tr p r m t set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_start (bk_image L D) p -> x_state m p r -> m = bk_image L D -> a64_cfg p r m tr t -> bk_inv L D c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				(let*
					((h (lambda (i) (list 'Lsyl (bkR-h 6 i) '(Lsyl anr (Lsyl anr anr)))))
						(ep '(Lsyl anl (Lsyl anr anr))) (er '(Lsyl anl anr)) (em 'anl)
						(cl (lambda (e) (list 'Lsyl '(bi2i mSetEq) e)))
						(m2i (list 'mEqTrd (list 'Lsyl '(bi2i mSetEq) 'anl) (h 4))))
					`(exp
						(exp
							(exp
								(exp (exp (!! put p2 (exp (!! put r2 (exp (!! put m2 (exp (iand (mpbid ,(bkR-ap 'bkR_cfgPRM (list 'Lsyl 'eqcom ep) (list 'Lsyl 'eqcom er) (list 'Lsyl 'eqcom em)) ,(h 5)) (iand (iand (mpbid (bitrd ,(bkR-ap 'bkR_stateM (cl (list 'Lsyl 'eqcom em))) ,(bkR-ap 'bkR_stateCong (cl (list 'Lsyl 'eqcom ep)) (cl (list 'Lsyl 'eqcom er)))) ,(h 3)) ,(bkR-ap 'bk_imageMem (h 0) m2i)) (Lsyl orl (Lsyl orl (Lsyl orl (iand (mEqTrd ,(cl ep) (Lsyl anr ,(h 2))) ,(bkR-ap 'bkR_ph0 (h 0) (h 1) m2i)))))))))))))))))))))
		(theorem F bkR_cfgCong ((p r m tr a b set)) #"a =s b -> (a64_cfg p r m tr a <-> a64_cfg p r m tr b)"
			'(!! exeqd x @ !! exeqd y @ aneq2d @ aneq2d pairEqOut))
		(theorem F bkR_invCong ((L D class) (c0 tr a b set))
			#"a =s b -> (bk_inv L D c0 tr a <-> bk_inv L D c0 tr b)"
			(with-dummies (aux1 aux2 aux3) '(!! exeqd p @ !! exeqd r @ !! exeqd m @ aneq1d bkR_cfgCong)))
		# Every configuration reached from the start satisfies the invariant
		(theorem F bk_invReach ((L D class) (c0 w tr p r m c n t set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_start (bk_image L D) p -> x_state (bk_image L D) p r -> m = bk_image L D -> a64_cfg p r m tr c -> foldVal c a64_step n t -> bk_inv L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(let*
					((h (lambda (i) (bkR-h 7 i))) (gc (lambda (i) (list 'Lsyl (bkR-h 7 i) '(Lsyl anl anl))))
						(sv (list 'mpbid (list 'Lsyl 'bkR_stateM (list 'Lsyl 'Teqcom (h 4))) (h 3))))
					`(exp
						(exp
							(exp
								(exp (exp (exp (Lsyl (bi1i (!! relationAt a b (La1i bkR_invCong))) (Lmpd ,(h 6) (Lsyl foldInduction (iand (!! iald e1 (a1d (Lsyl (bi2i (!! relationAt a b (La1i bkR_invCong))) ,(bkR-ap 'bk_invInit (h 0) (h 1) (h 2) sv (h 4) (h 5))))) (!! iald n1 (!! iald m1 (!! iald v1 (!! iald w1 (exp (a1d (exp (Lsyl (bi2i (!! relationAt a b (La1i bkR_invCong))) (Lmpd anr (Lsyl (!! eal w1) (Lsyl anl (Lmpd (Lsyl (bi1i (!! relationAt a b (La1i bkR_invCong))) anlr) ,(bkR-ap 'bk_invNext (gc 0) (gc 1)))))))))))))))))))))))))))
		(theorem F bk_invCfg ((L D class) (c0 tr t p r m u set))
			#"bk_inv L D c0 tr t -> a64_cfg p r m u t -> u = tr"
			(with-dummies (aux1 aux2 aux3)
				'(!! eex p2 @ !! eex r2 @ !! eex m2 @ exp @ Lsyl Teqcom @ Lsyl anr @ Lsyl anrr @ sylc
					bk_cfgInj (Lsyl anl anl) anr)))))
