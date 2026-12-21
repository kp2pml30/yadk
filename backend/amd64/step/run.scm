(define-library (backend amd64 step run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step stepOp) F) backend/amd64/step/stepOp:)
		(prefix (only (backend amd64 step stepMem) F) backend/amd64/step/stepMem:)
		(prefix (only (backend amd64 step stepCtl) F) backend/amd64/step/stepCtl:)
		(prefix (only (backend amd64 step stepByte) F) backend/amd64/step/stepByte:)
		(prefix (only (backend amd64 step stepUn) F) backend/amd64/step/stepUn:)
		(prefix (only (backend amd64 step start) F) backend/amd64/step/start:)
		(prefix (only (backend amd64 block run) F) backend/amd64/block/run:)
		(only (backend amd64 block run) bkR-ap bkR-h bkR-up)
		(only (backend amd64 block sNode) bkS_nApp)
		(only (backend amd64 step inv) p4c-facts)
		(only (backend amd64 step start) p4cT-slot))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/run"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/stepOp:F)
		(import-unit F backend/amd64/step/stepMem:F)
		(import-unit F backend/amd64/step/stepCtl:F)
		(import-unit F backend/amd64/step/stepByte:F)
		(import-unit F backend/amd64/step/stepUn:F)
		(import-unit F backend/amd64/step/start:F)
		(import-unit F backend/amd64/block/run:F)
		# A slot start in a phase: dispatch on the node phase
		(theorem F p4cR_slot ((L D class) (c0 w tr p r m t k set))
			#"p4c_ph L D c0 k r m -> p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> p4c_next L D c0 tr t"
			(let*
				((h (lambda (i) (bkR-h 7 i))) (b (list 'Lsyl 'anl (h 0))) (ke (list 'Lsyl 'anl b))
					(bj (list 'Lsyl 'anl (list 'Lsyl 'anr b))) (bt (list 'Lsyl 'anr (list 'Lsyl 'anr b)))
					(st
						(lambda (f)
							(list 'exp (bkR-ap f (bkR-up 1 (h 1)) (bkR-up 1 (h 2)) (bkR-up 1 (h 3)) (bkR-up 1 (h 4)) (bkR-up 1 (h 5)) (bkR-up 1 (h 6)) (bkR-up 1 ke) (bkR-up 1 bj) (bkR-up 1 bt) 'anr)))))
				`(!! eex j
					(!! eex M
						(!! eex T
							(!! eex q (exp (exp (exp (exp (exp (exp (Lmpd (Lsyl anr ,(h 0)) (eord (eord (eord ,(st 'p4c_stepImm) (eord ,(st 'p4c_stepBin) ,(st 'p4c_stepLt))) (eord ,(st 'p4c_stepMem) (eord ,(st 'p4c_stepExit) (eord ,(st 'p4c_stepJmp) ,(st 'p4c_stepBr))))) (eord ,(st 'p4c_stepUn) ,(st 'p4c_stepByte))))))))))))))))
		(theorem F p4cR_phCongK ((L D class) (c0 r m set) (A B class))
			#"A = B -> (p4c_ph L D c0 A r m <-> p4c_ph L D c0 B r m)"
			'(!! exeqd j @ !! exeqd M @ !! exeqd T @ !! exeqd q @ aneq1d @ aneq1d Teqeq1))
		# The memory after the startup is at block 0's first slot in the phase of its node 0
		(theorem F p4cR_ph0 ((L D class) (c0 w m r set))
			#"p4c_ok L D -> p4c_init L D c0 w -> x_grown (p4c_image L D) (p4_extent (p4c_total L) D) m -> p4c_ph L D c0 p4_k0 r m"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(let*
					((src '(Lsyl anl anll)) (nb (list 'Lsyl 'anlr src))
						(blk (bkR-ap 'p4c_idxBlock src '(La1i pZeroNat) nb)))
					`(exp
						(exp
							(!! bkR_use2 g s ,(bkR-ap 'p4c_hereInit 'anll 'anlr 'anr)
								(mpbid (Lsyl p4cR_phCongK (mEqTrd ,(bkR-up 1 (list 'Lsyl 'anl blk)) (La1i p4c_bsZero))) ,(bkR-ap 'p4c_enterPh (bkR-up 1 'anll) '(La1i pZeroNat) (bkR-up 1 nb) '(La1i pZeroNat) (bkR-up 1 (list 'Lsyl 'anrl blk)) '(La1i pZeroNat) (bkR-up 1 (list 'Lsyl 'anrr blk)) 'anr))))))))
		# A slot start in a startup phase: dispatch on the slot, block 0's phase after the startup by `p4cR_ph0`
		(theorem F p4c_stepStart ((L D class) (c0 w tr p r m t k set))
			#"p4c_sph L D k r m -> p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> p4c_next L D c0 tr t"
			(let*
				((h (λ (i) (list 'anwl (bkR-h 7 (- i 1)))))
					(slot
						(λ (k)
							(let* ((fs (list-ref p4c-facts k)) (ke (if (null? fs) 'anr '(Lsyl anl anr))))
								`(exp ,(bkS_nApp (p4cT-slot k)
									(append (list (h 2) (h 4) (h 5) (h 6) (h 7) ke)
										(if (= k 19) (list `(Lmpd ,(h 3) (Lsyl p4cR_ph0 ,(h 2)))) '())
										(if (null? fs) '() (list '(Lsyl anr anr))))))))))
				`(exp (exp (exp (exp (exp (exp
					(Lmpd ,(bkR-h 7 0) ,(fold (λ (acc x) (list 'eord acc x)) (slot 0) (map slot (iota 1 1 (length p4c-facts)))))))))))))
		(theorem F p4cR_case2 ((bound k set) (L D class) (c0 w tr p r m t set))
			#"E. k (p = bk_addr k /\ p4c_pa L D c0 k r m) -> p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p4c_next L D c0 tr t"
			(let*
				((h (lambda (i) (bkR-h 6 i)))
					(br
						(lambda (f)
							(list 'exp (bkR-ap f 'anr (bkR-up 1 (h 1)) (bkR-up 1 (h 2)) (bkR-up 1 (h 3)) (bkR-up 1 (h 4)) (bkR-up 1 (h 5)) (bkR-up 1 (list 'Lsyl 'anl (h 0))))))))
				`(!! eex k (exp (exp (exp (exp (exp (Lmpd (Lsyl anr ,(h 0)) (eord ,(br 'p4c_stepStart) ,(br 'p4cR_slot)))))))))))
		(theorem F p4cR_case3 ((bound k j i set) (L D class) (c0 w tr p r m t set))
			#"E. k E. j ((word_below (p4c_total L) k /\ (pNat j /\ paLT j bk_ten)) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (p4c_E L D) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (p4c_E L D) k) i = bk_nopB) /\ p4c_pa L D c0 (ms k) r m)))) -> p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p4c_next L D c0 tr t"
			(let*
				((h (lambda (i) (bkR-h 6 i))) (b (h 0)) (rr (list 'Lsyl 'anr b)) (y (list 'Lsyl 'anr rr)))
				`(!! eex k
					(!! eex j
						(exp
							(exp (exp (exp (exp ,(bkR-ap 'p4c_stepPad (h 1) (h 2) (h 3) (h 4) (h 5) (list 'Lsyl 'anll b) (list 'Lsyl 'anl (list 'Lsyl 'anlr b)) (list 'Lsyl 'anr (list 'Lsyl 'anlr b)) (list 'Lsyl 'anl rr) (list 'Lsyl 'anl y) (list 'Lsyl 'anl (list 'Lsyl 'anr y)) (list 'Lsyl 'anr (list 'Lsyl 'anr y))))))))))))
		# Every invariant configuration: successors keep the invariant, an `exit` is a source `exit`
		(theorem F p4c_invNext ((L D class) (c0 w tr t set))
			#"p4c_ok L D -> p4c_init L D c0 w -> p4c_inv L D c0 tr t -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				(let*
					((h (lambda (i) (bkR-h 4 i))) (cf '(Lsyl anl anr)) (st '(Lsyl anll (Lsyl anr anr)))
						(mm '(Lsyl anlr (Lsyl anr anr))) (ok 'anll) (it 'anlr)
						(ctx (lambda (k e) (bkR-up k e))))
					`(exp
						(Lcom12
							(!! eex p
								(!! eex r (!! eex m (Lcom12 (exp (Lmpd (Lsyl anrr anr) (eord (eord (eord (exp ,(bkR-ap 'p4c_stepEntry (ctx 1 ok) (ctx 1 it) (ctx 1 cf) (ctx 1 st) (ctx 1 mm) '(Lsyl anl anr) '(Lsyl anr anr))) (exp ,(bkR-ap 'p4c_stepDead (ctx 1 ok) (ctx 1 it) (ctx 1 cf) (ctx 1 st) (ctx 1 mm) 'anr))) (exp ,(bkR-ap 'p4cR_case2 'anr (ctx 1 ok) (ctx 1 it) (ctx 1 cf) (ctx 1 st) (ctx 1 mm)))) (exp ,(bkR-ap 'p4cR_case3 'anr (ctx 1 ok) (ctx 1 it) (ctx 1 cf) (ctx 1 st) (ctx 1 mm)))))))))))))))
		# The start configuration satisfies the invariant
		(theorem F p4c_invInit ((L D class) (c0 w tr p r m t set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_start (p4c_image L D) p -> x_state m p r -> m = p4c_image L D -> a64_cfg p r m tr t -> p4c_inv L D c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				(let*
					((h (lambda (i) (list 'Lsyl (bkR-h 6 i) '(Lsyl anr (Lsyl anr anr)))))
						(ep '(Lsyl anl (Lsyl anr anr))) (er '(Lsyl anl anr)) (em 'anl)
						(cl (lambda (e) (list 'Lsyl '(bi2i mSetEq) e)))
						(m2i (list 'mEqTrd (list 'Lsyl '(bi2i mSetEq) 'anl) (h 4))))
					`(exp
						(exp
							(exp
								(exp (exp (!! put p2 (exp (!! put r2 (exp (!! put m2 (exp (iand (mpbid ,(bkR-ap 'bkR_cfgPRM (list 'Lsyl 'eqcom ep) (list 'Lsyl 'eqcom er) (list 'Lsyl 'eqcom em)) ,(h 5)) (iand (iand (mpbid (bitrd ,(bkR-ap 'bkR_stateM (cl (list 'Lsyl 'eqcom em))) ,(bkR-ap 'bkR_stateCong (cl (list 'Lsyl 'eqcom ep)) (cl (list 'Lsyl 'eqcom er)))) ,(h 3)) ,(bkR-ap 'p4c_imageMem (h 0) m2i)) (Lsyl orl (Lsyl orl (Lsyl orl (iand (mEqTrd ,(cl ep) (Lsyl anr ,(h 2))) ,m2i))))))))))))))))))))
		(theorem F p4cR_invCong ((L D class) (c0 tr a b set))
			#"a =s b -> (p4c_inv L D c0 tr a <-> p4c_inv L D c0 tr b)"
			(with-dummies (aux1 aux2 aux3) '(!! exeqd p @ !! exeqd r @ !! exeqd m @ aneq1d bkR_cfgCong)))
		# Every configuration reached from the start satisfies the invariant
		(theorem F p4c_invReach ((L D class) (c0 w tr p r m c n t set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> m = p4c_image L D -> a64_cfg p r m tr c -> foldVal c p4c_step n t -> p4c_inv L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(let*
					((h (lambda (i) (bkR-h 7 i))) (gc (lambda (i) (list 'Lsyl (bkR-h 7 i) '(Lsyl anl anl))))
						(sv (list 'mpbid (list 'Lsyl 'bkR_stateM (list 'Lsyl 'Teqcom (h 4))) (h 3))))
					`(exp
						(exp
							(exp
								(exp (exp (exp (Lsyl (bi1i (!! relationAt a b (La1i p4cR_invCong))) (Lmpd ,(h 6) (Lsyl foldInduction (iand (!! iald e1 (a1d (Lsyl (bi2i (!! relationAt a b (La1i p4cR_invCong))) ,(bkR-ap 'p4c_invInit (h 0) (h 1) (h 2) sv (h 4) (h 5))))) (!! iald n1 (!! iald m1 (!! iald v1 (!! iald w1 (exp (a1d (exp (Lsyl (bi2i (!! relationAt a b (La1i p4cR_invCong))) (Lmpd anr (Lsyl (!! eal w1) (Lsyl anl (Lmpd (Lsyl (bi1i (!! relationAt a b (La1i p4cR_invCong))) anlr) ,(bkR-ap 'p4c_invNext (gc 0) (gc 1)))))))))))))))))))))))))))
		(theorem F p4cR_mmEq ((M K P Q R S class) (bound p2 r2 m2 set))
			#"M = K -> P = Q -> R = S -> (E. p2 E. r2 E. m2 x_mmapStep M P R p2 r2 m2 <-> E. p2 E. r2 E. m2 x_mmapStep K Q S p2 r2 m2)"
			'(exp (exp (!! exeqd p2 (!! exeqd r2 (!! exeqd m2 (p4cX_mmD anll anlr anr)))))))
		# The `mmap` conjunct of `p4c_next` at configuration `q s k v`, one variable at a time
		(theorem F p4cR_mmE4 ((L D class) (p r m u t q s k v set) (bound p2 r2 m2 set))
			#"u =s v -> (a64_cfg p r m u t -> E. p2 E. r2 E. m2 x_mmapStep m p r p2 r2 m2 -> m = p4c_image L D) -> m =s k -> r =s s -> p =s q -> a64_cfg q s k v t -> E. p2 E. r2 E. m2 x_mmapStep k q s p2 r2 m2 -> k = p4c_image L D"
			(let* ((h (λ (i) (bkR-h 7 i))) (eq (λ (i) `(Lsyl (bi2i mSetEq) ,(h i))))
					(cf `(mpbird (bitrd (Lsyl bkM_cfgT ,(h 0)) ,(bkS_nApp 'bkR_cfgPRM (list (h 4) (h 3) (h 2)))) ,(h 5)))
					(mm `(mpbird ,(bkS_nApp 'p4cR_mmEq (list (eq 2) (eq 4) (eq 3))) ,(h 6))))
				`(exp (exp (exp (exp (exp (exp (mEqTrd (opsSym ,(eq 2)) (Lmpd ,mm (Lmpd ,cf ,(h 1))))))))))))
		(theorem F p4cR_mmGet ((L D class) (t q s k v set) (bound p r m u p2 r2 m2 set))
			#"A. p A. r A. m A. u (a64_cfg p r m u t -> E. p2 E. r2 E. m2 x_mmapStep m p r p2 r2 m2 -> m = p4c_image L D) -> a64_cfg q s k v t -> E. p2 E. r2 E. m2 x_mmapStep k q s p2 r2 m2 -> k = p4c_image L D"
			'(!! get p (Lcom12 (!! get r (Lcom12 (!! get m (Lcom12 (!! get u p4cR_mmE4))))))))
		# Only the image calls `mmap`: a configuration reached from the start with an `mmap` step has the image as memory
		(theorem F p4c_reachMm ((L D class) (c0 w tr p r m c n t q s k u set) (bound p2 r2 m2 set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> m = p4c_image L D -> a64_cfg p r m tr c -> foldVal c p4c_step n t -> a64_cfg q s k u t -> E. p2 E. r2 E. m2 x_mmapStep k q s p2 r2 m2 -> k = p4c_image L D"
			(let* ((h (λ (i) (bkR-h 9 i)))
					(inv (bkS_nApp 'p4c_invReach (list (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6))))
					(nx (bkS_nApp 'p4c_invNext (list (h 0) (h 1) inv))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					`(exp (exp (exp (exp (exp (exp (exp (exp (Lmpd ,(h 8) (Lmpd ,(h 7) (Lsyl p4cR_mmGet (Lsyl anrr ,nx)))))))))))))))
		(theorem F p4c_invCfg ((L D class) (c0 tr t p r m u set))
			#"p4c_inv L D c0 tr t -> a64_cfg p r m u t -> u = tr"
			(with-dummies (aux1 aux2 aux3)
				'(!! eex p2 @ !! eex r2 @ !! eex m2 @ exp @ Lsyl Teqcom @ Lsyl anr @ Lsyl anrr @ sylc
					bk_cfgInj (Lsyl anl anl) anr)))))
