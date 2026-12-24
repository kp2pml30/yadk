# The first and the last states of the output and the program
(define-library (backend collector proof outer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/outer"))
		(import-unit F backend/collector/proof/state:F)
		(define str string-append)
		(define Z (num 0))

		# --The start
		(define void-set `(abp_setSet ,Z (xSetP ,Z ,(pS (num 7) Z Z Z Z))))
		(theorem F cgm_startBlock ((R class) (bound k set)) #"E. k sxd_block (cg_start R) = pr mz k"
			`(ax_mp tru (!! xPut k sxd_trSet (mEqTrd (La1i sxd_blockBlock)
				(sylc xPairEq (La1i (Teqtr (ax_mp sxd_tyNil sxd_from1Eq) sxd_from1Z)) (opsSym anr))))))
		(theorem F cgm_begun ((P class) (b set) (bound k set)) #"b ec. yo_start P <-> E. k (pr mz (pr mz k) e. P /\ b = yo_state obl_void mz mz k)"
			(named '(!! mBeta x (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F pub cgm_starts ((X Y Z R N class) (bound a b set))
				#"cgm_compiled X Y Z R N /\ obl_hasFirst (yod_prog X) -> E. b b ec. yo_start (yod_prog X) /\ E. a a ec. yb_start Z"
			(named `(iand
				(Lmpd anr (!! opsElim k (exp (!! xPut b ,(pS void-set Z Z V) (Lsyl (bi2i (!! cgm_begun k)) (Lsyl (!! iex k) (iand anlr anr)))))))
				(Lmpd (La1i (!! cgm_startBlock k)) (!! opsElim k (exp (!! xPut a ,(pS Z Z V) (Lsyl (bi2i (!! abpD_startAt k)) (Lsyl (!! iex k)
					(iand (mpbid (Lsyl obl_elL (sylc xPairEq ,same anlr)) ,(pth (up 2) 'anl 'anl 'anr)) anr))))))))))

		# --The end
		(theorem F cgm_statesCg1 ((A E class) (a b z set)) "a = b -> (cgf_states A E a z <-> cgf_states A E b z)" '(:steps (by congr)))
		(theorem F cgm_statesCg2 ((R Y L E class) (a b z set)) "a = b -> (cgm_states R Y L E a z <-> cgm_states R Y L E b z)" '(:steps (by congr)))
		(theorem F cgm_relAt ((R Y L class) (a b set) (bound a1 b1 o w z set))
			#"pr a b e. cgm_rel R Y L -> E. o E. w E. z (cgf_states o w b z /\ cgm_states R Y L w a z)"
			`(Lsyl (!! eex a1 (!! eex b1 (mpbid (Lsyl (!! exeqd o (!! exeqd w (!! exeqd z (aneqd (Lsyl cgm_statesCg1 anr) (Lsyl cgm_statesCg2 anl))))) anl) anr)))
				(!! xRelE a1 b1 ,V ,V)))
		(theorem F cgm_statesIs ((R Y L E class) (a z set) (bound e s m t i n g v p q set)) (str
			#"cgm_states R Y L E a z -> a = mz /\ z = mz \/ E. e E. s E. m E. t E. i E. n E. g E. v E. p E. q ("
				#"((obl_inBody s e g /\ cg_fits (sx_arg2 Y) s = sx_True) /\ "
					#"((obl_store m n i L v p q /\ obl_env L v g t p q) /\ cgm_extra E L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)) /\ "
				#"(a = yb_state m t (sxd_term (cg_term Y s e)) /\ z = yo_state i n g (yod_term s)))") 'Lid)
		# a state isn't the end: the body holds `z = yo_state ..` at `p`, under `z = mz`
		(define (not-at-end names p) (foldr (λ (x q) `(!! eex ,x ,q)) `(Lcom12 (exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,p) anlr)))) names))
		(theorem F cgm_ghostEnd ((A E class) (b z set)) "cgf_states A E b z -> b = mz -> z = mz"
			(named `(exp (Lmpd (Lsyl (!! cgf_statesE h m g k i n c) anl) (eord (exp (Lsyl anr anr)) (Lcom12
				,(not-at-end '(h m g k i n c) (pth 'anr 'anr 'anl))))))))
		(theorem F cgm_outEnd ((R Y L E class) (a z set)) "cgm_states R Y L E a z -> z = mz -> a = mz"
			(named `(exp (Lmpd (Lsyl (!! cgm_statesIs e s m t i n g v p q) anl) (eord (exp (Lsyl anl anr)) (Lcom12
				,(not-at-end '(e s m t i n g v p q) (pth 'anr 'anr 'anr))))))))
		(theorem F pub cgm_relEnd ((R Y L class) (a b set)) "pr a b e. cgm_rel R Y L -> b = mz -> a = mz"
			(named `(Lsyl (!! eex o (!! eex w (!! eex z (exp ,(mps 'cgm_outEnd '(Lsyl anr anl) (mps 'cgm_ghostEnd '(Lsyl anl anl) 'anr))))))
				(!! cgm_relAt a1 b1 o w z))))
		))
