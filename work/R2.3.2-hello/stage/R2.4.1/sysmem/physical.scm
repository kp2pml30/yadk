# Transpiled once from R2.3.2-hello/stage/R2.4.1/sysmem/physical.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R2.4.1 sysmem physical)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R2.4.1 sysmem request) F) R2.3.2-hello/stage/R2.4.1/sysmem/request:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R2.4.1/sysmem/physical"))
		(import-unit F R2.3.2-hello/stage/R2.4.1/sysmem/request:F)
		(theorem F sys_atValue ((g h b c set)) #"sys_at g h b -> yByte g h c -> c =s b"
			(fresh '(Lsyl (!! get u @ bi1d @ imeqd byteCongB eqeq1) anr)))
		(theorem F sys_memPair ((g t u v s h m k set))
			#"(zOp g t s /\ sys_at g h m) -> (zOp u v s /\ sys_at u h k) -> m =s k"
			(fresh
				'(exp @ sylc sys_atValue anrr
					(mpbid (Lsyl byteCongH @ Lsyl anl @ sylc opInject anll anrl) (Lsyl anl anlr)))))
		(theorem F pub sys_memUnique ((s h m k set)) #"sys_mem s h m -> sys_mem s h k -> m =s k"
			(fresh '(!! eex g @ !! eex t @ Lcom12 @ !! eex u @ !! eex v @ Lcom12 sys_memPair)))
		(theorem F sys_readAddress ((m a i q b set)) #"sys_read m a i b -> pAdd a i = q -> sys_at m q b"
			(fresh
				'(!! eex p @ exp @ mpbid (Lsyl sys_atCongQ @ Lsyl (bi1i mSetEq) @ mEqTrd (opsSym an3l) anr)
					anlr)))
		(theorem F sys_memSameByte ((s h m k a i q b set))
			#"(sys_mem s h k /\ sys_read k a i b) -> sys_mem s h m -> pAdd a i = q -> sys_at m q b"
			'(exp @ exp @ mpbid (Lsyl sys_atCongM @ sylc sys_memUnique an3l anlr)
				(sylc sys_readAddress anllr anr)))
		(theorem F pub sys_requestWrongPhysical ((s h a n m q set) (B class) (bound i b c set))
			#"sys_request s h a n B -> bytes_at B i b -> sys_mem s h m -> pAdd a i = q -> ~ c =s b -> ~ yByte m q c"
			(fresh
				'(exp @ exp @ exp @ Lsyl (!! sys_readWrong c) @ Lmpd anr @ Lmpd anlr @ Lsyl
					(!! eex k sys_memSameByte) @ sylc (!! sys_requestAt i b k) an3l anllr)))))
