# Forward node steps of the byte templates
(define-library (R3.1.3 fwd byte)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd jmp) F) jmp:)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sElim sExps sH sUp)
		(only (R3.1.3 fwd src) p4t-p p4t-ls p4t-lv p4t-elx))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/byte"))
		(import-unit F jmp:F)
		(theorem F p4t_fnewM ((f set) (bound h set)) #"f = ir_fMem h -> p4cS_fnew f" '(Lsyl orl (!! iex h)))
		# `ir_fMem h` advances the source with the handle `h` stored encoded in frame cell `en`
		(theorem F p4t_immM ((L D class) (c0 J M T g w s m f a k m2 g2 set) (bound h s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> p4cS_fnewC L D J M T f a -> a64_wr m (p4c_ca L (bk_en L J M T)) (p4c_ha L D (p4c_hix D h)) m2 -> f = ir_fMem h -> zOp h g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let*
				((h (lambda (k) (sH 10 k))) (E (sApp '(!! p4cS_fnewM r) (h 9) (h 7)))
					(hM `(Lmpd (Lsyl anr ,E) ,(sElim '(r) `(mEqTrd (opsSym anrr) (Lmpd anrl (Lsyl (!! eal r) (Lsyl anr (Lsyl p4cL_srcHeaps (Lsyl anl ,(sUp 1 (h 1)))))))))))
					(base (lambda (p) `(Lsyl ,p ,(sH 5 1)))) (op '(sylc ir_pairEq (La1i mEqId)))
					(node `(mEqTrd ,(sH 5 4) (mEqTrd ,(base (h 5)) (,@op (sylc ir_pairEq (mEqTrd ,(base (h 9)) (,@op ,(base hM))) (sylc ir_pairEq ,(base `(Lsyl anl ,E)) (La1i mEqId)))))))
					(step `(!! iald z (!! iald n (!! iald t
						,(sExps 5
							(sApp '(p4cB_node0 (ir_pairIsSet ir_n9IsSet ir_czIsSet)) `(mpbid (Lsyl fem_opCongX (opsSym ,(base hM))) (La1i fem_opMem))
								(sH 5 2) (sH 5 3) node (sH 5 5)))))))
					(u (lambda (k) (sUp 1 (h k)))))
				(with-dummies (aux1 aux2 aux3) (sExps 10
					(sApp 'p4t_advX (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) step (h 10)
						`(Lmpd (La1i (ir_pairIsSet ir_n2IsSet ir_n2IsSet))
							(!! eximd y0
								(exp
									(iand ,(sApp 'p4cS_fresN (u 5) `(Lsyl orr (Lsyl orr (Lsyl (!! iex h) (iand ,(u 9) anr)))))
										(iand (mpbird (Lsyl p4cS_fvalCong anr) (Lsyl p4cS_fvalMem (Lsyl anr ,(sUp 1 E))))
											(mpbird (Lsyl bkS_fwrCongX (mEqTrd (Lsyl p4cS_fencCong anr) (La1i (p4cS_encMem ir_n2IsSet)))) ,(u 8))))))))))))
		# Template `ir_fMem h`: `mov rax, <heap address>`, then the store of `rax`, as `p4t-stepI` of the table handle
		(define (p4t-stepM)
			(define (hi i) (if (>= i 11) (- i 1) i))
			(define h
				(lambda (D i)
					(if (= D 0) (sH 14 (hi i))
						(list 'Lsyl (sH 14 (hi i)) (mm1-apply-variadic p4t-p (p4t-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
			(define (HS D . xs) (mm1-apply-spread lv D 1 xs))
			(define (RB D . xs) (mm1-apply-spread lv D 2 xs)) (define (src D) (list 'Lsyl 'anl (h D 1)))
			(define (FE D) (sApp 'p4cS_fokN (src D) (h D 2) (h D 3) (h D 4) (h D 8) `(Lsyl p4t_fnewM ,(h D 9))))
			(define (ENC D)
				(sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat)))
					(list 'Lsyl 'anl (FE D))))
			(define (CA D) (sApp 'p4cK_caLt (h D 1) '(La1i bkS_enNat) (ENC D)))
			(define (immV D) `(Lsyl (! p4cI_immM L D f h) ,(h D 9)))
			(define (xw D) (sApp 'p4cP3_immW (h D 1) `(Lsyl orr (Lsyl anr ,(FE D))) (immV D)))
			(define (FN D) (sApp '(!! p4cS_fnewM r9) (h D 9) `(Lsyl anr ,(FE D))))
			(define (immVZ D) `(iand ,(immV D) (Lsyl anl ,(FN D))))
			# The handle of the only heap
			(define (HM D)
				`(Lmpd (Lsyl anr ,(FN D))
					,(sElim '(r9) `(mEqTrd (opsSym anrr) (Lmpd anrl (Lsyl (!! eal r9) (Lsyl anr (Lsyl p4cL_srcHeaps (Lsyl anl ,(h (+ D 1) 1))))))))))
			(define teqF
				`(mEqTrd ,(HS 1 'anr 'anl)
					(mEqTrd ,(h 1 8)
						(sylc ir_pairEq (La1i mEqId)
							(sylc ir_pairEq (mEqTrd ,(h 1 9) (sylc ir_pairEq (La1i mEqId) ,(HM 1)))
								(sylc ir_pairEq ,(h 1 10) (La1i mEqId)))))))
			(define ROP
				(sApp '(p4t_rOp0 (ir_pairIsSet ir_n9IsSet ir_czIsSet) p4cB_use) (HS 1 'anl 'anl) (HS 1 'anl 'anr)
					`(mpbid (Lsyl fem_opCongX (opsSym ,(HM 1))) (La1i fem_opMem)) teqF (HS 1 'anr 'anr)))
			(define (SEG D)
				(sApp 'p4t_segImm (h D 1) (h D 2) (h D 3) (h D 4) (h D 8) (immVZ D) (h D 6) (h D 5) (xw D)))
			(define (WRc D) (list 'mpbird (list 'Lsyl 'p4t_cWr3 (lv D 3)) (list 'Lsyl 'anl (SEG D))))
			(define (mem2 D)
				(sApp 'p4c_wrMem (h D 6) (WRc D) (list 'Lsyl 'anl (CA D)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
			(define NEXT
				(sApp 'p4t_immM (h 3 1) (h 3 3) (h 3 4) (h 3 7) (h 3 8) (list 'Lsyl 'anl (FE 3)) (list 'Lsyl 'anr (FE 3))
					(WRc 3) (h 3 9) (RB 3 'anl 'anl 'anl))) (define (H3 . xs) (mm1-apply-spread lv 5 5 xs))
			(define t3k (list 'mEqTrd (H3 'anr 'anl) (sApp 'p4t_fnextOpS (h 5 3) (h 5 4) (h 5 8))))
			(define st3
				(list 'mpbid (list 'Lsyl 'sem_stCq (sApp 'bkS_demptyEq (H3 'anl 'anr) (HS 5 'anl 'anr)))
					(list 'mpbid (list 'Lsyl 'sem_stCb (list 'Lsyl '(bi1i mSetEq) t3k))
						(list 'mpbid
							(list 'Lsyl 'sem_stCp (sApp 'bkS_demptyEq (H3 'anl 'anl) (HS 5 'anl 'anl)))
							(H3 'anr 'anr))))) (define s3s2 (sApp 'bkS_sstFun st3 (RB 5 'anl 'anl 'anr)))
			(define here2 (list 'Lsyl (list 'mpbid (list 'Lsyl 'p4cSc_hereCs s3s2) (lv 5 4)) 'anl))
			(define NX
				(sApp 'p4c_idxNext (src 6) (h 6 2) (h 6 3) (h 6 4) (list 'orld (list 'Lsyl 'bkS_isOpI (h 6 8)))))
			(define eqK
				(list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_4 (list 'opsSym (sApp 'p4c_sizeImm (h 6 8) (immVZ 6))))
					(list 'Lsyl 'anl NX)))
			(define seenN
				(list 'mpbird (sApp 'p4t_seenCongSM (lv 6 6) (lv 6 3))
					(list 'mpbid (list 'Lsyl 'p4t_seenCongP (list 'Lsyl 'bkL_addrCong eqK))
						(list 'Lsyl 'anr (SEG 6)))))
			(define NODE
				(sApp 'p4t_mkNode (h 6 1) (h 6 2) (list 'Lsyl 'anl (list 'Lsyl 'anr NX))
					(list 'Lsyl 'anr (list 'Lsyl 'anr NX)) seenN (mem2 6) here2
					(sApp 'p4t_readyStep (h 6 13) (RB 6 'anr))))
			(define OUT2 (list 'mpbid (list 'Lsyl '(!! eal o) (RB 6 'anl 'anr)) (h 6 12)))
			(define IH (list 'mpbid (list 'Lsyl 'p4t_qCong eqK) (h 6 15)))
			(define GOAL
				(list 'Lmpd OUT2
					(list 'Lmpd NODE
						(list 'Lmpd (h 6 14)
							(list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal s2) (list 'Lsyl '(!! eal c) IH)))))))
			(define B1S
				(sApp 'a64f_bankSet '(La1i ir_setIsSet) '(La1i (bkLc_natSet pZeroNat))
					(list 'Lsyl 'bkLc_natSet (list 'Lsyl 'anl (xw 5)))))
			(sExps 14
				(list 'Lmpd (list 'Lsyl 'p4t_hereState (h 0 7))
					(sElim '(z n t)
						(list 'Lmpd ROP
							(sElim '(g2 s2)
								(list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (SEG 2)))))) (sElim '(m2) (list 'Lmpd NEXT (sElim '(s3) (list 'Lmpd (list 'Lsyl 'p4t_hereState (lv 4 4)) (sElim '(z3 n3 t3) (list '!! 'opsUse 'b3 B1S GOAL)))))))))))))
		# Template `ir_fMem h`: the node step
		(theorem F p4t_stepMem
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f a k h c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f a k -> f = ir_fMem h -> a = cz -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T u2) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (p4t-stepM)))
		(theorem F p4t_l2 ((w a m0 m1 set)) #"m0 = ir_l1 w -> zOp a m0 m1 -> m1 = ir_l2 a w"
			'(exp @ sylc ir_eqtr (Lsyl (bi1i ir_pairOp) anr) @ sylc ir_pairEq (La1i mEqId) anl))
		# A unary operation node: the source successor, with its outcomes and its walk
		(theorem F p4t_rOp1 ((bound g2 s2 o set) (V P F class) (xi a c k t g w s z n set) (hF #"ir_isSet F"))
			#"fer_op V P F (ir_l2 a w) c -> zEmpty z -> zEmpty n -> ir_look g xi a -> t = ir_op F (ir_l1 xi) k -> ir_state z t g w n s -> E. g2 E. s2 (((zOp c g g2 /\ ir_state z k g2 w n s2) /\ A. o (ir_out V P s o <-> ir_out V P s2 o)) /\ yReach (ir_int V P) s s2)"
			(let*
				((h (lambda (D i) (if (= D 0) (sH 6 i) `(Lsyl ,(sH 6 i) ,(mm1-apply-variadic p4t-p (p4t-ls D))))))
					(lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
					(tf `(sylc bkS_deqR ,(h 1 5) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(lv 1 1) (La1i mEqId)))))
					(ENTER (sApp '(p4t_sEnter (ir_pairIsSet ir_setIsSet ir_czIsSet)) (h 1 6) (h 1 2) tf))
					(ARG (sApp '(p4t_sArg ir_czIsSet (ir_pairIsSet ir_czIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)))
						(lv 2 2 'anl 'anr 'anr) (lv 2 2 'anl 'anl 'anl) (lv 2 2 'anl 'anl 'anr) (h 2 4)))
					(HS (lambda (D) (sApp 'p4cB_use (h D 1) (lv D 1) (sApp 'p4t_l2 (lv D 2 'anl 'anr 'anl) (lv D 3 'anl 'anl 'anr)))))
					(EX `(Lmpd (La1i ax_6) (!! eximd x (exp (mpbird (Lsyl anr (Lsyl ,(HS 3) anl)) anr)))))
					(KOP (sApp 'p4t_sKOp (lv 3 3 'anl 'anr) (lv 3 2 'anl 'anl 'anl) (lv 3 3 'anl 'anl 'anl) `(Lsyl anl ,(HS 3)) EX))
					(xc `(mpbid (Lsyl anr ,(HS 4)) ,(lv 4 4 'anl 'anl)))
					(opc `(mpbid (Lsyl opCongA ,xc) ,(lv 4 4 'anl 'anr 'anl 'anl 'anr)))
					(zeq `(sylc bkS_demptyEq ,(lv 4 4 'anl 'anr 'anl 'anl 'anl) ,(h 4 2)))
					(neq `(sylc bkS_demptyEq ,(lv 4 4 'anl 'anr 'anl 'anr) ,(h 4 3)))
					(stZ `(mpbid (Lsyl sem_stCq ,neq) (mpbid (Lsyl sem_stCp ,zeq) ,(lv 4 4 'anl 'anr 'anr))))
					(OUT `(!! iald o ,(sApp '(p4cB_core1 hF)
						`(iand ,(h 4 1) (iand ,(h 4 4) (iand (iand ,(h 4 2) ,(h 4 3)) (iand ,opc ,stZ)))) (h 4 2) (h 4 5) (h 4 6))))
					(R (lambda (p) `(Lsyl p4t_rStep ,p)))
					(reach `(sylc ir_reachTrans (sylc ir_reachTrans ,(R (lv 4 2 'anr)) ,(R (lv 4 3 'anr))) ,(R (lv 4 4 'anr)))))
				(with-dummies (aux1)
					(sExps 6
						`(!! bkS_duse f hF
							(exp
								(Lmpd ,ENTER
									,(sElim '(y0 ce me de)
										`(Lmpd ,ARG
											,(sElim '(ca ma da)
												`(Lmpd ,KOP
													,(p4t-elx '(x z1 n1) `(!! eximd g2 (!! eximd s2 (exp (iand (iand (iand ,opc ,stZ) ,OUT) ,reach))))))))))))))))))
