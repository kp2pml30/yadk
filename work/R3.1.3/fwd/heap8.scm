# Source facts of `load8` and `store8`: undefined behaviour owes nothing, an applied access is inside the heap
(define-library (R3.1.3 fwd heap8)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd guard) F) guard:)
		(only (R3.1.3 stage R2.3.2b yair irData) ir_numSet)
		(only (R3.1.3 stagebe R3.2.3 bk sSrc) bks-an)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sElim sExps sH sUp))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/heap8"))
		(import-unit F guard:F)
		(define hF8 `(ir_pairIsSet ,(ir_numSet 6) ir_czIsSet))
		(theorem F p4t_goalU ((L D class) (c0 set) (Y class) (p r tr o set) (bound d z bit set))
			#"yU o -> p4t_goal L D c0 Y p r tr o"
			(let* ((U4 '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(BC4 '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(A12 `(exp (sylc absurd (Lsyl p4t_xNotU (Lsyl anr anr)) ,U4)))
					(BELOW
						`(Lmpd ,BC4
							(eord (exp (Lsyl bkS_sczBelow (mEqTrd anr (La1i bkS_LmzCz))))
								(exp (Lsyl bkS_sc1Below (mEqTrd anr (La1i p4t_u1c1)))))))
					(A3
						`(exp
							(Lmpd (Lsyl p4t_bitNum ,BELOW)
								(eord (exp (sylc absurd (Lsyl anll (Lsyl anr anl)) anr)) (exp (sylc absurd (Lsyl anlr (Lsyl anr anl)) anr)))))))
				`(iand (!! iald d (exp (sylc absurd (Lsyl (!! eex z (Lsyl opNonEmpty anr)) anr) anl)))
					(!! iald bit (exp (exp (exp (Lmpd (Lsyl anr anl) (eord (eord ,A12 ,A12) ,A3)))))))))
		(theorem F p4t_ldRC ((V class) (w a b x x2 set) (bound k m i q bb set))
			#"x =s x2 -> ((E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x) /\ wW V c8 x) <-> (E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x2) /\ wW V c8 x2))"
			'(aneqd
				(!! exeqd k (aneq2d (!! exeqd m (aneq2d (aneqd wWCong (!! aleqd i (imeq2d (!! exeqd q (!! exeqd bb (aneq2d p4cB_byteCong))))))))))
				wWCong))
		# A `load8` node whose octet does not exist: every outcome is undefined behaviour
		(theorem F p4t_ld8R
			((bound x x9 f m k set) (V P class) (xi yi a b k0 t g w s z n o set))
			#"A. x9 ~ (E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x9) /\ wW V c8 x9) /\ (ir_look g xi a /\ ir_look g yi b) -> zEmpty z -> t = ir_op ir_fLoad8 (ir_l2 xi yi) k0 -> ir_state z t g w n s -> (ir_out V P s o <-> yRes o (E. k (wNum V c64 c1 k /\ state_readable V c64 w a b k)) x (E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x) /\ wW V c8 x) (yU o))"
			(let* ((L3
						`(Lmpd (Lsyl anr anl)
							(Lmpd (Lsyl anr ,(bks-an 2)) (Lmpd (Lsyl anr ,(bks-an 3)) (Lsyl bkS_dl3 (Lsyl anr ,(bks-an 4)))))))
					(SEM `(sylc ir_semLoad8 anr ,L3))
					(hg `(exp (Lsyl anl ,SEM)))
					(hr `(exp (aneqd (Lsyl anr ,SEM) (Lsyl ir_gateLoad8 anr))))
					(H1 '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(HN `(exp (exp (exp (exp (sylc absurd (Lsyl (!! get x9 (exp (mpbid (Lsyl (noteqd p4t_ldRC) anl) anr))) (Lsyl anl (Lsyl anl ,H1))) (Lsyl anr (Lsyl anl ,H1))))))))
					(HL1 `(Lsyl bkS_slkEq (Lsyl anl (Lsyl anr ,(bks-an 2)))))
					(HL2 `(Lsyl bkS_slkEq (Lsyl anr (Lsyl anr ,(bks-an 3)))))
					(hK1 `(ir_pairIsSet ir_czIsSet (ir_pairIsSet ,hF8 ir_setIsSet))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5)
					`(!! bkS_drCode y1 cc1 m0 n1 d1 ,hF8 (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) ir_setIsSet
						(!! bkS_drArg xa ca m2 da ia ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet) ,hK1 ,HL1
							(!! bkS_drArg xb cb m db ib ir_setIsSet ir_czIsSet ,hK1 ,HL2
								(!! bkS_drKop x z2 h2 n2 d2 f bb ,hF8 ir_setIsSet ,hg ,hr (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) ,HN)))))))
		(theorem F p4t_ld8U
			((bound x x9 k set) (V P class) (xi yi a b k0 t g w s z n o set))
			#"A. x9 ~ (E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x9) /\ wW V c8 x9) /\ (ir_look g xi a /\ ir_look g yi b) -> zEmpty z -> t = ir_op ir_fLoad8 (ir_l2 xi yi) k0 -> ir_state z t g w n s -> ir_out V P s o -> yU o"
			(with-dummies (aux1 aux2)
				(sExps 5
					`(Lmpd (mpbid ,(sApp 'p4t_ld8R (sH 5 1) (sH 5 2) (sH 5 3) (sH 5 4)) ,(sH 5 5))
						(eord (exp (Lsyl (!! eex x anr) (Lsyl anr anr))) (exp (Lsyl anr anr)))))))
		# An octet loaded from `heap0` is at an address below its length
		(theorem F p4t_ldIn ((Z class) (w a x set) (bound b k h m m2 z q b2 set))
			#"fe_heap Z w -> a = fe_hM -> wNum word_V c64 c1 k -> state_loadV word_V c64 c8 w a b k x -> word_below Z b"
			(let* ((lv (lambda (k) (sUp (- 4 k) 'anr)))
					(H (lv 1))
					(hfm `(Lsyl anl (Lsyl anl (Lsyl anl ,H))))
					(mem `(Lsyl anr (Lsyl anl (Lsyl anl ,H))))
					(hels `(Lsyl anr (Lsyl anl ,H)))
					(hEq `(Lsyl (bi1i mSetEq) (sylc ir_eqtr ,hfm (Lsyl ir_eqcom ,(sUp 4 (sH 4 2))))))
					(mem2h `(mpbird (Lsyl state_memCongH ,hEq) (Lsyl anl ,(lv 2))))
					(mm `(sylc store_memUnique ,mem2h ,mem))
					(qe `(Lmpd (Lsyl anll anr) (sylc (eal (eal (eal (eal word_lawOff0)))) ,(sUp 4 (sH 4 3)) (Lsyl anr (Lsyl anr anl)))))
					(octm `(mpbid (Lsyl octetCongH ,mm) (Lsyl anlr anr)))
					(inZ `(Lsyl anl ,(sApp 'fem_elsOct hels octm))))
				(with-dummies ()
					(sExps 4
						`(Lmpd ,(sH 4 1)
							,(sElim '(h m)
								`(Lmpd ,(sUp 1 (sH 4 4))
									,(sElim '(m2)
										`(Lmpd (Lsyl fem_zero ,(sUp 2 (sH 4 3)))
											,(sElim '(z)
												`(Lmpd (Lmpd (Lsyl anr anr) (Lsyl (!! eal z) (Lsyl anr (Lsyl anr (Lsyl anr anl)))))
													,(sElim '(q b2) `(mpbid (Lsyl bkS_sbelowCong ,qe) ,inZ)))))))))))))
		(theorem F p4t_advWd ((L D class) (c0 J M T g w s m f a k m2 g2 set) (bound c y0 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fstepX L (bk_node L J M T) g w s k c -> p4cS_fwTy f y0 /\ ir_val word_V (bk_prog L) y0 c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let* ((h (lambda (k) (sH 10 k))) (v `(sylc p4cS_valWd (Lsyl anr ,(h 8)) (Lsyl (orim anr anr) (Lsyl anl ,(h 8))))))
				(with-dummies ()
					(sExps 10
						(sApp 'p4t_advX (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 10)
							`(Lsyl (!! iex y0)
								(iand (sylc (!! p4cS_fresN h1) ,(h 5) (Lsyl (orim Lid orl) (Lsyl anl ,(h 8))))
									(iand (Lsyl anl ,v) (mpbird (Lsyl bkS_fwrCongX (Lsyl anr ,v)) ,(h 9))))))))))
		# Past `load8` with the octet `c`, to the source environment `g2`
		(theorem F p4t_advLd ((L D class) (c0 J M T g w s m f a k x y i vm va m2 g2 set) (bound c y0 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> f = ir_fLoad8 -> a = ir_l2 x y -> p4c_direct L D J M T x i -> ir_look g x vm -> ir_look g y va -> fe_hb w va c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let* ((h (lambda (n k) (sUp n (sH 14 k)))) (id '(La1i mEqId))
					(base (lambda (p) `(Lsyl ,p ,(sH 5 1))))
					(nd `(mEqTrd ,(h 1 6) (sylc ir_pairEq ,id (sylc ir_pairEq ,(h 1 7) (sylc ir_pairEq ,(h 1 8) ,id)))))
					(ok (sApp 'p4cS_fokN `(Lsyl anl ,(h 1 1)) (h 1 2) (h 1 3) (h 1 4) (h 1 6) `(Lsyl orr (Lsyl orr ,(h 1 7)))))
					(vy (sApp 'p4cS_fwordArg (h 1 5) (sApp 'p4cS_fargLoad `(Lsyl anr ,ok) (h 1 7) (h 1 8)) (h 1 11)))
					(op
						`(mpbid (Lsyl fem_opCongQ (sylc ir_pairEq ,id (sylc ir_pairEq (opsSym ,(sApp 'p4cS_dirVal `(Lsyl anl ,(h 1 1)) (h 1 5) (h 1 9) (h 1 10))) ,id)))
							,(sApp 'fem_opLoad (h 1 12) `(Lsyl indNatCv (Lsyl anl ,vy)) `(Lsyl anr ,vy))))
					(STEP
						`(!! iald z9 (!! iald n9 (!! iald t9
							,(sExps 5
								(sApp `(p4cB_node2 ,hF8) (base op) (sH 5 2) (sH 5 3) (base (h 1 10)) (base (h 1 11)) `(mEqTrd ,(sH 5 4) ,(base nd)) (sH 5 5)))))))
					(LT `(Lsyl anr (Lsyl fem_hbOct ,(h 1 12))))
					(FW
						`(iand (orld (iand (orld ,(h 1 7)) anr))
							(mpbird (Lsyl ir_valW8 anr) (sylibr word_W8 (iand (sylc bkS_fltFin ,LT (La1i word_mod8Nat)) ,LT))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(sExps 14
						`(Lmpd (La1i (ir_pairIsSet ir_czIsSet ir_catS1))
							,(sElim '(y0) (sApp 'p4t_advWd (h 1 1) (h 1 3) (h 1 4) (h 1 5) (h 1 6) `(Lsyl anl ,ok) STEP FW (h 1 13) (h 1 14))))))))))
