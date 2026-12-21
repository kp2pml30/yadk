(define-library (backend amd64 step stepUn)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step slots) F) backend/amd64/step/slots:)
		(prefix (only (backend amd64 step adv) F) backend/amd64/step/adv:)
		(prefix (only (backend amd64 step slotByte) F) backend/amd64/step/slotByte:)
		(prefix (only (backend amd64 block xsLib) F) backend/amd64/block/xsLib:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-nat bkM-suc)
		(only (backend amd64 block bkLcong) bkLc-cong)
		(only (backend amd64 step stepK) bkLc-tab)
		(only (backend amd64 step auto) apart)
		(only (backend amd64 step slotByte) env-slot)
		(only (backend amd64 step stepOp) bkP3-phI bkP3-next)
		(only (backend amd64 block xsLib) xs-pw)
		(only (backend amd64 block dcell) sApp sElim sExps sH)
		(only (backend amd64 block stepMem) bkP2-ex bkP2-or))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/stepUn"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/slots:F)
		(import-unit F backend/amd64/step/adv:F)
		(import-unit F backend/amd64/step/slotByte:F)
		(import-unit F backend/amd64/block/xsLib:F)
		# The unary conversions, helper prefix `p4cB_un`
		(theorem F p4cB_unJ ((L D M T Q class) (c0 r m set) (X Y class)) #"X = Y -> (p4c_phUn L D c0 X M T Q r m <-> p4c_phUn L D c0 Y M T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phUn 3))))
		(theorem F p4cB_unM ((L D J T Q class) (c0 r m set) (X Y class)) #"X = Y -> (p4c_phUn L D c0 J X T Q r m <-> p4c_phUn L D c0 J Y T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phUn 4))))
		(theorem F p4cB_unT ((L D J M Q class) (c0 r m set) (X Y class)) #"X = Y -> (p4c_phUn L D c0 J M X Q r m <-> p4c_phUn L D c0 J M Y Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phUn 5))))
		(theorem F p4cB_unQ ((L D J M T class) (c0 r m set) (X Y class)) #"X = Y -> (p4c_phUn L D c0 J M T X r m <-> p4c_phUn L D c0 J M T Y r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phUn 6))))
		(theorem F p4cB_unPhI ((L D class) (c0 r m j M T q set) (K class))
			#"K = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phUn L D c0 j M T q r m -> p4c_ph L D c0 K r m"
			(mm1-proof (bkP3-phI 'p4cB_unJ 'p4cB_unM 'p4cB_unT 'p4cB_unQ (λ (p) (bkP2-or '(orr orl) p)))))
		(theorem F p4cB_unNext ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"p4c_src L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (p4c_size L j M T) -> p4c_phUn L D c0 j M T C1 r m -> p4c_ph L D c0 (ms k) r m"
			(mm1-proof (bkP3-next 'p4cB_unPhI 'p4cB_unQ)))
		(theorem F p4cB_unFok ((L D class) (J M T f x k set))
			#"p4c_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f (ir_l1 x) k /\ p4c_unary f -> paLT (bk_en L J M T) bk_fs /\ ((f = ir_fZext8 /\ p4c_arg L J M T x (ir_tWord ir_w8)) \/ ((f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8) /\ p4c_arg L J M T x (ir_tWord ir_w64)))"
			(let*
				((h (λ (i) `(Lsyl ,(sH 5 i) anl))) (un `(Lsyl anr ,(h 5)))
					(fok (sApp 'p4cS_fokN (h 1) (h 2) (h 3) (h 4)
							`(mEqTrd (Lsyl anl ,(h 5)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))
							`(Lsyl p4cS_funNew ,un))))
				(sExps 5 `(Lmpd (La1i ir_catL1S) ,(sElim '(a) `(iand (Lsyl anl ,fok) ,(sApp 'p4cS_fargUn `(Lsyl anr ,fok) un 'anr)))))))
		(theorem F p4cB_unSize ((L J M T class) (f x k set))
			#"bk_node L J M T = ir_op f (ir_l1 x) k /\ p4c_unary f -> p4c_size L J M T = Tb1 u1"
			`(Lmpd (La1i ir_catL1S)
				,(sElim '(a)
					'(sylc p4c_sizeUn (mEqTrd (Lsyl anl anl) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId))))) (Lsyl anr anl)))))
		(theorem F p4cB_unIns ((L D J M T Q E class) (f x k set))
			#"bk_node L J M T = ir_op f (ir_l1 x) k /\ p4c_unary f -> p4c_ucode f (p4c_xa L (bk_en L J M T) x) (p4c_ca L (bk_en L J M T)) Q E -> p4c_ins L D J M T Q E"
			`(exp (Lmpd (La1i ir_catL1S)
					,(sElim '(a)
						`(Lsyl orr ,(sApp 'p4cI_insUn
									'(mEqTrd (Lsyl anl (Lsyl anl anl)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))
									'(Lsyl anr (Lsyl anl anl)) 'anr '(Lsyl anr anl)))))))
		# The machine is at slot `q` of the conversion `f` of the value `v` of argument `x`
		(def F local p4cB_un ((L D class) (c0 tr p r m t k j M T q f x k1 g w s v set)) wff
			#"p4cB_env L D c0 tr p r m t k j M T q /\ (bk_node L j M T = ir_op f (ir_l1 x) k1 /\ p4c_unary f) /\ p4c_here L D c0 j M T g w s m /\ ir_look g x v")
		(define h (λ (i) `(Lsyl ,(sH 4 i) ,(sH 2 1))))
		(define e (λ (i) `(Lsyl ,(sH 8 i) ,(h 1))))
		(define at (list `(Lsyl anl ,(e 1)) `(Lsyl anl ,(e 7)) `(Lsyl anr ,(e 7)) `(Lsyl anl ,(e 8))))
		(define fok (apply sApp `(p4cB_unFok ,@at ,(h 2))))
		(define arg `(Lsyl anr ,fok))
		(define size `(Lsyl p4cB_unSize ,(h 2)))
		(define en-nat '(La1i bkS_enNat))
		(define (ins q e) (sApp 'p4cB_unIns (h 2) (bkP2-or q `(iand ,(sH 2 2) ,e))))
		(define (up p) `(anwl ,p))
		(define en-fit `(sylc bkK_asym ,en-nat (Lsyl anl ,fok)))
		# The next phase `i + 1` with the bank `r2`
		(define (next i up q st)
			(sApp 'p4cB_unNext (up `(Lsyl anl ,(e 1))) (up (e 6)) (up (e 7)) (up `(Lsyl anl ,(e 8))) q `(La1i ,(bkM-nat i)) `(La1i ,(bkM-add i 1))
					(up `(mpbird (Lsyl ordLtCongR ,size) (La1i ,(bkM-lt (+ i 1) 3))))
					(foldr (λ (v p) `(Lsyl (!! iex ,v) ,p)) `(iand (iand ,(up (h 2)) ,(up (h 3))) (iand ,(up (h 4)) ,st)) '(f x k1 g w s v))))
		# The cell of the argument holds its value
		(theorem F p4cB_unArg ((L D class) (c0 set) (J M T class) (g w s m f y v x set))
			#"p4c_here L D c0 J M T g w s m -> (f = ir_fZext8 /\ p4c_arg L J M T y (ir_tWord ir_w8)) \/ ((f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8) /\ p4c_arg L J M T y (ir_tWord ir_w64)) -> ir_look g y v -> a64_rd m (p4c_xa L (bk_en L J M T) y) x -> x = v"
			(let ((one (λ (set) `(exp (Lmpd (bkS_Tsyl3 p4cP2_argE ,(up (sH 4 1)) (Lsyl anr anr) ,(up (sH 4 4)))
								,(sElim '(v2) `(mEqTrd (Lsyl anr anr) (mEqTrd (La1i (p4cS_encWord ,set)) (Lsyl (bi2i mSetEq) (sylc ir_lookFun (Lsyl anl anr) (Lsyl ,(sH 4 3) anll)))))))))))
				(with-dummies () (sExps 4 `(Lmpd ,(sH 4 2) (eord ,(one 'ir_catS1) ,(one 'ir_catS2)))))))
		(theorem F p4cB_unLow ((F class)) #"a64_low (p4c_ureg F)"
			(let ((one (λ (ite n) `(exp (iand (mpbird (Lsyl bNatCong (Lsyl ,ite anr)) (La1i ,(bkM-nat n))) (mpbird (Lsyl word_ltCongL (Lsyl ,ite anr)) (La1i ,(bkM-lt n 8))))))))
				`(ax_mp tru (casesd ,(one 'wr_iteT 1) ,(one 'wr_iteF 0)))))
		# Load
		(theorem F p4cB_un0 ((L D class) (c0 tr p r m t k j M T q set) (bound f x k1 g w s v set))
			#"p4cB_un L D c0 tr p r m t k j M T q f x k1 g w s v -> q = mz -> p4c_next L D c0 tr t"
			(let ((xa `(Lmpd ,arg (eord (exp ,(sApp 'p4cK_xaLt (up (e 1)) '(Lsyl anr anr) (up en-fit))) (exp ,(sApp 'p4cK_xaLt (up (e 1)) '(Lsyl anr anr) (up en-fit)))))))
				(with-dummies (aux1)
					(sExps 2
						(env-slot 'p4cK_ld e (ins '(orl orl) '(La1i mEqId)) '(La1i p4cB_unLow) `(Lsyl anl ,xa) `(Lsyl anr ,xa)
							`(!! iald r2 (!! iald y
								(exp (exp ,(next 0 (λ (p) (up (up p))) (up (up (sH 2 2)))
									`(Lsyl orl (Lsyl orr (iand (La1i mEqId) (mEqTrd (Lsyl anl anr) ,(sApp 'p4cB_unArg (up (up (h 3))) (up (up arg)) (up (up (h 4))) 'anlr)))))))))))))))
		# Register and instruction of the conversion, by a fact `eq : f = tag`
		(define (isnt a b eq) `(mpbird (noteqd (Lsyl Teqeq1 ,eq)) (La1i ,(apart (list a) (list b)))))
		(theorem F p4cB_unShr ((F class)) #"F = ir_fShr32 -> p4c_ureg F = x_rcx /\ p4c_uop F = bk_eShr u20"
			'(iand (Lsyl wr_iteT orl) wr_iteT))
		(theorem F p4cB_unShl ((F class)) #"F = ir_fShl32 -> p4c_ureg F = x_rcx /\ p4c_uop F = p4_eShl32"
			`(iand (Lsyl wr_iteT orr) (mEqTrd (Lsyl wr_iteF ,(isnt 'ir_fShl32 'ir_fShr32 'Lid)) wr_iteT)))
		(theorem F p4cB_unLo ((F class)) #"F = ir_fZext8 \/ F = ir_fTrunc8 -> p4c_ureg F = x_rax /\ p4c_uop F = p4_eZx8"
			(let*
				((no (λ (b) `(eori ,(isnt 'ir_fZext8 b 'Lid) ,(isnt 'ir_fTrunc8 b 'Lid)))) (r (no 'ir_fShr32)) (l (no 'ir_fShl32)))
				`(iand (Lsyl wr_iteF (sylibr notor (iand ,r ,l))) (mEqTrd (Lsyl wr_iteF ,r) (Lsyl wr_iteF ,l)))))
		# Conversion
		(theorem F p4cB_pw32 () #"a64_pow2 u20 = u100000000"
			(list 'xs_pwV (bkM-nat 4294967296) (xs-pw 32)))
		# `(conv th case slot ures)`: the instruction of a case `th`, `slot` with its arguments, the result from `ures`
		(define (conv slot th more vars ures)
			(let ((k `(Lsyl ,th anr)) (u3 (λ (p) (up (up p)))))
				`(exp
					,(let ((ins1 (sApp 'p4cB_unIns (up (h 2)) (bkP2-or '(orl orr) `(iand ,(up `(Lsyl anl ,(sH 2 2))) (opsSym (Lsyl anr ,k))))))
									(body
										(foldr (λ (v p) `(!! iald ,v ,p))
											`(exp ,(next 1 u3 (u3 `(Lsyl anl ,(sH 2 2)))
														`(Lsyl orr (iand (La1i mEqId)
																,(ures (up 'anr) `(mEqTrd (Lsyl x_atCong (opsSym (Lsyl anl ,(up k)))) (Lsyl anr ,(u3 (sH 2 2)))) `(Lsyl x_atCong (Lsyl anl ,(up k)))))))) vars)))
							(if (eq? slot 'p4cK_shr) (apply env-slot `(,slot ,(λ (i) (up (e i))) ,ins1 ,@more ,body)) (sApp slot (up (h 1)) ins1 body))))))
		(theorem F p4cB_un1 ((L D class) (c0 tr p r m t k j M T q set) (bound f x k1 g w s v set))
			#"p4cB_un L D c0 tr p r m t k j M T q f x k1 g w s v -> q = u1 /\ x_reg r (p4c_ureg f) = v -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				(sExps 2
					`(Lmpd (Lsyl anr ,(h 2))
						(eord
							(eord
								(eord
									,(conv 'p4cK_shr 'p4cB_unShr `((La1i ,(bkM-nat 32)) (La1i ,(bkM-lt 32 64))) '(r2 q2 t2)
										(λ (f= val reg)
											`(Lsyl orl (Lsyl orl (iand ,f=
														(!! put v1 (exp (Lsyl (!! iex q2)
																	(iand (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (opsSym (mEqTrd ,reg (Lsyl anll (Lsyl anrr anr)))) anr))
																		(Lsyl (!! iex t2)
																			(iand (iand (Lsyl (Lsyl bkS_Tfin (Lsyl anrl (Lsyl anl anr))) anr) (Lsyl (mpbid (Lsyl ordLtCongR (La1i p4cB_pw32)) (Lsyl anrr (Lsyl anl anr))) anr))
																				(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq2 (opsSym (La1i p4cB_pw32))))
																					(opsSym (mEqTrd (Lsyl (bi2i mSetEq) anl) (opsSym (mEqTrd (opsSym (Lsyl (Lsyl anrl anr) anr)) (Lsyl ,val anr)))))))))))))))))
									,(conv 'p4cB_shl32 'p4cB_unShl '() '(r2)
										(λ (f= val reg) `(Lsyl orl (Lsyl orr (iand ,f= (mEqTrd ,reg (mEqTrd (Lsyl anll anr) (Lsyl bkM_wrapCong (Lsyl Tmuleq1 ,val))))))))))
								,(conv 'p4cB_zx8 '(Lsyl p4cB_unLo orl) '() '(r2)
									(λ (f= val reg) `(Lsyl orr (iand (Lsyl orl ,f=) (mEqTrd ,reg (mEqTrd (Lsyl anl anr) (Lsyl wrCode_loCong ,val))))))))
							,(conv 'p4cB_zx8 '(Lsyl p4cB_unLo orr) '() '(r2)
								(λ (f= val reg) `(Lsyl orr (iand (Lsyl orr ,f=) (mEqTrd ,reg (mEqTrd (Lsyl anl anr) (Lsyl wrCode_loCong ,val))))))))))))
		# Store
		(theorem F p4cB_unOp ((N class) (x set) (bound f k set)) #"N = ir_op f (ir_l1 x) k -> bk_isOp N"
			`(Lmpd (La1i ir_catL1S)
				,(sElim '(a)
					'(Lsyl (!! iex f)
						(Lsyl (!! iex a)
							(Lsyl (!! iex k)
								(mEqTrd anl (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))))))
		(theorem F p4cB_un2 ((L D class) (c0 tr p r m t k j M T q set) (bound f x k1 g w s v set))
			#"p4cB_un L D c0 tr p r m t k j M T q f x k1 g w s v -> q = u2 /\ p4c_ures f v (x_reg r (p4c_ureg f)) -> p4c_next L D c0 tr t"
			(let*
				((cl (sApp 'p4cK_caLt (e 1) en-nat (sApp 'wrW_ltAddR en-nat '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) `(Lsyl anl ,fok))))
					(low '(La1i p4cB_unLow)) (q2 `(Lsyl anl ,(sH 2 2))) (wt `(Lsyl anl ,(e 8))) (u3 (λ (p) (up (up p))))
					(word `(Lsyl anl (bkU_regW ,(e 3) (Lsyl anl ,low) ,(sApp 'ordTrans `(Lsyl anl ,low) `(Lsyl anr ,low) `(La1i (mpbir (ordLtCongR ,(bkM-suc 16)) ,(bkM-lt 8 17)))))))
					(adv
						(apply sApp
							`(p4c_advUn ,@(map up (list (e 1) `(Lsyl anl ,(e 7)) `(Lsyl anr ,(e 7)) wt (h 3) `(Lsyl anl ,(h 2)) `(Lsyl anr ,(h 2)) (h 4) word `(Lsyl anr ,(sH 2 2)))) anr)))
					(fin
						(apply sApp
							`(p4cP3_fin
								,@(map u3 (list (e 1) (e 6) (e 7) wt q2 `(La1i ,(bkM-nat 2)) `(mEqTrd (La1i ,(bkM-add 2 1)) (opsSym ,size)) `(Lsyl orl (Lsyl p4cB_unOp (Lsyl anl ,(h 2))))))
								anr))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(sExps 2
						(env-slot 'p4cK_st e (sApp 'p4cB_unIns (h 2) (bkP2-or '(orr) `(iand ,q2 (La1i mEqId))))
							low `(Lsyl anl ,cl) `(Lsyl anr ,cl) `(Lsyl p4cP2_caNlt ,en-nat) `(!! iald m2 (exp (Lmpd ,adv ,(sElim '(g2 s2) fin)))))))))
		(theorem F p4c_stepUn ((L D class) (c0 w tr p r m t k j M T q set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phUn L D c0 j M T q r m -> p4c_next L D c0 tr t"
			(let*
				((g (λ (i) (up (sH 9 i)))) (env (foldl '(3 4 5 6 7 8 9) (g 1) (λ (a i) `(iand ,a ,(g i)))))
					(un `(iand (iand (iand ,env (Lsyl anll anr)) (Lsyl anlr anr)) (Lsyl anrl anr)))
					(one (λ (th) `(exp ,(sApp th (up un) 'anr)))))
				(with-dummies ()
					(sExps 9
						(bkP2-ex '(f x k1 g w9 s v)
							`(Lmpd (Lsyl anrr anr) (eord (eord ,(one 'p4cB_un0) ,(one 'p4cB_un1)) ,(one 'p4cB_un2))))))))))
