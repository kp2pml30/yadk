(define-library (backend amd64 step enter)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step table) F) backend/amd64/step/table:)
		(prefix (only (backend amd64 step image) F) backend/amd64/step/image:)
		(prefix (only (backend amd64 step exec) F) backend/amd64/step/exec:)
		(prefix (only (backend amd64 step mems) F) backend/amd64/step/mems:)
		(prefix (only (backend amd64 step auto) F) backend/amd64/step/auto:)
		(prefix (only (backend amd64 block sAx) F) backend/amd64/block/sAx:)
		(prefix (only (backend amd64 step bkScong) F) backend/amd64/step/bkScong:)
		(prefix (only (backend amd64 step flow) F) backend/amd64/step/flow:)
		(only (backend amd64 step auto) apart)
		(prefix (only (backend amd64 block flow) F) backend/amd64/block/flow:)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(only (backend amd64 block bkScong) bkSc-cong)
		(only (backend amd64 step bkScong) bkSc-tab)
		(only (backend amd64 step flow) old-data sTB)
		(only (backend amd64 block dcell) sApp sElim sExps sH sIexs sQ sUp)
		(only (backend amd64 block flow) sNumNe sOkSel sOr sElimC sOrL sJ))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/enter"))
		(define ne apart)
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/table:F)
		(import-unit F backend/amd64/step/image:F)
		(import-unit F backend/amd64/step/exec:F)
		(import-unit F backend/amd64/step/mems:F)
		(import-unit F backend/amd64/step/auto:F)
		(import-unit F backend/amd64/block/sAx:F)
		(import-unit F backend/amd64/step/bkScong:F)
		(import-unit F backend/amd64/step/flow:F)
		(import-unit F backend/amd64/block/flow:F)
		(def F local p4cS_fPH ((L D class) (c0 set) (J M T class) (q r m set)) wff
			#"word_below (p4c_size L J M T) q /\ (((p4c_phImm L D c0 J M T q r m \/ (p4c_phBin L D c0 J M T q r m \/ p4c_phLt L D c0 J M T q r m)) \/ (p4c_phMem L D c0 J M T q r m \/ (p4c_phExit L D c0 J M T q r m \/ (p4c_phJmp L D c0 J M T q r m \/ p4c_phBr L D c0 J M T q r m)))) \/ (p4c_phUn L D c0 J M T q r m \/ p4c_phByte L D c0 J M T q r m))")
		(theorem F p4cS_fkImm ((L D class) (c0 set) (J M T class) (r m set) (bound q f a k g w s v set))
			#"bk_node L J M T = ir_op f a k -> p4c_here L D c0 J M T g w s m -> p4c_immV L D f v -> a = cz -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(let ((h (lambda (k) (sH 5 k))))
				(sExps 5
					`(iand
						,(sApp 'bkS_fwbq (h 5) `(mEqTrd (sylc p4c_sizeImm ,(h 1) (iand ,(h 3) ,(h 4))) (La1i (ax_mp wrW_s1 Teqcom))) '(La1i tu1))
						(orld (orld (orld ,(sIexs '(f a k g w s v) `(iand (iand ,(h 1) ,(h 2)) (iand (iand ,(h 3) ,(h 4)) (orld ,(h 5))))))))))))
		(theorem F p4cS_fkBin
			((L D class) (c0 set) (J M T class) (r m set) (bound q f a k x y g w s va vb set))
			#"bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 J M T g w s m -> ir_look g x va -> ir_look g y vb -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))) (up (lambda (k) (list 'Lsyl (sH 7 k) 'anl))))
					(let*
						((n2
								(list 'mEqTrd (h 1) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (h 2) '(La1i mEqId))))))
							(was
								(sApp 'bkS_fwbq (up 7) (list 'mEqTrd (sApp 'p4c_sizeAS (up 1) 'anr) '(La1i (ax_mp wrW_s3 Teqcom))) '(La1i (gd1 tu1))))
							(weq
								(sApp 'bkS_fwbq (up 7) (list 'mEqTrd (list 'Lsyl '(!! p4c_sizeEq f9) (list 'mEqTrd (up 1) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq 'anr '(La1i mEqId))))) '(La1i (ax_mp wrW_s6 Teqcom))) '(La1i (gd0 (gd1 tu1))))))
						(refine
							(sExps 7
								(list 'iand (list 'Lmpd (h 3) (list 'eord (list 'exp was) (list 'exp weq))) (list 'orld (list 'orld (list 'orrd (list 'orld (sIexs '(f x y k g w s va vb) (list 'iand (list 'iand (list 'iand n2 (h 3)) (h 4)) (list 'iand (list 'iand (h 5) (h 6)) (sOrL 4 (h 7))))))))))))))))
		(theorem F p4cU_fkLt ((L D class) (c0 set) (J M T class) (r m set) (bound q f a k x y g w s va vb set))
			#"bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fLtU64 -> p4c_here L D c0 J M T g w s m -> ir_look g x va -> ir_look g y vb -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))))
					(let ((n2 (list 'mEqTrd (h 1) (list 'bkS_n3Eq '(La1i mEqId) (h 2) '(La1i mEqId)))))
						(let
							((sz (list 'Lsyl '(!! p4c_sizeLt f9) (list 'mEqTrd (h 1) (list 'bkS_n3Eq (h 3) '(La1i mEqId) '(La1i mEqId))))))
							(refine
								(sExps 7 (list 'iand (sApp 'bkS_fwbq (h 7) (list 'mEqTrd sz (list 'La1i (list 'Teqcom (bkM-suc 13)))) (list 'La1i (bkM-nat 13))) (list 'orld (list 'orld (list 'orrd (list 'orrd (sIexs '(f x y k g w s va vb) (list 'iand (list 'iand (list 'iand n2 (h 3)) (h 4)) (list 'iand (list 'iand (h 5) (h 6)) (sOrL 13 (h 7)))))))))))))))))
		(theorem F p4cS_fkGet
			((L D class) (c0 set) (J M T class) (r m set) (bound q f a k e x y g w s vt vi set))
			#"bk_node L J M T = ir_op f a k -> f = ir_fGet e -> a = ir_l2 x y -> p4c_here L D c0 J M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(sExps 7
							(list 'iand
								(sApp 'bkS_fwbq (h 7) (list 'mEqTrd (list 'Lsyl 'p4c_sizeGet (list 'mEqTrd (h 1) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (h 2) '(La1i mEqId))))) '(La1i (ax_mp wrW_s8 Teqcom))) '(La1i tu8))
								(list 'orld (list 'orrd (list 'orld (sIexs '(f a k e x y g w s vt vi) (list 'iand (list 'iand (list 'orld (list 'iand (h 1) (list 'iand (h 2) (h 3)))) (h 4)) (list 'iand (list 'iand (h 5) (h 6)) (sOrL 5 (h 7))))))))))))))
		(theorem F p4cS_fkSet
			((L D class) (c0 set) (J M T class) (r m set) (bound q f a k e x y z g w s vt vi set))
			#"bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> p4c_here L D c0 J M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))))
					(with-dummies (aux1 aux2 aux3)
						(sExps 7
							(list 'iand
								(sApp 'bkS_fwbq (h 7) (list 'mEqTrd (list 'Lsyl 'p4c_sizeSet (list 'mEqTrd (h 1) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (h 2) '(La1i mEqId))))) '(La1i (ax_mp wrW_s8 Teqcom))) '(La1i tu8))
								(list 'orld (list 'orrd (list 'orld (sIexs '(f a k e x y g w s vt vi) (list 'iand (list 'iand (list 'orrd (list 'Lsyl '(!! iex z) (list 'iand (h 1) (list 'iand (h 2) (h 3))))) (h 4)) (list 'iand (list 'iand (h 5) (h 6)) (sOrL 5 (h 7))))))))))))))
		(theorem F p4cS_fkExit ((L D class) (c0 set) (J M T class) (r m set) (bound q x g w s c set))
			#"bk_node L J M T = ir_exit x -> p4c_here L D c0 J M T g w s m -> ir_look g x c -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 4 k))))
					(refine
						(sExps 4
							(list 'iand
								(sApp 'bkS_fwbq (h 4) (list 'mEqTrd (list 'Lsyl 'p4c_sizeExit (h 1)) '(La1i (ax_mp wrW_s2 Teqcom))) '(La1i tu2))
								(list 'orld (list 'orrd (list 'orrd (list 'orld (sIexs '(x g w s c) (list 'iand (list 'iand (h 1) (h 2)) (list 'iand (h 3) (sOrL 2 (h 4)))))))))))))))
		(theorem F p4cS_fkBr ((L D class) (c0 set) (J M T class) (r m set) (bound q x b d g w s c set))
			#"bk_node L J M T = ir_br x b d -> p4c_here L D c0 J M T g w s m -> ir_look g x c -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 4 k))))
					(refine
						(sExps 4
							(list 'iand
								(sApp 'bkS_fwbq (h 4) (list 'mEqTrd (list 'Lsyl 'p4c_sizeBr (h 1)) '(La1i (ax_mp wrW_s5 Teqcom))) '(La1i (gd1 tu2)))
								(list 'orld (list 'orrd (list 'orrd (list 'orrd (list 'orrd (sIexs '(x b d g w s c) (list 'iand (list 'iand (h 1) (h 2)) (list 'iand (h 3) (sOrL 5 (h 4))))))))))))))))
		(theorem F p4cS_fkJmp ((L D class) (c0 set) (J M T class) (r m set) (bound q x a S g w s v set))
			#"bk_node L J M T = ir_jmp x a -> p4c_arg L J M T x (ir_tCode S) -> p4c_here L D c0 J M T g w s m -> ir_look g x v -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))) (nX '(sylc pMulNat (La1i tu4) (La1i pTheNat))))
					(let*
						((sz
								(list 'mEqTrd (list 'Lsyl 'p4c_sizeJmp (h 1)) (list 'mEqTrd '(La1i (ax_mp (ax_mp wrW_s1 Teqcom) Taddeq2)) (list 'DaddS2 nX '(La1i tu1)))))
							(em0
								(list '!! 'put 'm0 (list 'exp (list 'mpbird '(Lsyl p4cSc_frameCm anl) (list 'Lsyl 'anrl (list 'Lsyl (h 3) 'anr)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
							(sExps 5
								(list 'iand (sApp 'bkS_fwbq (h 5) sz (list 'sylc 'pAddNat nX '(La1i tu1))) (list 'orld (list 'orrd (list 'orrd (list 'orrd (list 'orld (sIexs '(x a S g w s v) (list 'iand (list 'iand (list 'iand (h 1) (h 2)) (list 'iand (list 'iand (list 'Lsyl 'anl (h 3)) em0) (list 'Lsyl 'anrr (h 3)))) (list 'iand (h 4) (list 'orld (list 'iand (h 5) (list 'Lsyl 'anrl (h 3)))))))))))))))))))
		(theorem F p4cS_fkUn ((L D class) (c0 set) (J M T class) (r m set) (bound q f a k x g w s v set))
			#"bk_node L J M T = ir_op f a k -> a = ir_l1 x -> p4c_unary f -> p4c_here L D c0 J M T g w s m -> ir_look g x v -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(let* ((h (lambda (k) (sH 6 k))) (nd `(mEqTrd ,(h 1) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(h 2) (La1i mEqId)))))))
				(sExps 6
					`(iand
						,(sApp 'bkS_fwbq (h 6) `(mEqTrd (sylc p4c_sizeUn ,(h 1) ,(h 3)) (La1i (ax_mp wrW_s2 Teqcom))) '(La1i tu2))
						(orrd (orld ,(sIexs '(f x k g w s v) `(iand (iand (iand ,nd ,(h 3)) ,(h 4)) (iand ,(h 5) ,(sOrL 2 (h 6)))))))))))
		(define (sByte nd sz)
			(let ((h (lambda (k) (sH 8 k))))
				(sExps 8
					`(iand
						,(sApp 'bkS_fwbq (h 8) `(mEqTrd (sylc ,sz ,(h 1) ,(h 2)) (La1i (Teqcom ,(bkM-suc 17))))
							`(La1i ,(bkM-nat 17)))
						(orrd (orrd ,(sIexs '(f a k x y i g w s vm va)
							`(iand (iand ,(nd `(iand ,(h 1) (iand ,(h 2) ,(h 3)))) ,(h 4)) (iand (iand ,(h 5) (iand ,(h 6) ,(h 7))) ,(sOrL 7 (h 8)))))))))))
		(theorem F p4cS_fkLoad ((L D class) (c0 set) (J M T class) (r m set) (bound q f a k x y i g w s vm va set))
			#"bk_node L J M T = ir_op f a k -> p4c_load f -> a = ir_l2 x y -> p4c_here L D c0 J M T g w s m -> p4c_direct L D J M T x i -> ir_look g x vm -> ir_look g y va -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(with-dummies (aux1 aux2 aux3) (sByte (lambda (n) `(orld ,n)) 'p4c_sizeLoad)))
		(theorem F p4cS_fkStore ((L D class) (c0 set) (J M T class) (r m set) (bound q f a k x y z i g w s vm va set))
			#"bk_node L J M T = ir_eff f a k -> p4c_store f -> a = ir_l3 x y z -> p4c_here L D c0 J M T g w s m -> p4c_direct L D J M T x i -> ir_look g x vm -> ir_look g y va -> q = mz -> p4cS_fPH L D c0 J M T q r m"
			(with-dummies (aux1 aux2) (sByte (lambda (n) `(orrd (Lsyl (!! iex z) ,n))) 'p4c_sizeStore)))
		(theorem F p4cS_fimmC ((L D class) (f l set))
			#"(f = ir_fConst1 l \/ f = ir_fConst64 l) -> p4c_immV L D f l"
			(mm1-proof
				(let* ((LL '(opsSym (Lsyl (bi2i mSetEq) anl))))
					(let* ((E1 (list 'sylc 'ir_pairEq '(La1i mEqId) LL)))
						(with-dummies (aux1 aux2 aux3 aux4)
							(list 'orld
								(list 'orld (list 'orld (list '!! 'put 'l8 (list 'exp (list 'iand (list 'mpbid (list 'oreqd (list 'Lsyl 'Teqeq2 E1) (list 'Lsyl 'Teqeq2 E1)) 'anr) LL)))))))))))
		# Phase 0 of an operation node
		(theorem F p4cS_fopIs ((L D J M T class)) #"p4c_op0 L D J M T -> bk_isOp (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (list 'Lmpd 'Lid (sElim '(f a k) '(Lsyl bkS_isOpI (Lsyl anl anr))))))
		(theorem F p4cS_fgOp ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s set))
			#"p4c_src L D -> p4c_here L D c0 J M T g w s m -> q = mz -> p4c_op0 L D J M T -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((ND 'anr) (H (lambda (k) (list 'Lsyl (sH 4 k) 'anl))))
					(let*
						((c12
								(lambda (o) (sElim '(l) (sApp 'p4cS_fkImm (sUp 1 ND) (sUp 1 (H 2)) (sApp 'p4cS_fimmC (list o '(Lsyl anll anr))) '(Lsyl anlr anr) (sUp 1 (H 3))))))
							(c3
								(list 'Lmpd '(Lsyl anr anr) (sElim '(x y) (list 'Lmpd (sApp 'p4c_hereArg (sUp 2 (H 2)) '(Lsyl anrl anr)) (sElim '(va) (list 'Lmpd (sApp 'p4c_hereArg (sUp 3 (H 2)) '(Lsyl anrr (Lsyl anr anl))) (sElim '(vb) (let* ((arm (lambda (th tag) (sApp th (sUp 5 ND) (sUp 3 '(Lsyl anl anr)) tag (sUp 5 (H 2)) '(Lsyl anl (Lsyl anr anll)) '(Lsyl anl anlr) (sUp 5 (H 3)))))) (list 'Lmpd (sUp 3 '(Lsyl anl anr)) (list 'eord (list 'exp (arm 'p4cS_fkBin '(Lsyl bkS_for3 anr))) (list 'exp (arm 'p4cU_fkLt 'anr))))))))))))
							(c4
								(sElim '(v1 s1) (list 'Lmpd '(La1i (ax_mp p4cL_bsNat bk_addrNat)) (sElim '(n9) (sApp 'p4cS_fkImm (sUp 2 ND) (sUp 2 (H 2)) (list 'orld (list 'orld (list 'orrd (list 'Lsyl '(!! iex v1) (list 'Lsyl '(!! iex s1) '(iand (Lsyl anll (Lsyl anr anl)) (Lsyl anr anr))))))) '(Lsyl anlr (Lsyl anr anl)) (sUp 2 (H 3)))))))
							(c5
								(sElim '(h1 e1) (list 'Lmpd (sApp 'p4c_caNat (sUp 1 (H 1)) '(La1i (ax_mp (ax_mp pTheNat (ax_mp pTheNat pMulNat)) (ax_mp tu40 pAddNat)))) (sElim '(n9) (sApp 'p4cS_fkImm (sUp 2 ND) (sUp 2 (H 2)) (list 'orld (list 'orrd (list 'Lsyl '(!! iex h1) (list 'Lsyl '(!! iex e1) '(iand (Lsyl anll (Lsyl anr anl)) (Lsyl anr anr)))))) '(Lsyl anlr (Lsyl anr anl)) (sUp 2 (H 3)))))))
							(c6
								(sElimC '(e1) '(x y) (list 'Lmpd (sApp 'p4c_hereArg (sUp 2 (H 2)) '(Lsyl anrl anr)) (sElim '(va) (list 'Lmpd (sApp 'p4c_hereArg (sUp 3 (H 2)) '(Lsyl anrr (Lsyl anr anl))) (sElim '(vb) (sApp 'p4cS_fkGet (sUp 4 ND) (sUp 3 'anr) (sUp 2 '(Lsyl anl anr)) (sUp 4 (H 2)) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr) (sUp 4 (H 3))))))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
							(sExps 4
								(list 'Lmpd (list 'Lsyl 'p4cS_fopIs (sH 4 4)) (sElim '(f a k) (list 'Lmpd (list 'Lsyl 'anr (sApp 'p4cS_fokE (H 4) ND)) (list 'eord (list 'eord (list 'eord (list 'eord (list 'eord (c12 'orld) (c12 'orrd)) (list 'exp c3)) c4) c5) c6))))))))))
		# Phase 0 of an effect node
		(def F local p4cS_fkE ((L J M T class) (f a set) (dummy e x y z set)) wff
			#"E. e (f = ir_eSet e /\ E. x E. y E. z (a = ir_l3 x y z /\ (p4c_arg L J M T x (ir_tTable ir_w64 e) /\ (p4c_arg L J M T y (ir_tWord ir_w64) /\ p4c_arg L J M T z e))))")
		(theorem F p4cS_feffF ((L J M T class) (bound f a k set))
			#"p4c_eff0 L J M T -> E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ p4cS_fkE L J M T f a)"
			'Lid)
		(theorem F p4cS_fgEff ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s set))
			#"p4c_here L D c0 J M T g w s m -> q = mz -> p4c_eff0 L J M T -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((ND '(Lsyl anl anr)) (H (lambda (k) (list 'Lsyl (sH 3 k) 'anl))))
					(refine
						(sExps 3
							(list 'Lmpd (list 'Lsyl 'p4cS_feffF (sH 3 3))
								(sElim '(f a k) (list 'Lmpd '(Lsyl anr anr) (sElimC '(e1) '(x y z) (list 'Lmpd (sApp 'p4c_hereArg (sUp 2 (H 1)) '(Lsyl anrl anr)) (sElim '(va) (list 'Lmpd (sApp 'p4c_hereArg (sUp 3 (H 1)) '(Lsyl anl (Lsyl anrr (Lsyl anr anl)))) (sElim '(vb) (sApp 'p4cS_fkSet (sUp 4 ND) (sUp 3 'anr) (sUp 2 '(Lsyl anl anr)) (sUp 4 (H 1)) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr) (sUp 4 (H 2))))))))))))))))
		# Phase 0 of an operation of `p4c_op1` and of a store on memory
		(theorem F p4cS_fop1F ((L D J M T class) (bound f a k set)) #"p4c_op1 L D J M T -> E. f E. a E. k bk_node L J M T = ir_op f a k"
			(with-dummies (aux1 aux2 aux3 aux4) '(!! eximi f (!! eximi a (!! eximi k anl)))))
		(theorem F p4cS_fgOp1 ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s set))
			#"p4c_src L D -> p4c_here L D c0 J M T g w s m -> q = mz -> p4c_op1 L D J M T -> p4cS_fPH L D c0 J M T q r m"
			(let*
				((H (lambda (n k) (sUp n (sH 4 k))))
					(mem
						(sElim '(h1)
							`(Lmpd (La1i p4cS_haNat)
								,(sElim '(n9)
									(sApp 'p4cS_fkImm '(Lsyl anr anll) (H 3 2)
										`(orrd (Lsyl (!! iex h1) (iand (Lsyl anll (Lsyl anr anl)) (Lsyl anr anr)))) '(Lsyl anlr (Lsyl anr anl)) (H 3 3))))))
					(un
						(lambda (tag)
							(sElimC '() '(x)
								`(Lmpd ,(sApp 'p4c_hereArg (H 3 2) '(Lsyl anr anr))
									,(sElim '(v)
										(sApp 'p4cS_fkUn '(Lsyl anr (Lsyl anl anll)) '(Lsyl anl (Lsyl anr anl)) `(Lsyl ,tag (Lsyl anr anll)) (H 4 2) '(Lsyl anl anr) (H 4 3)))))))
					(load
						(sElimC '() '(x y)
							`(Lmpd (Lsyl anrl anr)
								,(sElim '(i)
									`(Lmpd ,(sApp 'p4c_hereArg (H 4 2) '(Lsyl p4cS_dirArg anr))
										,(sElim '(vm)
											`(Lmpd ,(sApp 'p4c_hereArg (H 5 2) '(Lsyl anrr (Lsyl anr anll)))
												,(sElim '(va)
													(sApp 'p4cS_fkLoad '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anll)))) '(Lsyl anr (Lsyl anl (Lsyl anl anll))) '(Lsyl anl (Lsyl anr (Lsyl anl anll))) (H 6 2)
														'(Lsyl anr anll) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr) (H 6 3)))))))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5)
					(sExps 4
						`(Lmpd (Lsyl p4cS_fop1F ,(sH 4 4))
							,(sElim '(f a k)
								`(Lmpd (Lsyl anr ,(sApp 'p4cS_fnewE (H 1 4) 'anr))
									(eord (eord (eord ,mem ,(un '(eori (eori (Lsyl orl (Lsyl orl (Lsyl orl Lid))) (Lsyl orl (Lsyl orl (Lsyl orr Lid)))) (Lsyl orr Lid))))
										,(un '(Lsyl orl (Lsyl orr Lid)))) ,load))))))))
		(def F local p4cS_fstC ((L D J M T class) (f a set) (dummy r x y z set)) wff
			#"p4c_store f /\ E. x E. y E. z (a = ir_l3 x y z /\ (p4cS_fhas L D J M T x /\ (p4c_arg L J M T y (ir_tWord ir_w64) /\ p4c_arg L J M T z (p4c_stTy f))))")
		(theorem F p4cS_fstT ((L D J M T class) (f a f1 a1 set)) #"f1 = f -> a1 = a -> p4cS_fstC L D J M T f1 a1 -> p4cS_fstC L D J M T f a"
			(with-dummies (aux1 aux2 aux3)
				'(exp (bi1d (aneqd (Lsyl p4cL_storeCong anl)
					(exeqd (exeqd (exeqd (aneqd (Lsyl Teqeq1 anr) (aneq2d (aneq2d (Lsyl p4cSc_k_arg_5 (Lsyl p4cL_stTyCong anl)))))))))))))
		(theorem F p4cS_fstH ((L D J M T class) (f a set)) #"p4cS_fstC L D J M T f a -> p4c_store f" (with-dummies (aux1 aux2 aux3) 'anl))
		(theorem F p4cS_fstF ((L D J M T class) (bound f a k set))
			#"p4c_eff1 L D J M T -> E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ p4cS_fstC L D J M T f a)"
			'Lid)
		(theorem F p4cS_fstE ((L D J M T class) (f a k set))
			#"p4c_eff1 L D J M T -> bk_node L J M T = ir_eff f a k -> p4cS_fstC L D J M T f a"
			(let ((inj '(Lsyl sem_injE (mEqTrd (opsSym anlr) (Lsyl anl anr)))))
				(sExps 2
					`(Lmpd (Lsyl p4cS_fstF anl)
						,(sElim '(f1 a1 k1)
							(sApp 'p4cS_fstT `(Lsyl (bi2i mSetEq) (Lsyl anll ,inj)) `(Lsyl (bi2i mSetEq) (Lsyl anlr ,inj)) '(Lsyl anr anr)))))))
		(theorem F p4cS_fgEff1 ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s set))
			#"p4c_here L D c0 J M T g w s m -> q = mz -> p4c_eff1 L D J M T -> p4cS_fPH L D c0 J M T q r m"
			(let ((H (lambda (n k) (sUp n (sH 3 k)))))
				(with-dummies (aux1 aux2 aux3)
					(sExps 3
						`(Lmpd (Lsyl p4cS_fstF ,(sH 3 3))
							,(sElim '(f a k)
								`(Lmpd (Lsyl anrr anr)
									,(sElim '(x y z)
										`(Lmpd (Lsyl anrl anr)
											,(sElim '(i)
												`(Lmpd ,(sApp 'p4c_hereArg (H 3 1) '(Lsyl p4cS_dirArg anr))
													,(sElim '(vm)
														`(Lmpd ,(sApp 'p4c_hereArg (H 4 1) '(Lsyl anl (Lsyl anrr (Lsyl anr anll))))
															,(sElim '(va)
																(sApp 'p4cS_fkStore (sUp 4 '(Lsyl anl anr)) (sUp 4 '(Lsyl anrl anr)) (sUp 3 '(Lsyl anl anr)) (H 5 1)
																	'(Lsyl anr anll) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr) (H 5 2))))))))))))))))
		# A supported node as 1 of the 4 kinds
		(theorem F p4cS_fop1Is ((L D J M T class)) #"p4c_op1 L D J M T -> bk_isOp (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4) '(!! eex f (!! eex a (!! eex k (Lsyl bkS_isOpI anl))))))
		(theorem F p4cS_feff0Is ((L J M T class) (bound f a k set)) #"p4c_eff0 L J M T -> E. f E. a E. k bk_node L J M T = ir_eff f a k"
			(with-dummies (aux1 aux2 aux3 aux4) '(!! eximi f (!! eximi a (!! eximi k anl)))))
		(theorem F p4cS_feff1Is ((L D J M T class) (bound f a k set)) #"p4c_eff1 L D J M T -> E. f E. a E. k bk_node L J M T = ir_eff f a k"
			(with-dummies (aux1 aux2 aux3 aux4) '(!! eximi f (!! eximi a (!! eximi k anl)))))
		# Phase 0 of a spine branch and of a terminator
		(theorem F p4cS_fgBr ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s x b d set))
			#"p4c_here L D c0 J M T g w s m -> q = mz -> bk_node L J M T = ir_br x b d -> p4c_arg L J M T x (ir_tWord ir_w1) -> p4cS_fPH L D c0 J M T q r m"
			(sExps 4
				(list 'Lmpd (sApp 'p4c_hereArg (sH 4 1) (sH 4 4))
					(sElim '(c9)
						(sApp 'p4cS_fkBr (list 'Lsyl (sH 4 3) 'anl) (list 'Lsyl (sH 4 1) 'anl)
							'(Lsyl anl anr) (list 'Lsyl (sH 4 2) 'anl))))))
		(theorem F p4cS_fgEnd ((L D class) (c0 set) (J M T class) (r m set) (bound q g w s set))
			#"p4c_here L D c0 J M T g w s m -> q = mz -> p4c_endOk L J M T -> p4cS_fPH L D c0 J M T q r m"
			(mm1-proof
				(let* ((H (lambda (k) (list 'Lsyl (sH 2 k) 'anl))))
					(with-dummies (aux1 aux2 aux3 aux4)
						(sExps 2
							(list 'eord
								(sElim '(x) (list 'Lmpd (sApp 'p4c_hereArg (H 1) '(Lsyl anl (Lsyl anr anr))) (sElim '(c9) (sApp 'p4cS_fkExit '(Lsyl anl (Lsyl anr anl)) (sUp 1 (H 1)) '(Lsyl anl anr) (sUp 1 (H 2))))))
								(sElimC '(x a) '(S9) (list 'Lmpd (sApp 'p4c_hereArg (sUp 1 (H 1)) '(Lsyl anl anr)) (sElim '(v9) (sApp 'p4cS_fkJmp '(Lsyl anr (Lsyl anl anl)) '(Lsyl anl (Lsyl anr anl)) (sUp 2 (H 1)) '(Lsyl anl anr) (sUp 2 (H 2))))))))))))
		# Phase 0 at a node given by set variables
		(theorem F p4cS_fenterB ((L D class) (c0 r m set) (K class) (bound j M T q g w s set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> q = mz -> p4c_here L D c0 j M T g w s m -> K = p4c_idx L j M T q -> p4c_ph L D c0 K r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 7 k))) (u (lambda (k) (list 'Lsyl (sH 7 k) 'anl))))
					(let*
						((PH
								(list 'Lmpd (sApp 'p4c_kind (list 'Lsyl 'anl (h 1)) (h 2) (h 3) (h 4)) (list 'eord (list 'eord (list 'exp (list 'Lmpd '(Lsyl anl anr) (list 'eord (list 'eord (list 'exp (sApp 'p4cS_fgOp (list 'Lsyl 'anl (sUp 1 (u 1))) (sUp 1 (u 6)) (sUp 1 (u 5)) 'anr)) (list 'exp (sApp 'p4cS_fgEff (sUp 1 (u 6)) (sUp 1 (u 5)) 'anr))) (list 'eord (list 'exp (sApp 'p4cS_fgOp1 (list 'Lsyl 'anl (sUp 1 (u 1))) (sUp 1 (u 6)) (sUp 1 (u 5)) 'anr)) (list 'exp (sApp 'p4cS_fgEff1 (sUp 1 (u 6)) (sUp 1 (u 5)) 'anr)))))) (list 'syl5 'anr (sElim '(x b d) (sApp 'p4cS_fgBr (u 6) (u 5) '(Lsyl anl anr) '(Lsyl anr anr))))) (list 'syl5 'anl (sApp 'p4cS_fgEnd (h 6) (h 5)))))))
						(with-dummies (aux1)
							(sExps 7
								(sIexs '(j M T q) (list 'iand (list 'iand (h 7) (list 'iand (list 'iand (h 2) (h 3)) (list 'iand (h 4) (list 'Lsyl 'anl PH)))) (list 'Lsyl 'anr PH)))))))))
		(theorem F p4cS_fenterC
			((L D class) (c0 set) (J M T class) (g w s m r set) (bound j9 M9 T9 q9 g9 w9 s9 set))
			#"p4c_ok L D -> paLT J (bk_nb L) -> paLT M (ms (bk_n L J)) -> paLT T (bk_gl L J M) -> p4c_here L D c0 J M T g w s m -> j9 = J -> M9 = M -> T9 = T -> q9 = mz -> g9 =s g -> w9 =s w -> s9 =s s -> p4c_ph L D c0 (p4c_idx L J M T mz) r m"
			(mm1-proof
				(let* ((h (lambda (k) (sH 12 k))))
					(let*
						((wb (lambda (p n) (list 'iand (sApp 'bkS_fltFin p n) p)))
							(pj (list 'mpbird (list 'Lsyl 'word_ltCongL (h 6)) (h 2)))
							(pM
								(list 'mpbird (list 'Lsyl 'word_ltCongL (h 7)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkSc_k_bk_n_1 (h 6)))) (h 3))))
							(pT
								(list 'mpbird (list 'Lsyl 'word_ltCongL (h 8)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_gl_1 (h 6)) (list 'Lsyl 'bkSc_k_bk_gl_2 (h 7)))) (h 4))))
							(here
								(list 'mpbird (list 'Lsyl 'p4cSc_k_here_3 (h 6)) (list 'mpbird (list 'Lsyl 'p4cS_fhereCongM (h 7)) (list 'mpbird (list 'Lsyl 'p4cS_fhereCongT (h 8)) (list 'mpbird (list 'Lsyl 'p4cSc_hereCg (h 10)) (list 'mpbird (list 'Lsyl 'p4cSc_hereCw (h 11)) (list 'mpbird (list 'Lsyl 'p4cSc_hereCs (h 12)) (h 5))))))))
							(keq
								(list 'opsSym (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_1 (h 6)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_2 (h 7)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_3 (h 8)) (list 'Lsyl 'p4cLc_k_idx_4 (h 9))))))))
						(with-dummies (aux1 aux2 aux3 aux4)
							(sExps 12
								(sApp 'p4cS_fenterB (h 1) (wb pj '(La1i pTheNat)) (wb pM '(La1i (ax_mp pTheNat pSuccNat))) (wb pT '(La1i pTheNat)) (h 9) here keq)))))))
		# At a node, every bank is in its phase 0
		(theorem F p4c_enterPh ((L D class) (c0 set) (J M T class) (g w s m r set))
			#"p4c_ok L D -> pNat J -> paLT J (bk_nb L) -> pNat M -> paLT M (ms (bk_n L J)) -> pNat T -> paLT T (bk_gl L J M) -> p4c_here L D c0 J M T g w s m -> p4c_ph L D c0 (p4c_idx L J M T mz) r m"
			(mm1-proof
				(let* ((G (lambda (k) (sUp 7 (sH 8 k)))))
					(refine
						(sExps 8
							(list 'Lmpd (sH 8 2)
								(sElim '(j9) (list 'Lmpd (sUp 1 (sH 8 4)) (sElim '(M9) (list 'Lmpd (sUp 2 (sH 8 6)) (sElim '(T9) (list 'Lmpd '(La1i pZeroNat) (sElim '(q9) (list 'Lmpd '(La1i (! bkS_Lcp g g9)) (sElim '(g9) (list 'Lmpd '(La1i (! bkS_Lcp w w9)) (sElim '(w9) (list 'Lmpd '(La1i (! bkS_Lcp s s9)) (sElim '(s9) (sApp 'p4cS_fenterC (G 1) (G 3) (G 5) (G 7) (G 8) (sUp 6 '(Lsyl anr anr)) (sUp 5 '(Lsyl anr anr)) (sUp 4 '(Lsyl anr anr)) (sUp 3 '(Lsyl anr anr)) (sUp 2 'anr) (sUp 1 'anr) 'anr))))))))))))))))))))
		# After an operation the environment fits the frame: operations have `en < bk_fs`, other nodes keep `en`
		(theorem F p4cS_fopLt ((L D J M T class)) #"p4c_op0 L D J M T -> paLT (bk_en L J M T) bk_fs"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (list 'Lmpd 'Lid (sElim '(f a k) '(Lsyl anl (Lsyl anr anr))))))
		(theorem F p4cS_fop1Lt ((L D J M T class)) #"p4c_op1 L D J M T -> paLT (bk_en L J M T) bk_fs"
			(with-dummies (aux1 aux2 aux3 aux4) '(!! eex f (!! eex a (!! eex k anrl)))))
		(theorem F p4cS_fmidOp ((L D J M T class))
			#"p4c_midOk L D J M T -> bk_isOp (bk_node L J M T) -> paLT (bk_en L J M T) bk_fs"
			(let
				((no (lambda (th) `(exp (Lmpd (Lsyl ,th anr) ,(sElim '(f a k) '(sylc absurd (Lsyl bkS_notOpEff anr) (Lsyl anr anll))))))))
				`(exp
					(Lmpd anl
						(eord (eord (exp (Lsyl p4cS_fopLt anr)) ,(no 'p4cS_feff0Is))
							(eord (exp (Lsyl p4cS_fop1Lt anr)) ,(no 'p4cS_feff1Is)))))))
		(theorem F p4cS_fopEn ((L D class) (j M y set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) y -> bk_isOp (bk_node L j M y) -> paLT (bk_en L j M y) bk_fs"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))))
					(refine
						(sExps 5
							(list 'Lmpd (sApp 'p4c_kind (h 1) (h 2) (h 3) (h 4))
								(list 'eord (list 'eord (list 'exp (sApp 'p4cS_fmidOp '(Lsyl anl anr) (sUp 1 (h 5)))) (list 'syl5 'anr (sElim '(x b c) (list 'sylc 'absurd '(Lsyl bkS_notOpBr (Lsyl anl anr)) (sUp 1 (h 5)))))) (list 'exp (sApp 'bkL_endNot '(Lsyl anr anr) (list 'orld (list 'orld (sUp 1 (h 5)))))))))))))
		(theorem F p4cS_fopEn0 ((L D class) (j M set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> bk_isOp (bk_node L j M mz) -> paLT (bk_en L j M mz) bk_fs"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (sH 4 k) 'anl))) (Q '(Lsyl anr anr)))
					(let* ((glpos (list 'Lsyl 'anl (sApp 'p4cL_glEx (sApp 'p4cL_srcBlk (h 1) (h 2)) (h 3)))))
						(let*
							((wbq (list 'iand '(Lsyl anl anr) (list 'mpbird (list 'Lsyl 'word_ltCongL Q) glpos)))
								(opq (list 'mpbird (list 'Lsyl 'bkS_nisOpCong (list 'Lsyl 'bkS_nCongT Q)) (h 4))))
							(refine
								(sExps 4 (list 'Lmpd '(La1i pZeroNat) (sElim '(q) (list 'mpbid (list 'Lsyl 'word_ltCongL (list 'bkS_nenCongT Q)) (sApp 'p4cS_fopEn (h 1) (h 2) (h 3) wbq opq)))))))))))
		(theorem F p4cS_fsPS ((L D class) (j set) (bound y set))
			#"(p4c_src L D /\ word_below (bk_nb L) j) /\ pNat y -> bkS_fsP L j y -> bkS_fsP L j (ms y)"
			(mm1-proof
				(let*
					((src (sUp 3 'anll)) (wbj (sUp 3 'anlr)) (ny (sUp 3 'anr)) (Py (sUp 2 'anr))
						(lt1 (sUp 1 'anr)) (wbm '(Lsyl anl anr)) (opm '(Lsyl anr anr))
						(u (lambda (p) (sUp 1 p))) (u2 (lambda (p) (sUp 2 p))))
					(let*
						((yM
								(list 'iand (list 'Lsyl 'bkS_Tfin ny) (list 'ordSuccDown ny '(La1i (ax_mp pTheNat pSuccNat)) lt1))))
						(let*
							((OP (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (sApp 'bkS_enOpS (u ny) 'anr))) (sApp 'bkS_fsucLe '(La1i bkS_enNat) '(La1i tu40) (sApp 'p4cS_fopEn0 (u src) (u wbj) (u yM) 'anr))))
								(nm (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (u wbm)))))
							(let*
								((EQc (list 'sylc 'absurd '(Lsyl anr anl) (list 'mpbid '(Lsyl bkS_nisOpCong (Lsyl bkS_nCongM anr)) (u2 opm)))) (LTc (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (sApp 'bkS_enKeepS (u2 ny) '(Lsyl anr anl)))) (list 'Lmpd (list 'Lsyl '(!! iex m) (list 'iand (list 'iand (list 'Lsyl 'anl (u2 wbm)) 'anr) (u2 opm))) (list 'Lmpd (list 'bkS_Tsyl3 'ordTrans (u2 ny) (list 'Lsyl 'ordLtSuccSelf (u2 ny)) (u2 lt1)) (u2 Py))))))
								(let* ((NOP (list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc nm (u ny)) (list 'Lsyl 'anr (u wbm))) (list 'eord (list 'exp LTc) (list 'exp EQc))))) (with-dummies (aux1) (list 'exp (list 'exp (sElim '(m) (list 'casesd (list 'exp OP) (list 'exp NOP)))))))))))))
		(theorem F p4cS_fenS ((L D class) (j set) (X class))
			#"p4c_src L D -> word_below (bk_nb L) j -> pNat X -> bkS_fsP L j X"
			'(exp @ !! interpIndD x y bkS_fsPCong bkS_fsPCong bkS_fsPCong bkS_fsPCong (La1i bkS_fsP0)
				p4cS_fsPS))
		(theorem F p4cS_fgPS ((L D class) (j M set) (bound y set))
			#"((p4c_src L D /\ word_below (bk_nb L) j) /\ word_below (ms (bk_n L j)) M) /\ pNat y -> bkS_fgP L j M y -> bkS_fgP L j M (ms y)"
			(mm1-proof
				(let*
					((src (sUp 3 '(Lsyl anll anl))) (wbj (sUp 3 '(Lsyl anlr anl)))
						(wbM (sUp 3 '(Lsyl anr anl))) (ny (sUp 3 'anr)) (Py (sUp 2 'anr)) (lt1 (sUp 1 'anr))
						(u (lambda (p) (sUp 1 p))))
					(let*
						((yG (list 'iand (list 'Lsyl 'bkS_Tfin ny) (list 'ordSuccDown ny '(La1i pTheNat) lt1)))
							(nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbM))))
						(let*
							((OP (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (sApp 'bkS_enOpT (u nM) (u ny) 'anr))) (sApp 'bkS_fsucLe '(La1i bkS_enNat) '(La1i tu40) (sApp 'p4cS_fopEn (u src) (u wbj) (u wbM) (u yG) 'anr))))
								(TB (list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc '(Lsyl indNatCv (Lsyl anll anr)) (sUp 2 ny)) '(Lsyl anlr anr)) (list 'eord '(exp (orrd (sylc bkS_fgEI (iand (Lsyl anll (Lsyl anr anl)) anr) (Lsyl anr (Lsyl anr anl))))) (list 'exp (list 'sylc 'absurd (sUp 2 'anr) '(mpbid (Lsyl bkS_nisOpCong (Lsyl bkS_nCongT anr)) (Lsyl anr (Lsyl anr anl)))))))))
							(let*
								((NOP (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (sApp 'bkS_enKeepT (u nM) (u ny) 'anr))) (list 'Lmpd (list 'Lmpd (u 'anr) (list 'eord '(exp (orld anr)) (sElim '(t8) TB))) (list 'Lmpd (list 'bkS_Tsyl3 'ordTrans (u ny) (list 'Lsyl 'ordLtSuccSelf (u ny)) (u lt1)) (u Py))))))
								(with-dummies (aux1) (list 'exp (list 'exp (list 'exp (list 'casesd (list 'exp OP) (list 'exp NOP))))))))))))
		(theorem F p4cS_fenG ((L D class) (j M set) (X class))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> pNat X -> bkS_fgP L j M X"
			'(exp @ exp @ !! interpIndD x y bkS_fgPCong bkS_fgPCong bkS_fgPCong bkS_fgPCong
				(La1i bkS_fgP0) p4cS_fgPS))
		# At a node with an argument of table type the environment fits the frame
		(theorem F p4cS_fenOps ((L D class) (j M T set) (bound m t set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> E. m (word_below M m /\ bk_isOp (bk_node L j m mz)) \/ E. t (word_below T t /\ bk_isOp (bk_node L j M t)) -> ~ paLT bk_fs (bk_en L j M T)"
			(let*
				((g (lambda (k) (sUp 1 (sH 5 k)))) (nat (lambda (k) `(Lsyl indNatCv (Lsyl anl ,(g k)))))
					(gP
						(lambda (d)
							`(Lmpd ,d
								(Lmpd (bkS_Tsyl3 ordTrans ,(nat 4) (Lsyl anr ,(g 4)) (Lsyl ordLtSuccSelf (La1i pTheNat)))
									,(sApp 'p4cS_fenG (g 1) (g 2) (g 3) (nat 4))))))
					(S
						`(exp
							,(gP
								`(orld
									(Lmpd anr
										(Lmpd (bkS_Tsyl3 ordTrans ,(nat 3) (Lsyl anr ,(g 3)) (Lsyl ordLtSuccSelf (La1i (ax_mp pTheNat pSuccNat))))
											,(sApp 'p4cS_fenS (g 1) (g 2) (nat 3)))))))))
				(with-dummies (aux1 aux2 aux3) (sExps 5 `(Lmpd ,(sH 5 5) (eord ,S (exp ,(gP '(orrd anr)))))))))
		(theorem F p4cS_fenTab ((L D class) (j M T x e set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4c_arg L j M T x (ir_tTable ir_w64 e) -> ~ paLT bk_fs (bk_en L j M T)"
			(let*
				((g (lambda (k) (sUp 2 (sH 5 k))))
					(ops
						(lambda (or i)
							(apply sApp `(p4cS_fenOps ,@(map (lambda (k) (sUp 2 (sH 5 k))) '(1 2 3 4)) (Lsyl ,or (Lsyl (!! eximi ,i anl) anr))))))
					(P
						(sElim '(i)
							`(Lmpd (Lmpd (Lsyl anll anr) (Lsyl eal (Lsyl anrr (Lsyl anl ,(sApp 'p4cL_srcBlk (g 1) (g 2))))))
								,(sElim '(t9) (sApp 'bkS_fvtTab '(Lsyl anr anr) `(opsSym ,(sApp 'bkS_nthFun '(Lsyl anr (Lsyl anr anl)) '(Lsyl anl anr)))))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(sExps 5
						`(Lmpd (Lsyl p4cS_argTy ,(sH 5 5)) ,(sElim '(n) `(Lmpd (Lsyl anrr anr) (eord (eord (exp ,(ops 'orl 'm)) (exp ,(ops 'orr 't))) ,P))))))))
		# The arguments of a table `set` node
		(theorem F p4cS_fsetA ((L D class) (J M T x y z e k set))
			#"p4c_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_eff (ir_eSet e) (ir_l3 x y z) k -> p4c_arg L J M T x (ir_tTable ir_w64 e) /\ (p4c_arg L J M T y (ir_tWord ir_w64) /\ p4c_arg L J M T z e)"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 2 (sH 5 k)))) (F% '(Lsyl anr anl)) (A 'anr))
					(let*
						((nd9
								(list 'mEqTrd (h 5) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (list 'opsSym F%) (list 'sylc 'ir_pairEq (list 'opsSym A) '(La1i mEqId)))))))
						(let*
							((inj (list 'Lsyl 'sem_injE (list 'mEqTrd '(opsSym (Lsyl anl anr)) (sUp 3 nd9)))))
							(let*
								((F01 (list 'opsSym (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anll inj)))) (F1 (sUp 2 (list 'mEqTrd F01 (sUp 3 F%)))) (A1 (sUp 2 (list 'mEqTrd (list 'opsSym (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anlr inj))) (sUp 3 A)))))
								(let* ((ee (list 'sylc '(bkS_fhdEq ir_catS1 ir_setIsSet ir_setIsSet) F1 '(Lsyl anr anl))) (xyz (list 'Lsyl 'ir_catL3E (list 'mEqTrd '(opsSym (Lsyl anl anr)) A1)))) (let* ((FIN (list 'iand (list 'mpbid (list 'bitrd (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anll xyz)) (list 'Lsyl 'p4cSc_k_arg_5 (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'opsSym ee))))) '(Lsyl anrl anr)) (list 'iand (list 'mpbid (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anlr xyz)) '(Lsyl anl (Lsyl anrr anr))) (list 'mpbid (list 'bitrd (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anr xyz)) (list 'Lsyl 'p4cSc_k_arg_5 (list 'opsSym ee))) '(Lsyl anr (Lsyl anrr anr))))))) (let* ((NOP (lambda (th) (list 'exp (list 'sylc 'absurd (list 'Lsyl 'bkS_notOpEff (sUp 2 nd9)) (list 'Lsyl th 'anr))))) (K1 (list 'exp (list 'Lmpd '(Lsyl anl anr) (list 'eord (list 'eord (NOP 'p4cS_fopIs) (list 'exp (list 'Lmpd '(Lsyl p4cS_feffF anr) (sElim '(f1 a1 k1) (list 'Lmpd '(Lsyl anr anr) (sElimC '(e1) '(x1 y1 z1) FIN)))))) (list 'eord (NOP 'p4cS_fop1Is) (list 'exp (list 'Lmpd '(Lsyl p4cS_fstF anr) (sElim '(f1 a1 k1) (let ((other (lambda (h) `(exp (p4c_clash ,(ne h '(ir_eSet e)) (mEqTrd (Lsyl (opsSym ,F01) anl) anr) (Lsyl ,(sUp 3 F%) anl)))))) `(Lmpd (Lsyl p4cS_fstH (Lsyl anr anr)) (eord ,(other '(ir_eStore8)) ,(other '(ir_eStore64))))))))))))) (K2 (list 'syl5 'anr (sElim '(xb bb cb) (list 'sylc 'absurd '(La1i sem_neEB) (list 'mEqTrd (list 'opsSym (sUp 1 nd9)) '(Lsyl anl anr)))))) (K3 (list 'exp (sApp 'bkL_endNot '(Lsyl anr anr) (list 'orld (list 'orrd (list 'Lsyl 'bkL_isEffI (sUp 1 nd9)))))))) (refine (sExps 5 (list 'Lmpd '(La1i (ir_pairIsSet ir_catS1 ir_setIsSet)) (sElim '(f9) (list 'Lmpd '(La1i (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)))) (sElim '(a9) (list 'Lmpd (sApp 'p4c_kind (h 1) (h 2) (h 3) (h 4)) (list 'eord (list 'eord K1 K2) K3)))))))))))))))))
		# The cell overwritten by a `set` holds a value of the element type
		(theorem F p4cS_fsetCell ((L D class) (w m e vt vi set) (bound r u set))
			#"p4c_src L D -> p4c_tabs L D w m -> word_below (bk_nt (p4_old D)) r -> bk_th (p4_old D) r = vt -> bk_te (p4_old D) r = e -> paLT vi (bk_ncell (p4_old D)) -> E. u (table_cell w vt vi u /\ ir_val word_V (bk_prog L) e u)"
			(mm1-proof
				(let* ((G '(Lsyl anl anl)) (I '(Lsyl anr anl)))
					(let* ((H (lambda (k) (list 'Lsyl (sH 6 k) G))))
						(let*
							((h1vt (list 'mEqTrd '(Lsyl anll anr) (H 4)))
								(y1e (list 'mEqTrd '(Lsyl anl (Lsyl anrl anr)) (H 5))))
							(let*
								((cellvt (list 'mpbid (list 'sylc 'bkS_wCellCong (list 'Lsyl '(bi1i mSetEq) h1vt) I) '(Lsyl anlr anr))) (ival0 '(Lsyl anr (Lsyl anrl anr))))
								(let* ((PUT (list '!! 'put 'u (list 'exp (list 'iand (list 'mpbird '(Lsyl bkS_bcellX anl) (list 'Lsyl cellvt 'anr)) (list 'mpbid (list 'sylc 'ir_valCong (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl y1e 'anr)) '(Lsyl eqcom anl)) (list 'Lsyl ival0 'anr))))))) (let* ((H2 (lambda (k) (list 'Lsyl (sH 6 k) 'anl)))) (let* ((pi9 (list 'mpbird '(Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anr)) (H2 6)))) (let* ((wbI (list 'iand (sApp 'bkS_fltFin pi9 '(La1i pTheNat)) pi9))) (let* ((W (list 'Lmpd wbI (list 'Lmpd (H2 3) (list 'Lsyl 'eal (list 'Lsyl 'eal (H2 2))))))) (with-dummies (aux1 aux2 aux3) (sExps 6 (list 'Lmpd (list 'La1i '(! bkS_Lcp vi i9)) (sElim '(i9) (list 'Lmpd W (sElim '(x1 h1 y1) PUT)))))))))))))))))
		(theorem F p4cS_ftabsSet ((L D class) (w m d m2 e vt vi vz set) (bound r set))
			#"p4c_src L D -> p4c_tabs L D w m -> word_below (bk_nt (p4_old D)) r -> bk_th (p4_old D) r = vt -> bk_te (p4_old D) r = e -> paLT vi (bk_ncell (p4_old D)) -> pNat vi -> ir_val word_V (bk_prog L) e vz -> table_update w vt vi vz d -> a64_wr m (p4c_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell (p4_old D))) vi))) (p4c_enc L D e vz) m2 -> p4c_tabs L D d m2"
			(mm1-proof
				(let*
					((hs (lambda (k) (sUp 3 (sH 10 k))))
						(up3 (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anr anr))))) (R1R '(Lsyl anl anr))
						(I1VI '(Lsyl anr anr)))
					(let*
						((thr1 (list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl bkS_fatCong (Lsyl anl anr))) (hs 4)))
							(ter1
								(list 'mEqTrd '(Lsyl bkS_ffstCong (Lsyl bkS_fsndCong (Lsyl bkS_fatCong (Lsyl anl anr)))) (hs 5)))
							(YE '(Lsyl (bi2i mSetEq) anl)) (HE '(Lsyl (bi2i mSetEq) (Lsyl anl anr)))
							(XE '(Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr)))))
						(let*
							((INNER (list 'iand (list 'iand (list 'mEqTrd HE (list 'opsSym (up3 thr1))) (list 'mpbird (list 'sylc 'bkS_wCellCong '(Lsyl anl anr) (up3 (list 'Lsyl '(bi1i mSetEq) I1VI))) (list 'mpbird (list 'Lsyl 'bkS_updSame (up3 (hs 9))) '(Lsyl anl (Lsyl anr anr))))) (list 'iand (list 'iand (list 'mEqTrd YE (list 'opsSym (up3 ter1))) (list 'mpbird '(sylc ir_valCong anl (Lsyl anl (Lsyl anr anr))) (up3 (hs 8)))) (list 'mpbird (list 'bkS_frdD (list 'Lsyl 'p4cL_caCong (list 'Taddeq2d (list 'Taddeqd (list 'Lsyl 'Tmuleq1 (up3 R1R)) (up3 I1VI)))) (list 'mEqTrd '(Lsyl p4cS_fencCong (Lsyl (bi2i mSetEq) anl)) (list 'Lsyl 'p4cS_fencCongX XE))) (list 'Lsyl 'bk_wrRd (up3 (hs 10))))))))
							(let*
								((SAME (list '!! 'put 'x8 (list 'exp (list '!! 'put 'h8 (list 'exp (list '!! 'put 'y8 (list 'exp INNER))))))) (ho (lambda (k) (sUp 3 (sH 10 k)))) (ht (lambda (k) (sUp 4 (sH 10 k)))) (hu (lambda (k) (sUp 5 (sH 10 k)))) (wbr1t '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (wbi1t '(Lsyl anr (Lsyl anl anl))))
								(let* ((NOTP (list 'mtd '(Lsyl anr anl) (list 'exp (list 'iand (list 'Lmpd (list 'mEqTrd '(opsSym (Lsyl anll (Lsyl anr anl))) (list 'mEqTrd '(Lsyl (bi2i mSetEq) (Lsyl anl anr)) (list 'opsSym (hu 4)))) (list 'Lmpd (hu 3) (list 'Lsyl 'eal (list 'Lsyl 'anrl (list 'Lmpd (list 'Lsyl wbr1t 'anl) (list 'Lsyl 'eal (sTB (hu 1)))))))) '(Lsyl (bi2i mSetEq) (Lsyl anr anr)))))) (nr1 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbr1t))) (ni1 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wbi1t))) (nr (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (ht 3))))) (let* ((nX1 (list 'sylc 'pAddNat (list 'sylc 'pMulNat nr1 '(La1i pTheNat)) ni1)) (nXw (list 'sylc 'pAddNat (list 'sylc 'pMulNat nr '(La1i pTheNat)) (ht 7)))) (let* ((nC1 (list 'sylc 'pAddNat '(La1i tu40) nX1)) (nCw (list 'sylc 'pAddNat '(La1i tu40) nXw)) (u1 (lambda (p) (sUp 1 p)))) (let* ((EQc (list 'exp (list 'sylc 'absurd (u1 '(Lsyl anr anl)) (sApp 'bkS_fcellInj '(La1i pTheNat) (u1 (list 'Lsyl 'anl wbr1t)) (u1 (list 'Lsyl 'anl (ht 3))) (u1 ni1) (u1 (ht 7)) (u1 (list 'Lsyl 'anr wbi1t)) (u1 (ht 6)) (list 'wrLe_cancelD (u1 nX1) (u1 nXw) '(La1i tu40) 'anr))))) (LTc (list 'exp (sApp 'p4cS_fkeepLo (u1 (ht 1)) (u1 (ht 10)) (u1 nCw) (u1 nC1) 'anr '(Lsyl anrr (Lsyl anr anl))))) (GTc (list 'exp (sApp 'p4cS_fkeepHi (u1 (ht 1)) (u1 (ht 10)) (u1 nCw) (u1 nC1) 'anr '(Lsyl anrr (Lsyl anr anl)))))) (let* ((TR (list 'iand (list 'iand '(Lsyl anll anr) (list 'mpbird (sApp 'bkS_cellOff (ht 9) NOTP) '(Lsyl anlr anr))) (list 'iand '(Lsyl anrl anr) (list 'Lmpd (list 'sylc 'bkS_Ttri nCw nC1) (list 'eord (list 'eord EQc LTc) GTc)))))) (let* ((OTHER (list 'Lmpd (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd '(Lsyl anr (Lsyl anl anl)) (list 'Lsyl 'eal (list 'Lsyl 'eal (ho 2))))) (list '!! 'eximd 'x8 (list '!! 'eximd 'h8 (list '!! 'eximd 'y8 (list 'exp TR))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20) (sExps 10 (list '!! 'iald 'r1 (list '!! 'iald 'i1 (list 'exp (list 'exp (list 'casesd (list 'exp SAME) (list 'exp OTHER))))))))))))))))))))
		(theorem F p4cS_fworldSet ((L D class) (w m d m2 e vt vi vz set) (bound r set))
			#"p4c_src L D -> p4c_world L D w m -> word_below (bk_nt (p4_old D)) r -> bk_th (p4_old D) r = vt -> bk_te (p4_old D) r = e -> paLT vi (bk_ncell (p4_old D)) -> pNat vi -> ir_val word_V (bk_prog L) e vz -> table_update w vt vi vz d -> a64_wr m (p4c_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell (p4_old D))) vi))) (p4c_enc L D e vz) m2 -> p4c_world L D d m2"
			(let*
				((h (lambda (k) (sH 10 k))) (nr `(Lsyl indNatCv (Lsyl anl ,(h 3)))) (nX `(sylc pAddNat (sylc pMulNat ,nr (La1i pTheNat)) ,(h 7)))
					(lt (sApp 'wrW_ltAddL nX '(La1i tu40) (sApp 'bkS_fcellLt '(La1i pTheNat) `(Lsyl anl ,(h 3)) `(Lsyl anr ,(h 3)) (h 7) (h 6)))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sExps 10
					`(iand ,(apply sApp `(p4cS_ftabsSet ,(h 1) (Lsyl anl ,(h 2)) ,@(map h '(3 4 5 6 7 8 9 10))))
						,(sApp 'p4cM_memsSame (sApp 'p4cM_memsWr `(Lsyl anr ,(h 2)) (h 10) `(sylc pAddNat (La1i tu40) ,nX) lt)
							`(!! iald j8 (!! iald y8 (Lsyl table_memoryFrame ,(h 9))))))))))
		(theorem F p4cS_fvalIr ((L D class) (y0 v set)) #"p4c_val L D y0 v -> ir_val word_V (bk_prog L) y0 v"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) '(Lsyl (! bkS_fvalIr L (p4_old D) y0 v) anl)))
		(theorem F p4cS_fframeNext ((L D J class) (M T g m set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> ~ bk_isOp (bk_node L J M T) -> p4c_frame L D J M T g m -> p4c_frame L D J (bk_fwM M T) (bk_fwT T) g m"
			(let*
				((h (lambda (k) (sUp 1 (sH 4 k)))) (up2 (lambda (p) (sUp 2 p))) (nM `(Lsyl indNatCv (Lsyl anl ,(h 1)))) (nT `(Lsyl indNatCv (Lsyl anl ,(h 2))))
					(no0 `(mpbid (noteqd (Lsyl bkS_nisOpCong (Lsyl bkS_nCongT anr))) ,(h 3)))
					(keep
						(lambda (en ite ty)
							(sApp 'p4cS_frameKeep en
								`(!! iald N7
									(!! iald Y7
										(exp
											(exp
												(mpbird
													(bitrd (Lsyl p4cS_ftyCongM (Lsyl ,ite (Lsyl anr anll))) (Lsyl p4cS_ftyCongT (Lsyl ,ite (Lsyl anr anll))))
													,ty)))))
								(h 4)))))
				(sExps 4
					`(casesd
						(exp
							,(keep
								`(mEqTrd (bkS_nenCongM (Lsyl wr_iteT anr))
									(mEqTrd (bkS_nenCongT (Lsyl wr_iteT anr)) (mEqTrd ,(sApp 'bkS_enKeepS nM no0) (bkS_nenCongT (Lsyl Teqcom anr)))))
								'wr_iteT (sApp 'p4cS_tyKeepS (up2 nM) (up2 no0) '(Lsyl anr anl) '(mpbid (Lsyl p4cS_ftyCongT (Lsyl anr anll)) anr))))
						(exp
							,(keep
								`(mEqTrd (bkS_nenCongM (Lsyl wr_iteF anr)) (mEqTrd (bkS_nenCongT (Lsyl wr_iteF anr)) ,(sApp 'bkS_enKeepT nM nT (h 3))))
								'wr_iteF (sApp 'p4cS_tyKeepT (up2 nM) (up2 nT) (up2 (h 3)) '(Lsyl anr anl) 'anr)))))))
		(theorem F p4cS_fframeEff ((L D J class) (M T g m m2 set) (C X class))
			#"p4c_src L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> ~ bk_isOp (bk_node L J M T) -> p4c_frame L D J M T g m -> a64_wr m (p4c_ca L C) X m2 -> pNat C -> ~ paLT C (bk_en L J M T) -> p4c_frame L D J (bk_fwM M T) (bk_fwT T) g m2"
			(let ((h (lambda (k) (sH 8 k))))
				(sExps 8 (sApp 'p4cS_fframeNext (h 2) (h 3) (h 4) (sApp 'p4cS_frameWr (h 1) (h 6) (h 7) (h 8) (h 5))))))
		# `p4c_advSet` with the table, the stored value and the updated world given
		(theorem F p4cS_fsetB
			((bound u set) (L D class) (c0 J M T g w s m e x y z k vt vi vz m2 d set) (bound r s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_eff (ir_eSet e) (ir_l3 x y z) k -> ir_look g x vt -> ir_look g y vi -> ir_look g z vz -> paLT vi (bk_ncell (p4_old D)) -> a64_wr m (p4c_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell (p4_old D))) vi))) (p4c_enc L D e vz) m2 -> word_below (bk_nt (p4_old D)) r -> bk_th (p4_old D) r = vt -> bk_te (p4_old D) r = e -> ir_val word_V (bk_prog L) e vz -> wW word_V c64 vi -> pNat vi -> table_update w vt vi vz d -> E. u (table_cell w vt vi u /\ ir_val word_V (bk_prog L) e u) -> ~ paLT bk_fs (bk_en L J M T) -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g d s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (sH 20 k))))
					(let*
						((nX
								(list 'sylc 'pAddNat (list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 12))) '(La1i pTheNat)) (h 17))))
						(let*
							((SRC (sApp 'bkS_fnext (list 'Lsyl 'anl (h 5)) (sApp 'bkS_fsetStep (h 7) (h 8) (h 9) (h 16) (h 15) (h 19) (h 18) (h 6)) (sApp 'bkS_fnextEff (h 3) (h 4) (h 6))))
								(FR (sApp 'p4cS_fframeEff (list 'Lsyl 'anl (h 1)) (h 3) (h 4) (list 'Lsyl 'bkS_fnotOpE (h 6)) (list 'Lsyl 'anrl (h 5)) (h 11) (list 'sylc 'pAddNat '(La1i tu40) nX) (sApp 'bkS_fgeFs '(La1i tu40) nX (h 20))))
								(WD (sApp 'p4cS_fworldSet (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anrr (h 5)) (h 12) (h 13) (h 14) (h 10) (h 17) (h 15) (h 18) (h 11))))
							(with-dummies (aux1 aux2 aux3)
								(sExps 20 (list 'Lmpd SRC (list '!! 'eximd 's2 (list 'exp (list 'iand 'anr (list 'iand (list 'Lsyl FR 'anl) (list 'Lsyl WD 'anl)))))))))))))
		# Straight-line `set`: the stored cell gives the position at the next node with the updated world
		(theorem F p4c_advSet ((L D class) (c0 J M T g w s m e x y z k vt vi vz m2 set) (bound w2 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_eff (ir_eSet e) (ir_l3 x y z) k -> ir_look g x vt -> ir_look g y vi -> ir_look g z vz -> paLT vi (bk_ncell (p4_old D)) -> a64_wr m (p4c_ca L (pAdd bk_fs (pAdd (pMul (bk_tix (p4_old D) vt) (bk_ncell (p4_old D))) vi))) (p4c_enc L D e vz) m2 -> E. w2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g w2 s2 m2"
			(mm1-proof
				(let* ((h (lambda (k) (sH 11 k))) (g (lambda (k) (sUp 5 (sH 11 k)))))
					(let* ((ARGS (sApp 'p4cS_fsetA (list 'Lsyl 'anl (h 1)) (h 2) (h 3) (h 4) (h 6))))
						(let*
							((aX (list 'Lsyl 'anl ARGS)) (aY (list 'Lsyl 'anrl ARGS))
								(aZ (list 'Lsyl 'anrr ARGS)) (wbr '(Lsyl anl anr)) (thr '(Lsyl anrl anr))
								(ter '(Lsyl anrr anr)))
							(let*
								((CELL (sApp 'p4cS_fsetCell (sUp 2 (list 'Lsyl 'anl (h 1))) (sUp 2 (list 'Lsyl 'anl (list 'Lsyl 'anrr (h 5)))) (sUp 1 wbr) (sUp 1 thr) (sUp 1 ter) (sUp 2 (h 10)))) (WVI (sApp 'p4cS_fwordArg (g 5) (sUp 5 aY) (g 8))) (TIX (sApp 'p4cS_ftix (list 'Lsyl 'anl (g 1)) (sUp 4 wbr) (sUp 4 thr))))
								(let* ((IVZ (list 'mpbid (list 'sylc 'ir_valCong '(La1i eqid) (list 'sylc 'ir_lookFun (list 'Lsyl 'anl (sUp 3 'anr)) (g 9))) (list 'Lsyl 'p4cS_fvalIr (list 'Lsyl 'anrl (sUp 3 'anr))))) (WR (list 'mpbid (list 'Lsyl 'bkS_fwrCongA (list 'Lsyl 'p4cL_caCong (list 'Taddeq2d (list 'Taddeqd (list 'Lsyl 'Tmuleq1 TIX) '(La1i mEqId))))) (g 11)))) (let* ((FSETB (sApp 'p4cS_fsetB (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) (g 9) (g 10) WR (sUp 4 wbr) (sUp 4 thr) (sUp 4 ter) IVZ (list 'Lsyl '(bi2i word_W64) WVI) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WVI)) 'anr (sUp 3 CELL) (sApp 'p4cS_fenTab (list 'Lsyl 'anl (g 1)) (g 2) (g 3) (g 4) (sUp 5 aX))))) (with-dummies (aux1) (sExps 11 (list 'Lmpd (sApp 'p4cS_fgetH (h 5) aX (h 7)) (sElim '(r) (list 'Lmpd (sApp 'p4c_hereArg (sUp 1 (h 5)) (sUp 1 aZ)) (sElim '(v9) (list 'Lmpd CELL (sElim '(u9) (list 'Lmpd '(Lsyl anl anr) (sElim '(t9) (list 'Lmpd (list 'Lsyl '(! table_updateExists t9 d9 w vt vi vz) '(Lsyl anl anr)) (sElim '(d9) (list '!! 'put 'w2 (list 'exp (list 'Lmpd (list 'Lsyl FSETB 'anr) (list '!! 'eximd 's2 (list 'exp '(mpbird (Lsyl p4cSc_hereCw (Lsyl anl anl)) anr))))))))))))))))))))))))))))
