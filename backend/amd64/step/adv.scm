(define-library (backend amd64 step adv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step heap) F) backend/amd64/step/heap:)
		(prefix (only (backend amd64 step mems) F) backend/amd64/step/mems:)
		(prefix (only (backend amd64 step src) F) backend/amd64/step/src:)
		(prefix (only (backend amd64 step flow) F) backend/amd64/step/flow:)
		(prefix (only (backend amd64 step enter) F) backend/amd64/step/enter:)
		(prefix (only (backend amd64 step jump) F) backend/amd64/step/jump:)
		(prefix (only (backend amd64 block ltWord) F) backend/amd64/block/ltWord:)
		(only (backend amd64 step auto) apart)
		(only (model yair irData) ir_numSet)
		(only (model amd64 mem sem) bkM-lt)
		(only (backend amd64 block dcell) sApp sElim sExps sH sUp)
		(only (backend amd64 block flow) sNumNe sElimC))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/adv"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/heap:F)
		(import-unit F backend/amd64/step/mems:F)
		(import-unit F backend/amd64/step/src:F)
		(import-unit F backend/amd64/step/flow:F)
		(import-unit F backend/amd64/step/enter:F)
		(import-unit F backend/amd64/step/jump:F)
		(import-unit F backend/amd64/block/ltWord:F)
		(define (tag x) (if (pair? x) x (list x)))
		(define (ne a b) (apart (tag a) (tag b)))
		(define (clash a b p q) `(p4c_clash ,(ne a b) ,p ,q))
		# Values of words and of the heap handle
		(theorem F p4cS_valWd ((L D class) (y0 c set))
			#"ir_val word_V (bk_prog L) y0 c -> y0 = ir_tWord ir_w8 \/ y0 = ir_tWord ir_w64 -> p4c_val L D y0 c /\ p4c_enc L D y0 c = c"
			(let
				((one
						(lambda (wS)
							`(exp
								(iand
									(iand
										(iand
											(!! put y8
												(exp
													(!! put x8
														(exp
															(iand (iand (Lsyl (bi2i mSetEq) anrl) (Lsyl (bi2i mSetEq) anl))
																(mpbird (sylc ir_valCong anrl anl) (Lsyl anl (Lsyl anr anr))))))))
											(!! iald w9
												(!! iald e9
													(exp (sylc absurd (Lsyl (bkS_fhd ir_czIsSet ir_catS3 ,wS ir_catPS ,(sNumNe 0 3)) (Lsyl anr anl)) anr)))))
										(!! iald w9
											(exp (sylc absurd (Lsyl (bkS_fhd ir_czIsSet ir_catS2 ,wS ir_setIsSet ,(sNumNe 0 2)) (Lsyl anr anl)) anr))))
									(mEqTrd (Lsyl p4cS_fencCong anr) (La1i (p4cS_encWord ,wS))))))))
				(with-dummies (aux1 aux2) `(eord ,(one 'ir_catS1) ,(one 'ir_catS2)))))
		(theorem F p4cS_fvalW8 ((L D class) (v set)) #"p4c_val L D (ir_tWord ir_w8) v -> word_below word_mod8 v"
			(with-dummies (aux1 aux2 aux3)
				`(Lmpd (Lsyl anl anl)
					,(sElim '(y9 x9)
						'(sylib word_W8
							(mpbid (Lsyl ir_valW8 (Lsyl anll anr)) (mpbid (sylc ir_valCong (La1i eqid) (Lsyl (bi1i mSetEq) (Lsyl anlr anr))) (Lsyl anr anr))))))))
		(theorem F p4cS_fvalSt ((L D class) (f v set)) #"p4c_store f -> p4c_val L D (p4c_stTy f) v -> p4cM_val f v"
			(let ((at (lambda (ty val) `(iand anr (Lsyl (iand (Lsyl indNatCv anl) anr) (Lsyl ,val (mpbid (Lsyl p4cS_fvalCong (Lsyl ,ty anr)) anlr)))))))
				`(exp (Lmpd anl (eord (exp (orld ,(at '(Lsyl wr_iteF (Lsyl p4c_wide8 orr)) 'p4cS_fvalW8))) (exp (orrd ,(at '(Lsyl wr_iteT orr) 'p4cS_fvalW64))))))))
		(theorem F p4cS_fargVal ((L D class) (c0 set) (J M T Y class) (g w s m x va set))
			#"p4c_here L D c0 J M T g w s m -> p4c_arg L J M T x Y -> ir_look g x va -> p4c_val L D Y va"
			(sExps 3
				`(Lmpd ,(sApp 'p4c_hereArg (sH 3 1) (sH 3 2))
					,(sElim '(v9)
						`(mpbid (Lsyl p4cS_jValC (Lsyl (bi2i mSetEq) (sylc ir_lookFun (Lsyl anl anr) (Lsyl ,(sH 3 3) anl)))) (Lsyl anrl anr))))))
		(theorem F p4cS_dirVal ((L D class) (c0 set) (J M T class) (g w s m x vm i set))
			#"p4c_src L D -> p4c_here L D c0 J M T g w s m -> p4c_direct L D J M T x i -> ir_look g x vm -> vm = fe_hM"
			(with-dummies (aux1 aux2 aux3)
				(sExps 4
					`(Lmpd (La1i ir_catS2)
						,(sElim '(w1)
							`(Lmpd (Lmpd (sylc ir_pairEq (La1i mEqId) (opsSym anr)) (Lsyl (!! eal w1) (Lsyl anr (Lsyl ,(sApp 'p4cS_fargVal (sH 4 2) `(Lsyl p4cS_dirArg ,(sH 4 3)) (sH 4 4)) anl))))
								,(sElim '(r1) `(mEqTrd (opsSym (Lsyl anr anr)) (sylc p4cH_handle (Lsyl p4cL_srcHeaps ,(sUp 2 (sH 4 1))) (Lsyl anl anr))))))))))
		# An operation with a word result `c`, stored in the next frame cell
		(def F local p4cS_fwTy ((f y0 set)) wff
			#"(f = ir_fLoad8 \/ f = ir_fTrunc8) /\ y0 = ir_tWord ir_w8 \/ (f = ir_fZext8 \/ f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fLoad64) /\ y0 = ir_tWord ir_w64")
		(theorem F p4cS_fadvWd ((L D class) (c0 J M T g w s m f a k m2 set) (bound c y0 g2 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fstepX L (bk_node L J M T) g w s k c -> p4cS_fwTy f y0 /\ ir_val word_V (bk_prog L) y0 c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let* ((h (lambda (k) (sH 9 k))) (v `(sylc p4cS_valWd (Lsyl anr ,(h 8)) (Lsyl (orim anr anr) (Lsyl anl ,(h 8))))))
				(with-dummies ()
					(sExps 9
						(sApp 'p4cS_fadvV (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)
							`(Lsyl (!! iex y0)
								(iand (sylc (!! p4cS_fresN h1) ,(h 5) (Lsyl (orim Lid orl) (Lsyl anl ,(h 8))))
									(iand (Lsyl anl ,v) (mpbird (Lsyl bkS_fwrCongX (Lsyl anr ,v)) ,(h 9))))))))))
		# The argument types of the byte operations
		(theorem F p4cS_fargUn ((L D J M T class) (f a x set))
			#"p4cS_fnewC L D J M T f a -> p4c_unary f -> a = ir_l1 x -> (f = ir_fZext8 /\ p4c_arg L J M T x (ir_tWord ir_w8)) \/ ((f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8) /\ p4c_arg L J M T x (ir_tWord ir_w64))"
			(let
				((no
						(lambda (a u eq)
							(let ((c (lambda (b) `(exp (p4c_clash ,(ne b a) anr (Lsyl ,eq anl))))))
								`(Lmpd (Lsyl anlr ,u) (eord (eord (eord ,(c 'ir_fShr32) ,(c 'ir_fShl32)) ,(c 'ir_fZext8)) ,(c 'ir_fTrunc8))))))
					(arg
						(lambda (or)
							(sElimC '() '(x1)
								`(,or (iand (Lsyl anr anl) (mpbid (Lsyl p4cS_fargCong (Lsyl ir_catL1E (mEqTrd (opsSym (Lsyl anl anr)) (Lsyl anr anll)))) (Lsyl anr anr))))))))
				(with-dummies (aux1 aux2)
					(sExps 3
						`(Lmpd ,(sH 3 1)
							(eord (eord (eord ,(sElim '(h1) (no '(ir_fMem h1) 'anl '(Lsyl anll anr))) ,(arg 'orrd)) ,(arg 'orld))
								(exp (Lmpd (Lsyl anl anr) (eord (exp ,(no 'ir_fLoad8 '(Lsyl anl anl) 'anr)) (exp ,(no 'ir_fLoad64 '(Lsyl anl anl) 'anr)))))))))))
		(theorem F p4cS_fargLoad ((L D J M T class) (f a x y set))
			#"p4cS_fnewC L D J M T f a -> p4c_load f -> a = ir_l2 x y -> p4c_arg L J M T y (ir_tWord ir_w64)"
				(with-dummies (aux1)
					(sExps 3
						`(Lmpd ,(sH 3 1)
							(eord
								(exp (sylc absurd (Lsyl p4cL_loadNotOther (Lsyl anlr anl)) (Lsyl (orim (orim (!! eximi h1 anll) anl) anl) anr)))
								,(sElimC '() '(x1 y1)
									`(mpbid (Lsyl p4cS_fargCong (Lsyl anr (Lsyl ir_catL2E (mEqTrd (opsSym (Lsyl anl anr)) (Lsyl anr anll))))) (Lsyl anrr anr))))))))
		(theorem F p4cS_fargStore ((L D J M T class) (f a x y z set))
			#"p4cS_fstC L D J M T f a -> a = ir_l3 x y z -> p4c_arg L J M T y (ir_tWord ir_w64) /\ p4c_arg L J M T z (p4c_stTy f)"
			(let ((e '(Lsyl ir_catL3E (mEqTrd (opsSym (Lsyl anl anr)) (Lsyl anr anl)))))
				(with-dummies ()
					`(exp
						(Lmpd (Lsyl anr anl)
							,(sElim '(x1 y1 z1)
								`(iand (mpbid (Lsyl p4cS_fargCong (Lsyl anlr ,e)) (Lsyl anl (Lsyl anrr anr)))
									(mpbid (Lsyl p4cS_fargCong (Lsyl anr ,e)) (Lsyl anr (Lsyl anrr anr))))))))))
		# The results of the conversions
		(theorem F p4cS_opF ((V P F G Q X class)) #"F = G -> (fer_op V P F Q X <-> fer_op V P G Q X)"
			(with-dummies (aux1 aux2 aux3) '(aleqd (aleqd (imeq1d (Lsyl ir_eqeq2 Lid))))))
		(def F local p4cS_uTy ((f v set)) wff
			#"(f = ir_fZext8 /\ word_below word_mod8 v) \/ ((f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8) /\ word_below word_mod64 v)")
		(def F local p4cS_uVal ((P class) (f c set) (dummy y0 set)) wff #"E. y0 (p4cS_fwTy f y0 /\ ir_val word_V P y0 c)")
		(def F local p4cS_uRes ((P class) (f v w set) (R class) (dummy c set)) wff
			#"E. c (c = R /\ (fer_op word_V P f (ir_l2 v w) c /\ p4cS_uVal P f c))")
		(theorem F p4cS_uW64 ((f v set) (A class) (n #"~ ir_fZext8 = A")) #"p4cS_uTy f v /\ f = A -> word_below word_mod64 v"
			'(Lmpd anl (eord (exp (p4c_clash n (Lsyl anl anr) anlr)) (exp anrr))))
		(theorem F p4cS_uW8 ((f v set)) #"p4cS_uTy f v /\ f = ir_fZext8 -> word_below word_mod8 v"
			(let ((c (lambda (b) `(exp ,(clash b 'ir_fZext8 'anr '(Lsyl anr anll))))))
				`(Lmpd anl (eord (exp anrr) (exp (Lmpd (Lsyl anl anr) (eord (eord ,(c 'ir_fShr32) ,(c 'ir_fShl32)) ,(c 'ir_fTrunc8))))))))
		# `uRes` from the result `c`: its equation, its operation, its type, the width's set proof and value lemma, and its word
		(define (u-body eq op ty wS val word)
			`(iand ,eq
				(iand ,op
					(Lmpd (La1i (ir_pairIsSet ir_czIsSet ,wS)) (!! eximd y0 (exp (iand ,ty (mpbird (Lsyl ,val anr) (Lsyl ,word anl)))))))))
		(define (u-fin . xs) `(Lsyl (!! iex c) ,(apply u-body xs)))
		(theorem F p4cS_uShr ((P R class) (f v w v1 q1 set))
			#"f = ir_fShr32 /\ word_below word_mod64 v -> pNat R -> (v1 = v /\ q1 = R) /\ word_div v1 u100000000 q1 -> p4cS_uRes P f v w R"
			(sExps 3
				`(Lmpd (Lsyl cv_shrEx (sylibr word_W64 (Lsyl anr ,(sH 3 1))))
					,(sElim '(c)
						(let*
							((D '(mpbid (Lsyl word_divCong (Lsyl anll anlr)) (Lsyl anr anlr))) (nq '(mpbird (Lsyl bNatCong (Lsyl anlr anlr)) (Lsyl anr anll)))
								(uq (sApp '(p4cB_divUniq tu100000000) '(cv_natW (Lsyl anlr anr)) nq '(Lsyl anr anr) D)))
							(u-fin `(mEqTrd ,uq (Lsyl anlr anlr)) `(mpbird (Lsyl p4cS_opF (Lsyl anl (Lsyl anll anl))) (Lsyl p4cB_opShr anr))
								'(orrd (iand (orld (orld (orrd (Lsyl anl (Lsyl anll (Lsyl anl anl)))))) anr)) 'ir_catS2 'ir_valW64 '(Lsyl anlr anr)))))))
		(theorem F p4cS_uShl ((P R class) (f v w set))
			#"f = ir_fShl32 /\ word_below word_mod64 v -> pNat R -> R = a64_wrap (pMul v u100000000) -> p4cS_uRes P f v w R"
			(sExps 3
				`(Lmpd (Lsyl cv_shlEx (sylibr word_W64 (Lsyl anr anll)))
					,(sElim '(c)
						(let
							((rem '(bkU_wrapRem (sylc pMulNat (Lsyl indNatCv (Lsyl anl (Lsyl anr (Lsyl anl anll)))) (La1i tu100000000)) (opsSym (Lsyl anr anl)))))
							(u-fin `(word_uniqueD (La1i word_mod64Nat) (cv_natW (Lsyl anlr anr)) (Lsyl anlr anl) (Lsyl anr anr) ,rem)
								'(mpbird (Lsyl p4cS_opF (Lsyl anl (Lsyl anll anl))) (Lsyl p4cB_opShl anr))
								'(orrd (iand (orld (orrd (Lsyl anl (Lsyl anll (Lsyl anl anl))))) anr)) 'ir_catS2 'ir_valW64 '(Lsyl anlr anr)))))))
		(theorem F p4cS_uTrunc ((P R class) (f v w set))
			#"f = ir_fTrunc8 /\ word_below word_mod64 v -> R = wr_lo v -> p4cS_uRes P f v w R"
			(let* ((wV '(Lsyl anr anll)) (lo `(Lsyl wrLe_lo (Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))))
				(sExps 2
					`(Lmpd (Lsyl anl ,lo)
						,(sElim '(c)
							(let*
								((rem `(mpbird (Lsyl word_remCongR (Lsyl anr anr)) (Lsyl anr (Lsyl ,lo anl))))
									(wc `(sylibr word_W8 (iand (Lsyl anl anr) (Lsyl anl ,rem)))))
								(u-fin '(mEqTrd (Lsyl anr anr) (opsSym (Lsyl anr anl)))
									`(mpbird (Lsyl p4cS_opF (Lsyl anl anll)) (Lsyl p4cB_opTrunc (iand (iand (sylibr word_W64 ,wV) ,wc) ,rem)))
									'(orld (iand (orrd (Lsyl anl (Lsyl anll anl))) anr)) 'ir_catS1 'ir_valW8 wc)))))))
		(theorem F p4cS_uZext ((P R class) (f v w set))
			#"f = ir_fZext8 /\ word_below word_mod8 v -> R = wr_lo v -> p4cS_uRes P f v w R"
			(let* ((E '(Lsyl (bi2i mSetEq) anl)) (wb '(Lsyl anr (Lsyl anl anr))) (N `(Lsyl indNatCv (Lsyl anl ,wb))) (B `(Lsyl anr ,wb)))
				`(exp
					(!! put c
						(exp
							,(u-body
								`(mEqTrd ,E (opsSym (mEqTrd (Lsyl anr anr) (Lsyl wrLe_loEq (iand ,N (word_remSelfD ,N (La1i word_mod8Nat) ,B))))))
								`(mpbird (Lsyl p4cS_opF (Lsyl anl (Lsyl anl anr)))
									(mpbird (Lsyl fem_opCongX ,E) ,(sApp 'fem_opZext N B)))
								'(orrd (iand (orld (orld (orld (Lsyl anl (Lsyl anl (Lsyl anr anl)))))) anr)) 'ir_catS2 'ir_valW64
								`(mpbird (Lsyl wWCong anl)
									(sylibr word_W64
										(iand (Lsyl anl ,wb)
											(bkS_Tsyl3 ordTrans ,N ,B (La1i ,(bkM-lt 256 18446744073709551616))))))))))))
		(theorem F p4cS_uAll ((P R class) (f v w set))
			#"p4cS_uTy f v -> pNat R -> p4c_ures f v R -> p4cS_uRes P f v w R"
			(let
				((w1 (lambda (a F%) `(iand ,F% (Lsyl (p4cS_uW64 ,(ne 'ir_fZext8 a)) (iand (Lsyl anll anll) ,F%)))))
					(w (lambda (a F%) `(iand ,F% (Lsyl (p4cS_uW64 ,(ne 'ir_fZext8 a)) (iand (Lsyl anll anl) ,F%))))))
				(with-dummies ()
					(sExps 3
						`(Lmpd ,(sH 3 3)
							(eord (eord ,(sElimC '() '(v1 q1) (sApp 'p4cS_uShr (w1 'ir_fShr32 '(Lsyl anr anl)) '(Lsyl anlr anll) 'anr))
									(exp ,(sApp 'p4cS_uShl (w 'ir_fShl32 '(Lsyl anl anr)) '(Lsyl anlr anl) '(Lsyl anr anr))))
								(impd
									(eord (exp (exp (sylc p4cS_uZext (iand anlr (Lsyl p4cS_uW8 (iand (Lsyl anll anll) anlr))) anr)))
										(exp (exp (sylc p4cS_uTrunc (iand anlr (Lsyl (p4cS_uW64 ,(ne 'ir_fZext8 'ir_fTrunc8)) (iand (Lsyl anll anll) anlr))) anr)))))))))))
		(define (base p) `(Lsyl ,p ,(sH 5 1)))
		(define (src-step node) `(!! iald z9 (!! iald n9 (!! iald t9 ,(sExps 5 node)))))
		(theorem F p4cS_funNew ((f set)) #"p4c_unary f -> p4cS_fnew f"
			(with-dummies (aux1)
				'(Lsyl orr (eori (eori (eori (Lsyl orl (Lsyl orl (Lsyl orl orl))) (Lsyl orl (Lsyl orl (Lsyl orl orr)))) (Lsyl orl orr)) (Lsyl orl (Lsyl orl orr))))))
		# Past `shr32`, `shl32`, `zext8`, `trunc8`
		(theorem F p4c_advUn ((L D class) (c0 J M T g w s m f x k v m2 set) (R class) (bound g2 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l1 x) k -> p4c_unary f -> ir_look g x v -> pNat R -> p4c_ures f v R -> a64_wr m (p4c_ca L (bk_en L J M T)) R m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let*
				((h (lambda (n k) (sUp n (sH 11 k))))
					(nd (lambda (n) `(mEqTrd ,(h (+ n 1) 6) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym ,(sUp n 'anr)) (La1i mEqId)))))))
					(ok
						(lambda (n)
							(sApp 'p4cS_fokN `(Lsyl anl ,(h (+ n 1) 1)) (h (+ n 1) 2) (h (+ n 1) 3) (h (+ n 1) 4) (nd n) `(Lsyl p4cS_funNew ,(h (+ n 1) 7)))))
					(arg (lambda (n) (sApp 'p4cS_fargUn `(Lsyl anr ,(ok n)) (h (+ n 1) 7) (sUp n 'anr))))
					(val (lambda (th) `(exp (iand (Lsyl anl anr) (Lsyl ,th ,(sApp 'p4cS_fargVal (h 2 5) '(Lsyl anr anr) (h 2 8))))))))
				(with-dummies (aux1 aux2 aux3) (sExps 11
					`(Lmpd (La1i ir_catL1S)
						,(sElim '(a)
							`(Lmpd ,(sApp '(! p4cS_uAll (bk_prog L) R f v w) `(Lmpd ,(arg 0) (eord (syl6 orl ,(val 'p4cS_fvalW8)) (syl6 orr ,(val 'p4cS_fvalW64)))) (h 1 9) (h 1 10))
								,(sElim '(c)
									`(Lmpd (Lsyl anr (Lsyl anr anr))
										,(sElim '(y0)
											(sApp 'p4cS_fadvWd (h 3 1) (h 3 3) (h 3 4) (h 3 5) (nd 2) `(Lsyl anl ,(ok 2))
												(src-step
													(sApp '(p4cB_node1 ir_setIsSet) (base '(Lsyl anl (Lsyl anr (Lsyl anr anl)))) (sH 5 2) (sH 5 3) (base (h 3 8)) `(mEqTrd ,(sH 5 4) ,(base (h 3 6))) (sH 5 5)))
												'anr `(mpbird (Lsyl bkS_fwrCongX (Lsyl anl (Lsyl anr anl))) ,(h 3 11)))))))))))))
		# What a load gives is a word of its result type
		(def F local p4cS_ldRes ((P class) (f va w set) (R class) (dummy c set)) wff
			#"E. c (c = R /\ (fer_op word_V P f (ir_l3 va fe_hM w) c /\ p4cS_uVal P f c))")
		(theorem F p4cS_loadedRes ((P R class) (f va w set))
			#"p4c_loaded P f va R w -> word_below word_mod64 va -> p4cS_ldRes P f va w R"
			(let*
				((va '(Lsyl anr anll)) (F% '(Lsyl anl (Lsyl anr anl))) (X '(Lsyl anr (Lsyl anr anl))) (eq '(Lsyl anr anr))
					(by (lambda (nat p) `(exp (Lmpd ,nat ,(sElim '(c) p)))))
					(word (lambda (th w) `(sylibr ,th (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL ,eq) (Lsyl anr ,w)))))))
				(sExps 2
					`(Lmpd ,(sH 2 1)
						(eord
							,(by '(Lsyl anl (Lsyl fem_hbOct (Lsyl anr anr)))
								(u-fin eq
									`(mpbird (Lsyl p4cS_opF ,F%)
										,(sApp 'fem_opLoad `(mpbird (Lsyl fem_hbCongB ,eq) ,X) `(Lsyl indNatCv (Lsyl anl ,va)) `(Lsyl anr ,va)))
									`(orld (iand (orld (Lsyl ,F% anl)) anr)) 'ir_catS1 'ir_valW8 (word 'word_W8 `(Lsyl fem_hbOct ,X))))
							,(by '(Lsyl anl (Lsyl anl (Lsyl anr anr)))
								(u-fin eq
									`(mpbird (Lsyl p4cS_opF ,F%) (mpbird (Lsyl fem_opCongX ,eq) (Lsyl anr ,X)))
									`(orrd (iand (orrd (Lsyl ,F% anl)) anr)) 'ir_catS2 'ir_valW64 (word 'word_W64 `(Lsyl anl ,X)))))))))
		# Past a load
		(theorem F p4c_advLoad ((L D class) (c0 J M T g w s m f a k x y i vm va m2 set) (R class) (bound g2 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> p4c_load f -> a = ir_l2 x y -> p4c_direct L D J M T x i -> ir_look g x vm -> ir_look g y va -> p4c_loaded (bk_prog L) f va R w -> a64_wr m (p4c_ca L (bk_en L J M T)) R m2 -> E. g2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let*
				((h (lambda (n k) (sUp n (sH 13 k)))) (id '(La1i mEqId))
					(nd (lambda (n) `(mEqTrd ,(h n 6) (sylc ir_pairEq ,id (sylc ir_pairEq ,id (sylc ir_pairEq ,(h n 8) ,id))))))
					(ok (lambda (n) (sApp 'p4cS_fokN `(Lsyl anl ,(h n 1)) (h n 2) (h n 3) (h n 4) (h n 6) `(Lsyl orr (Lsyl orr ,(h n 7))))))
					(vy (sApp 'p4cS_fwordArg (h 0 5) (sApp 'p4cS_fargLoad `(Lsyl anr ,(ok 0)) (h 0 7) (h 0 8)) (h 0 11)))
					(op
						`(mpbid (Lsyl fem_opCongQ (sylc ir_pairEq ,id (sylc ir_pairEq (opsSym ,(sApp 'p4cS_dirVal `(Lsyl anl ,(h 2 1)) (h 2 5) (h 2 9) (h 2 10))) ,id)))
							(Lsyl anl (Lsyl anr (Lsyl anr anl))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5)
					(sExps 13
						`(Lmpd (sylc p4cS_loadedRes ,(h 0 12) ,vy)
							,(sElim '(c)
								`(Lmpd (Lsyl anr (Lsyl anr anr))
									,(sElim '(y0)
										(sApp 'p4cS_fadvWd (h 2 1) (h 2 3) (h 2 4) (h 2 5) (h 2 6) `(Lsyl anl ,(ok 2))
											(src-step
												(sApp '(p4cB_node2 ir_setIsSet) (base op) (sH 5 2) (sH 5 3) (base (h 2 10)) (base (h 2 11))
													`(mEqTrd ,(sH 5 4) ,(base (nd 2))) (sH 5 5)))
											'anr `(mpbird (Lsyl bkS_fwrCongX (Lsyl anl (Lsyl anr anl))) ,(h 2 13)))))))))))
		# At a store on memory
		(theorem F p4cS_fstOk ((L D class) (J M T f a k set))
			#"p4c_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_eff f a k -> p4c_store f -> p4cS_fstC L D J M T f a"
			(let*
				((h (lambda (n k) (sUp n (sH 6 k)))) (no (lambda (th) `(exp (sylc absurd (Lsyl bkS_notOpEff ,(h 2 5)) (Lsyl ,th anr)))))
					(inj `(Lsyl sem_injE (mEqTrd (opsSym ,(h 3 5)) (Lsyl anl anr))))
					(set-not (lambda (b) `(exp ,(clash '(ir_eSet e1) b '(Lsyl (Lsyl anl anr) anl)
									`(mEqTrd (Lsyl (Lsyl (Lsyl (bi2i mSetEq) (Lsyl anll ,inj)) anl) anl) anr))))))
				(with-dummies (aux1 aux2 aux3)
					(sExps 6
						`(Lmpd ,(sApp 'p4c_kind (h 0 1) (h 0 2) (h 0 3) (h 0 4))
							(eord
								(eord
									(exp
										(Lmpd (Lsyl anl anr)
											(eord
												(eord ,(no 'p4cS_fopIs)
													(exp
														(Lmpd (Lsyl p4cS_feffF anr)
															,(sElim '(f1 a1 k1)
																`(Lmpd (Lsyl anr anr)
																	,(sElim '(e1)
																		`(Lmpd (Lsyl ,(h 3 6) anl)
																			(eord ,(set-not 'ir_eStore8) ,(set-not 'ir_eStore64)))))))))
												(eord ,(no 'p4cS_fop1Is) (exp (sylc p4cS_fstE anr ,(h 2 5)))))))
									(syl5 anr ,(sElim '(x1 b1 c1) `(sylc absurd (La1i sem_neEB) (mEqTrd (opsSym ,(h 1 5)) (Lsyl anl anr))))))
								(exp ,(sApp 'bkL_endNot '(Lsyl anr anr) `(orld (orrd (Lsyl bkL_isEffI ,(h 1 5))))))))))))
		# A store leaves the frame and the tables
		(theorem F p4cS_fframeLow ((L D J M T R class) (g m m2 set))
			#"p4cM_low m m2 (p4_hstart (p4c_total L) D R) -> ~ paLT bk_fs (bk_en L J M T) -> p4c_frame L D J M T g m -> p4c_frame L D J M T g m2"
			(let*
				((en '(La1i bkS_enNat)) (ni '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))) (lt '(Lsyl anr (Lsyl anr anl))) (ns '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))
					(xe (sApp 'p4c_xaCell '(Lsyl indNatCv (Lsyl anl (Lsyl anr anll))) '(Lsyl indNatCv anrl) '(Lsyl anl anrr))) (cg `(bkS_frdD ,xe (La1i mEqId)))
					(keep
						`(exp
							(Lmpd ,(sApp 'bkS_fslot en ni lt)
								,(sElim '(s)
									`(mpbird ,cg
										,(sApp 'p4cM_lowCell (sUp 2 (sH 4 1)) `(mpbid ,cg (Lsyl anr anl)) '(Lsyl indNatCv anrl)
											(sApp 'p4cS_fcellLt '(Lsyl indNatCv anrl) (sApp 'bkS_fltLe '(Lsyl indNatCv anrl) en '(La1i tu40) '(Lsyl anr anrr) (sUp 2 (sH 4 2)))))))))))
				(with-dummies ()
					(sExps 3
						`(Lmpd ,(sH 3 3)
							(!! alimd i (bkS_fim1 (!! eximd x (!! eximd y (anim2d (anim2d ,keep)))))))))))
		(theorem F p4cS_ftabsLow ((L D R class) (w d m m2 set))
			#"p4cM_low m m2 (p4_hstart (p4c_total L) D R) -> fem_tsame w d -> p4c_tabs L D w m -> p4c_tabs L D d m2"
			(let*
				((r '(Lsyl anlr anl)) (i '(Lsyl anr anl)) (nx `(sylc pAddNat (sylc pMulNat (Lsyl indNatCv (Lsyl anl ,r)) (La1i pTheNat)) (Lsyl indNatCv (Lsyl anl ,i)))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(sExps 3
						`(Lmpd ,(sH 3 3)
							(!! alimd r
								(!! alimd i
									(bkS_fim2
										(!! eximd x
											(!! eximd h
												(!! eximd y
													(exp
														(iand (iand (Lsyl anll anr) (mpbird (Lsyl fem_tsCell ,(sUp 1 '(Lsyl anr (Lsyl anl anll)))) (Lsyl anlr anr)))
															(iand (Lsyl anrl anr)
																,(sApp 'p4cM_lowCell (sUp 1 '(Lsyl anl (Lsyl anl anll))) '(Lsyl anrr anr) `(sylc pAddNat (La1i tu40) ,nx)
																	(sApp 'wrW_ltAddL nx '(La1i tu40)
																		(sApp 'bkS_fcellLt '(La1i pTheNat) `(Lsyl anl ,r) `(Lsyl anr ,r) `(Lsyl indNatCv (Lsyl anl ,i)) `(Lsyl anr ,i))))))))))))))))))
		(theorem F p4cS_fnextEff ((L J class) (M T f a k set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_eff f a k -> bk_node L J (bk_fwM M T) (bk_fwT T) = k"
			(let*
				((h (lambda (k) (sUp 1 (sH 3 k)))) (nM `(Lsyl indNatCv (Lsyl anl ,(h 1))))
					(at (lambda (ite p) `(exp (mEqTrd (Lsyl bkS_nCongM (Lsyl ,ite anr)) (mEqTrd (Lsyl bkS_nCongT (Lsyl ,ite anr)) ,p))))))
				(sExps 3
					`(casesd ,(at 'wr_iteT (sApp 'bkS_nodeNextS nM `(orrd (mEqTrd (Lsyl bkS_nCongT (Lsyl Teqcom anr)) ,(h 3)))))
						,(at 'wr_iteF (sApp 'bkS_nodeNextT nM `(Lsyl indNatCv (Lsyl anl ,(h 2))) `(orrd ,(h 3))))))))
		(theorem F p4cS_fenDir ((L D class) (j M T x r set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4c_direct L D j M T x r -> ~ paLT bk_fs (bk_en L j M T)"
			(let ((re (lambda (v cong) `(Lsyl (!! p4cS_fcbv i ,v (aneqd (Lsyl bkS_sbelowCong Lid) (Lsyl bkS_nisOpCong (Lsyl ,cong (bi2i mSetEq))))) (!! eximi i anl)))))
			(with-dummies ()
				(sExps 5
					`(Lmpd (Lsyl anr ,(sH 5 5))
						,(sElim '(h1 k1)
							`(Lmpd (Lsyl anr anr)
								,(sElim '(n)
									(apply sApp
										`((!! p4cS_fenOps m t) ,@(map (lambda (k) (sUp 2 (sH 5 k))) '(1 2 3 4))
											(Lsyl (orim ,(re 'm 'bkS_nCongM) ,(re 't 'bkS_nCongT)) (Lsyl anrr anr))))))))))))
		(theorem F p4cS_fsok ((L D P E B class) (w m i set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) i -> pNat E -> paLT E (p4_hlen D i) -> pNat B /\ paLT B word_mod8 -> fem_sok P B E w"
			(let ((h (lambda (k) (sUp 1 (sH 6 k)))))
				(sExps 6
					`(Lmpd (La1i (! bkS_Lcp i r1))
						,(sElim '(r1)
							(sApp '(!! p4cM_sok r1) (h 1) (h 2) `(mpbird (Lsyl bkS_sbelowCong anr) ,(h 3)) (h 4)
								`(mpbird (Lsyl ordLtCongR (Lsyl p4_hlenCong (Lsyl (bi2i mSetEq) anr))) ,(h 5)) (h 6)))))))
		(theorem F p4cS_fcan ((L D P E X class) (f w m i set))
			#"p4c_store f -> p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) i -> pNat E -> paLT E (p4c_lim f (p4_hlen D i)) -> p4cM_val f X -> p4cM_can f P X E w"
			(let ((h (lambda (k) (sUp 1 (sH 7 k)))))
				(sExps 7
					`(Lmpd (La1i (! bkS_Lcp i r1))
						,(sElim '(r1)
							(sApp '(!! p4cM_canI r1) (h 1) (h 2) (h 3) `(mpbird (Lsyl bkS_sbelowCong anr) ,(h 4)) (h 5)
								`(mpbird (Lsyl ordLtCongR (Lsyl p4cL_limZ (Lsyl p4_hlenCong (Lsyl (bi2i mSetEq) anr)))) ,(h 6)) (h 7)))))))
		# Past a store
		(theorem F p4c_advStore ((L D class) (c0 J M T g w s m f a k x y z i vm va u m2 set) (bound w2 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_eff f a k -> p4c_store f -> a = ir_l3 x y z -> p4c_direct L D J M T x i -> ir_look g x vm -> ir_look g y va -> ir_look g z u -> paLT va (p4c_lim f (p4_hlen D i)) -> p4cM_wr f m (pAdd (p4c_ha L D i) va) u m2 -> E. w2 E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g w2 s2 m2"
			(let*
				((h (lambda (n k) (sUp n (sH 14 k)))) (id '(La1i mEqId)) (src (lambda (n) `(Lsyl anl ,(h n 1)))) (here (lambda (n p) `(Lsyl ,p ,(h n 5))))
					(nd (lambda (n) `(mEqTrd ,(h n 6) (sylc ir_pairEq ,id (sylc ir_pairEq ,id (sylc ir_pairEq ,(h n 8) ,id))))))
					(args (lambda (n) (sApp 'p4cS_fargStore (sApp 'p4cS_fstOk (src n) (h n 2) (h n 3) (h n 4) (h n 6) (h n 7)) (h n 8))))
					(vy (lambda (n) (sApp 'p4cS_fwordArg (h n 5) `(Lsyl anl ,(args n)) (h n 11))))
					(ny (lambda (n) `(Lsyl indNatCv (Lsyl anl ,(vy n)))))
					(vz (lambda (n) (sApp 'p4cS_fvalSt (h n 7) (sApp 'p4cS_fargVal (h n 5) `(Lsyl anr ,(args n)) (h n 12)))))
					(wb (lambda (n) `(Lsyl anl ,(h n 9)))) (mems (lambda (n) (here n '(Lsyl anr (Lsyl anr anr)))))
					(can (lambda (n) (sApp '(! p4cS_fcan L D (bk_prog L) va u f w m i) (h n 7) (h n 1) (mems n) (wb n) (ny n) (h n 13) (vz n))))
					(low (sApp 'p4cM_wrLows (h 1 7) (ny 1) (h 1 14)))
					(en (sApp 'p4cS_fenDir (src 1) (h 1 2) (h 1 3) (h 1 4) (h 1 9)))
					(node (sApp 'bkS_fnext (here 1 'anl)
							(src-step
								(sApp '(p4cB_nodeEff ir_setIsSet) (base (sApp 'p4cB_doesSt (h 1 7) (can 1) 'anr)) (base (sApp 'p4cS_dirVal (src 1) (h 1 5) (h 1 9) (h 1 10)))
									(sH 5 2) (sH 5 3) (base (h 1 10)) (base (h 1 11)) (base (h 1 12)) `(mEqTrd ,(sH 5 4) ,(base (nd 1))) (sH 5 5)))
							(sApp 'p4cS_fnextEff (h 1 3) (h 1 4) (h 1 6))))
					(frame
						(sApp 'p4cS_fframeNext (h 1 3) (h 1 4) `(Lsyl bkS_notOpEff ,(h 1 6)) (sApp 'p4cS_fframeLow low en (here 1 '(Lsyl anl anr)))))
					(ts (sApp 'p4cM_stSame (h 1 7) 'anr (ny 1) `(Lsyl anr ,(vy 1)) (vz 1)))
					(world
						`(iand ,(sApp 'p4cS_ftabsLow low ts (here 1 '(Lsyl anl (Lsyl anr anr))))
							,(sApp 'p4cM_wrMems (h 1 7) (h 1 1) (mems 1) (wb 1) (ny 1) (h 1 13) (vz 1) 'anr (h 1 14)))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(sExps 14
						`(Lmpd ,(sApp 'p4cM_canSt (h 0 7) (can 0))
							,(sElim '(d)
								`(Lsyl (Lsyl (!! p4cS_fcbv d w2 (!! exeqd s2 (Lsyl p4cSc_hereCw Lid))) (!! iex d)) (Lmpd ,node (!! eximd s2 (exp (iand anr (iand (Lsyl ,frame anl) (Lsyl ,world anl))))))))))))
)))
