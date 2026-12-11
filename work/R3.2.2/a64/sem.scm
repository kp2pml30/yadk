# Transpiled once from R3.2.2/a64/sem.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 a64 sem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 a64 model) F) R3.2.2/a64/model:)
		(only (R0.2b library logic) foldl))
	(export F a64-nat a64-suc a64-add a64-lt a64-ne a64-up a64-pj a64-exp a64-ap a64-rexNe a64-rexEsc a64-eexs a64-under a64-rx4 a64-o0r a64-o1r a64-br a64-isrex a64-clashPf a64-path a64-insPf a64-rexIns a64-id a64-iota a64-liveBody a64-liveBody%m a64-live a64-pnat a64-pnat%m a64-gprN a64-gprN%m a64-gprL a64-gprL%m a64-regN a64-regN%m a64-addN a64-addN%m a64-next a64-next%m a64-litEsc)
	(begin
		(define F (unit "R3.2.2/a64/sem"))
		(import-unit F R3.2.2/a64/model:F)
		(define (a64-nat n)
			(if (= n 0) 'pZeroNat (list (if (= (modulo n 2) 0) 'gd0 'gd1) (a64-nat (quotient n 2)))))
		(define (a64-suc n)
			(if (= n 0) '(Teqcom Tb10)
				(if (= (modulo n 2) 0) (list 'Tsucb0 (a64-nat (quotient n 2)))
					(list 'Teqtr (list 'Tsucb1 (a64-nat (quotient n 2)))
						(list 'Tb0eq (a64-suc (quotient n 2)))))))
		(define (a64-add a b)
			(if (= a 0) (list 'Tadd01 (a64-nat b))
				(if (= b 0) (list 'Tadd0 (a64-nat a))
					(let*
						((x (quotient a 2)) (y (quotient b 2)) (i (modulo a 2)) (j (modulo b 2))
							(nx (a64-nat (quotient a 2))) (ny (a64-nat (quotient b 2))))
						(if (= i 0)
							(if (= j 0) (list 'Teqtr (list 'Taddb00 nx ny) (list 'Tb0eq (a64-add x y)))
								(list 'Teqtr (list 'Taddb01 nx ny) (list 'Tb1eq (a64-add x y))))
							(if (= j 0) (list 'Teqtr (list 'Taddb10 nx ny) (list 'Tb1eq (a64-add x y)))
								(list 'Teqtr (list 'Taddb11 nx ny) (list 'Tb0eq (list 'Teqtr (list 'Tsuceq (a64-add x y)) (a64-suc (+ x y)))))))))))
		(define (a64-lt a b)
			(let* ((d (- (- b a) 1)))
				(list 'gLt (a64-nat d) (list 'Teqtr (list 'Taddeq1 (a64-suc a)) (a64-add (+ a 1) d)))))
		(define (a64-ne a b)
			(if (< a b) (list 'lit_lessNe (a64-nat a) (a64-lt a b))
				(list 'mt 'Teqcom (list 'lit_lessNe (a64-nat b) (a64-lt b a)))))
		# `a64_wrap` is the remainder modulo `2^64`
		(theorem F a64w_at ((X class) (y set) (bound r set))
			#"finiteNat y -> (pEl y (pAb r (paRem X word_mod64 r)) <-> paRem X word_mod64 y)"
			'(syl5bb (bitr bElCv (!! mBeta r @ aneqd bFin (Lsyl word_remCongR (bi2i mSetEq)))) bian1))
		(theorem F a64_wrapEq ((X R class)) #"pNat R /\ paRem X word_mod64 R -> a64_wrap X = R"
			(fresh
				'(sylc (!! pTheid x) anl @ !! iald y @ exp @ bitrd (Lsyl (!! a64w_at r) anr) @ bitrd
					(ibid
						(exp @ word_uniqueD (La1i word_mod64Nat) (Lsyl bNatCv anlr) (Lsyl anl anll) anr
							(Lsyl anr anll)) (exp @ mpbird (Lsyl word_remCongR anr) (Lsyl anr anll)))
					(bicomd (Lsyl bSingleAt anr)))))
		(theorem F a64_wrapRem ((X class)) #"pNat X -> pNat (a64_wrap X) /\ paRem X word_mod64 (a64_wrap X)"
			(fresh
				'(!! opsUse r (ax_mp word_m64Positive (ax_mp word_mod64Nat word_remTotal)) @ iand
					(mpbird (Lsyl bNatCong @ Lsyl a64_wrapEq @ iand (Lsyl bNatCv anrl) anrr)
						(Lsyl bNatCv anrl))
					(mpbird (Lsyl word_remCongR @ Lsyl a64_wrapEq @ iand (Lsyl bNatCv anrl) anrr) anrr))))
		# Arithmetic of the model
		(theorem F a64_wrapId ((X class)) #"pNat X -> paLT X word_mod64 -> a64_wrap X = X"
			'(exp @ Lsyl a64_wrapEq @ iand anl @ Lmpd anr @ Lsyl (word_remSmall word_mod64Nat) anl))
		(theorem F a64_wrapWord ((X class)) #"pNat X -> x_word (a64_wrap X)"
			'(iand (Lsyl anl a64_wrapRem) (Lsyl anl @ Lsyl anr a64_wrapRem)))
		# Congruences
		(theorem F a64c_the ((C D class)) #"C = D -> pThe C = pThe D"
			(fresh
				'(mAbsCond @ !! exeqd y @ aneq1d @ aneq2d @ !! aleqd x @ imeq2d @ bieq1d @ !! exeqd z @ aneq2d
					bCEval)))
		(theorem F a64c_rel ((bound i b set) (G wff) (P Q (wff i b)) (h #"G -> (P <-> Q)"))
			#"G -> relationClass i b P = relationClass i b Q"
			(fresh '(mAbsCond @ !! exeqd i @ !! exeqd b @ aneq2d h)))
		(theorem F a64c_fetch ((M A B class)) #"A = B -> (x_fetch M A <-> x_fetch M B)"
			'(aneqd (aneqd x_rxCong (Lsyl bNatCong x_byteCong)) (Lsyl word_ltCongL x_byteCong)))
		(theorem F a64c_atM ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			(fresh '(!! exeqd p @ aneq2d bCEval)))
		(theorem F a64_wrapCong ((A B class)) #"A = B -> a64_wrap A = a64_wrap B"
			(fresh '(Lsyl a64c_the @ !! mAbsCond r @ aneq2d word_remCongT)))
		(theorem F a64_addLtD
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (lt #"G -> paLT B C"))
			#"G -> paLT (pAdd A B) (pAdd A C)"
			(fresh
				'(!! opsUse k lt @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(Lsyl Taddeq1 (opsSym (DaddS2 (anwl na) (anwl nb)))) @ mEqTrd
					(Daddass (anwl na) (Lsyl pSuccNat (anwl nb)) (Lsyl indNatCv anrl)) (Lsyl Taddeq2 anrr))))
		# A multiple `Q M` below `M` is zero
		(theorem F a64_quoZero
			((G wff) (Q M C class) (nq #"G -> pNat Q") (nm #"G -> pNat M") (nc #"G -> pNat C")
				(lt #"G -> paLT C M") (e #"G -> pMul Q M = C"))
			#"G -> C = mz"
			(fresh
				'(Lmpd (Lsyl word_splitNat nq) @ eord
					(exp @ mEqTrd (opsSym (anwl e)) @ mEqTrd (Lsyl Tmuleq1 anr) (Dmul01 (anwl nm)))
					(!! opsElim k @ exp @ word_noUp (anwl nc) (sylc pMulNat (Lsyl indNatCv anrl) (anwl nm))
						(anwl lt) @ mEqTrd (Daddcom (anwl nm) (sylc pMulNat (Lsyl indNatCv anrl) (anwl nm))) @
						mEqTrd (opsSym (DmulS1 (Lsyl indNatCv anrl) (anwl nm))) @ mEqTrd
						(Lsyl Tmuleq1 (opsSym anrr)) (anwl e)))))
		(theorem F a64w_m81 () #"pMul u8 u1 = u8"
			'(Teqtr (Tmuleq2 Tb10) (Tmul12 tu8)))
		(theorem F a64w_lt8 () #"paLT u8 u10"
			(a64-lt 8 16))
		(theorem F a64w_a88 () #"pAdd u8 u8 = u10"
			(a64-add 8 8))
		(theorem F a64_rel8Fwd ((P B N class))
			#"pNat P -> pNat B -> paLT B u80 -> paLT (pAdd (pAdd P u2) B) word_mod64 -> (a64_rel8 P B N <-> N = pAdd (pAdd P u2) B)"
			(let* ((nS '(sylc pAddNat (sylc pAddNat an3l (La1i tu2)) anllr)) (wS `(sylc a64_wrapId ,nS anr)))
				`(exp
					(exp
						(exp
							(ibid
								(exp (Lmpd (Lsyl anr anr) (eord (exp (mEqTrd (Lsyl anr anr) (anwll ,wS))) (exp (sylc absurd (Lsyl anl anr) (anwll anlr))))))
								(exp (iand (mpbird (Lsyl hWordCong anr) (anwl (iand ,nS anr))) (orld (iand (anwl anlr) (mEqTrd anr (opsSym (anwl ,wS)))))))))))))
		(theorem F a64_gprWord ((H L class))
			#"a64_bit H -> a64_low L -> pNat (a64_gpr H L) /\ paLT (a64_gpr H L) u10"
			(let*
				((nL '(Lsyl anl (Lsyl anr anl))) (lL '(Lsyl anr (Lsyl anr anl)))
					(e0 `(mEqTrd (Lsyl Taddeq1 (mEqTrd (Tmuleq2d anr) (La1i (Tmul0 tu8)))) (Dadd01 ,nL)))
					(e1 '(Lsyl Taddeq1 (mEqTrd (Tmuleq2d anr) (La1i a64w_m81)))))
				`(exp
					(Lmpd anl
						(eord
							(exp
								(iand (mpbird (Lsyl bNatCong ,e0) ,nL) (mpbird (Lsyl word_ltCongL ,e0) (Lmpd (La1i a64w_lt8) (sylc ordTrans ,nL ,lL)))))
							(exp
								(iand (mpbird (Lsyl bNatCong ,e1) (sylc pAddNat (La1i tu8) ,nL)) (mpbird (Lsyl word_ltCongL ,e1) (mpbid (La1i (ordLtCongR a64w_a88)) (a64_addLtD (La1i tu8) ,nL ,lL))))))))))
		(theorem F a64_atShift ((M P K B class))
			#"pNat P -> pNat K -> (a64_at M P K B <-> a64_at M (pAdd P K) mz B)"
			(let* ((e '(opsSym (Dadd02 (sylc pAddNat anl anr)))))
				`(exp (aneqd (Lsyl a64c_fetch ,e) (Lsyl Teqeq1 (Lsyl x_byteCong ,e))))))
		# The R1.1.1 word operations at width 64 are the model's `a64_wrap` arithmetic
		(theorem F a64_addAt ((a b c set))
			#"word_below word_mod64 a -> word_below word_mod64 b -> (word_addAt word_mod64 a b c <-> c = a64_wrap (pAdd a b))"
			(let*
				((nab '(sylc pAddNat (Lsyl indNatCv (Lsyl anl anl)) (Lsyl indNatCv (Lsyl anl anr))))
					(wc `(mpbird (Lsyl hWordCong anr) (Lsyl a64_wrapWord (anwl ,nab)))))
				`(exp
					(ibid
						(exp
							(opsSym
								(Lsyl a64_wrapEq (iand (Lsyl indNatCv (Lsyl anl (Lsyl anlr anr))) (Lsyl anr anr)))))
						(exp
							(iand
								(iand (iand (anwl anl) (anwl anr)) (iand (Lsyl lit_fin (Lsyl anl ,wc)) (Lsyl anr ,wc)))
								(mpbird (Lsyl word_remCongR anr) (Lsyl anr (Lsyl a64_wrapRem (anwl ,nab))))))))))
		(theorem F a64_subAt ((a b c set))
			#"word_below word_mod64 a -> word_below word_mod64 b -> (word_subAt word_mod64 a b c <-> (x_word c /\ a64_wrap (pAdd b c) = a))"
			(let*
				((bc '(Lsyl anr (Lsyl anll anr)))
					(nbc '(sylc pAddNat (Lsyl indNatCv (Lsyl anl (anwl anr))) (Lsyl anl anrl))))
				`(exp
					(ibid
						(exp
							(iand (iand (Lsyl indNatCv (Lsyl anl ,bc)) (Lsyl anr ,bc))
								(Lsyl a64_wrapEq (iand (Lsyl indNatCv (Lsyl anl (Lsyl anlr anr))) (Lsyl anr anr)))))
						(exp
							(iand
								(iand (iand (anwl anr) (iand (Lsyl lit_fin (Lsyl anl anrl)) (Lsyl anr anrl))) (anwl anl))
								(mpbid (Lsyl word_remCongR anrr) (Lsyl anr (Lsyl a64_wrapRem ,nbc)))))))))
		(theorem F a64_subZero ((a b c set))
			#"word_below word_mod64 a -> word_below word_mod64 b -> x_word c -> a64_wrap (pAdd b c) = a -> (c = mz <-> a = b)"
			(mm1-proof
				(let*
					((nB '(anwl (Lsyl indNatCv (Lsyl anl anllr)))) (nC '(anwl (Lsyl anl anlr)))
						(lC '(anwl (Lsyl anr anlr))) (nBC `(sylc pAddNat ,nB ,nC))
						(rem
							`(mpbid (Lsyl word_remCongR (mEqTrd (anwl anr) anr))
								(Lsyl anr (Lsyl a64_wrapRem ,nBC)))) (nQ '(Lsyl indNatCv anrl))
						(nQM `(sylc pMulNat ,nQ (La1i word_mod64Nat)))
						(eq
							`(Lmpd (mEqTrd (Daddcom (anwl ,nB) ,nQM) anrr)
								(Lmpd (anwl ,nB) (sylc word_cancel ,nQM (anwl ,nC))))))
					(fresh
						`(exp
							(exp
								(exp (ibid (exp (mEqTrd (opsSym (anwl anr)) (mEqTrd (Lsyl a64_wrapCong (mEqTrd (Lsyl Taddeq2 anr) (Dadd02 ,nB))) (sylc a64_wrapId ,nB (anwl (Lsyl anr anllr)))))) (exp (!! opsUse q (Lsyl anr ,rem) (a64_quoZero ,nQ (La1i word_mod64Nat) (anwl ,nC) (anwl ,lC) ,eq)))))))))))
		# Congruences of the instruction forms in rip, bank, next rip and next bank
		(theorem F a64c_xat ((A B I class)) #"A = B -> x_at A I = x_at B I"
			(fresh '(mAbsCond @ !! exeqd j @ !! exeqd b @ aneq1d @ aneq2d a64c_atM)))
		(theorem F a64c_regD ((G wff) (R T J class) (h #"G -> R = T")) #"G -> x_reg R J = x_reg T J"
			'(Lsyl a64c_xat h))
		(theorem F a64c_atD ((G wff) (M P Q K B class) (h #"G -> P = Q"))
			#"G -> (a64_at M P K B <-> a64_at M Q K B)"
			'(aneqd (Lsyl a64c_fetch (Lsyl Taddeq1 h)) (Lsyl Teqeq1 (Lsyl x_byteCong (Lsyl Taddeq1 h)))))
		(theorem F a64c_fetchAtD ((G wff) (M P Q K class) (h #"G -> P = Q"))
			#"G -> (x_fetchAt M P K <-> x_fetchAt M Q K)"
			'(Lsyl a64c_fetch (Lsyl Taddeq1 h)))
		(theorem F a64c_codeD ((G wff) (M P Q K class) (h #"G -> P = Q"))
			#"G -> x_codeAt M P K = x_codeAt M Q K"
			'(Lsyl x_byteCong (Lsyl Taddeq1 h)))
		(theorem F a64c_immD ((G wff) (M P Q class) (h #"G -> P = Q")) #"G -> x_imm M P = x_imm M Q"
			(let* ((c '(a64c_codeD h)))
				`(x_digitEq ,c
					(x_digitEq ,c
						(x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c (x_digitEq ,c ,c)))))))))
		(theorem F a64c_fetchImmD ((G wff) (M P Q class) (h #"G -> P = Q"))
			#"G -> (x_fetchImm M P <-> x_fetchImm M Q)"
			(let* ((f '(a64c_fetchAtD h)) (half `(aneqd (aneqd (aneqd ,f ,f) ,f) ,f))) `(aneqd ,half ,half)))
		(theorem F a64c_effD
			((G wff) (R T S U J K V W class) (hr #"G -> R = T") (hs #"G -> S = U") (hj #"G -> J = K")
				(hv #"G -> V = W"))
			#"G -> (x_movEffect R S J V <-> x_movEffect T U K W)"
			(fresh
				'(aneqd (Teqeqd (mEqTrd (a64c_regD hs) (Lsyl x_atCong hj)) hv)
					(!! aleqd j @ imeqd (noteqd (Lsyl Teqeq2 hj)) (Teqeqd (a64c_regD hs) (a64c_regD hr))))))
		(theorem F a64c_arithD
			((G wff) (R T S U J K V W class) (hr #"G -> R = T") (hs #"G -> S = U") (hj #"G -> J = K")
				(hv #"G -> V = W"))
			#"G -> (a64_arith R S J V <-> a64_arith T U K W)"
			(fresh
				'(aneqd
					(aneqd (Teqeqd (mEqTrd (a64c_regD hs) (Lsyl x_atCong hj)) hv)
						(Lsyl hWordCong (a64c_regD hs)))
					(!! aleqd j @ imeqd (noteqd (Lsyl Teqeq2 hj))
						(imeq2d (Teqeqd (a64c_regD hs) (a64c_regD hr)))))))
		(theorem F a64c_rel8D
			((G wff) (P Q B C N O class) (hp #"G -> P = Q") (hb #"G -> B = C") (hn #"G -> N = O"))
			#"G -> (a64_rel8 P B N <-> a64_rel8 Q C O)"
			(let* ((w '(Lsyl a64_wrapCong (Taddeqd (Lsyl Taddeq1 hp) hb))))
				`(aneqd (Lsyl hWordCong hn)
					(oreqd (aneqd (Lsyl word_ltCongL hb) (Teqeqd hn ,w))
						(aneqd (noteqd (Lsyl word_ltCongL hb))
							(Teqeqd (Lsyl a64_wrapCong (Lsyl Taddeq1 hn)) ,w))))))
		(theorem F a64c_insD
			((G wff) (M P Q R T N O S U class) (hp #"G -> P = Q") (hr #"G -> R = T") (hn #"G -> N = O")
				(hs #"G -> S = U"))
			#"G -> (a64_ins M P R N S <-> a64_ins M Q T O U)"
			(mm1-proof
				(let*
					((at '(a64c_atD hp)) (id '(La1i mEqId)) (nx '(Teqeqd hn (Lsyl Taddeq1 hp)))
						(rr '(a64c_regD hr)) (rs '(a64c_regD hs))
						(ex4 (lambda (e) `(!! exeqd a (!! exeqd b (!! exeqd c (!! exeqd d (aneq2d ,e)))))))
						(movI
							`(!! exeqd h
								(!! exeqd l (aneq2d (aneqd (aneqd ,at ,at) (aneqd (a64c_fetchImmD hp) (aneqd ,nx (a64c_effD hr hs ,id (a64c_immD hp)))))))))
						(movR (ex4 `(aneqd (aneqd ,at ,at) (aneqd ,at (aneqd ,nx (a64c_effD hr hs ,id ,rr))))))
						(add
							(ex4
								`(aneqd (aneqd ,at ,at) (aneqd ,at (aneqd ,nx (a64c_arithD hr hs ,id (Lsyl a64_wrapCong (Taddeqd ,rr ,rr))))))))
						(sub
							(ex4
								`(aneqd (aneqd ,at ,at) (aneqd ,at (aneqd ,nx (aneqd (a64c_arithD hr hs ,id ,rs) (aneqd (Lsyl hWordCong ,rs) (Teqeqd (Lsyl a64_wrapCong (Taddeqd ,rr ,rs)) (Lsyl a64_wrapCong ,rr)))))))))
						(jr
							`(aneqd (aneqd ,at (a64c_fetchAtD hp))
								(aneqd (Teqeqd hs hr) (oreqd (aneqd (Teqeq1d ,rr) (a64c_rel8D hp (a64c_codeD hp) hn)) (aneqd (noteqd (Teqeq1d ,rr)) (Teqeqd hn (Lsyl Taddeq1 hp)))))))
						(jmp `(aneqd (aneqd ,at ,at) (aneqd (Teqeqd hs hr) (Teqeqd hn ,rr))))
						(nop `(aneqd ,at (aneqd (Teqeqd hs hr) ,nx))))
					(fresh
						`(oreqd (oreqd ,movI ,movR) (oreqd (oreqd ,add ,sub) (oreqd ,jr (oreqd ,jmp ,nop))))))))
		# Configurations
		(theorem F a64c_opL ((a a2 b p set)) #"a =s a2 -> (zOp a b p <-> zOp a2 b p)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq1d @ aneqd (bitrd upInL upInR) upInL)))
		(theorem F a64c_opR ((a b b2 p set)) #"b =s b2 -> (zOp a b p <-> zOp a b2 p)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq1d @ aneq2d upInR)))
		(theorem F a64c_cfgP ((p q r t c set)) #"p =s q -> (a64_cfg p r t c <-> a64_cfg q r t c)"
			(fresh '(!! exeqd x @ aneq2d a64c_opL)))
		(theorem F a64c_cfgR ((p r s t c set)) #"r =s s -> (a64_cfg p r t c <-> a64_cfg p s t c)"
			(fresh '(!! exeqd x @ aneq1d a64c_opL)))
		(theorem F a64c_cfgT ((p r t s c set)) #"t =s s -> (a64_cfg p r t c <-> a64_cfg p r s c)"
			(fresh '(!! exeqd x @ aneq1d a64c_opR)))
		(theorem F a64c_cfgC ((p r t c d set)) #"c =s d -> (a64_cfg p r t c <-> a64_cfg p r t d)"
			(fresh '(!! exeqd x @ aneq2d pairEqOut)))
		(theorem F a64s_cfgInj ((p r t p2 r2 t2 c set))
			#"a64_cfg p r t c -> a64_cfg p2 r2 t2 c -> p = p2 /\ (r = r2 /\ t = t2)"
			(mm1-proof
				(let*
					((i1 '(sylc opInject (Lsyl anr anlr) (Lsyl anr anr)))
						(zx `(mpbid (Lsyl pairEqOut (Lsyl eqcom (Lsyl anr ,i1))) (Lsyl anl anr)))
						(i2 `(sylc opInject (Lsyl anl anlr) ,zx)))
					(fresh
						`(exp
							(!! opsUse x anl
								(!! opsUse y (anwl anr) (iand (Lsyl (bi2i mSetEq) (Lsyl anl ,i1)) (iand (Lsyl (bi2i mSetEq) (Lsyl anl ,i2)) (Lsyl (bi2i mSetEq) (Lsyl anr ,i2)))))))))))
		(theorem F a64s_cfgExists ((bound c set) (p r t set)) #"E. c a64_cfg p r t c"
			(fresh
				'(excom @ ax_mp (! orderedPairExists r t x) @ !! eximi x @ Lmpd
					(La1i (! orderedPairExists p x c)) (!! eximd c ian))))
		# Steps
		(define (a64-up e k) (if (= k 0) e (list 'Lsyl (a64-up e (- k 1)) 'anl)))
		(theorem F a64s_at ((M class) (u w set) (bound p r t p2 r2 t2 b z d e set))
			#"iterEdge u w (a64_step M) <-> E. p E. r E. t E. p2 E. r2 E. t2 ((a64_cfg p r t u /\ a64_cfg p2 r2 t2 w) /\ ((t2 = t /\ a64_ins M p r p2 r2) \/ E. b E. z E. d E. e (x_emitStep M p r p2 r2 b z d e /\ zOp e t2 t)))"
			(fresh
				'(relationAt @ exp @ !! exeqd p @ !! exeqd r @ !! exeqd t @ !! exeqd p2 @ !! exeqd r2 @ !!
					exeqd t2 @ aneq1d @ aneqd (Lsyl a64c_cfgC anl) (Lsyl a64c_cfgC anr))))
		(theorem F a64s_emitTrap ((M P R N S B Z D class) (e set))
			#"x_emitStep M P R N S B Z D e -> x_trap M P N"
			'(Lsyl anl @ Lsyl anll anl))
		(theorem F a64n_ne2a () #"~ u2 = x_lenMov"
			(a64-ne 2 10))
		# An octet other than `0F` at rip is no `syscall`
		(theorem F a64_noSys ((M P B class)) #"a64_at M P mz B -> ~ B = x_escape -> ~ x_sysPrefix M P"
			(let* ((nP '(Lsyl ripNat (Lsyl anll (Lsyl anl (Lsyl anl anr))))))
				`(exp
					(mtand anr
						(mEqTrd (opsSym (Lsyl anr anll))
							(mEqTrd (Lsyl x_byteCong (Dadd02 ,nP)) (Lsyl anrl anr)))))))
		(theorem F a64_noTrap ((M P B N class)) #"a64_at M P mz B -> ~ B = x_escape -> ~ x_trap M P N"
			'(exp @ mtand (sylc a64_noSys anl anr) @ Lmpd anr @ eord
				(exp @ Lsyl (absurd a64n_ne2a) (Lsyl anrl (Lsyl anr anr))) (exp @ Lsyl anl anr)))
		(theorem F a64s_noEmit ((M class) (p r p2 r2 t2 t set) (bound b z d e set))
			#"~ x_trap M p p2 -> ~ E. b E. z E. d E. e (x_emitStep M p r p2 r2 b z d e /\ zOp e t2 t)"
			'(!! nexd b @ !! nexd z @ !! nexd d @ !! nexd e @ con3 (Lsyl a64s_emitTrap anl)))
		# Successors of a silent step from `<p, <r, tr>>`
		(def F local a64s_out ((M class) (p r tr w set) (dummy p2 r2 set)) wff
			#"E. p2 E. r2 (a64_cfg p2 r2 tr w /\ a64_ins M p r p2 r2)")
		(theorem F a64s_silent ((M B class) (p r tr u w set))
			#"a64_at M p mz B -> ~ B = x_escape -> a64_cfg p r tr u -> (iterEdge u w (a64_step M) <-> a64s_out M p r tr w)"
			(mm1-proof
				(let*
					((inj `(sylc a64s_cfgInj ,(a64-up 'anr 2) (Lsyl anll anr))) (hp `(Lsyl anl ,inj))
						(hr `(Lsyl anrl ,inj)) (ht `(Lsyl anrr ,inj))
						(cfgW
							`(mpbid
								(Lsyl a64c_cfgT (Lsyl (bi1i mSetEq) (sylc Teqtr4 (Lsyl anl anr) (anwl ,ht))))
								(Lsyl anlr (Lsyl anr anl))))
						(insW
							`(mpbid
								(a64c_insD (opsSym (anwl ,hp)) (opsSym (anwl ,hr)) (La1i mEqId) (La1i mEqId))
								(Lsyl anr anr)))
						(silent `(exp (Lsyl (!! iex b1) (Lsyl (!! iex b2) (iand ,cfgW ,insW)))))
						(atA `(mpbid (a64c_atD ,hp) ,(a64-up 'anll 2)))
						(emit `(Lsyl absurd (Lsyl a64s_noEmit (sylc a64_noTrap ,atA ,(a64-up 'anlr 2)))))
						(fwd
							`(exp
								(Lmpd (Lsyl (bi1i (!! a64s_at a1 a2 a3 b1 b2 b3 b z d e)) anr) (Lcom12 (!! eex a1 (!! eex a2 (!! eex a3 (!! eex b1 (!! eex b2 (!! eex b3 (Lcom12 (exp (Lmpd (Lsyl anr anr) (eord ,silent ,emit))))))))))))))
						(X '(Lsyl anr (Lsyl anr (Lsyl anr anr)))) (e1 '(Lsyl anl (Lsyl anr (Lsyl anr anr))))
						(e2 '(Lsyl anl (Lsyl anr anr))) (e3 '(Lsyl anl anr)) (e4 'anl)
						(cfgU
							`(mpbird
								(bitrd (Lsyl a64c_cfgP ,e1) (bitrd (Lsyl a64c_cfgR ,e2) (Lsyl a64c_cfgT ,e3)))
								(Lsyl anr (Lsyl anl ,X))))
						(cfgV `(mpbird (Lsyl a64c_cfgT ,e4) (Lsyl anl (Lsyl anr ,X))))
						(sb `(Lsyl (bi2i mSetEq) (sylc ax_7 (Lsyl eqcom ,e4) (Lsyl eqcom ,e3))))
						(insV
							`(mpbird
								(a64c_insD (Lsyl (bi2i mSetEq) ,e1) (Lsyl (bi2i mSetEq) ,e2) (La1i mEqId) (La1i mEqId))
								(Lsyl anr (Lsyl anr ,X))))
						(bwd
							`(Lcom12
								(!! eex q2 (!! eex s2 (Lcom12 (exp (mpbird (La1i (!! a64s_at a1 a2 a3 q2 s2 b3 b z d e)) (! put a1 p _ _ (exp (! put a2 r _ _ (exp (! put a3 tr _ _ (exp (Lsyl (!! iex q2) (Lsyl (!! iex s2) (! put b3 tr _ _ (exp (iand (iand ,cfgU ,cfgV) (orld (iand ,sb ,insV)))))))))))))))))))))
					(fresh `(exp (exp (ibid ,fwd ,bwd)))))))
		# Octets: fields of REX and ModRM are unique, opcodes are distinct
		(theorem F a64o_lt02 () #"paLT mz u2"
			(a64-lt 0 2))
		(theorem F a64o_lt12 () #"paLT u1 u2"
			(a64-lt 1 2))
		(theorem F a64o_lt24 () #"paLT u2 u4"
			(a64-lt 2 4))
		(theorem F a64o_lt28 () #"paLT u2 u8"
			(a64-lt 2 8))
		(theorem F a64o_lt04 () #"paLT mz u4"
			(a64-lt 0 4))
		(theorem F a64o_lt08 () #"paLT mz u8"
			(a64-lt 0 8))
		(theorem F a64o_m41 () #"pMul u4 u1 = u4"
			'(Teqtr (Tmuleq2 Tb10) (Tmul12 tu4)))
		(theorem F a64o_a44 () #"pAdd u4 u4 = u8"
			(a64-add 4 4))
		(theorem F a64o_rexTop () #"pAdd x_rexW u8 = Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1)))))"
			(a64-add 72 8))
		(theorem F a64o_bit ((G wff) (H class) (h #"G -> a64_bit H")) #"G -> pNat H /\ paLT H u2"
			'(Lmpd h @ eord
				(exp @ iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat))
					(mpbird (Lsyl word_ltCongL anr) (La1i a64o_lt02)))
				(exp @ iand (mpbird (Lsyl bNatCong anr) (La1i tu1))
					(mpbird (Lsyl word_ltCongL anr) (La1i a64o_lt12)))))
		(theorem F a64o_rexV ((G wff) (R B class) (hr #"G -> a64_bit R") (hb #"G -> a64_bit B"))
			#"G -> pNat (pAdd (pMul u4 R) B) /\ paLT (pAdd (pMul u4 R) B) u8"
			(let*
				((nB '(Lsyl anl (a64o_bit hb))) (lB '(Lsyl anr (a64o_bit hb)))
					(e0
						`(mEqTrd (Lsyl Taddeq1 (mEqTrd (Tmuleq2d anr) (La1i (Tmul0 tu4)))) (Dadd01 (anwl ,nB))))
					(e1 '(Lsyl Taddeq1 (mEqTrd (Tmuleq2d anr) (La1i a64o_m41)))))
				`(Lmpd hr
					(eord
						(exp
							(iand (mpbird (Lsyl bNatCong ,e0) (anwl ,nB))
								(mpbird (Lsyl word_ltCongL ,e0) (Lmpd (La1i a64o_lt28) (sylc ordTrans (anwl ,nB) (anwl ,lB))))))
						(exp
							(iand (mpbird (Lsyl bNatCong ,e1) (sylc pAddNat (La1i tu4) (anwl ,nB)))
								(mpbird (Lsyl word_ltCongL ,e1) (mpbid (La1i (ordLtCongR a64o_a44)) (a64_addLtD (La1i tu4) (anwl ,nB) (Lmpd (La1i a64o_lt24) (sylc ordTrans (anwl ,nB) (anwl ,lB))))))))))))
		(theorem F a64o_rexLt ((G wff) (R B class) (hr #"G -> a64_bit R") (hb #"G -> a64_bit B"))
			#"G -> paLT (a64_rex R B) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1))))))"
			(let* ((v '(a64o_rexV hr hb)))
				(list 'mpbid '(La1i (ordLtCongR a64o_rexTop))
					(list 'a64_addLtD (list 'La1i (a64-nat 72)) `(Lsyl anl ,v) `(Lsyl anr ,v)))))
		# `Y = M + V` with `A < M` is no `A`
		(theorem F a64o_geNe
			((G wff) (A M V Y class) (nv #"pNat V") (ny #"pNat Y") (e #"pAdd M V = Y") (lt #"G -> paLT A M"))
			#"G -> ~ A = Y"
			'(Lsyl (inotda @ word_noUp (La1i ny) (La1i nv) (mpbid (Lsyl word_ltCongL anr) anl) (La1i e)) lt))
		# `M + V` is no `A < M`
		(theorem F a64o_belowNe ((G wff) (A M V class) (na #"pNat A") (lt #"paLT A M") (nv #"G -> pNat V"))
			#"G -> ~ pAdd M V = A"
			'(Lsyl (inotda @ word_noUp (La1i na) anl (La1i lt) anr) nv))
		(theorem F a64o_atFun
			((G wff) (M P K X Y class) (hx #"G -> a64_at M P K X") (hy #"G -> a64_at M P K Y"))
			#"G -> X = Y"
			'(sylc Teqtr3 (Lsyl anr hx) (Lsyl anr hy)))
		(theorem F a64o_clash
			((G Z wff) (M P K X Y class) (hx #"G -> a64_at M P K X") (hy #"G -> a64_at M P K Y")
				(ne #"G -> ~ X = Y"))
			#"G -> Z"
			'(sylc absurd ne (a64o_atFun hx hy)))
		(theorem F a64o_zeroMul
			((G wff) (M K class) (nm #"G -> pNat M") (pos #"G -> paLT mz M") (nk #"G -> pNat K")
				(e #"G -> pMul M K = mz"))
			#"G -> K = mz"
			(mm1-proof
				(let* ((nd '(Lsyl bNatCv anrl)) (nmd '(sylc pMulNat (anwll nm) (Lsyl bNatCv anrl))))
					(fresh
						`(casesd idd
							(exp
								(!! opsUse d (sylc ordNonzero (anwl nk) anr) (word_noUp (La1i pZeroNat) ,nmd (anwll pos) (mEqTrd (Daddcom (anwll nm) ,nmd) (mEqTrd (opsSym (DmulS2 (anwll nm) ,nd)) (mEqTrd (Tmuleq2d (mEqTrd (Lsyl Tsuceq (opsSym (Dadd01 ,nd))) (mEqTrd (opsSym (DaddS1 (La1i pZeroNat) ,nd)) anrr))) (anwll e))))))))))))
		(theorem F a64o_mulLe
			((G wff) (M A B class) (nm #"G -> pNat M") (pos #"G -> paLT mz M") (nb #"G -> pNat B")
				(le #"G -> word_le B A") (e #"G -> pMul M A = pMul M B"))
			#"G -> A = B"
			(mm1-proof
				(let*
					((nk '(Lsyl bNatCv anrl)) (nmk '(sylc pMulNat (anwl nm) (Lsyl bNatCv anrl)))
						(nmb '(sylc pMulNat (anwl nm) (anwl nb))))
					(fresh
						`(!! opsUse k le
							(mEqTrd (opsSym anrr)
								(mEqTrd (Lsyl Taddeq2 (a64o_zeroMul (anwl nm) (anwl pos) ,nk (Lmpd (mEqTrd (opsSym (Dmuladd (anwl nm) (anwl nb) ,nk)) (mEqTrd (Tmuleq2d anrr) (mEqTrd (anwl e) (opsSym (Dadd02 ,nmb))))) (Lmpd ,nmb (sylc word_cancel ,nmk (La1i pZeroNat)))))) (Dadd02 (anwl nb)))))))))
		(theorem F a64o_mulCancel
			((G wff) (M A B class) (nm #"G -> pNat M") (pos #"G -> paLT mz M") (na #"G -> pNat A")
				(nb #"G -> pNat B") (e #"G -> pMul M A = pMul M B"))
			#"G -> A = B"
			'(Lmpd (sylc word_compare na nb) @ eord
				(exp @ a64o_mulLe (anwl nm) (anwl pos) (anwl nb) anr (anwl e))
				(exp @ opsSym @ a64o_mulLe (anwl nm) (anwl pos) (anwl na) (word_ltLe (anwl na) anr)
					(opsSym (anwl e)))))
		# Digits below `K` of a base-`K` numeral are unique
		(theorem F a64o_digit
			((G wff) (K a A c C class) (nk #"G -> pNat K") (na #"G -> pNat a") (nA #"G -> pNat A")
				(nc #"G -> pNat c") (nC #"G -> pNat C") (pos #"G -> paLT mz K") (lc #"G -> paLT c K")
				(lC #"G -> paLT C K") (e #"G -> pAdd (pMul K a) c = pAdd (pMul K A) C"))
			#"G -> a = A /\ c = C"
			(let*
				((cc
						'(word_uniqueD nk nc nC (iand lc (word_quoI na (Lsyl Taddeq1 (Dmulcom na nk))))
							(iand lC (word_quoI nA (mEqTrd (Lsyl Taddeq1 (Dmulcom nA nk)) (opsSym e))))))
					(nKa '(sylc pMulNat nk na)) (nKA '(sylc pMulNat nk nA))
					(eqX
						`(mEqTrd (Daddcom nc ,nKa)
							(mEqTrd e (mEqTrd (Lsyl Taddeq2 (opsSym ,cc)) (Daddcom ,nKA nc))))))
				`(iand (a64o_mulCancel nk pos na nA (Lmpd ,eqX (Lmpd nc (sylc word_cancel ,nKa ,nKA)))) ,cc)))
		(theorem F a64o_rexInj
			((G wff) (a c A C class) (ha #"G -> a64_bit a") (hc #"G -> a64_bit c") (hA #"G -> a64_bit A")
				(hC #"G -> a64_bit C") (e #"G -> a64_rex a c = a64_rex A C"))
			#"G -> a = A /\ c = C"
			(let*
				((v1 '(Lsyl anl (a64o_rexV ha hc))) (v2 '(Lsyl anl (a64o_rexV hA hC)))
					(n (lambda (h) `(Lsyl anl (a64o_bit ,h))))
					(l (lambda (h) `(Lmpd (La1i a64o_lt24) (sylc ordTrans ,(n h) (Lsyl anr (a64o_bit ,h)))))))
				`(a64o_digit (La1i tu4) ,(n 'ha) ,(n 'hA) ,(n 'hc) ,(n 'hC) (La1i a64o_lt04) ,(l 'hc) ,(l 'hC)
					(Lmpd e (Lmpd (La1i ,(a64-nat 72)) (sylc word_cancel ,v1 ,v2))))))
		(theorem F a64o_modrmInj
			((G wff) (b d B D class) (hb #"G -> a64_low b") (hd #"G -> a64_low d") (hB #"G -> a64_low B")
				(hD #"G -> a64_low D") (e #"G -> a64_modrm b d = a64_modrm B D"))
			#"G -> b = B /\ d = D"
			(let*
				((n (lambda (h) `(Lsyl anl ,h)))
					(v (lambda (x y) `(sylc pAddNat (sylc pMulNat (La1i tu8) ,(n x)) ,(n y)))))
				`(a64o_digit (La1i tu8) ,(n 'hb) ,(n 'hB) ,(n 'hd) ,(n 'hD) (La1i a64o_lt08) (Lsyl anr hd)
					(Lsyl anr hD)
					(Lmpd e (Lmpd (La1i ,(a64-nat 192)) (sylc word_cancel ,(v 'hb 'hd) ,(v 'hB 'hD)))))))
		# Field congruences
		(theorem F a64c_atBD ((G wff) (M P K B C class) (h #"G -> B = C"))
			#"G -> (a64_at M P K B <-> a64_at M P K C)"
			'(aneq2d (Lsyl Teqeq2 h)))
		(theorem F a64c_bitD ((G wff) (A B class) (h #"G -> A = B")) #"G -> (a64_bit A <-> a64_bit B)"
			'(oreqd (Teqeq1d h) (Teqeq1d h)))
		(theorem F a64c_lowD ((G wff) (A B class) (h #"G -> A = B")) #"G -> (a64_low A <-> a64_low B)"
			'(aneqd (Lsyl bNatCong h) (Lsyl word_ltCongL h)))
		(theorem F a64c_rexD ((G wff) (A B C D class) (h #"G -> A = C") (k #"G -> B = D"))
			#"G -> a64_rex A B = a64_rex C D"
			'(Taddeq2d (Taddeqd (Tmuleq2d h) k)))
		(theorem F a64c_modrmD ((G wff) (A B C D class) (h #"G -> A = C") (k #"G -> B = D"))
			#"G -> a64_modrm A B = a64_modrm C D"
			'(Taddeq2d (Taddeqd (Tmuleq2d h) k)))
		(theorem F a64c_gprD ((G wff) (A B C D class) (h #"G -> A = C") (k #"G -> B = D"))
			#"G -> a64_gpr A B = a64_gpr C D"
			'(Taddeqd (Tmuleq2d h) k))
		(define (a64-pj i n) (if (= n 1) 'Lid (if (= i n) 'anr (list 'Lsyl (a64-pj i (- n 1)) 'anl))))
		(define (a64-exp n e) (if (= n 1) e (list 'exp (a64-exp (- n 1) e))))
		(define a64-ap
			(mm1-fix-variadic
				(lambda (a64-ap %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (a64-rexNe bh ch y)
			(list 'a64o_geNe (a64-nat (- y 80)) (a64-nat y) (a64-add 80 (- y 80)) (list 'a64o_rexLt bh ch)))
		(define (a64-rexEsc bh ch)
			(list 'a64o_belowNe (a64-nat 15) (a64-lt 15 72) (list 'Lsyl 'anl (list 'a64o_rexV bh ch))))
		(define (a64-eexs vs e) (if (null? vs) e (list '!! 'eex (car vs) (a64-eexs (cdr vs) e))))
		(define (a64-under vs pf)
			(if (null? vs) (list 'exp pf) (list 'Lcom12 (a64-eexs vs (list 'Lcom12 (list 'exp pf))))))
		(define a64-rx4 (list 'rex '(Lsyl anll (Lsyl anl anr)) '(Lsyl anrl (Lsyl anl anr))))
		(define a64-o0r '(Lsyl anll (Lsyl anr anr)))
		(define a64-o1r '(Lsyl anlr (Lsyl anr anr)))
		(define (a64-br j)
			(let ((%m0 j))
				(cond
					((equal? %m0 0)
						(list '(h l) (list 'rex '(La1i (orl mEqId)) '(Lsyl anl (Lsyl anl anr))) a64-o0r
							(list 'mi '(Lsyl anl (Lsyl anr (Lsyl anl anr)))) a64-o1r))
					((equal? %m0 1) (list '(a b c d) a64-rx4 a64-o0r 137 a64-o1r))
					((equal? %m0 2) (list '(a b c d) a64-rx4 a64-o0r 1 a64-o1r))
					((equal? %m0 3) (list '(a b c d) a64-rx4 a64-o0r 41 a64-o1r))
					((equal? %m0 4) (list '() 227 '(Lsyl anll anr) '() '()))
					((equal? %m0 5) (list '() 255 '(Lsyl anll anr) 225 '(Lsyl anlr anr)))
					((equal? %m0 6) (list '() 144 '(Lsyl anl anr) '() '()))
					(else (error "match: no arm matches" %m0)))))
		(define (a64-isrex x) (not (number? x)))
		(define (a64-clashPf br tg)
			(let ((%m1 br))
				(cond
					((and (pair? %m1) (pair? (cdr %m1)) (pair? (cdr (cdr %m1))) (pair? (cdr (cdr (cdr %m1))))
							(pair? (cdr (cdr (cdr (cdr %m1))))) (null? (cdr (cdr (cdr (cdr (cdr %m1)))))))
						(let*
							((vs (car %m1)) (b0 (car (cdr %m1))) (p0 (car (cdr (cdr %m1))))
								(b1 (car (cdr (cdr (cdr %m1))))) (p1 (car (cdr (cdr (cdr (cdr %m1)))))))
							(let ((%m2 tg))
								(cond ((and (pair? %m2) (pair? (cdr %m2)) (pair? (cdr (cdr %m2))) (pair? (cdr (cdr (cdr %m2)))) (null? (cdr (cdr (cdr (cdr %m2)))))) (let* ((t0 (car %m2)) (q0 (car (cdr %m2))) (t1 (car (cdr (cdr %m2)))) (q1 (car (cdr (cdr (cdr %m2)))))) (let* ((q0 (list 'anwl q0)) (q1 (list 'anwl q1)) (cl (lambda (hx hy ne) (list 'a64o_clash hx hy ne))) (below (lambda (x nv) (list 'a64o_belowNe (a64-nat x) (a64-lt x 184) nv)))) (if (and (a64-isrex b0) (a64-isrex t0)) (if (number? b1) (if (number? t1) (cl p1 q1 (list 'La1i (a64-ne b1 t1))) (let ((%m3 t1)) (cond ((and (pair? %m3) (equal? (car %m3) 'mi) (pair? (cdr %m3)) (null? (cdr (cdr %m3)))) (let* ((nl (car (cdr %m3)))) (cl q1 p1 (below b1 (list 'anwl nl))))) (else (error "match: no arm matches" %m3))))) (let ((%m4 b1)) (cond ((and (pair? %m4) (equal? (car %m4) 'mi) (pair? (cdr %m4)) (null? (cdr (cdr %m4)))) (let* ((nl (car (cdr %m4)))) (cl p1 q1 (below t1 nl)))) (else (error "match: no arm matches" %m4))))) (if (a64-isrex b0) (let ((%m5 b0)) (cond ((and (pair? %m5) (equal? (car %m5) 'rex) (pair? (cdr %m5)) (pair? (cdr (cdr %m5))) (null? (cdr (cdr (cdr %m5))))) (let* ((bh (car (cdr %m5))) (ch (car (cdr (cdr %m5))))) (cl p0 q0 (if (= t0 15) (a64-rexEsc bh ch) (a64-rexNe bh ch t0))))) (else (error "match: no arm matches" %m5)))) (if (a64-isrex t0) (let ((%m6 t0)) (cond ((and (pair? %m6) (equal? (car %m6) 'rex) (pair? (cdr %m6)) (pair? (cdr (cdr %m6))) (null? (cdr (cdr (cdr %m6))))) (let* ((bh (car (cdr %m6))) (ch (car (cdr (cdr %m6))))) (cl q0 p0 (a64-rexNe (list 'anwl bh) (list 'anwl ch) b0)))) (else (error "match: no arm matches" %m6)))) (cl p0 q0 (list 'La1i (a64-ne b0 t0))))))))) (else (error "match: no arm matches" %m2))))))
					(else (error "match: no arm matches" %m1)))))
		(define (a64-path k pf)
			(let ((%m7 k))
				(cond ((equal? %m7 0) (list 'orld (list 'orld pf)))
					((equal? %m7 1) (list 'orld (list 'orrd pf)))
					((equal? %m7 2) (list 'orrd (list 'orld (list 'orld pf))))
					((equal? %m7 3) (list 'orrd (list 'orld (list 'orrd pf))))
					((equal? %m7 4) (list 'orrd (list 'orrd (list 'orld pf))))
					((equal? %m7 5) (list 'orrd (list 'orrd (list 'orrd (list 'orld pf)))))
					((equal? %m7 6) (list 'orrd (list 'orrd (list 'orrd (list 'orrd pf)))))
					(else (error "match: no arm matches" %m7)))))
		(define (a64-insPf k n tg hit intro)
			(mm1-lazy
				(let*
					((b
							(lambda (j)
								(let ((%m9 (a64-br j))) (cond ((and (pair? %m9) (pair? (cdr %m9)) (pair? (cdr (cdr %m9))) (pair? (cdr (cdr (cdr %m9)))) (pair? (cdr (cdr (cdr (cdr %m9))))) (null? (cdr (cdr (cdr (cdr (cdr %m9))))))) (let* ((vs (car %m9)) (b0 (car (cdr %m9))) (p0 (car (cdr (cdr %m9)))) (b1 (car (cdr (cdr (cdr %m9))))) (p1 (car (cdr (cdr (cdr (cdr %m9))))))) (a64-under vs (if (= j k) hit (a64-clashPf (a64-br j) tg))))) (else (error "match: no arm matches" %m9)))))))
					(fresh
						(a64-exp n
							(list 'ibid
								(list 'eord (list 'eord (b 0) (b 1)) (list 'eord (list 'eord (b 2) (b 3)) (list 'eord (b 4) (list 'eord (b 5) (b 6)))))
								(list 'exp (a64-path k intro))))))))
		(define (a64-rexIns k y tc)
			(mm1-lazy
				(let ((g (lambda (i) (a64-pj i 7))))
					(let ((gu (lambda (i) (list 'anwl (a64-pj i 7)))))
						(let
							((rx `(a64o_rexInj (Lsyl anll (Lsyl anl anr)) (Lsyl anrl (Lsyl anl anr)) ,(gu 1) ,(gu 3) (a64o_atFun (Lsyl anll (Lsyl anr anr)) ,(gu 5)))))
							(let
								((mx `(a64o_modrmInj (Lsyl anlr (Lsyl anl anr)) (Lsyl anrr (Lsyl anl anr)) ,(gu 2) ,(gu 4) (a64o_atFun (Lsyl anrl (Lsyl anr anr)) ,(gu 7)))))
								(tac-bind (tac-bind (mm1-call tc `(a64c_gprD (Lsyl anr ,rx) (Lsyl anr ,mx)) `(a64c_gprD (Lsyl anl ,rx) (Lsyl anl ,mx))) (lambda (%u11) (tac-return `(iand (Lsyl anl (Lsyl anrr (Lsyl anr anr))) (mpbid ,%u11 (Lsyl anr (Lsyl anrr (Lsyl anr anr)))))))) (lambda (hit) (let ((L (lambda (i) (a64-up (g i) 5)))) (let ((eq (lambda (j) (list 'Lsyl 'anr (a64-up 'anr j))))) (let ((ea (eq 3))) (let ((eb (eq 2))) (let ((ec (eq 1))) (let ((ed (eq 0))) (let ((spec (a64-up 'anr 4))) (tac-bind (tac-bind (mm1-call tc `(a64c_gprD ,ec ,ed) `(a64c_gprD ,ea ,eb)) (lambda (%u12) (tac-return `(iand (iand (iand (mpbird (a64c_bitD ,ea) ,(L 1)) (mpbird (a64c_lowD ,eb) ,(L 2))) (iand (mpbird (a64c_bitD ,ec) ,(L 3)) (mpbird (a64c_lowD ,ed) ,(L 4)))) (iand (iand (mpbird (a64c_atBD (a64c_rexD ,ea ,ec)) ,(L 5)) ,(L 6)) (iand (mpbird (a64c_atBD (a64c_modrmD ,eb ,ed)) ,(L 7)) (iand (Lsyl anl ,spec) (mpbird ,%u12 (Lsyl anr ,spec))))))))) (lambda (body) (let ((nat (lambda (i) (list 'Lsyl 'anl (list 'a64o_bit (g i)))))) (let ((intro `(!! opsUseNat a ,(a64-up (nat 1) 1) (!! opsUseNat b ,(a64-up `(Lsyl anl ,(g 2)) 2) (!! opsUseNat c ,(a64-up (nat 3) 3) (!! opsUseNat d ,(a64-up `(Lsyl anl ,(g 4)) 4) (Lsyl (!! iex a) (Lsyl (!! iex b) (Lsyl (!! iex c) (Lsyl (!! iex d) ,body)))))))))) (a64-insPf k 7 (list (list 'rex (g 1) (g 3)) (g 5) y (g 6)) hit intro))))))))))))))))))))
		(define a64-id '(La1i mEqId))
		# `MOV r/m64, r64` at `P` steps exactly as `a64_movR` with these fields
		(theorem F a64i_movR ((M A B C D P R N S class))
			#"a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M P mz (a64_rex A C) -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) -> a64_at M P u2 (a64_modrm B D) -> (a64_ins M P R N S <-> (N = pAdd P (Tb1 u1) /\ x_movEffect R S (a64_gpr C D) (x_reg R (a64_gpr A B))))"
			(mm1-proof (a64-rexIns 1 137 (lambda (x y) `(a64c_effD ,a64-id ,a64-id ,x (Lsyl x_atCong ,y))))))
		# `MOV r64, imm64` at `P` steps exactly as `a64_movI` with these fields
		(theorem F a64i_movI ((M H L P R N S class))
			#"a64_bit H -> a64_low L -> a64_at M P mz (a64_rex mz H) -> a64_at M P u1 (pAdd x_movRax L) -> x_fetchImm M P -> (a64_ins M P R N S <-> (N = pAdd P x_lenMov /\ x_movEffect R S (a64_gpr H L) (x_imm M P)))"
			(mm1-proof
				(let*
					((g (lambda (i) (a64-pj i 5))) (gu (lambda (i) (list 'anwl (a64-pj i 5))))
						(b0 '(La1i (orl mEqId)))
						(hH
							`(Lsyl anr
								(a64o_rexInj ,b0 (Lsyl anl (Lsyl anl anr)) ,b0 ,(gu 1) (a64o_atFun (Lsyl anll (Lsyl anr anr)) ,(gu 3)))))
						(lL
							(list 'Lmpd `(a64o_atFun (Lsyl anlr (Lsyl anr anr)) ,(gu 4))
								(list 'Lmpd (list 'La1i (a64-nat 184)) `(sylc word_cancel (Lsyl anl (Lsyl anr (Lsyl anl anr))) (anwl (Lsyl anl ,(g 2)))))))
						(T '(Lsyl anrr (Lsyl anr anr)))
						(hit
							`(iand (Lsyl anl ,T)
								(mpbid (a64c_effD ,a64-id ,a64-id (a64c_gprD ,hH ,lL) ,a64-id) (Lsyl anr ,T))))
						(L (lambda (i) (a64-up (g i) 3))) (eh '(Lsyl anr (Lsyl anr anl))) (el '(Lsyl anr anr))
						(spec (a64-up 'anr 2))
						(body
							`(iand (iand (mpbird (a64c_bitD ,eh) ,(L 1)) (mpbird (a64c_lowD ,el) ,(L 2)))
								(iand (iand (mpbird (a64c_atBD (a64c_rexD ,a64-id ,eh)) ,(L 3)) (mpbird (a64c_atBD (Taddeq2d ,el)) ,(L 4))) (iand ,(L 5) (iand (Lsyl anl ,spec) (mpbird (a64c_effD ,a64-id ,a64-id (a64c_gprD ,eh ,el) ,a64-id) (Lsyl anr ,spec)))))))
						(intro
							`(!! opsUseNat h ,(a64-up `(Lsyl anl (a64o_bit ,(g 1))) 1)
								(!! opsUseNat l ,(a64-up `(Lsyl anl ,(g 2)) 2) (Lsyl (!! iex h) (Lsyl (!! iex l) ,body))))))
					(a64-insPf 0 5 (list (list 'rex b0 (g 1)) (g 3) (list 'mi `(Lsyl anl ,(g 2))) (g 4)) hit
						intro))))
		# `JRCXZ rel8` at `P` steps exactly as `a64_jrcxz`
		(theorem F a64i_jrcxz ((M P R N S class))
			#"a64_at M P mz (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) -> x_fetchAt M P u1 -> (a64_ins M P R N S <-> (S = R /\ (x_reg R x_rcx = mz /\ a64_rel8 P (x_codeAt M P u1) N \/ ~ x_reg R x_rcx = mz /\ N = pAdd P u2)))"
			(mm1-proof
				(let* ((g (lambda (i) (a64-pj i 2))))
					(a64-insPf 4 2 (list 227 (g 1) '() '()) '(Lsyl anr anr)
						`(iand (iand (anwl ,(g 1)) (anwl ,(g 2))) anr)))))
		# `JMP RCX` at `P` steps exactly as `a64_jmpRcx`
		(theorem F a64i_jmp ((M P R N S class))
			#"a64_at M P mz (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) -> (a64_ins M P R N S <-> (S = R /\ N = x_reg R x_rcx))"
			(mm1-proof
				(let* ((g (lambda (i) (a64-pj i 2))))
					(a64-insPf 5 2 (list 255 (g 1) 225 (g 2)) '(Lsyl anr anr)
						`(iand (iand (anwl ,(g 1)) (anwl ,(g 2))) anr)))))
		# `NOP` at `P` steps exactly as `a64_nop`
		(theorem F a64i_nop ((M P R N S class))
			#"a64_at M P mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))) -> (a64_ins M P R N S <-> (S = R /\ N = pAdd P u1))"
			(mm1-proof (a64-insPf 6 1 (list 144 'Lid '() '()) '(Lsyl anr anr) '(iand (anwl Lid) anr))))
		# `ADD r/m64, r64` at `P` steps exactly as `a64_add` with these fields
		(theorem F a64i_add ((M A B C D P R N S class))
			#"a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M P mz (a64_rex A C) -> a64_at M P u1 u1 -> a64_at M P u2 (a64_modrm B D) -> (a64_ins M P R N S <-> (N = pAdd P (Tb1 u1) /\ a64_arith R S (a64_gpr C D) (a64_wrap (pAdd (x_reg R (a64_gpr C D)) (x_reg R (a64_gpr A B))))))"
			(mm1-proof
				(a64-rexIns 2 1
					(lambda (x y)
						`(a64c_arithD ,a64-id ,a64-id ,x
							(Lsyl a64_wrapCong (Taddeqd (Lsyl x_atCong ,x) (Lsyl x_atCong ,y))))))))
		# `SUB r/m64, r64` at `P` steps exactly as `a64_sub` with these fields
		(theorem F a64i_sub ((M A B C D P R N S class))
			#"a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M P mz (a64_rex A C) -> a64_at M P u1 (Tb1 (Tb0 (Tb0 (Tb1 u2)))) -> a64_at M P u2 (a64_modrm B D) -> (a64_ins M P R N S <-> (N = pAdd P (Tb1 u1) /\ (a64_arith R S (a64_gpr C D) (x_reg S (a64_gpr C D)) /\ (x_word (x_reg S (a64_gpr C D)) /\ a64_wrap (pAdd (x_reg R (a64_gpr A B)) (x_reg S (a64_gpr C D))) = a64_wrap (x_reg R (a64_gpr C D))))))"
			(mm1-proof
				(a64-rexIns 3 41
					(lambda (x y)
						`(aneqd (a64c_arithD ,a64-id ,a64-id ,x (Lsyl x_atCong ,x))
							(aneqd (Lsyl hWordCong (Lsyl x_atCong ,x))
								(Teqeqd (Lsyl a64_wrapCong (Taddeqd (Lsyl x_atCong ,y) (Lsyl x_atCong ,x))) (Lsyl a64_wrapCong (Lsyl x_atCong ,x)))))))))
		# No instruction form starts with the `syscall` prefix
		(theorem F a64_sysAt ((M P class)) #"x_sysPrefix M P -> a64_at M P mz x_escape"
			(let* ((e '(Dadd02 (Lsyl ripNat (Lsyl anll (Lsyl anl anl))))))
				`(iand (mpbird (Lsyl a64c_fetch ,e) (Lsyl anl anl)) (mEqTrd (Lsyl x_byteCong ,e) anrl))))
		(theorem F a64_sysNoIns ((M P R N S class)) #"x_sysPrefix M P -> ~ a64_ins M P R N S"
			(mm1-proof
				(let*
					((tg (list 15 'a64_sysAt '() '()))
						(b
							(lambda (j)
								(let ((%m12 (a64-br j))) (cond ((and (pair? %m12) (pair? (cdr %m12)) (pair? (cdr (cdr %m12))) (pair? (cdr (cdr (cdr %m12)))) (pair? (cdr (cdr (cdr (cdr %m12))))) (null? (cdr (cdr (cdr (cdr (cdr %m12))))))) (let* ((vs (car %m12)) (b0 (car (cdr %m12))) (p0 (car (cdr (cdr %m12)))) (b1 (car (cdr (cdr (cdr %m12))))) (p1 (car (cdr (cdr (cdr (cdr %m12))))))) (a64-under vs (a64-clashPf (a64-br j) tg)))) (else (error "match: no arm matches" %m12)))))))
					(fresh
						(list 'Lsyl 'inot
							(list 'eord (list 'eord (b 0) (b 1))
								(list 'eord (list 'eord (b 2) (b 3)) (list 'eord (b 4) (list 'eord (b 5) (b 6))))))))))
		(theorem F a64s_emitRax ((M P R N S B Z D class) (e set))
			#"x_emitStep M P R N S B Z D e -> x_reg R x_rax = u1"
			'(Lsyl anll (Lsyl anlr (Lsyl anl anl))))
		(theorem F a64s_noEmitR ((M class) (p r p2 r2 t2 t set) (bound b z d e set))
			#"~ x_reg r x_rax = u1 -> ~ E. b E. z E. d E. e (x_emitStep M p r p2 r2 b z d e /\ zOp e t2 t)"
			'(!! nexd b @ !! nexd z @ !! nexd d @ !! nexd e @ con3 (Lsyl a64s_emitRax anl)))
		# Register words and kept states
		(theorem F a64_regWordS ((M P R J class))
			#"x_state M P R -> pNat J -> paLT J (ms u10) -> x_word (x_reg R J)"
			(fresh
				'(exp @ exp @ !! opsUseNat j anlr @ mpbid (Lsyl hWordCong (Lsyl x_atCong (Lsyl anr anr)))
					(Lmpd (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl anr anl)))
						(Lsyl (!! eal j) (Lsyl anr (Lsyl anll anl)))))))
		(theorem F a64_regWord ((M P R J class))
			#"x_state M P R -> pNat J -> paLT J u10 -> x_word (x_reg R J)"
			'(exp @ exp @ Lmpd (Lmpd (La1i (ordLtSuccSelf tu10)) (sylc ordTrans anlr anr))
				(sylc a64_regWordS anll anlr)))
		(theorem F a64_movState ((M P R S J V N class))
			#"x_state M P R -> x_word N -> x_word V -> x_movEffect R S J V -> x_state M N S"
			(mm1-proof
				(let* ((g (lambda (i) (a64-pj i 4))))
					(fresh
						(a64-exp 4
							`(iand (iand (Lsyl anl (Lsyl anl ,(g 1))) ,(g 2))
								(Lmpd (Lsyl anr ,(g 1)) (!! alimd j (imim2d (exp (casesd (exp (mpbird (Lsyl hWordCong (mEqTrd (Lsyl x_atCong anr) (Lsyl anl ,(a64-up (g 4) 2)))) ,(a64-up (g 3) 2))) (exp (mpbird (Lsyl hWordCong (Lmpd anr (Lsyl (!! eal j) (Lsyl anr ,(a64-up (g 4) 2))))) (Lsyl anr anl))))))))))))))
		(theorem F a64_immWord ((M P class))
			#"x_fetchImm M P -> pNat (x_imm M P) /\ paLT (x_imm M P) word_mod64"
			'(x_prepend tu100000000000000 (Lsyl x_fetchBound (Lsyl anll (Lsyl anl anl))) @ x_prepend
				tu1000000000000 (Lsyl x_fetchBound (Lsyl anlr (Lsyl anl anl))) @ x_prepend tu10000000000
				(Lsyl x_fetchBound (Lsyl anr (Lsyl anl anl))) @ x_prepend tu100000000
				(Lsyl x_fetchBound (Lsyl anr anl)) @ x_prepend tu1000000
				(Lsyl x_fetchBound (Lsyl anll (Lsyl anl anr))) @ x_prepend tu10000
				(Lsyl x_fetchBound (Lsyl anlr (Lsyl anl anr))) @ x_prepend tu100
				(Lsyl x_fetchBound (Lsyl anr (Lsyl anl anr))) (Lsyl x_fetchBound (Lsyl anr anr))))
		# Successor rips and banks are sets
		(def F local a64b_isSet ((A class) (dummy x set)) wff #"E. x x = A")
		(theorem F a64b_natSet ((A class)) #"pNat A -> a64b_isSet A"
			(fresh '(!! eximi x anr)))
		(theorem F a64b_selfSet ((r set)) #"a64b_isSet r"
			(fresh '(!! eximi y (bi2i mSetEq) (! ax_6 y r))))
		(theorem F a64b_clCong ((a b set) (A class)) #"a =s b -> (a ec. A <-> b ec. A)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F a64b_atPair ((r i c y set)) #"zOp i c y -> bytes_at r i c -> y es. r"
			(fresh
				'(Lcom12 @ !! eex p @ exp @ sylc memberFlip (sylc opUnique anr anll)
					(Lsyl (bi1i mMember) anlr))))
		(theorem F a64b_putSub ((r j v k y set)) #"zOp j v k -> y ec. x_put r j v -> y es. r \/ y =s k"
			(mm1-proof
				(let*
					((zjv
							'(mpbid
								(bitrd (Lsyl a64c_opL (Lsyl (bi1i mSetEq) (Lsyl anl anr))) (Lsyl a64c_opR (Lsyl (bi1i mSetEq) (Lsyl anr anr))))
								(Lsyl anll anl))))
					(fresh
						`(Lcom12
							(Lsyl
								(!! eex i (!! eex c (exp (Lmpd (Lsyl anr anl) (eord (exp (orrd (sylc opUnique ,zjv (Lsyl anr anl)))) (exp (orld (sylc a64b_atPair (Lsyl anll anl) (Lsyl anr anr)))))))))
								(bi1i (!! relationBit i c))))))))
		(theorem F a64b_putSet ((r j v set)) #"a64b_isSet (x_put r j v)"
			(fresh
				'(ax_mp tru @ !! opsUse k (La1i (! orderedPairExists j v k)) @ !! opsUse b
					(La1i (! insertExists r k b)) @ !! opsUse x (La1i (! separate b x z #"z ec. x_put r j v"))
					@ Lsyl (!! iex x) @ !! iald y @ bitrd (La1i mMember) @ bitrd
					(Lsyl (!! get z @ bi1d @ bieqd elemEq (aneqd elemEq a64b_clCong)) anr) @ ibid (La1i anr) @
					exp @ iand
					(mpbird (Lsyl insertAt (Lsyl anr (Lsyl anl anl)))
						(Lmpd anr (Lsyl a64b_putSub (Lsyl anr (Lsyl anl (Lsyl anl anl)))))) anr)))
		(theorem F a64b_putCong ((R J V K W class)) #"J = K -> V = W -> x_put R J V = x_put R K W"
			(fresh
				'(exp @ a64c_rel @ oreqd (aneqd (Lsyl Teqeq2 anl) (Lsyl Teqeq2 anr))
					(aneq1d @ noteqd @ Lsyl Teqeq2 anl))))
		(theorem F a64b_putIs ((r set) (J V class)) #"pNat J -> pNat V -> a64b_isSet (x_put r J V)"
			(fresh
				'(exp @ !! opsUseNat j anl @ !! opsUseNat v (anwl anr) @ sylc (!! x_setTransfer x)
					(sylc a64b_putCong (opsSym (Lsyl anr (Lsyl anr anl))) (opsSym (Lsyl anr anr)))
					(La1i (! a64b_putSet r j v)))))
		(theorem F a64_frameAt ((R J V A class)) #"pNat A -> ~ A = J -> x_at (x_put R J V) A = x_at R A"
			(fresh
				'(exp @ !! opsUseNat a anl @ mEqTrd (Lsyl x_atCong (opsSym (Lsyl anr anr))) @ mEqTrd
					(Lsyl x_putFrame (mtbid (Lsyl Teqeq1 (opsSym (Lsyl anr anr))) (Lsyl anr anl)))
					(Lsyl x_atCong (Lsyl anr anr)))))
		# Writing a word below `16` gives an ADD/SUB result bank when the flags are a word
		(theorem F a64_putArith ((M P R J V class))
			#"x_state M P R -> pNat J -> paLT J u10 -> pNat V -> a64_arith R (x_put R J V) J V"
			(mm1-proof
				(let*
					((g (lambda (i) (a64-pj i 4)))
						(neF `(Lsyl (con3 Teqcom) (a64o_geNe pZeroNat tu10 (Tadd0 tu10) ,(g 3)))))
					(fresh
						(a64-exp 4
							`(iand
								(iand (sylc bankValue ,(g 2) ,(g 4)) (mpbird (Lsyl hWordCong (Lmpd ,neF (La1i (a64_frameAt bankFlagsNat)))) (Lmpd (La1i (ordLtSuccSelf tu10)) (sylc a64_regWordS ,(g 1) (La1i bankFlagsNat)))))
								(!! iald j (La1i (Lsyl ax_1 x_putFrame)))))))))
		# A SUB result exists for words
		(theorem F a64_subExists
			((G wff) (X Y class) (bound c set) (wx #"G -> x_word X") (wy #"G -> x_word Y"))
			#"G -> E. c (x_word c /\ a64_wrap (pAdd Y c) = X)"
			(mm1-proof
				(let*
					((ea '(Lsyl anr (Lsyl anr anl))) (eb '(Lsyl anr anr))
						(ba
							`(iand (Lsyl anl (Lsyl anr anl))
								(mpbird (Lsyl word_ltCongL ,ea) (Lsyl anr (anwl (anwl wx))))))
						(bb
							`(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL ,eb) (Lsyl anr (anwl (anwl wy))))))
						(S `(mpbid (anwl ,(a64-ap 'a64_subAt ba bb)) anr)))
					(fresh
						`(!! opsUseNat a (Lsyl anl wx)
							(!! opsUseNat b (anwl (Lsyl anl wy))
								(Lmpd ,(a64-ap 'word_subTotal '(La1i word_mod64Nat) ba bb) (!! eximd c (exp (iand (Lsyl anl ,S) (mEqTrd (Lsyl a64_wrapCong (Lsyl Taddeq1 (opsSym (anwl ,eb)))) (mEqTrd (Lsyl anr ,S) (anwl ,ea)))))))))))))
		# `X + 2^64 - 256 + 256` is `X` modulo `2^64`
		(theorem F a64_wrapBack ((X class))
			#"pNat X -> a64_wrap (pAdd (a64_wrap (pAdd X (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 uffffffffffffff)))))))))) u100) = a64_wrap X"
			(let*
				((nM '(La1i word_mod64Nat)) (nK (list 'La1i (a64-nat (- (expt 2 64) 256))))
					(nXK `(sylc pAddNat Lid ,nK)) (nW `(Lsyl anl (Lsyl a64_wrapRem ,nXK)))
					(n256 '(La1i tu100)) (nY `(sylc pAddNat ,nXK ,n256)) (nW2 `(sylc pAddNat ,nW ,n256))
					(m2
						`(word_modShift ,nM ,nW ,nXK ,n256
							(word_modRem ,nM ,nXK (Lsyl anr (Lsyl a64_wrapRem ,nXK)))))
					(e
						(list 'mEqTrd `(Lsyl Taddeq1 (Dmul01 ,nM))
							(list 'mEqTrd `(Dadd01 ,nY)
								(list 'mEqTrd `(Daddass Lid ,nK ,n256) (list 'mEqTrd (list 'Lsyl 'Taddeq2 (list 'La1i (a64-add (- (expt 2 64) 256) 256))) `(mEqTrd (Daddcom Lid ,nM) (opsSym (Lsyl Taddeq1 (mEqTrd (La1i (Tmuleq1 Tb10)) (Dmul11 ,nM))))))))))
					(m4 `(word_modTr ,nM ,nW2 ,nY Lid ,m2 (word_modI (La1i pZeroNat) (La1i tu1) ,e)))
					(nR `(Lsyl anl (Lsyl a64_wrapRem ,nW2))) (rR `(Lsyl anr (Lsyl a64_wrapRem ,nW2)))
					(m6
						`(word_modTr ,nM Lid ,nW2 ,nR (word_modSym ,m4)
							(word_modSym (word_modRem ,nM ,nW2 ,rR)))))
				`(opsSym (Lsyl a64_wrapEq (iand ,nR (word_modToRem ,nM Lid ,nR (Lsyl anl ,rR) ,m6))))))
		(define (a64-iota a b) (if (> a b) '() (cons a (a64-iota (+ a 1) b))))
		(define (a64-liveBody g n next nN sv spec)
			(let* ((L (lambda (i) (a64-up (g i) 3))))
				`(!! opsUse x (Lsyl a64b_natSet ,(nN g))
					(!! opsUse y (anwl ,(sv g))
						(Lmpd (La1i (! a64s_cfgExists w x y tr))
							(!! eximd w
								(exp (mpbird ,(mm1-apply-spread a64-ap (list '!! next 'x 'y) (map L (a64-iota 1 n))) (Lsyl (!! iex x) (Lsyl (!! iex y) (iand anr ,(spec L (a64-up 'anr 2) (a64-up 'anr 1)))))))))))))
		(define (a64-liveBody%m g n next nN sv spec)
			(mm1-lazy
				(let*
					((L
							(mm1-efn
								(lambda (i) (mm1-lazy (tac-bind (mm1-call g i) (lambda (%v14) (tac-return (a64-up %v14 3)))))))))
					(tac-bind (mm1-call nN g)
						(lambda (%u15)
							(tac-bind (mm1-call sv g)
								(lambda (%u16) (tac-bind (tac-bind (mm1-map L (a64-iota 1 n)) (lambda (%v17) (tac-return (mm1-apply-spread a64-ap (list '!! next 'x 'y) %v17)))) (lambda (%u18) (tac-bind (mm1-call spec L (a64-up 'anr 2) (a64-up 'anr 1)) (lambda (%u19) (tac-return `(!! opsUse x (Lsyl a64b_natSet ,%u15) (!! opsUse y (anwl ,%u16) (Lmpd (La1i (! a64s_cfgExists w x y tr)) (!! eximd w (exp (mpbird ,%u18 (Lsyl (!! iex x) (Lsyl (!! iex y) (iand anr ,%u19)))))))))))))))))))))
		(define (a64-live n next nN sv spec)
			(mm1-lazy
				(tac-bind
					(tac-bind (a64-liveBody%m (lambda (i) (a64-pj i n)) n next nN sv spec)
						(lambda (%v20) (tac-return (a64-exp n %v20)))) (lambda (%v21) (fresh %v21)))))
		(define (a64-pnat g) (list 'Lsyl 'anl (list 'Lsyl 'anlr (g 1))))
		(define (a64-pnat%m g)
			(mm1-lazy
				(tac-bind (tac-bind (mm1-call g 1) (lambda (%v22) (tac-return (list 'Lsyl 'anlr %v22))))
					(lambda (%v23) (tac-return (list 'Lsyl 'anl %v23))))))
		(define (a64-gprN g i j) (list 'Lsyl 'anl (a64-ap 'a64_gprWord (g i) (g j))))
		(define (a64-gprN%m g i j)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call g i)
						(lambda (%v24)
							(tac-bind (mm1-call g j)
								(lambda (%v25) (tac-return (a64-ap 'a64_gprWord %v24 %v25))))))
					(lambda (%v26) (tac-return (list 'Lsyl 'anl %v26))))))
		(define (a64-gprL g i j) (list 'Lsyl 'anr (a64-ap 'a64_gprWord (g i) (g j))))
		(define (a64-gprL%m g i j)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call g i)
						(lambda (%v27)
							(tac-bind (mm1-call g j)
								(lambda (%v28) (tac-return (a64-ap 'a64_gprWord %v27 %v28))))))
					(lambda (%v29) (tac-return (list 'Lsyl 'anr %v29))))))
		(define (a64-regN g i j)
			(list 'Lsyl 'anl (a64-ap 'a64_regWord (g 1) (a64-gprN g i j) (a64-gprL g i j))))
		(define (a64-regN%m g i j)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call g 1)
						(lambda (%v30)
							(tac-bind (a64-gprN%m g i j)
								(lambda (%v31) (tac-bind (a64-gprL%m g i j) (lambda (%v32) (tac-return (a64-ap 'a64_regWord %v30 %v31 %v32))))))))
					(lambda (%v33) (tac-return (list 'Lsyl 'anl %v33))))))
		(define (a64-addN g)
			(list 'Lsyl 'anl (list 'Lsyl 'a64_wrapRem (list 'sylc 'pAddNat (a64-regN g 4 5) (a64-regN g 2 3)))))
		(define (a64-addN%m g)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (a64-regN%m g 4 5)
							(lambda (%v34)
								(tac-bind (a64-regN%m g 2 3) (lambda (%v35) (tac-return (list 'sylc 'pAddNat %v34 %v35))))))
						(lambda (%v36) (tac-return (list 'Lsyl 'a64_wrapRem %v36))))
					(lambda (%v37) (tac-return (list 'Lsyl 'anl %v37))))))
		(define (a64-next n i0 ne ins hs)
			(let* ((g (lambda (i) (a64-pj i n))))
				(a64-exp n
					(list 'bitrd (a64-ap 'a64s_silent (g i0) (ne g) (g n))
						(list '!! 'exeqd 'p2
							(list '!! 'exeqd 'r2 (list 'aneq2d (mm1-apply-spread a64-ap ins (map g hs)))))))))
		(define (a64-next%m n i0 ne ins hs)
			(mm1-lazy
				(let* ((g (lambda (i) (a64-pj i n))))
					(tac-bind
						(tac-bind
							(tac-bind (mm1-call ne g)
								(lambda (%v38) (tac-return (a64-ap 'a64s_silent (g i0) %v38 (g n)))))
							(lambda (%v39)
								(tac-return (list 'bitrd %v39 (list '!! 'exeqd 'p2 (list '!! 'exeqd 'r2 (list 'aneq2d (mm1-apply-spread a64-ap ins (map g hs)))))))))
						(lambda (%v40) (tac-return (a64-exp n %v40)))))))
		(define (a64-litEsc y) (lambda (g) (list 'La1i (a64-ne y 15))))
		# `MOV r64, imm64`
		(theorem F a64_movINext ((M H L class) (p r tr u w set) (bound p2 r2 set))
			#"x_state M p r -> a64_bit H -> a64_low L -> a64_at M p mz (a64_rex mz H) -> a64_at M p u1 (pAdd x_movRax L) -> x_fetchImm M p -> a64_cfg p r tr u -> (iterEdge u w (a64_step M) <-> E. p2 E. r2 (a64_cfg p2 r2 tr w /\ (p2 = pAdd p x_lenMov /\ x_movEffect r r2 (a64_gpr H L) (x_imm M p))))"
			(mm1-proof
				(a64-next%m 7 4
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (mm1-call g 2) (lambda (%v41) (tac-return (a64-rexEsc '(La1i (orl mEqId)) %v41)))))))
					'a64i_movI '(2 3 4 5 6))))
		(theorem F a64_movILive ((M H L class) (p r tr u set) (bound w set))
			#"x_state M p r -> a64_bit H -> a64_low L -> a64_at M p mz (a64_rex mz H) -> a64_at M p u1 (pAdd x_movRax L) -> x_fetchImm M p -> a64_cfg p r tr u -> E. w iterEdge u w (a64_step M)"
			(mm1-proof
				(let*
					((nJ
							(mm1-efn
								(lambda (g) (mm1-lazy (tac-bind (tac-bind (mm1-call g 2) (lambda (%v42) (tac-bind (mm1-call g 3) (lambda (%v43) (tac-return (a64-ap 'a64_gprWord %v42 %v43)))))) (lambda (%v44) (tac-return (list 'Lsyl 'anl %v44))))))))
						(nV
							(mm1-efn
								(lambda (g) (mm1-lazy (tac-bind (tac-bind (mm1-call g 6) (lambda (%v45) (tac-return (list 'Lsyl 'a64_immWord %v45)))) (lambda (%v46) (tac-return (list 'Lsyl 'anl %v46)))))))))
					(a64-live 7 'a64_movINext
						(mm1-efn
							(lambda (g)
								(mm1-lazy (tac-bind (a64-pnat%m g) (lambda (%v47) (tac-return (list 'sylc 'pAddNat %v47 (list 'La1i (a64-nat 10)))))))))
						(mm1-efn
							(lambda (g)
								(mm1-lazy (tac-bind (mm1-call nJ g) (lambda (%v48) (tac-bind (mm1-call nV g) (lambda (%v49) (tac-return (list 'sylc 'a64b_putIs %v48 %v49)))))))))
						(mm1-efn
							(lambda (L ex ey)
								(mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-call nJ L) (lambda (%v50) (tac-bind (mm1-call nV L) (lambda (%v51) (tac-return (list 'sylc 'x_putMove %v50 %v51)))))) (lambda (%v52) (tac-return (list 'mpbird (list 'a64c_effD a64-id ey a64-id a64-id) %v52)))) (lambda (%v53) (tac-return (list 'iand ex %v53)))))))))))
		(theorem F a64_movIState ((M H L class) (p r p2 r2 set))
			#"x_state M p r -> a64_bit H -> a64_low L -> x_fetchImm M p -> x_movEffect r r2 (a64_gpr H L) (x_imm M p) -> x_word p2 -> x_state M p2 r2"
			(let* ((g (lambda (i) (a64-pj i 6))))
				(a64-exp 6 (a64-ap 'a64_movState (g 1) (g 6) (list 'Lsyl 'a64_immWord (g 4)) (g 5)))))
		# `MOV r/m64, r64`
		(theorem F a64_movRNext ((M A B C D class) (p r tr u w set) (bound p2 r2 set))
			#"x_state M p r -> a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M p mz (a64_rex A C) -> a64_at M p u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) -> a64_at M p u2 (a64_modrm B D) -> a64_cfg p r tr u -> (iterEdge u w (a64_step M) <-> E. p2 E. r2 (a64_cfg p2 r2 tr w /\ (p2 = pAdd p (Tb1 u1) /\ x_movEffect r r2 (a64_gpr C D) (x_reg r (a64_gpr A B)))))"
			(mm1-proof
				(a64-next%m 9 6
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (mm1-call g 2) (lambda (%v54) (tac-bind (mm1-call g 4) (lambda (%v55) (tac-return (a64-rexEsc %v54 %v55)))))))))
					'a64i_movR '(2 3 4 5 6 7 8))))
		(theorem F a64_movRLive ((M A B C D class) (p r tr u set) (bound w set))
			#"x_state M p r -> a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M p mz (a64_rex A C) -> a64_at M p u1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) -> a64_at M p u2 (a64_modrm B D) -> a64_cfg p r tr u -> E. w iterEdge u w (a64_step M)"
			(mm1-proof
				(a64-live 9 'a64_movRNext
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (a64-pnat%m g) (lambda (%v56) (tac-return (list 'sylc 'pAddNat %v56 (list 'La1i (a64-nat 3)))))))))
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (a64-gprN%m g 4 5) (lambda (%v57) (tac-bind (a64-regN%m g 2 3) (lambda (%v58) (tac-return (list 'sylc 'a64b_putIs %v57 %v58)))))))))
					(mm1-efn
						(lambda (L ex ey)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (a64-gprN%m L 4 5) (lambda (%v59) (tac-bind (a64-regN%m L 2 3) (lambda (%v60) (tac-return (list 'sylc 'x_putMove %v59 %v60)))))) (lambda (%v61) (tac-return (list 'mpbird (list 'a64c_effD a64-id ey a64-id a64-id) %v61)))) (lambda (%v62) (tac-return (list 'iand ex %v62))))))))))
		(theorem F a64_movRState ((M A B C D class) (p r p2 r2 set))
			#"x_state M p r -> a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> x_movEffect r r2 (a64_gpr C D) (x_reg r (a64_gpr A B)) -> x_word p2 -> x_state M p2 r2"
			(let* ((g (lambda (i) (a64-pj i 7))) (w (a64-ap 'a64_gprWord (g 2) (g 3))))
				(a64-exp 7
					(a64-ap 'a64_movState (g 1) (g 7)
						(a64-ap 'a64_regWord (g 1) (list 'Lsyl 'anl w) (list 'Lsyl 'anr w)) (g 6)))))
		# `ADD r/m64, r64`
		(theorem F a64_addNext ((M A B C D class) (p r tr u w set) (bound p2 r2 set))
			#"x_state M p r -> a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M p mz (a64_rex A C) -> a64_at M p u1 u1 -> a64_at M p u2 (a64_modrm B D) -> a64_cfg p r tr u -> (iterEdge u w (a64_step M) <-> E. p2 E. r2 (a64_cfg p2 r2 tr w /\ (p2 = pAdd p (Tb1 u1) /\ a64_arith r r2 (a64_gpr C D) (a64_wrap (pAdd (x_reg r (a64_gpr C D)) (x_reg r (a64_gpr A B)))))))"
			(mm1-proof
				(a64-next%m 9 6
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (mm1-call g 2) (lambda (%v63) (tac-bind (mm1-call g 4) (lambda (%v64) (tac-return (a64-rexEsc %v63 %v64)))))))))
					'a64i_add '(2 3 4 5 6 7 8))))
		(theorem F a64_addLive ((M A B C D class) (p r tr u set) (bound w set))
			#"x_state M p r -> a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M p mz (a64_rex A C) -> a64_at M p u1 u1 -> a64_at M p u2 (a64_modrm B D) -> a64_cfg p r tr u -> E. w iterEdge u w (a64_step M)"
			(mm1-proof
				(a64-live 9 'a64_addNext
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (a64-pnat%m g) (lambda (%v65) (tac-return (list 'sylc 'pAddNat %v65 (list 'La1i (a64-nat 3)))))))))
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (a64-gprN%m g 4 5) (lambda (%v66) (tac-bind (a64-addN%m g) (lambda (%v67) (tac-return (list 'sylc 'a64b_putIs %v66 %v67)))))))))
					(mm1-efn
						(lambda (L ex ey)
							(mm1-lazy
								(tac-bind (tac-bind (tac-bind (mm1-call L 1) (lambda (%v68) (tac-bind (a64-gprN%m L 4 5) (lambda (%v69) (tac-bind (a64-gprL%m L 4 5) (lambda (%v70) (tac-bind (a64-addN%m L) (lambda (%v71) (tac-return (a64-ap 'a64_putArith %v68 %v69 %v70 %v71)))))))))) (lambda (%v72) (tac-return (list 'mpbird (list 'a64c_arithD a64-id ey a64-id a64-id) %v72)))) (lambda (%v73) (tac-return (list 'iand ex %v73))))))))))
		# `SUB r/m64, r64`
		(theorem F a64_subNext ((M A B C D class) (p r tr u w set) (bound p2 r2 set))
			#"x_state M p r -> a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M p mz (a64_rex A C) -> a64_at M p u1 (Tb1 (Tb0 (Tb0 (Tb1 u2)))) -> a64_at M p u2 (a64_modrm B D) -> a64_cfg p r tr u -> (iterEdge u w (a64_step M) <-> E. p2 E. r2 (a64_cfg p2 r2 tr w /\ (p2 = pAdd p (Tb1 u1) /\ (a64_arith r r2 (a64_gpr C D) (x_reg r2 (a64_gpr C D)) /\ (x_word (x_reg r2 (a64_gpr C D)) /\ a64_wrap (pAdd (x_reg r (a64_gpr A B)) (x_reg r2 (a64_gpr C D))) = a64_wrap (x_reg r (a64_gpr C D)))))))"
			(mm1-proof
				(a64-next%m 9 6
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (mm1-call g 2) (lambda (%v74) (tac-bind (mm1-call g 4) (lambda (%v75) (tac-return (a64-rexEsc %v74 %v75)))))))))
					'a64i_sub '(2 3 4 5 6 7 8))))
		(theorem F a64_subLive ((M A B C D class) (p r tr u set) (bound w set))
			#"x_state M p r -> a64_bit A -> a64_low B -> a64_bit C -> a64_low D -> a64_at M p mz (a64_rex A C) -> a64_at M p u1 (Tb1 (Tb0 (Tb0 (Tb1 u2)))) -> a64_at M p u2 (a64_modrm B D) -> a64_cfg p r tr u -> E. w iterEdge u w (a64_step M)"
			(mm1-proof
				(let*
					((g (lambda (i) (a64-pj i 9)))
						(wr
							(mm1-efn
								(lambda (g i j) (mm1-lazy (tac-bind (mm1-call g 1) (lambda (%v76) (tac-bind (a64-gprN%m g i j) (lambda (%v77) (tac-bind (a64-gprL%m g i j) (lambda (%v78) (tac-return (a64-ap 'a64_regWord %v76 %v77 %v78))))))))))))
						(g2 (lambda (i) (if (= i 10) 'anr (list 'Lsyl (a64-pj i 9) 'anl))))
						(spec
							(mm1-efn
								(lambda (L ex ey) (mm1-lazy (tac-bind (a64-gprN%m L 4 5) (lambda (nJ) (tac-bind (tac-bind (tac-bind (mm1-call L 10) (lambda (%v79) (tac-return (list 'Lsyl 'anl %v79)))) (lambda (%v80) (tac-return (list 'Lsyl 'anl %v80)))) (lambda (nc) (let ((rv (list 'mEqTrd (list 'a64c_regD ey) (list 'sylc 'bankValue nJ nc)))) (tac-bind (mm1-call wr L 4 5) (lambda (w1) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call L 1) (lambda (%v81) (tac-bind (a64-gprL%m L 4 5) (lambda (%v82) (tac-return (a64-ap 'a64_putArith %v81 nJ %v82 nc)))))) (lambda (%v83) (tac-return (list 'mpbird (list 'a64c_arithD a64-id ey a64-id rv) %v83)))) (lambda (%v91) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call L 10) (lambda (%v84) (tac-return (list 'Lsyl 'anl %v84)))) (lambda (%v85) (tac-return (list 'mpbird (list 'Lsyl 'hWordCong rv) %v85)))) (lambda (%v89) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call L 10) (lambda (%v86) (tac-return (list 'Lsyl 'anr %v86)))) (lambda (%v87) (tac-return (list 'mEqTrd %v87 (list 'opsSym (list 'sylc 'a64_wrapId (list 'Lsyl 'anl w1) (list 'Lsyl 'anr w1))))))) (lambda (%v88) (tac-return (list 'mEqTrd (list 'Lsyl 'a64_wrapCong (list 'Taddeq2d rv)) %v88)))) (lambda (%v90) (tac-return (list 'iand %v89 %v90)))))) (lambda (%v92) (tac-return (list 'iand %v91 %v92)))))) (lambda (%v93) (tac-return (list 'iand ex %v93))))))))))))))))
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (mm1-call wr g 4 5) (lambda (%v94) (tac-bind (mm1-call wr g 2 3) (lambda (%v95) (tac-return (list 'a64_subExists %v94 %v95))))))
								(lambda (%v101) (tac-bind (a64-liveBody%m g2 9 'a64_subNext (mm1-efn (lambda (g) (mm1-lazy (tac-bind (a64-pnat%m g) (lambda (%v96) (tac-return (list 'sylc 'pAddNat %v96 (list 'La1i (a64-nat 3))))))))) (mm1-efn (lambda (g) (mm1-lazy (tac-bind (a64-gprN%m g 4 5) (lambda (%v99) (tac-bind (tac-bind (tac-bind (mm1-call g 10) (lambda (%v97) (tac-return (list 'Lsyl 'anl %v97)))) (lambda (%v98) (tac-return (list 'Lsyl 'anl %v98)))) (lambda (%v100) (tac-return (list 'sylc 'a64b_putIs %v99 %v100))))))))) spec) (lambda (%v102) (tac-return (list '!! 'opsUse 'c %v101 %v102))))))
							(lambda (%v103) (tac-return (a64-exp 9 %v103)))) (lambda (%v104) (fresh %v104))))))
		# ADD and SUB keep `x_state`
		(theorem F a64_arithState ((M J V class) (p r p2 r2 set))
			#"x_state M p r -> pNat J -> paLT J u10 -> a64_arith r r2 J V -> x_word V -> x_word p2 -> x_state M p2 r2"
			(mm1-proof
				(let* ((g (lambda (i) (a64-pj i 6))))
					(fresh
						(a64-exp 6
							`(iand (iand (Lsyl anl (Lsyl anl ,(g 1))) ,(g 6))
								(Lmpd (Lsyl anr ,(g 1)) (!! alimd j (imim2d (exp (casesd (exp (mpbird (Lsyl hWordCong (mEqTrd (Lsyl x_atCong anr) (Lsyl anll ,(a64-up (g 4) 2)))) ,(a64-up (g 5) 2))) (exp (casesd (exp (mpbird (Lsyl hWordCong (Lsyl x_atCong anr)) (Lsyl anlr ,(a64-up (g 4) 3)))) (exp (mpbird (Lsyl hWordCong (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl (!! eal j) (Lsyl anr ,(a64-up (g 4) 3)))))) (Lsyl anr (Lsyl anl anl)))))))))))))))))
		# `JRCXZ rel8`
		(theorem F a64_jrcxzNext ((M class) (p r tr u w set) (bound p2 r2 set))
			#"x_state M p r -> a64_at M p mz (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) -> x_fetchAt M p u1 -> a64_cfg p r tr u -> (iterEdge u w (a64_step M) <-> E. p2 E. r2 (a64_cfg p2 r2 tr w /\ (r2 = r /\ (x_reg r x_rcx = mz /\ a64_rel8 p (x_codeAt M p u1) p2 \/ ~ x_reg r x_rcx = mz /\ p2 = pAdd p u2))))"
			(mm1-proof (a64-next%m 4 2 (a64-litEsc 227) 'a64i_jrcxz '(2 3))))
		(theorem F a64_jrcxzLive ((M class) (p r tr u set) (bound w set))
			#"x_state M p r -> a64_at M p mz (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) -> x_fetchAt M p u1 -> a64_cfg p r tr u -> E. w iterEdge u w (a64_step M)"
			(mm1-proof
				(let
					((nX
							(mm1-efn
								(lambda (g) (mm1-lazy (tac-bind (tac-bind (a64-pnat%m g) (lambda (%v105) (tac-return (list 'sylc 'pAddNat %v105 '(La1i tu2))))) (lambda (%v108) (tac-bind (tac-bind (tac-bind (mm1-call g 3) (lambda (%v106) (tac-return (list 'Lsyl 'x_fetchBound %v106)))) (lambda (%v107) (tac-return (list 'Lsyl 'anl %v107)))) (lambda (%v109) (tac-return (list 'sylc 'pAddNat %v108 %v109)))))))))))
					(let
						((nXK
								(mm1-efn (lambda (g) (mm1-lazy (tac-bind (mm1-call nX g) (lambda (%v110) (tac-return (list 'sylc 'pAddNat %v110 (list 'La1i (a64-nat (- (expt 2 64) 256))))))))))))
						(let ((gN (lambda (i) (if (= i 5) 'anr (list 'Lsyl (a64-pj i 4) 'anl)))))
							(let
								((gL (lambda (i) (if (= i 6) 'anr (if (= i 5) '(Lsyl anr anl) (list 'Lsyl (list 'Lsyl (a64-pj i 4) 'anl) 'anl))))))
								(let ((sv (lambda (g) '(La1i a64b_selfSet)))) (tac-bind (a64-liveBody%m gN 4 'a64_jrcxzNext (mm1-efn (lambda (g) (mm1-lazy (tac-bind (a64-pnat%m g) (lambda (%v111) (tac-return (list 'sylc 'pAddNat %v111 '(La1i tu2)))))))) sv (mm1-efn (lambda (L ex ey) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-call L 5) (lambda (%v112) (tac-return (list 'iand %v112 ex)))) (lambda (%v113) (tac-return (list 'orrd %v113)))) (lambda (%v114) (tac-return (list 'iand ey %v114)))))))) (lambda (bNe) (tac-bind (a64-liveBody%m gL 4 'a64_jrcxzNext (mm1-efn (lambda (g) (mm1-lazy (tac-bind (tac-bind (mm1-call nX g) (lambda (%v115) (tac-return (list 'Lsyl 'a64_wrapRem %v115)))) (lambda (%v116) (tac-return (list 'Lsyl 'anl %v116))))))) sv (mm1-efn (lambda (L ex ey) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-call L 5) (lambda (%v123) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nX L) (lambda (%v117) (tac-return (list 'Lsyl 'a64_wrapWord %v117)))) (lambda (%v118) (tac-return (list 'mpbird (list 'Lsyl 'hWordCong ex) %v118)))) (lambda (%v121) (tac-bind (tac-bind (tac-bind (mm1-call L 6) (lambda (%v119) (tac-return (list 'iand %v119 ex)))) (lambda (%v120) (tac-return (list 'orld %v120)))) (lambda (%v122) (tac-return (list 'iand %v121 %v122)))))) (lambda (%v124) (tac-return (list 'iand %v123 %v124)))))) (lambda (%v125) (tac-return (list 'orld %v125)))) (lambda (%v126) (tac-return (list 'iand ey %v126)))))))) (lambda (bLt) (tac-bind (a64-liveBody%m gL 4 'a64_jrcxzNext (mm1-efn (lambda (g) (mm1-lazy (tac-bind (tac-bind (mm1-call nXK g) (lambda (%v127) (tac-return (list 'Lsyl 'a64_wrapRem %v127)))) (lambda (%v128) (tac-return (list 'Lsyl 'anl %v128))))))) sv (mm1-efn (lambda (L ex ey) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-call L 5) (lambda (%v138) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call nXK L) (lambda (%v129) (tac-return (list 'Lsyl 'a64_wrapWord %v129)))) (lambda (%v130) (tac-return (list 'mpbird (list 'Lsyl 'hWordCong ex) %v130)))) (lambda (%v136) (tac-bind (tac-bind (tac-bind (mm1-call L 6) (lambda (%v133) (tac-bind (tac-bind (tac-bind (mm1-call nX L) (lambda (%v131) (tac-return (list 'Lsyl 'a64_wrapBack %v131)))) (lambda (%v132) (tac-return (list 'mEqTrd (list 'Lsyl 'a64_wrapCong (list 'Lsyl 'Taddeq1 ex)) %v132)))) (lambda (%v134) (tac-return (list 'iand %v133 %v134)))))) (lambda (%v135) (tac-return (list 'orrd %v135)))) (lambda (%v137) (tac-return (list 'iand %v136 %v137)))))) (lambda (%v139) (tac-return (list 'iand %v138 %v139)))))) (lambda (%v140) (tac-return (list 'orld %v140)))) (lambda (%v141) (tac-return (list 'iand ey %v141)))))))) (lambda (bGe) (fresh (a64-exp 4 (list 'casesd (list 'exp (list 'casesd (list 'exp bLt) (list 'exp bGe))) (list 'exp bNe)))))))))))))))))
		# `JMP RCX`
		(theorem F a64_jmpNext ((M class) (p r tr u w set) (bound p2 r2 set))
			#"x_state M p r -> a64_at M p mz (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) -> a64_at M p u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) -> a64_cfg p r tr u -> (iterEdge u w (a64_step M) <-> E. p2 E. r2 (a64_cfg p2 r2 tr w /\ (r2 = r /\ p2 = x_reg r x_rcx)))"
			(mm1-proof (a64-next%m 4 2 (a64-litEsc 255) 'a64i_jmp '(2 3))))
		(theorem F a64_jmpLive ((M class) (p r tr u set) (bound w set))
			#"x_state M p r -> a64_at M p mz (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) -> a64_at M p u1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) -> a64_cfg p r tr u -> E. w iterEdge u w (a64_step M)"
			(mm1-proof
				(a64-live 4 'a64_jmpNext
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (tac-bind (mm1-call g 1) (lambda (%v142) (tac-return (a64-ap 'a64_regWord %v142 '(La1i bankRcxNat) (list 'La1i (a64-lt 1 16)))))) (lambda (%v143) (tac-return (list 'Lsyl 'anl %v143)))))))
					(lambda (g) '(La1i a64b_selfSet)) (lambda (L ex ey) (list 'iand ey ex)))))
		# `NOP`
		(theorem F a64_nopNext ((M class) (p r tr u w set) (bound p2 r2 set))
			#"x_state M p r -> a64_at M p mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))) -> a64_cfg p r tr u -> (iterEdge u w (a64_step M) <-> E. p2 E. r2 (a64_cfg p2 r2 tr w /\ (r2 = r /\ p2 = pAdd p u1)))"
			(mm1-proof (a64-next%m 3 2 (a64-litEsc 144) 'a64i_nop '(2))))
		(theorem F a64_nopLive ((M class) (p r tr u set) (bound w set))
			#"x_state M p r -> a64_at M p mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))) -> a64_cfg p r tr u -> E. w iterEdge u w (a64_step M)"
			(mm1-proof
				(a64-live 3 'a64_nopNext
					(mm1-efn
						(lambda (g)
							(mm1-lazy
								(tac-bind (a64-pnat%m g) (lambda (%v144) (tac-return (list 'sylc 'pAddNat %v144 '(La1i tu1))))))))
					(lambda (g) '(La1i a64b_selfSet)) (lambda (L ex ey) (list 'iand ey ex)))))
		# `SYSCALL` with RAX = 60 is the terminal `exit`: no step; an octet other than `0F` at rip is no `exit`
		(theorem F a64_exitNoNext ((M class) (p r tr u w set))
			#"x_sysPrefix M p -> x_reg r x_rax = x_exitNr -> a64_cfg p r tr u -> ~ iterEdge u w (a64_step M)"
			(mm1-proof
				(let*
					((g (lambda (i) (a64-pj i 3))) (inj `(sylc a64s_cfgInj ,(a64-up 'anr 2) (Lsyl anll anr)))
						(hp `(Lsyl anl ,inj)) (hr `(Lsyl anrl ,inj))
						(silent
							`(exp
								(sylc absurd (mtbird (a64c_insD (opsSym (anwl ,hp)) (opsSym (anwl ,hr)) (La1i mEqId) (La1i mEqId)) (Lsyl a64_sysNoIns ,(a64-up (g 1) 3))) (Lsyl anr anr))))
						(emit
							(list 'Lsyl 'absurd
								(list 'Lsyl 'a64s_noEmitR (list 'mpbird (list 'noteqd (list 'Teqeq1d (list 'mEqTrd `(a64c_regD (opsSym ,hr)) (a64-up (g 2) 2)))) (list 'La1i (a64-ne 60 1)))))))
					(fresh
						`(exp
							(exp
								(Lsyl inot (exp (Lmpd (Lsyl (bi1i (!! a64s_at a1 a2 a3 b1 b2 b3 b z d e)) anr) (Lcom12 (!! eex a1 (!! eex a2 (!! eex a3 (!! eex b1 (!! eex b2 (!! eex b3 (Lcom12 (exp (Lmpd (Lsyl anr anr) (eord ,silent ,emit))))))))))))))))))))
		(theorem F a64_notExit ((M B class) (p r bit set))
			#"a64_at M p mz B -> ~ B = x_escape -> ~ x_exitStep M p r bit"
			'(exp @ Lsyl (con3 anll) (sylc a64_noSys anl anr)))
		# Configurations are pairs: equal configurations have equal components
		(theorem F a64_cfgInj ((p r t p2 r2 t2 c set))
			#"a64_cfg p r t c -> a64_cfg p2 r2 t2 c -> p = p2 /\ (r = r2 /\ t = t2)"
			'a64s_cfgInj)
		(theorem F a64_cfgExists ((bound c set) (p r t set)) #"E. c a64_cfg p r t c"
			'(!! a64s_cfgExists c))))
