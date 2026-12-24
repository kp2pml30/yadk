# What the mask of a register to some bits and the comparison of 2 names do
(define-library (backend amd64-baseline proof maskop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat mul lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof doesconst) branch)
		(prefix (only (backend amd64-bootstrap proof tailarith) F) backend/amd64-bootstrap/proof/tailarith:)
		(prefix (only (backend amd64-baseline proof quadex) F) backend/amd64-baseline/proof/quadex:)
		(prefix (only (backend amd64-baseline proof rest) F) backend/amd64-baseline/proof/rest:))
	(export F num8)
	(begin
		(define F (unit "backend/amd64-baseline/proof/maskop"))
		(import-unit F backend/amd64-bootstrap/proof/tailarith:F)
		(import-unit F backend/amd64-baseline/proof/quadex:F)
		(import-unit F backend/amd64-baseline/proof/rest:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (is k) `(La1i ,(sxb-isnat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define self (λ (p) p))
		(define (hr d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))

		# the number K below 8 is one of a register, and below 8 for SX, in any context
		(define (num8 k)
			`(iand (iand ,(is k) (mpbird (Lsyl word_ltCongL ,(sxb-natv k)) (La1i ,(lt k 16))))
				(mpbird (sylc sxa_ltV ,(is k) ,(is 8)) (mpbird (Lsyl word_ltCongL ,(sxb-natv k)) (mpbird (Lsyl ordLtCongR ,(sxb-natv 8)) (La1i ,(lt k 8)))))))

		# -- The mask

		(def F abl_down ((V M S class) (dummy c set)) wff #"E. c ((pNat c /\ pAdd c M = u40) /\ abp_shDown V c S)")
		(theorem F abl_ltPart ((C M K class) (bound d set)) #"pNat C /\ (paLT mz M /\ pAdd M C = K) -> paLT C K"
			(let ((nC '(Lsyl anl anl)) (nd `(Lsyl indNatCv ,(pth 'anr 'anl))) (z '(La1i pZeroNat)))
				`(!! opsUse d ,(pth 'anr 'anl) (Lsyl (!! iex d) (iand ,(pth 'anr 'anl)
					,(tr `(DaddS1 ,nC ,nd) `(Lsyl Tsuceq (Daddcom ,nC ,nd)) (sym `(DaddS1 ,nd ,nC))
						`(sylc pAddEq ,(tr `(Lsyl Tsuceq ,(sym `(Dadd01 ,nd))) (sym `(DaddS1 ,z ,nd)) (pth 'anr 'anr)) ,same) (pth 'anl 'anr 'anr)))))))
		(theorem F abl_destOf ((R class)) #"abl_num R -> abl_dest (natv R)" '(iand (Lsyl abl_natSet (Lsyl natvNat anl)) abl_numFlags))
		(theorem F abl_downCg ((V C D S class)) #"D = C -> (abp_shDown V D S <-> abp_shDown V C S)" '(:steps (by congr)))
		# SHL and then SHR by C
		(theorem F abl_downOf ((R T S J C M class) (bound q t set))
			#"(pNat C /\ pAdd C M = u40) /\ (abl_shOp R T u4 J C /\ abl_shOp T S (Tb1 u2) J C) -> abl_spare J R S /\ abl_down (x_reg R J) M (x_reg S J)"
			(let* ((left `(Lsyl (Lsyl abl_shLeft (iand ,same ,(pth 'anr 'anl))) anl)) (right (pth 'anr 'anr 'anr)) (has `(Lsyl abl_arithHas ,right))
					(nC (pth 'anl 'anl 'anl)) (free `(orld ,same)))
				(with-dummies (a) (cases-ex `(Lsyl (!! abl_shRight q t) (iand ,same ,(pth 'anr 'anr))) '(q t)
					`(iand
						(Lsyl abl_spareTrans (iand
							(Lsyl abl_spareArith (iand (iand ,free (La1i pTheNat)) ,left))
							(Lsyl abl_spareArith (iand (iand ,free ,(pth 'anr 'anl 'anl)) ,right))))
						,(put 'c nC `(iand (iand (mpbird (Lsyl bNatCong anr) (Lsyl ,nC anl)) ,(tr `(sylc pAddEq anr ,same) (pth 'anl 'anl 'anl 'anr)))
							(mpbird (Lsyl abl_downCg anr) (Lsyl (iand (mpbird (Lsyl bNatCong ,has) ,(pth 'anr 'anl 'anl))
								(Lsyl (!! iex t) (iand ,(pth 'anr 'anl 'anr)
									,(tr (sym `(Lsyl abl_arithHas ,left)) (pth 'anr 'anr 'anl) `(sylc pAddEq (sylc pMulEq ,(sym has) ,same) ,same))))) anl)))))))))
		# all 64 bits
		(theorem F abl_downAll ((V class) (bound t c set)) #"x_word V -> abl_down V u40 V"
			(let* ((one (tr '(La1i (ax_mp pZeroNat abp_pow2Eq)) `(La1i (ax_mp ,(nat 2) word_powZero)))) (v1 (tr `(sylc pMulEq ,same ,one) '(Dmul12 anl))))
				(put 'c '(La1i pZeroNat) `(iand (iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat)) ,(tr `(sylc pAddEq anr ,same) `(La1i (Tadd01 ,(nat 64)))))
					(mpbird (Lsyl abl_downCg anr) (Lsyl (iand anl ,(put 't '(La1i pZeroNat) `(iand
						(iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat))
							(mpbird (Lsyl word_ltCongL anr) (mpbird (Lsyl ordLtCongR ,one) (La1i (ax_mp pZeroNat ordLtSuccSelf)))))
						,(tr `(Lsyl ,(tr `(Lsyl bkM_wrapCong ,v1) '(sylc bkM_wrapId anl anr)) anl)
							(sym (tr `(sylc pAddEq (Lsyl ,v1 anl) anr) '(Dadd02 (Lsyl anl anl)))))))) anl))))))
		(theorem F abl_shOpG ((R S J C G M class)) #"G = M -> (abl_shOp R S G J C <-> abl_shOp R S M J C)" '(:steps (by congr)))
		(theorem F abl_downEq ((V M K S class)) #"M = K /\ S = V -> (abl_down V M S <-> abl_down V K V)" '(:steps (by congr)))
		(theorem F pub abl_doMask ((G wff) (N X V E L T M R J class) (r k set) (bound s set)
				(hr #"G -> (abl_num R /\ x_word (x_reg r (natv R))) /\ (sx_isNat M /\ (paLT mz (natv M) /\ ~ paLT u40 (natv M)))")
				(hx #"G /\ (abl_spare (natv R) r s /\ abl_down (x_reg r (natv R)) (natv M) (x_reg s (natv R))) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_mask M R J) r k"
			(let* ((num-r (hr 1 'anl 'anl)) (nM (hr 1 'anr 'anl)) (nC `(sylc nat_subTy ,(is 64) ,nM))
					(sum (tr (mp* 'sxa_subV (is 64) nM `(mtbird (Lsyl word_ltCongL ,(sxb-natv 64)) ,(hr 1 'anr 'anr 'anr))) (sxb-natv 64)))
					(gen (λ (k p) `(mpbid (Lsyl abl_shOpG ,(sxb-natv k)) ,p)))
					(exists (λ (k p) `(mpbird (!! exeqd s3 (Lsyl abl_shOpG ,(sxb-natv k))) ,p)))
					(shift (λ (d k s hs hx) `(!! abl_doShift ,s s3 (Lsyl (iand (iand ,(num8 k) ,num-r) (iand ,nC
						(Lsyl (!! abl_ltPart d) (iand (Lsyl natvNat ,nC) (iand ,(hr 1 'anr 'anr 'anl) ,sum))))) ,(up d)) ,(exists k hs) ,hx)))
					(dest `(Lsyl abl_destOf ,num-r)))
				(with-dummies (a) `(casesd
					,(branch 'ws_ifT self (shift 0 4 't `(Lsyl (!! abl_exShl s3) ,dest)
						(shift 1 5 's
							`(Lsyl (!! abl_exShr s3) (iand (Lsyl ,dest anl) (iand
								(mpbird (Lsyl bNatCong (Lsyl abl_arithHas (Lsyl abl_shLeft (iand ,same ,(gen 4 'anr))))) (La1i pTheNat)) (Lsyl natvNat (Lsyl ,nC anl)))))
							`(Lsyl hx (iand ,(up 3) (Lsyl (!! abl_downOf q t2) (iand
								(Lsyl (iand (Lsyl natvNat ,nC) ,(tr `(Daddcom (Lsyl natvNat ,nC) (Lsyl natvNat ,nM)) sum)) ,(up 2))
								(iand ,(gen 4 '(Lsyl anr anl)) ,(gen 5 'anr)))))))))
					,(branch 'ws_ifF self `(!! opsUse s (La1i xSetS) (mpbid (Lsyl abl_doesReg anr) (Lsyl hx (iand ,(up 2) (iand
						(Lsyl abl_spareOthers (iand (orld ,same) (Lsyl abl_othersSame anr)))
						(mpbird (Lsyl abl_downEq (iand
								(Lmpd (sylc word_compare (Lsyl natvNat ,(hr 2 'anr 'anl)) (La1i ,(nat 64))) (eord
									(exp (Lmpd (bytes_leCases (La1i ,(nat 64)) anr) (eord (exp (opsSym anr)) (exp (sylc absurd ,(hr 4 'anr 'anr 'anr) anr)))))
									(exp (sylc absurd (Lsyl (mtd anr (exp (mpbird (sylc sxa_ltV ,(hr 2 'anr 'anl) ,(is 64))
										(mpbird (Lsyl ordLtCongR ,(sxb-natv 64)) anr)))) ,(up 2)) anr))))
								(Lsyl congr_x_reg (iand anr ,same))))
							(Lsyl (!! abl_downAll t2 c) ,(hr 2 'anl 'anr)))))))))))))

		# -- The comparison

		(theorem F abl_cmpOf ((R S J X class) (bound f set)) #"cpu_quadOp R S cpu_x3B J X -> E. f (cpu_cmpSigned f (x_reg R J) X /\ x_movEffect R S x_flags f)"
			(let ((no (λ (v) `(Lsyl (absurd ,(bkM-ne 59 v)) anl))))
				(with-dummies (y) `(eori (eori ,(no 139) ,(no 3)) (eori ,(no 43) (eori ,(no 35) (eori ,(no 11) anr)))))))
		(theorem F abl_signedCg ((F E A B C class)) #"F = E /\ A = B -> (cpu_cmpSigned F A C <-> cpu_cmpSigned E B C)" '(:steps (by congr)))
		(theorem F abl_cmpDoes ((R S J X U D class) (bound f set)) #"cpu_quadOp R S cpu_x3B J X /\ x_reg R J = U -> abl_spare D R S /\ cpu_cmpSigned (x_reg S x_flags) U X"
			(cases-ex '(Lsyl (!! abl_cmpOf f) anl) '(f) `(iand
				(Lsyl abl_spareMov (iand (iand (orrd (orrd (orrd ,same))) (Lsyl (Lsyl anl (Lsyl anl anl)) ,(pth 'anr 'anl))) ,(pth 'anr 'anr)))
				(mpbird (Lsyl abl_signedCg (iand (Lsyl abl_movHas ,(pth 'anr 'anr)) ,(sym (pth 'anl 'anr)))) ,(pth 'anr 'anl)))))
		(theorem F abl_regNot ((L R K Q Y U T class)) #"abl_held (bl_place Q Y) L R K Y U /\ ~ natv T = u1 -> ~ natv (bl_reg Q Y T) = u1"
			(let ((by (λ (lemma p) `(mpbird (noteqd (Lsyl Teqeq1 (Lsyl natvEq (Lsyl ,lemma anr)))) ,p))))
				`(casesda ,(by 'ws_ifT `(Lsyl ,(pth 'anl 'anr 'anl 'anr) (Lsyl abl_heldReg (iand ,(pth 'anl 'anl) anr)))) ,(by 'ws_ifF (pth 'anl 'anr)))))
		(theorem F abl_othersAt ((J R S I class)) #"abl_others J R S /\ (pNat I /\ ~ I = J) -> x_reg S I = x_reg R I"
			`(!! opsUse i (Lsyl abl_natSet ,(pth 'anr 'anl)) ,(tr '(Lsyl abl_regOf (opsSym anr))
				`(Lmpd (mpbird (noteqd (Lsyl Teqeq1 anr)) ,(pth 'anl 'anr 'anr)) (Lsyl (!! eal i) ,(pth 'anl 'anl 'anl))) '(Lsyl abl_regOf anr))))
		(theorem F abl_heldNotRax ((P L R K Y U class)) #"abl_held P L R K Y U -> sx_head P = sym_pReg -> ~ natv (sx_arg1 P) = x_rax"
			`(exp ,(pth 'abl_heldReg 'anl 'anr 'anl 'anl)))
		(theorem F pub abl_doCmp ((G wff) (N X V E L T Q Y Z J U W class) (r k set) (bound s set)
				(hr #"G -> (x_word U /\ abl_held (bl_place Q Y) L r k Y U) /\ (x_word W /\ abl_held (bl_place Q Z) L r k Z W)")
				(hx #"G /\ (abl_spare x_rax r s /\ cpu_cmpSigned (x_reg s x_flags) U W) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_cmp Q Y Z J) r k"
			(let* ((op (λ (p) `(mpbid ,(cg 'congr_cpu_quadOp same same (sxb-natv #x3B) same same) ,p)))
					(spare1 `(Lsyl abl_spareOthers (iand (orld ,(sxb-natv 0)) ,(pth 'anr 'anl))))
					(not-rcx `(Lsyl abl_regNot (iand ,(hr 1 'anl 'anr) (mpbird (noteqd (Lsyl Teqeq1 ,(sxb-natv 0))) (La1i ,(bkM-ne 0 1))))))
					(kept `(Lsyl abl_othersAt (iand ,(pth 'anr 'anl) (iand (Lsyl natvNat (Lsyl (Lsyl anl ,(pth 'anr 'anr 'anl)) anl)) (Lsyl ,not-rcx anl))))))
				`(!! abl_doOpLoad t (iand ,(fst (num8 0)) (Lsyl anl hr))
					(!! abl_doOpAlu t2 s s3
						(iand (iand (iand ,(num8 7) (iand ,(is #x3B) (orrd (orrd (iand ,(sxb-natv 7) ,(sxb-natv #x3B)))))) ,(pth 'anr 'anr 'anl))
							(iand ,(hr 1 'anr 'anl) (Lsyl abl_spareHeld (iand (iand ,spare1 (Lsyl abl_heldNotRax ,(hr 1 'anr 'anr))) ,(hr 1 'anr 'anr)))))
						(mpbird (!! exeqd s3 ,(cg 'congr_cpu_quadOp same same (sxb-natv #x3B) same same)) (La1i (!! abl_exCmp s3)))
						(Lsyl hx (iand ,(up 2) (Lmpd
							(Lsyl (!! abl_cmpDoes f)(iand ,(op (pth 'anr 'anr)) ,(tr kept '(Lsyl (Lsyl anr (Lsyl anr anr)) anl))))
							(exp (iand (Lsyl abl_spareTrans (iand (Lsyl ,spare1 ,(up 2))
									(Lsyl abl_spareTrans (iand (Lsyl abl_spareOthers (iand (orrd (orrd (orld ,same))) ,(pth 'anl 'anr 'anl))) (Lsyl anl anr)))))
								(Lsyl anr anr))))))))))))
