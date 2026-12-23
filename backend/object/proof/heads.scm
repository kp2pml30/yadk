# The first block of the program, and the number of blocks
(define-library (backend object proof heads)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-suc bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(prefix (only (backend object proof entered) F) backend/object/proof/entered:)
		(prefix (only (backend object proof layouts) F) backend/object/proof/layouts:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/heads"))
		(import-unit F backend/object/proof/entered:F)
		(import-unit F backend/object/proof/layouts:F)
		(define V 'xSetS)
		(define one '(ax_mp sx_isNat_Z sx_isNat_B1))
		(define lowered-set '(xSetP (ax_mp sxd_trSet sxd_from1Set) sxd_trSet))
		(define top (- (expt 2 64) 1))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define cons-set '(La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))))
		(generate F (λ (env mutation)
			(let ((cons-of '(sx_Cons (sx_oBlock S T) R)))
				(map (λ (r) (equation env r))
					`((obq_startsNil () () (ol_starts (sx_Nil))) (obq_startsBlock (S T R) ((sx_isList (sxt_OBlock) ,cons-of)) (ol_starts ,cons-of)))))))

		# --Lengths
		(theorem F obl_oblocksSized () #"sxx_allSized sxt_OBlock" '(!! ax_gen x (Lsyl sx_isOBlockSized (Lsyl sx_isOBlock_elE (Lsyl sx_elOf Lid)))))
		(theorem F obl_lenOTy ((L class)) #"sx_isList sxt_OBlock L -> sx_isNat (list_len L)" '(sylc list_lenTy Lid (La1i obl_oblocksSized)))
		(theorem F obl_lenOCons ((H L class)) #"sx_isOBlock H /\ sx_isList sxt_OBlock L -> natv (list_len (sx_Cons H L)) = ms (natv (list_len L))"
			`(mEqTrd (Lsyl natvEq ,(mps 'sxa_lenC '(Lsyl sx_indSet anl) '(Lsyl sx_indSet anr)
					'(sylc sx_isListSized (La1i obl_oblocksSized) (sylc sx_isList_Cons (Lsyl sx_isOBlock_el anl) anr))))
				(Lsyl sxa_incV (Lsyl obl_lenOTy anr))))
		(def F local obl_lenSame ((X class)) wff #"natv (list_len (ol_blocks X)) = natv (list_len X)")
		(def F local obl_oblocks ((X class)) wff #"sx_isList sxt_OBlock X")
		(theorem F congr_obl_oblocks ((A1 B1 class)) #"A1 = B1 -> (obl_oblocks A1 <-> obl_oblocks B1)" 'sx_indCong)
		# X is `Nil` or a typed block and a list
		(def F local obl_headCase ((X class) (dummy s t l set)) wff
			#"X = sx_Nil \/ E. s E. t E. l (((sx_isList__OTy s /\ sx_isOTerm t) /\ obl_oblocks l) /\ X = sx_Cons (sx_oBlock s t) l)")
		(define F (congr-lemmas F '((obl_lenSame 1 #t) (obl_headCase 1 #t))))
		(define (typed g) `(sylc sx_isList_Cons (Lsyl sx_isOBlock_el (sylc sx_isOBlock_oBlock (Lsyl sx_isList__OTyInst ,(pth g 'anl 'anl)) ,(pth g 'anl 'anr))) ,(snd g)))
		(theorem F obl_lenBlock ((S T L class)) #"((sx_isList__OTy S /\ sx_isOTerm T) /\ sx_isList sxt_OBlock L) /\ obl_lenSame L -> obl_lenSame (sx_Cons (sx_oBlock S T) L)"
			(let* ((s-ty `(Lsyl sx_isList__OTyInst ,(pth 'anl 'anl 'anl))) (t-ty (pth 'anl 'anl 'anr)) (ty64 '(La1i obl_isTy64))
					(sig `(Lsyl sx_isList__BTyInst (sylc sx_isList__BTy_Cons ,ty64 (sylc sx_isList__BTy_Cons ,ty64 (Lsyl sx_isList__BTyMem (Lsyl ol_typesTy ,s-ty))))))
					(body `(sylc ol_termTy ,t-ty (sylc ol_paramsTy ,s-ty (La1i ,one)))))
				`(mEqTrd (Lsyl natvEq (Lsyl list_lenEq (Lsyl obq_blocksBlock ,(typed 'anl))))
					(mEqTrd (Lsyl obl_lenCons (iand (sylc sx_isBBlock_bBlock ,sig ,body) (Lsyl ol_blocksTy (Lsyl anr anl))))
						(mEqTrd (Lsyl Tsuceq anr) (opsSym (Lsyl obl_lenOCons (iand (sylc sx_isOBlock_oBlock ,s-ty ,t-ty) (Lsyl anr anl)))))))))
		(define (cong name) `(Lsyl ,name (sylc sx_Cons_eq anrr ,same)))
		(define form '(Lsyl (!! obl_blockForm s t) anll))
		(define old 'anl)
		(theorem F obl_lenStep ((h l set) (bound s t set))
			#"(sx_isOBlock h /\ sx_isList sxt_OBlock l) /\ obl_lenSame l -> obl_lenSame (sx_Cons h l)"
			`(Lmpd ,form (!! opsElim s (!! opsElim t (exp (mpbird ,(cong 'congr_obl_lenSame)
				(Lsyl obl_lenBlock (iand (iand anrl ,(pth old 'anl 'anr)) ,(pth old 'anr)))))))))
		(theorem F obl_headStep ((h l set) (bound s t set)) #"sx_isOBlock h /\ sx_isList sxt_OBlock l -> obl_headCase (sx_Cons h l)"
			`(Lmpd (Lsyl (!! obl_blockForm s t) anl) (!! opsElim s (!! opsElim t (exp (orrd ,(put-names '() `((s1 ,V) (t1 ,V) (l1 ,V)) (λ (lf eq)
				(lf '(and (and (and (sx_isList__OTy s1) (sx_isOTerm t1)) (obl_oblocks l1)) (= (sx_Cons h l) (sx_Cons (sx_oBlock s1 t1) l1)))
					`(iand (iand anrl ,(snd old)) (sylc sx_Cons_eq anrr ,same)))))))))))
		(define (by-list case-of nil step)
			`(Lsyl (!! sx_abE u v ,case-of) (!! sx_isListInd h l (ax_mp ,nil (ax_mp sx_Nil_set (!! sx_abI u v ,case-of)))
				(exp (exp (sylc (!! sx_abI u v ,case-of) ,cons-set ,step))))))
		(define block-ty '(Lsyl sx_isOBlock_elE (Lsyl sx_elOf anll)))
		(theorem F obl_lenAll1 ((X class) (bound h l s t u v set)) #"sx_isList sxt_OBlock X -> obl_lenSame X"
			(by-list 'congr_obl_lenSame '(ax_mp (ax_mp (ax_mp sx_isList_Nil obq_blocksNil) list_lenEq) natvEq)
				`(Lsyl (!! obl_lenStep s t) (iand (iand ,block-ty anlr) (Lsyl (!! sx_abE u v congr_obl_lenSame) (Lsyl sx_elOf anr))))))
		(theorem F obl_lenAll ((X class)) #"sx_isList sxt_OBlock X -> obl_lenSame X" (named 'obl_lenAll1))
		(theorem F obl_headNil () #"obl_headCase sx_Nil" (named '(ax_mp mEqId orl)))
		(theorem F obl_headAll1 ((X class) (bound h l s t u v set)) #"sx_isList sxt_OBlock X -> obl_headCase X"
			(by-list 'congr_obl_headCase 'obl_headNil`(Lsyl (!! obl_headStep s t) (iand ,block-ty anlr))))
		(theorem F obl_headAll ((X class)) #"sx_isList sxt_OBlock X -> obl_headCase X" (named 'obl_headAll1))

		# --The first block
		(theorem F obl_nilOf ((S class)) #"sx_isList__OTy S /\ sx_head S = sym_Nil -> S = sx_Nil"
			`(Lmpd (Lsyl sx_isList__OTyInv anl) (eord idd (exp (sylc absurd (La1i ,(sx-sym-ne 'Nil 'Cons)) (mEqTrd (opsSym (Lsyl anr anl)) (Lsyl anl anr)))))))
		(define (sx-str n) (cond ((= n 0) "sx_Z") (else (string-append (if (= 1 (remainder n 2)) "(sx_B1 " "(sx_B0 ") (sx-str (quotient n 2)) ")"))))
		(theorem F obl_headOf ((X class) (bound s t l set))
			(string-append "sx_isList sxt_OBlock X /\\ ol_starts X = sx_True -> E. s E. t E. l ((((sx_isList__OTy s /\\ sx_isOTerm t) /\\ sx_isList sxt_OBlock l) /\\ X = sx_Cons (sx_oBlock s t) l) /\\ (s = sx_Nil /\\ nat_lt (nat_inc (list_len l)) " (sx-str top) " = sx_True))")
			`(Lmpd (Lsyl obl_headAll anl) (eord
				(exp (sylc absurd (La1i obq_neFT) (mEqTrd (opsSym (mEqTrd (Lsyl ol_startsEq anr) (La1i obq_startsNil))) (Lsyl anr anl))))
				(!! eximd s (!! eximd t (!! eximd l (exp (iand anr
					,(let ((parts `(Lsyl obl_ifThen (mEqTrd (opsSym (mEqTrd (Lsyl ol_startsEq anrr) (Lsyl obq_startsBlock ,(typed 'anrl)))) (Lsyl anr anl)))))
						`(iand (Lsyl obl_nilOf (iand ,(pth 'anrl 'anl 'anl) ,(fst parts))) ,(snd parts)))))))))))
		(theorem F obl_progHead ((S T L class)) #"(sx_isList__OTy S /\ sx_isOTerm T) /\ sx_isList sxt_OBlock L -> pr mz (pr (sxd_from1 (yod_ty S)) (yod_term T)) e. yod_prog (sx_Cons (sx_oBlock S T) L)"
			(let ((block-ty `(sylc sx_isOBlock_oBlock (Lsyl sx_isList__OTyInst anll) anlr)))
				`(!! opsUse z1 (La1i ,(num 0)) (sylc xElL (Lsyl xEq1 anr) (mpbird (Lsyl obl_elR (Lsyl ,(mps 'yod_progCons block-ty 'anr) anl))
					(mpbird (Lsyl (obl_consZeroC ,lowered-set) anr) (La1i (ax_mp yod_blockBlock Teqcom))))))))
		(theorem F obl_firstAt ((X class) (bound k s t l set)) #"sx_isList sxt_OBlock X /\ ol_starts X = sx_True -> E. k pr mz (pr mz k) e. yod_prog X"
			`(Lmpd (!! obl_headOf s t l) (!! opsElim s (!! opsElim t (!! opsElim l (exp ,(put-names '() '((k sxd_trSet)) (λ (lf eq)
				(lf '(wcel (pr (mz) (pr (mz) k)) (yod_prog X))
					`(mpbird (Lsyl obl_elR (Lsyl congr_yod_prog ,(pth 'anr 'anl 'anr))) (sylc xElL
						(sylc xPairEq ,same (sylc xPairEq (mEqTrd (Lsyl sxd_from1Eq (mEqTrd (Lsyl sxb_trEq ,(pth 'anr 'anr 'anl)) (La1i yod_tyNil))) (La1i sxd_from1Z)) ,same))
						(Lsyl obl_progHead ,(pth 'anr 'anl 'anl)))))))))))))
		(theorem F pub obl_firstBlock ((X class) (bound k set)) #"sx_isList sxt_OBlock X /\ ol_starts X = sx_True -> E. k pr mz (pr mz k) e. yod_prog X"
			(named '(!! obl_firstAt k)))
		(theorem F obl_fewBlocks ((X class) (bound s t l set)) #"sx_isList sxt_OBlock X /\ ol_starts X = sx_True -> paLT (ms (natv (list_len X))) word_mod64"
			(let* ((l-ty (pth 'anr 'anl 'anl 'anr)) (len-ty `(Lsyl nat_incTy (Lsyl obl_lenOTy ,l-ty)))
					(len-is `(mEqTrd (Lsyl natvEq (Lsyl list_lenEq ,(pth 'anr 'anl 'anr))) (mEqTrd
						(Lsyl obl_lenOCons (iand (sylc sx_isOBlock_oBlock (Lsyl sx_isList__OTyInst ,(pth 'anr 'anl 'anl 'anl 'anl)) ,(pth 'anr 'anl 'anl 'anl 'anr)) ,l-ty))
						(opsSym (Lsyl sxa_incV (Lsyl obl_lenOTy ,l-ty)))))))
				`(Lmpd (!! obl_headOf s t l) (!! opsElim s (!! opsElim t (!! opsElim l (exp ,(mps 'obl_layNext `(iand (La1i ,(bkM-nat top)) (Lsyl natvNat ,len-ty))
					`(iand (iand (Lsyl Tsuceq ,len-is) (La1i (ax_mp ,(bkM-suc top) Teqcom)))
						(mpbid (Lsyl ordLtCongR ,(sxb-natv top)) (mpbid (sylc sxa_ltV ,len-ty (La1i ,(sxb-isnat top))) ,(pth 'anr 'anr 'anr))))))))))))
		(theorem F obl_outSizedAt ((X H class) (bound s t l set)) #"sx_isList sxt_OBlock X /\ ol_starts X = sx_True -> sx_isBBlock H -> paLT (natv (list_len (sx_Cons H (ol_blocks X)))) word_mod64"
			`(exp (mpbird (Lsyl obl_layLt (mEqTrd (Lsyl obl_lenCons (iand anr (Lsyl ol_blocksTy anll))) (Lsyl Tsuceq (Lsyl obl_lenAll anll))))
				(Lsyl (!! obl_fewBlocks s t l) anl))))
		(theorem F pub obl_outSized ((X H class)) #"sx_isList sxt_OBlock X /\ ol_starts X = sx_True -> sx_isBBlock H -> paLT (natv (list_len (sx_Cons H (ol_blocks X)))) word_mod64"
			(named 'obl_outSizedAt))
		))
