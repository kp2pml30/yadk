# Transpiled once from R3.4a/dataT.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a dataT)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a dataDefs) F) R3.4a/dataDefs:)
		(prefix (only (R3.4a step) F) R3.4a/step:))
	(export F r34u-up)
	(begin
		(define F (unit "R3.4a/dataT"))
		(import-unit F R3.4a/dataDefs:F)
		(import-unit F R3.4a/step:F)
		(define (r34u-up n x) (if (= n 0) x (list 'Lsyl (r34u-up (- n 1) x) 'anl)))
		# Cells of the threshold table
		(theorem F r34u_selI ((T K L I J X class)) #"I = J -> (r34_sel T K L I X <-> r34_sel T K L J X)"
			'(oreqd (aneq1d word_ltCongL) (aneq1d @ noteqd word_ltCongL)))
		(theorem F r34u_selX ((T K L I X Y class)) #"X = Y -> (r34_sel T K L I X <-> r34_sel T K L I Y)"
			'(oreqd (aneq2d Teqeq1) (aneq2d Teqeq1)))
		(theorem F r34u_selC ((T K L M class)) #"r34_sel T K L M (ws_if (paLT M T) K L)"
			'(cases (Lsyl orl @ iand Lid ws_ifT) (Lsyl orr @ iand Lid ws_ifF)))
		(theorem F r34u_selT ((T K L I X class)) #"paLT I T -> r34_sel T K L I X -> X = K"
			'(exp @ Lmpd anr @ eord (La1i anr) (exp @ sylc absurd (Lsyl anl anr) anll)))
		(theorem F r34u_selF ((T K L I X class)) #"~ paLT I T -> r34_sel T K L I X -> X = L"
			'(exp @ Lmpd anr @ eord (exp @ sylc absurd anll (Lsyl anl anr)) (La1i anr)))
		(theorem F r34u_selFun ((T K L I X Y class)) #"r34_sel T K L I X -> r34_sel T K L I Y -> X = Y"
			'(exp @ casesd (exp @ sylc ir_eqtr4 (sylc r34u_selT anr anll) (sylc r34u_selT anr anlr))
				(exp @ sylc ir_eqtr4 (sylc r34u_selF anr anll) (sylc r34u_selF anr anlr))))
		# Existence: lists of every length whose cells follow the table from an offset `M`
		(def F local r34u_C ((T K L M X class) (dummy i x set)) wff
			#"A. i A. x (bk_nth X i x -> r34_sel T K L (pAdd M i) x)")
		(def F local r34u_Ex ((T K L M N class) (dummy t set)) wff #"E. t (bk_list t N /\ r34u_C T K L M t)")
		(theorem F r34u_CCong ((T K L M X Y class)) #"X = Y -> (r34u_C T K L M X <-> r34u_C T K L M Y)"
			(fresh '(!! aleqd i @ !! aleqd x @ imeq1d bkS_LnthCongL)))
		(theorem F r34u_ExM ((T K L M M2 N class)) #"M = M2 -> (r34u_Ex T K L M N <-> r34u_Ex T K L M2 N)"
			(fresh '(!! exeqd t @ aneq2d @ !! aleqd i @ !! aleqd x @ imeq2d @ Lsyl r34u_selI r34t_addEq0)))
		(theorem F r34u_ExN ((T K L M N N2 class)) #"N = N2 -> (r34u_Ex T K L M N <-> r34u_Ex T K L M N2)"
			(fresh '(!! exeqd t @ aneq1d r34t_listCongN)))
		(theorem F r34u_nthXS ((L J X class)) #"bk_nth L J X -> ir_isSet X"
			(fresh '(!! eex l @ !! eex r @ !! eximi x anlr)))
		(theorem F r34u_natS ((A class)) #"pNat A -> ir_isSet A"
			(fresh '(!! eximi n anr)))
		(theorem F r34u_Cget ((T K L M X I Y class))
			#"r34u_C T K L M X -> bk_nth X I Y -> r34_sel T K L (pAdd M I) Y"
			(fresh
				'(exp @ !! ir_use i (Lsyl bkS_LnthSet anr) @ !! ir_use x (Lsyl r34u_nthXS (Lsyl anr anl)) @
					mpbid (bitrd (Lsyl r34u_selI (Lsyl r34t_addEq1 anlr)) (Lsyl r34u_selX anr)) @ Lmpd
					(mpbird (bitrd (Lsyl bkS_LnthCongJ anlr) (Lsyl bkS_LnthCongX anr)) anllr) @ Lsyl
					(!! eal x) (Lsyl (!! eal i) an3l))))
		(theorem F r34u_exI ((T K L M N X class))
			#"ir_isSet X -> bk_list X N -> r34u_C T K L M X -> r34u_Ex T K L M N"
			(fresh
				'(exp @ exp @ !! ir_use t anll @ Lsyl (!! iex t) @ iand
					(mpbird (Lsyl r34t_listCongL anr) (Lsyl anlr anl))
					(mpbird (Lsyl r34u_CCong anr) (Lsyl anr anl)))))
		(def F local r34u_Q ((T K L N class) (dummy m set)) wff #"A. m (pNat m -> r34u_Ex T K L m N)")
		(theorem F r34u_QCong ((T K L N N2 class)) #"N = N2 -> (r34u_Q T K L N <-> r34u_Q T K L N2)"
			(fresh '(!! aleqd m @ imeq2d r34u_ExN)))
		(theorem F r34u_instS ((T K L N class) (n set)) #"r34u_Q T K L N -> pNat n -> r34u_Ex T K L n N"
			'(!! get m @ bi1d @ Lsyl (imeqd bNatCong r34u_ExM) (bi2i mSetEq)))
		(theorem F r34u_inst ((T K L M N class)) #"r34u_Q T K L N -> pNat M -> r34u_Ex T K L M N"
			(fresh
				'(exp @ !! ir_use n (Lsyl r34u_natS anr) @ mpbid (Lsyl r34u_ExM anr) @ sylc r34u_instS
					(Lsyl anl anl) (mpbird (Lsyl bNatCong anr) (Lsyl anr anl)))))
		(theorem F r34u_ex ((T K L N class)) #"ir_isSet K /\ ir_isSet L -> pNat N -> r34u_Q T K L N"
			(fresh
				(begin (define CG 'r34u_QCong)
					(define BASE
						'(!! iald m
							(a1d
								(!! ir_use t (La1i ir_czIsSet) (Lsyl (!! iex t) (iand (mpbird (Lsyl r34t_listCongL anr) (La1i r34t_listCz)) (!! iald i (!! iald x (exp (sylc absurd (La1i r34t_nthCz) (mpbid (Lsyl bkS_LnthCongL (Lsyl anr anl)) anr)))))))))))
					(define CS '(fev_ifSd (a1d (Lsyl anl an4l)) (a1d (Lsyl anr an4l))))
					(define PM4 '(Lsyl anlr (Lsyl anl anl)))
					(define CASE0
						`(exp
							(mpbird
								(bitrd (Lsyl r34u_selI (mEqTrd (Lsyl r34t_addEq1 anrl) (Dadd02 ,PM4))) (Lsyl r34u_selX anrr))
								(La1i r34u_selC)))) (define PK '(Lsyl indNatCv (Lsyl anl anr)))
					(define E2
						`(mEqTrd (DaddS1 ,PM4 ,PK)
							(mEqTrd (opsSym (DaddS2 ,PM4 ,PK)) (Taddeq2d (opsSym (Lsyl anrl anr))))))
					(define CASE1
						`(!! opsElim q
							(exp
								(mpbid (Lsyl r34u_selI ,E2) (sylc r34u_Cget (Lsyl anrr (Lsyl anl anl)) (Lsyl anrr anr))))))
					(define CM
						`(!! iald i
							(!! iald x
								(exp (Lmpd (Lmpd anr (sylc r34t_nthPair (Lsyl ,CS anl) (La1i ir_setIsSet))) (eord ,CASE0 ,CASE1))))))
					(define LIST `(Lmpd anrl (sylc r34t_listCons ,CS (La1i ir_setIsSet))))
					(define EX
						'(!! ir_use n (La1i (r34t_msS ir_setIsSet))
							(mpbid (Lsyl r34u_ExM anr)
								(sylc r34u_instS (Lsyl anr (Lsyl anl anl)) (mpbird (Lsyl bNatCong anr) (Lsyl pSuccNat anlr))))))
					(define STEP
						`(exp
							(!! iald m
								(exp (Lmpd ,EX (!! opsElim t (exp (Lmpd ,CM (Lmpd ,LIST (Lsyl r34u_exI (sylc ir_pairIsSet ,CS (La1i ir_setIsSet))))))))))))
					`(!! interpIndD k j ,CG ,CG ,CG ,CG ,BASE ,STEP))))
		# Uniqueness: lists of one length with equal cells are equal
		(def F local r34u_E ((A B class) (dummy i x y set)) wff
			#"A. i A. x A. y (bk_nth A i x -> bk_nth B i y -> x = y)")
		(theorem F r34u_ECongL ((A B C class)) #"A = B -> (r34u_E A C <-> r34u_E B C)"
			(fresh '(!! aleqd i @ !! aleqd x @ !! aleqd y @ imeq1d bkS_LnthCongL)))
		(theorem F r34u_ECongR ((A B C class)) #"B = C -> (r34u_E A B <-> r34u_E A C)"
			(fresh '(!! aleqd i @ !! aleqd x @ !! aleqd y @ imeq2d @ imeq1d bkS_LnthCongL)))
		(theorem F r34u_Eget ((A B I X Y class)) #"r34u_E A B -> bk_nth A I X -> bk_nth B I Y -> X = Y"
			(fresh
				'(exp @ exp @ !! ir_use i (Lsyl bkS_LnthSet anlr) @ !! ir_use x (Lsyl r34u_nthXS anllr) @ !!
					ir_use y (Lsyl r34u_nthXS anllr) @ mEqTrd (opsSym anlr) @ mEqTrd
					(Lmpd (mpbird (bitrd (Lsyl bkS_LnthCongJ anllr) (Lsyl bkS_LnthCongX anr)) an3lr) @ Lmpd
						(mpbird (bitrd (Lsyl bkS_LnthCongJ anllr) (Lsyl bkS_LnthCongX anlr)) an4lr) @ Lsyl
						(!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal i) (anw4l anl)))) anr)))
		(def F local r34u_U ((N class) (dummy t u set)) wff
			#"A. t A. u (bk_list t N -> bk_list u N -> r34u_E t u -> t = u)")
		(theorem F r34u_UCong ((N N2 class)) #"N = N2 -> (r34u_U N <-> r34u_U N2)"
			(fresh '(!! aleqd t @ !! aleqd u @ imeqd r34t_listCongN @ imeq1d r34t_listCongN)))
		(theorem F r34u_ext ((N class)) #"pNat N -> r34u_U N"
			(fresh
				(begin (define CG 'r34u_UCong)
					(define BASE
						'(!! ax_gen t
							(!! ax_gen u
								(exp (a1d (sylc ir_eqtr4 (Lsyl bkS_slist0 anl) (Lsyl bkS_slist0 anr)))))))
					(define (Z n x) (r34u-up n x)) (define ZPJ '(Lsyl anl an3l)) (define ZPP '(Lsyl anr an3l))
					(define NA `(Lmpd (Lsyl bkS_NzLtS ,ZPJ) (sylc bkS_listNth anllr (La1i pZeroNat))))
					(define NB (Z 2 `(Lmpd (Lsyl bkS_NzLtS ,ZPJ) (sylc bkS_listNth anlr (La1i pZeroNat)))))
					(define PJ4 (Z 4 ZPJ))
					(define LR `(Lmpd ,(Z 4 'anllr) (sylc bkS_slistS ,PJ4 ,(Z 2 'anr))))
					(define LS `(Lmpd ,(Z 4 'anlr) (sylc bkS_slistS ,PJ4 anr)))
					(define AB `(Lmpd anlr (sylc r34u_Eget ,(Z 4 'anr) ,(Z 3 'anr))))
					(define PI '(Lsyl bkS_snthNat anlr))
					(define ERS
						`(!! iald i
							(!! iald x
								(!! iald y (exp (exp (Lmpd (mpbird (sylc bkS_nthSucc ,PI ,(Z 2 'anr)) anr) (Lmpd (mpbird (sylc bkS_nthSucc ,PI ,(Z 4 'anr)) anlr) (Lsyl r34u_Eget ,(Z 6 'anr))))))))))
					(define HT
						'(!! get t
							(bi1d
								(!! aleqd u (imeqd bkS_slistCong (imeq2d (imeqd (Lsyl r34u_ECongL (bi2i mSetEq)) (Lsyl Teqeq1 (bi2i mSetEq)))))))))
					(define HU
						'(!! get u
							(bi1d
								(imeq2d (imeqd bkS_slistCong (imeqd (Lsyl r34u_ECongR (bi2i mSetEq)) (Lsyl Teqeq2 (bi2i mSetEq))))))))
					(define RS `(Lmpd ,ERS (Lmpd ,LS (Lmpd ,LR (Lsyl ,HU (Lsyl ,HT ,(Z 4 ZPP)))))))
					(define STEP
						`(exp
							(!! iald t
								(!! iald u (exp (exp (exp (!! opsUse a ,NA (!! opsUse r (Lsyl bkS_snth0E anr) (!! opsUse b ,NB (!! opsUse s (Lsyl bkS_snth0E anr) (mEqTrd (Lsyl (bi1i ir_pairOp) ,(Z 2 'anr)) (mEqTrd (sylc ir_pairEq ,AB ,RS) (opsSym (Lsyl (bi1i ir_pairOp) anr)))))))))))))))
					`(!! interpInd k j ,CG ,CG ,CG ,CG ,BASE ,STEP))))
		(theorem F r34u_tabU ((T K L N class) (bound t u set))
			#"pNat N -> r34_tabP T K L N t -> r34_tabP T K L N u -> t = u"
			(fresh
				'(exp @ exp @ Lmpd
					(!! iald i @ !! iald x @ !! iald y @ exp @ exp @ sylc r34u_selFun
						(Lmpd anlr @ Lsyl (!! eal x) @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl anlr anll)
						(Lmpd anr @ Lsyl (!! eal y) @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl anr anll)) @ Lmpd
					(Lsyl anl anr) @ Lmpd (Lsyl anl anlr) @ Lsyl (!! eal u) @ Lsyl (!! eal t) @ Lsyl r34u_ext
					anll)))
		(theorem F r34u_tabIs ((T K L N class) (bound t0 set))
			#"pNat N -> r34_tabP T K L N t0 -> r34_tab T K L N = t0"
			(fresh
				'(exp @ !! iald z @ ibid
					(syl5 (bi1i @ !! mBeta w @ !! exeqd t @ aneq2d elemEq) @ !! opsElim t @ exp @ Lsyl
						(bi2i mMember) @ mpbid
						(Lsyl elemEq2 @ Lsyl (bi1i mSetEq) @ Lmpd (Lsyl anr anl)
							(sylc r34u_tabU (Lsyl anl anl) (Lsyl anl anr))) (Lsyl anr anr))
					(syl6 (bi2i @ !! mBeta w @ !! exeqd t0 @ aneq2d elemEq) @ exp @ Lsyl (!! iex t0) @ iand
						(Lsyl anr anl) (Lsyl (bi1i mMember) anr)))))
		(theorem F r34u_core ((T K L N class) (bound t set))
			#"ir_isSet K -> ir_isSet L -> pNat N -> E. t (r34_tab T K L N = t /\ (bk_list t N /\ r34u_C T K L mz t))"
			(fresh
				'(exp @ exp @ Lmpd (Lmpd (La1i pZeroNat) (Lsyl r34u_inst (sylc r34u_ex anl anr))) @ !! eximd t
					@ exp @ iand
					(sylc r34u_tabIs (Lsyl anr anl) @ iand (Lsyl anl anr) @ !! iald i @ !! iald x @ exp @
						mpbid (Lsyl r34u_selI (Dadd01 (Lsyl bkS_snthNat anr)))
						(sylc r34u_Cget (Lsyl anrr anl) anr)) anr)))
		# The threshold table is a list of `N` sets following `r34_sel`
		(theorem F pub r34_tabList ((T K L N class))
			#"ir_isSet K -> ir_isSet L -> pNat N -> bk_list (r34_tab T K L N) N"
			(fresh
				'(exp @ exp @ Lmpd (Lmpd anr (sylc r34u_core anll anlr)) @ !! opsElim t @ exp @ mpbird
					(Lsyl r34t_listCongL (Lsyl anl anr)) (Lsyl anrl anr))))
		(theorem F pub r34_tabNth ((T K L N I X class))
			#"ir_isSet K -> ir_isSet L -> pNat N -> bk_nth (r34_tab T K L N) I X -> r34_sel T K L I X"
			(mm1-proof
				(let* ((NT '(mpbid (Lsyl bkS_LnthCongL (Lsyl anl anr)) (Lsyl anr anl))))
					(fresh
						`(exp
							(exp
								(exp (Lmpd (Lmpd anlr (sylc r34u_core an3l anllr)) (!! opsElim t (exp (mpbid (Lsyl r34u_selI (Dadd01 (Lsyl bkS_snthNat ,NT))) (sylc r34u_Cget (Lsyl anrr anr) ,NT))))))))))))
		(theorem F pub r34_tabS ((T K L N class))
			#"ir_isSet K -> ir_isSet L -> pNat N -> ir_isSet (r34_tab T K L N)"
			(fresh
				'(exp @ exp @ Lmpd (Lmpd anr (sylc r34u_core anll anlr)) @ !! opsElim t @ exp @ sylc fev_isEq
					(opsSym (Lsyl anl anr)) (La1i ir_setIsSet))))))
