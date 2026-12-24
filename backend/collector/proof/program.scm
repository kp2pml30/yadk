# What `cg_program` gives has all that the proof of its runs asks for
(define-library (backend collector proof program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof simtac) V mps congr)
		(only (backend collector proof output) by-list number tr sym both)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:)
		(prefix (only (backend collector proof output) F) backend/collector/proof/output:)
		(prefix (only (backend collector proof lowlay) F) backend/collector/proof/lowlay:)
		(prefix (only (backend collector proof typed) F) backend/collector/proof/typed:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/program"))
		(import-unit F backend/collector/proof/state:F)
		(import-unit F backend/collector/proof/output:F)
		(import-unit F backend/collector/proof/lowlay:F)
		(import-unit F backend/collector/proof/typed:F)
		(define str string-append)
		(define lowered-set '(xSetP (ax_mp sxd_trSet sxd_from1Set) sxd_trSet))

		# -- Block by block

		(theorem F congr_cg_fits ((A1 A2 B1 B2 class)) #"A1 = B1 /\ A2 = B2 -> cg_fits A1 A2 = cg_fits B1 B2" '(sylc cg_fitsEq anl anr))
		(theorem F congr_cgm_lowered ((A1 A2 A3 B1 B2 B3 class)) #"A1 = B1 /\ (A2 = B2 /\ A3 = B3) -> cgm_lowered A1 A2 A3 = cgm_lowered B1 B2 B3"
			'(:steps (by congr)))
		(def F local cgp_pairs ((Q A X class) (dummy i w s t set)) wff (str #"A. i A. w (pr i w e. yod_prog X -> E. s E. t ("
			#"(obl_typedBlock s t /\ cg_fits A t = sx_True) /\ (w = obl_blockOf s t /\ pr i (cgm_lowered Q s t) e. sxd_prog (cg_blocks Q X))))"))
		(def F local cgp_pairsOf ((Q A X class)) wff
			#"(sx_isProgram Q /\ sx_isSigs A) /\ (ol_fits_all X = sx_True /\ cg_fits_all A X = sx_True) -> cgp_pairs Q A X")
		(theorem F cgp_pairsCg ((Q A X Y class)) "X = Y -> (cgp_pairsOf Q A X <-> cgp_pairsOf Q A Y)" '(:steps (by congr)))
		(generate F (λ (env mutation) (list
			(equation env '(cgp_fitsAllCons (A S T R) ((ws_isSet A) (sx_isList (sxt_OBlock) (sx_Cons (sx_oBlock S T) R))) (cg_fits_all A (sx_Cons (sx_oBlock S T) R))) 'cg_fits)
			(equation env '(cgp_saneIs (R) () (cg_sane R)) 'nat_lt 'nat_eq 'nat_mod2k 'bool_and))))
		(theorem F cgp_pairsNil ((Q A class)) "cgp_pairsOf Q A sx_Nil" (named '(!! iald i1 (!! iald w1 (exp (Lsyl xNone (iand (La1i yod_progNil) anr)))))))
		(theorem F cgp_pairsCons ((Q A class) (s t l set))
			#"((sx_isProgram Q /\ sx_isList sxt_OBlock l) /\ (obl_typedBlock s t /\ cg_fits A t = sx_True)) /\ cgp_pairs Q A l -> cgp_pairs Q A (sx_Cons (sx_oBlock s t) l)"
			(let* ((q (λ (d) (pth (up d) 'anl 'anl 'anl))) (l-ty (λ (d) (pth (up d) 'anl 'anl 'anr)))
					(s-ty (λ (d) `(Lsyl sx_isList__OTyInst ,(pth (up d) 'anl 'anr 'anl 'anl 'anl)))) (t-ty (λ (d) (pth (up d) 'anl 'anr 'anl 'anl 'anr)))
					(block (λ (d) `(sylc sx_isOBlock_oBlock ,(s-ty d) ,(t-ty d)))) (typed (λ (d) `(sylc sx_isList_Cons (Lsyl sx_isOBlock_el ,(block d)) ,(l-ty d))))
					(body (λ (d) (mps 'cg_termTy (q d) (t-ty d) `(sylc ol_paramsTy ,(s-ty d) (La1i ,(sxb-isnat 1))))))
					(source (λ (d) (tr (mps 'yod_progCons (block d) (l-ty d)) `(sylc sxd_consEq (La1i yod_blockBlock) ,same))))
					(target (λ (d) (tr `(Lsyl congr_sxd_prog (sylc cgp_blocksCons (Lsyl sx_indSet ,(q d)) ,(typed d)))
						(mps 'sxd_progCons `(sylc sx_isBBlock_bBlock (Lsyl cg_codeTy ,(s-ty d)) ,(body d)) `(sylc cg_blocksTy ,(q d) ,(l-ty d)))
						`(sylc sxd_consEq (La1i sxd_blockBlock) ,same))))
					(there (λ (d p) `(mpbird (Lsyl obl_elR ,(target d)) ,p))))
				(named `(!! iald i1 (!! iald w1 (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j1)) (mpbid (Lsyl obl_elR ,(source 1)) anr)) (eord
					(exp ,(put-names '() `((s1 ,V) (t1 ,V)) (λ (lf eq)
						(lf '(and (and (obl_typedBlock s1 t1) (= (cg_fits A t1) (sx_True))) (and (= w1 (obl_blockOf s1 t1)) (wcel (pr i1 (cgm_lowered Q s1 t1)) R)))
							`(iand ,(pth (up 2) 'anl 'anr) (iand anrr ,(there 2 `(mpbird (Lsyl (obl_consZeroC ,lowered-set) anrl) ,same))))))))
					(!! opsElim j1 (exp (Lmpd (Lmpd anrr (Lsyl (!! eal w1) (Lsyl (!! eal j1) ,(pth (up 2) 'anr))))
						(!! eximd s1 (!! eximd t1 (exp (iand anrl (iand ,(pth 'anr 'anr 'anl)
							,(there 3 `(mpbird (Lsyl (obl_consUpC ,lowered-set) ,(fst (at 3 2))) ,(pth 'anr 'anr 'anr)))))))))))))))))))
		(theorem F cgp_pairsStep ((Q A class) (h l set) (bound s t set))
			#"(sx_isOBlock h /\ sx_isList sxt_OBlock l) /\ cgp_pairsOf Q A l -> cgp_pairsOf Q A (sx_Cons h l)"
			(let* ((l-ty (pth (up 2) 'anl 'anr)) (st (fst (at 2 1)))
					(typed `(sylc sx_isList_Cons (Lsyl sx_isOBlock_el (sylc sx_isOBlock_oBlock (Lsyl sx_isList__OTyInst ,(fst st)) ,(snd st))) ,l-ty))
					(first `(Lsyl obl_ifThen (mEqTrd (opsSym (Lsyl obq_fitsAllBlock ,typed)) ,(pth 'anr 'anr 'anl))))
					(second `(Lsyl obl_ifThen (mEqTrd (opsSym (sylc cgp_fitsAllCons (Lsyl sx_indSet ,(pth 'anr 'anl 'anr)) ,typed)) ,(pth 'anr 'anr 'anr)))))
				`(Lmpd (Lsyl (!! obl_blockForm s t) anll) (!! opsElim s (!! opsElim t (exp (mpbird (Lsyl cgp_pairsCg (sylc sx_Cons_eq anrr ,same)) (exp
					(Lsyl cgp_pairsCons (iand (iand (iand ,(pth 'anr 'anl 'anl) ,l-ty) (iand (iand ,st ,(fst first)) ,(fst second)))
						(Lmpd (iand ,(pth 'anr 'anl) (iand ,(snd first) ,(snd second))) ,(pth (up 2) 'anr))))))))))))
		(theorem F cgp_pairsAll ((Q A X class) (bound h l u v s t set)) "sx_isList sxt_OBlock X -> cgp_pairsOf Q A X"
			(by-list 'cgp_pairsCg 'cgp_pairsNil 'sx_isOBlock_elE '(!! cgp_pairsStep s t)))

		# -- All of the output

		(define input #"(sx_isRoom R /\ sx_isList sxt_OBlock P) /\ cgp_tests R P")
		(define r-ty '(Lsyl anl anl))
		(define p-ty '(Lsyl anr anl))
		(theorem F cgp_ltR ((A B M class)) #"A = B -> (paLT M A <-> paLT M B)" '(:steps (by congr)))
		(theorem F cgp_belowWord ((C class)) "pNat C -> paLT C u800000000000 -> paLT C u10000000000000000" (proof (by lia :cert ((0 1)))))
		(theorem F cgp_saneC ((R class)) #"cgm_roomed R -> paLT (natv (sx_arg1 R)) u800000000000"
			(let* ((room (λ path (apply pth (cons '(Lsyl sx_isRoomInv anl) (cons 'anr path))))) (lt (λ (x y) `(sylc nat_ltTy ,x ,y))) (lit (λ (n) `(La1i ,(sxb-isnat n))))
					(c-lt (lt (room 'anl) (lit #x800000000000))) (s (room 'anr 'anl))
					(halves `(sylc bool_andTy ,c-lt (sylc bool_andTy ,(lt (lit 0) s) ,(lt s (lit #x400000000000)))))
					(first (fst (both halves '(mEqTrd (opsSym (La1i cgp_saneIs)) anr)))))
				`(mpbid (Lsyl cgp_ltR ,(sxb-natv #x800000000000)) (mpbid (sylc sxa_ltV ,(room 'anl) ,(lit #x800000000000)) ,(fst (both c-lt first))))))
		(theorem F cgp_blocksCg ((Z N M A B class)) #"N = M /\ A = B -> (cgm_blocksAt Z N A <-> cgm_blocksAt Z M B)" '(:steps (by congr)))
		(theorem F cgp_blocksIn ((X N Y class)) #"sx_isList sxt_BBlock Y /\ cgp_from X N Y -> cgm_blocksAt (sxd_prog X) N Y"
			(named `(!! iald i1 (!! iald h1 (exp (!! opsUse v1 (La1i sxd_blockSet) (sylc xElL (Lsyl xEq2 anr)
				(Lmpd ,(mps 'sxd_progAt (pth (up 2) 'anl) 'anlr 'anr) (Lsyl (!! eal v1) (Lsyl (!! eal i1) ,(pth (up 2) 'anr)))))))))))
		(theorem F cgp_matchedIs ((R P class)) (str input " -> cgm_matched P (cgp_info P) (sxd_prog (cgp_out R P))")
			(let* ((info (λ (d) `(Lsyl cgp_infoIs (Lsyl ,p-ty ,(up d))))) (ss `(Lsyl cg_fits_allEq (La1i cgp_arg2)))
					(pairs `(Lmpd (iand (iand (Lsyl cgp_infoIs ,p-ty) (mpbird (La1i (ax_mp cgp_arg2 sx_indCong)) (Lsyl cgp_ssTy ,p-ty)))
							(iand ,(pth 'anr 'anr 'anl 'anr) (mEqTrd (sylc cg_fits_allEq (La1i cgp_arg2) ,same) ,(pth 'anr 'anr 'anr))))
						(Lsyl cgp_pairsAll ,p-ty)))
					(in `(sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl ,(pth 'anr 'anr 'anr) anl)))
					(from (pth `(Lsyl cgp_places (Lsyl anl ,(up 3))) 'anl 'anr)))
				(named `(!! iald i1 (!! iald w1 (exp (Lmpd (Lmpd anr (Lsyl (!! eal w1) (Lsyl (!! eal i1) (Lsyl ,pairs anl))))
					(!! eximd s1 (!! eximd t1 (exp (iand anrl (iand ,(pth 'anr 'anr 'anl) (!! opsUse v1 (La1i ,lowered-set)
						(sylc xElL (Lsyl xEq1 ,(mps 'cgp_oneMore (number `(sylc cg_blocksTy ,(info 3) (Lsyl ,p-ty ,(up 3))) in) same))
							(sylc xElL (Lsyl xEq2 anr) (Lmpd ,in (Lsyl (!! eal v1) (Lsyl (!! eal i1) ,from))))))))))))))))))
		(theorem F cgp_compiledIs ((R P class)) (str input " -> cgm_compiled P (cgp_info P) (sxd_prog (cgp_out R P)) R (cg_program_g P)")
			(let ((places '(Lsyl cgp_places anl)) (i-is '(La1i (ax_mp sx_arg1Node nat_incEq))))
				`(iand (iand cgp_matchedIs ,(pth places 'anl 'anl)) (iand (Lsyl cgp_infoTy ,p-ty) (iand
					(mpbird (Lsyl cgp_blocksCg (iand (Lsyl natvEq ,i-is) ,(mps 'cg_triplesEq '(La1i sx_arg3Node) i-is same)))
						(Lsyl cgp_blocksIn (iand (Lsyl cgp_triplesTy ,p-ty) ,(pth places 'anr 'anl))))
					(Lsyl cgp_blocksIn (iand (Lsyl cgp_collectorTy anl) ,(pth places 'anr 'anr))))))))
		(define F (congr-lemmas F '((cgm_matched 3 #t) (cgm_typed 2 #t))))
		(theorem F cgp_nextCg ((Y A class)) "Y = A -> natv (nat_inc (sx_arg1 Y)) = natv (nat_inc (sx_arg1 A))" '(:steps (by congr)))
		(theorem F cgp_triplesCg ((Y N A B class))
			#"Y = A /\ N = B -> cg_triples (sx_arg3 Y) (nat_inc (sx_arg1 Y)) N = cg_triples (sx_arg3 A) (nat_inc (sx_arg1 A)) B" '(:steps (by congr)))
		# all at once would take more bound variables than `mm0-c` allows
		(theorem F cgp_compiledFor ((X Y Z R N A B class)) #"(Y = A /\ N = B) /\ cgm_compiled X A Z R B -> cgm_compiled X Y Z R N"
			`(iand (iand (mpbird ,(congr 'congr_cgm_matched same 'anll same) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr))
				(iand (iand (mpbird (Lsyl sx_indCong anll) ,(pth 'anr 'anr 'anl 'anl)) (mpbird (Lsyl sx_indCong anlr) ,(pth 'anr 'anr 'anl 'anr))) (iand
					(mpbird (Lsyl cgp_blocksCg (iand (Lsyl cgp_nextCg anll) (Lsyl cgp_triplesCg anl))) ,(pth 'anr 'anr 'anr 'anl))
					(mpbird (Lsyl cgp_blocksCg (iand (Lsyl natvEq anlr) (sylc cg_collectorEq ,same anlr))) ,(pth 'anr 'anr 'anr 'anr))))))
		(def F local cgp_good ((R P B class) (dummy l y n set)) wff
			(str #"(E. l (yb_layout (sxd_prog B) l /\ yb_low (natv (sx_arg1 R)) l) /\ (cgm_roomed R /\ obl_hasFirst (yod_prog P))) /\ "
				#"E. y E. n (cgm_compiled P y (sxd_prog B) R n /\ cgm_typed P y)"))
		(theorem F cgp_goodCg ((R P A B class)) "A = B -> (cgp_good R P A <-> cgp_good R P B)" '(:steps (by congr)))
		(theorem F cgp_goodOut ((R P class)) (str input " -> cgp_good R P (cgp_out R P)")
			(let ((c-nat (λ (g) `(Lsyl natvNat ,(pth `(Lsyl sx_isRoomInv ,g) 'anr 'anl)))) (roomed `(iand ,r-ty ,(pth 'anr 'anl 'anl))))
				(named `(iand (iand
						(Lsyl (!! cgp_lowLayout l1) (iand (Lsyl cgp_outTy anl) (iand (iand ,(c-nat r-ty) (sylc cgp_belowWord ,(c-nat r-ty) (Lsyl cgp_saneC ,roomed)))
							(Lsyl cgp_fewer (iand anl ,(pth 'anr 'anl 'anr))))))
						(iand ,roomed (Lsyl (!! obl_firstBlock k1) (iand ,p-ty ,(pth 'anr 'anr 'anl 'anl)))))
					(!! opsUse y2 (Lsyl sx_indSet (Lsyl cgp_infoIs ,p-ty)) (!! opsUse n2 (Lsyl sx_indSet (Lsyl (Lsyl cgp_gTy ,p-ty) anl))
						(!! xPut y1 ,V (!! xPut n1 ,V (iand
							(Lsyl cgp_compiledFor (iand (iand (mEqTrd anlr ,(at 4 1)) (mEqTrd anr ,(at 4 2))) (Lsyl cgp_compiledIs ,(up 4))))
							(mpbird ,(congr 'congr_cgm_typed same `(mEqTrd anlr ,(at 4 1))) (Lsyl cgp_typedIs (Lsyl ,p-ty ,(up 4)))))))))))))
		(theorem F pub cgm_program ((R P B class) (bound l y n set)) (str #"sx_isRoom R /\ sx_isList sxt_OBlock P -> cg_program R P = sx_Some B -> "
				#"((sx_isList sxt_BBlock B /\ E. l (yb_layout (sxd_prog B) l /\ yb_low (natv (sx_arg1 R)) l)) /\ "
				#"(cgm_roomed R /\ obl_hasFirst (yod_prog P))) /\ E. y E. n (cgm_compiled P y (sxd_prog B) R n /\ cgm_typed P y)")
			(let* ((is '(Lsyl anr cgp_takesAt)) (good `(mpbird (Lsyl cgp_goodCg ,is) (Lsyl cgp_goodOut (iand anl (Lsyl anl cgp_takesAt))))))
				(named `(exp (iand (iand (iand (mpbird (Lsyl sx_indCong ,is) (Lsyl cgp_outTy anl)) ,(pth good 'anl 'anl)) ,(pth good 'anl 'anr)) ,(snd good))))))
		))
