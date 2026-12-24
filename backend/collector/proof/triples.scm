# The index of a pair of types is the place of its 3 blocks
(define-library (backend collector proof triples)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof simtac) V mps congr)
		(only (backend collector proof output) by-list number tr sym)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:)
		(prefix (only (backend collector proof output) F) backend/collector/proof/output:)
		(prefix (only (backend collector proof fullrun) F) backend/collector/proof/fullrun:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/triples"))
		(import-unit F backend/collector/proof/state:F)
		(import-unit F backend/collector/proof/output:F)
		(import-unit F backend/collector/proof/fullrun:F)
		(define str string-append)
		(define three "(sx_B1 (sx_B1 sx_Z))")
		(define three-ty `(La1i ,(sxb-isnat 3)))
		(define nil-sized '(La1i (ax_mp sx_isList_Nil (ax_mp sxt_PairSized sx_isListSized))))

		(def F cgx_triple ((Z N S T B class)) wff
			(str #"pr (natv B) (sxd_block (cg_save B N S T)) e. Z /\ "
				#"(pr (ms (natv B)) (sxd_block (cg_reload S)) e. Z /\ pr (ms (ms (natv B))) (sxd_block (cg_reload T)) e. Z)"))
		(theorem F cgx_blocksCg ((Z N M A B class)) #"N = M /\ A = B -> (cgm_blocksAt Z N A <-> cgm_blocksAt Z M B)" '(:steps (by congr)))
		(theorem F cgx_blockCg ((A B class)) "A = B -> sxd_block A = sxd_block B" '(:steps (by congr)))
		(theorem F cgx_blockIn ((Z I J A B class)) #"I = J /\ A = B -> pr I (sxd_block A) e. Z -> pr J (sxd_block B) e. Z"
			'(Lsyl xElL (mEqTrd (Lsyl xEq1 anl) (Lsyl xEq2 (Lsyl cgx_blockCg anr)))))
		(theorem F cgx_tripleIs ((Z N S T B S2 T2 B2 class)) #"(S = S2 /\ T = T2) /\ B = B2 -> cgx_triple Z N S T B -> cgx_triple Z N S2 T2 B2"
			(let ((number '(Lsyl natvEq anlr)) (s '(Lsyl anll anl)) (t '(Lsyl anlr anl)))
				`(exp (iand (sylc cgx_blockIn (iand ,number ,(mps 'cg_saveEq 'anlr same s t)) anrl) (iand
					(sylc cgx_blockIn (iand (Lsyl Tsuceq ,number) (Lsyl cg_reloadEq ,s)) ,(pth 'anr 'anr 'anl))
					(sylc cgx_blockIn (iand (Lsyl Tsuceq (Lsyl Tsuceq ,number)) (Lsyl cg_reloadEq ,t)) ,(pth 'anr 'anr 'anr)))))))
		(define (moved s t b p) `(sylc cgx_tripleIs (iand (iand ,s ,t) ,b) ,p))

		# -- Block by block

		(theorem F cgx_plusZero ((N I class)) "pNat N -> I = mz -> pAdd N I = N" (proof (by lia :cert ((0 1)))))
		(theorem F cgx_plusSuc ((N I J class)) #"pNat N /\ pNat I -> J = ms I -> pAdd N J = pAdd (ms N) I" (proof (by lia :cert ((0 1)))))
		(theorem F cgx_blocksCons1 ((Z N H L class) (bound i1 j1 h1 v1 set))
			#"(sx_isBBlock H /\ sx_isList sxt_BBlock L) /\ (pNat N /\ cgm_blocksAt Z N (sx_Cons H L)) -> pr N (sxd_block H) e. Z /\ cgm_blocksAt Z (ms N) L"
			(let* ((elems (λ (d) `(Lsyl obl_elR (sylc sxd_elemsCons ,(pth (up d) 'anl 'anl) ,(pth (up d) 'anl 'anr))))) (n-nat (λ (d) (pth (up d) 'anr 'anl)))
					(at-block (λ (d i in) `(Lmpd ,in (Lsyl (!! eal h1) (Lsyl (!! eal ,i) ,(pth (up d) 'anr 'anr)))))))
				(named `(iand
					(!! opsUse i1 (La1i ,(num 0)) (!! opsUse h1 (Lsyl sx_indSet ,(pth (up 1) 'anl 'anl))
						(sylc xElL (mEqTrd (Lsyl xEq1 (sylc cgx_plusZero ,(n-nat 2) anlr)) (Lsyl xEq2 (Lsyl cgx_blockCg anr)))
							,(at-block 2 'i1 `(mpbird ,(elems 2) (mpbird (Lsyl (obl_consZeroC ,V) anlr) anr))))))
					(!! iald i1 (!! iald h1 (exp (!! opsUse v1 (La1i sxd_blockSet) (!! opsUse j1 (La1i (obl_msSetC ,V))
						(sylc xElL (Lsyl xEq1 (sylc cgx_plusSuc
								(iand ,(n-nat 3) ,(number (pth (up 3) 'anl 'anr) (mps 'sxd_progAt (pth (up 3) 'anl 'anr) (at 3 1) (at 3 2)))) anr))
							,(at-block 3 'j1 `(mpbird ,(elems 3) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) (Lsyl (obl_consAfter ,V) ,(at 3 1)))))))))))))))
		(theorem F cgx_blocksCons ((Z N H L class))
			#"(sx_isBBlock H /\ sx_isList sxt_BBlock L) /\ (pNat N /\ cgm_blocksAt Z N (sx_Cons H L)) -> pr N (sxd_block H) e. Z /\ cgm_blocksAt Z (ms N) L"
			(named 'cgx_blocksCons1))
		(theorem F cgx_threeOn ((A B C class)) #"pNat A -> B = pAdd A C -> C = Tb1 u1 -> ms (ms (ms A)) = B" (proof (by lia :cert ((0 -1) (1 -1)))))
		(theorem F cgx_threeV ((J class)) (str "sx_isNat J -> ms (ms (ms (natv J))) = natv (nat_add J " three ")")
			`(sxn_syl3 cgx_threeOn natvNat (sylc sxa_addV Lid ,three-ty) ,(sxb-natv 3)))
		(theorem F cgx_split ((Z N H L J class))
			(str #"((sx_isPair H /\ sx_isList sxt_Pair L) /\ (sx_isNat J /\ sx_isNat N)) /\ cgm_blocksAt Z (natv J) (cg_triples (sx_Cons H L) J N) -> "
				#"cgx_triple Z N (sx_arg1 H) (sx_arg2 H) J /\ cgm_blocksAt Z (natv (nat_add J " three ")) (cg_triples L (nat_add J " three ") N)")
			(let* ((h-ty (pth 'anl 'anl 'anl)) (l-ty (pth 'anl 'anl 'anr)) (j-ty (pth 'anl 'anr 'anl)) (n-ty (pth 'anl 'anr 'anr))
					(sig (λ (which) (pth `(Lsyl sx_isPairInv ,h-ty) 'anr which))) (one (λ (which) `(Lsyl cg_reloadTy ,(sig which))))
					(cons-ty (λ (b r) `(sylc sx_isList_Cons (Lsyl sx_isBBlock_el ,b) ,r)))
					(rest-ty (mps 'cg_triplesTy l-ty `(sylc nat_addTy ,j-ty ,three-ty) n-ty)) (r1 (cons-ty (one 'anr) rest-ty)) (r2 (cons-ty (one 'anl) r1))
					(n0 `(Lsyl natvNat ,j-ty)) (suc (λ (p) `(Lsyl pSuccNat ,p)))
					(s1 `(Lsyl cgx_blocksCons (iand (iand ,(mps 'cg_saveTy j-ty n-ty (sig 'anl) (sig 'anr)) ,r2) (iand ,n0
						(mpbid (Lsyl cgx_blocksCg (iand ,same ,(mps 'cgp_triplesCons `(sylc sx_isList_Cons (Lsyl sx_isPair_el ,h-ty) ,l-ty) j-ty n-ty))) anr)))))
					(s2 `(Lsyl cgx_blocksCons (iand (iand ,(one 'anl) ,r1) (iand ,(suc n0) ,(snd s1)))))
					(s3 `(Lsyl cgx_blocksCons (iand (iand ,(one 'anr) ,rest-ty) (iand ,(suc (suc n0)) ,(snd s2))))))
				(named `(iand (iand ,(fst s1) (iand ,(fst s2) ,(fst s3))) (mpbid (Lsyl cgx_blocksCg (iand (Lsyl cgx_threeV ,j-ty) ,same)) ,(snd s3))))))

		# -- The place of a pair

		(generate F (λ (env mutation) (map (λ (r) (equation env r 'nat_inc)) '(
			(cgx_indexNil (P I) ((ws_isSet P) (ws_isSet I) (sx_sized (sx_Nil))) (cg_index P (sx_Nil) I))
			(cgx_indexHere (P H R I) ((ws_isSet P) (sx_isList (sxt_Pair) (sx_Cons H R)) (sx_isNat I) (wceq P H)) (cg_index P (sx_Cons H R) I))
			(cgx_indexThere (P H R I) ((ws_isSet P) (sx_isList (sxt_Pair) (sx_Cons H R)) (sx_isNat I) (wn (wceq P H))) (cg_index P (sx_Cons H R) I))))))
		(define (counts b i j k) (str "pAdd (natv " b ") (pMul (Tb1 u1) (natv " i ")) = pAdd (natv " j ") (pMul (Tb1 u1) (natv " k "))"))
		(define (found i j k) (str "E. b ((sx_isNat b /\\ " (counts "b" i j k) #") /\ cgx_triple Z N (sx_arg1 P) (sx_arg2 P) b)"))
		(def F local cgx_found ((Z N P X class) (dummy i j k b set)) wff
			(str #"sx_isPair P /\ sx_isNat N -> A. i A. j A. k (((sx_isNat i /\ sx_isNat j) /\ sx_isNat k) /\ "
				#"(cg_index P X i = sx_Some k /\ cgm_blocksAt Z (natv j) (cg_triples X j N)) -> " (found "i" "j" "k") ")"))
		(theorem F cgx_foundCg ((Z N P A B class)) "A = B -> (cgx_found Z N P A <-> cgx_found Z N P B)" '(:steps (by congr)))
		(define (no-index eq) `(mEqTrd (Lsyl sx_headEq ,eq) (La1i sx_headNode)))
		(define (is-some eq) `(mpbird (noteqd (Lsyl Teqeq1 ,(no-index eq))) (La1i ,(sx-sym-ne 'Some 'None))))
		(theorem F cgx_foundNil ((Z N P class)) "cgx_found Z N P sx_Nil"
			(named `(!! iald i1 (!! iald j1 (!! iald k1 (exp (sylc absurd ,(is-some (pth 'anr 'anr 'anl))
				,(no-index (mps 'cgx_indexNil `(Lsyl sx_indSet ,(pth 'anl 'anl)) `(Lsyl sx_indSet ,(pth 'anr 'anl 'anl 'anl)) nil-sized)))))))))
		(theorem F cgx_countHere ((B I J K class)) "B = J -> I = K -> pAdd B (pMul (Tb1 u1) I) = pAdd J (pMul (Tb1 u1) K)"
			`(exp (sylc pAddEq anl (sylc pMulEq ,same anr))))
		(theorem F cgx_countThere ((B I J K L M class))
			#"((pNat I /\ pNat J) /\ (pNat B /\ pNat K)) -> pAdd B (pMul (Tb1 u1) L) = pAdd M (pMul (Tb1 u1) K) -> L = ms I -> ms (ms (ms J)) = M -> pAdd B (pMul (Tb1 u1) I) = pAdd J (pMul (Tb1 u1) K)"
			(proof (by lia :cert ((0 1) (2 -1) (1 -3)))))
		(theorem F cgx_foundStep ((Z N P class) (h l set)) #"(sx_isPair h /\ sx_isList sxt_Pair l) /\ cgx_found Z N P l -> cgx_found Z N P (sx_Cons h l)"
			(let* ((h-ty (λ (d) (pth (up d) 'anl 'anl 'anl 'anl))) (l-ty (λ (d) (pth (up d) 'anl 'anl 'anl 'anr))) (outer (λ (d) (pth (up d) 'anl 'anr)))
					(p-set (λ (d) `(Lsyl sx_indSet ,(pth (outer d) 'anl)))) (n-ty (λ (d) (pth (outer d) 'anr)))
					(i-ty (λ (d) (pth (up d) 'anr 'anl 'anl 'anl))) (j-ty (λ (d) (pth (up d) 'anr 'anl 'anl 'anr))) (k-ty (λ (d) (pth (up d) 'anr 'anl 'anr)))
					(index (λ (d) (pth (up d) 'anr 'anr 'anl)))
					(both-ty (λ (d) `(sylc sx_isList_Cons (Lsyl sx_isPair_el ,(h-ty d)) ,(l-ty d))))
					(split (λ (d) `(Lsyl cgx_split (iand (iand (iand ,(h-ty d) ,(l-ty d)) (iand ,(j-ty d) ,(n-ty d))) ,(pth (up d) 'anr 'anr 'anr)))))
					(here `(Lsyl sx_Some_inj1 (mEqTrd ,(sym (mps 'cgx_indexHere (p-set 1) (both-ty 1) (i-ty 1) 'anr)) ,(index 1))))
					(next (λ (ty x) `(mpbird (Lsyl sx_indCong ,x) ,ty))))
				(named `(exp (!! iald i1 (!! iald j1 (!! iald k1 (exp (casesd
					(exp (!! xPut b1 ,V (iand
						(iand (mpbird (Lsyl sx_indCong anr) ,(j-ty 2))
							(sylc cgx_countHere (Lsyl natvEq anr) (Lsyl natvEq (Lsyl ,here anl))))
						,(moved (sym '(Lsyl sxx_arg1Eq anlr)) (sym '(Lsyl sxx_arg2Eq anlr)) (sym 'anr) `(Lsyl ,(fst (split 1)) anl)))))
					(exp (!! opsUse i2 (Lsyl sx_indSet (Lsyl nat_incTy ,(i-ty 1))) (!! opsUse j2 (Lsyl sx_indSet (sylc nat_addTy ,(j-ty 2) ,three-ty))
						(Lmpd (Lmpd
								(iand (iand (iand ,(next `(Lsyl nat_incTy ,(i-ty 3)) 'anlr) ,(next `(sylc nat_addTy ,(j-ty 3) ,three-ty) 'anr)) ,(k-ty 3))
									(iand
										,(tr (mps 'cg_indexEq same same 'anlr) (sym (mps 'cgx_indexThere (p-set 3) (both-ty 3) (i-ty 3) (at 3 1))) (index 3))
										(mpbird (Lsyl cgx_blocksCg (iand (Lsyl natvEq anr) ,(mps 'cg_triplesEq same 'anr same))) ,(snd (split 3)))))
								(Lsyl (!! eal k1) (Lsyl (!! eal j2) (Lsyl (!! eal i2) (Lmpd ,(outer 3) ,(pth (up 3) 'anl 'anl 'anr))))))
							(!! eximd b1 (exp (iand (iand ,(pth 'anr 'anl 'anl)
									,(mps 'cgx_countThere
										`(iand (iand (Lsyl natvNat ,(i-ty 4)) (Lsyl natvNat ,(j-ty 4))) (iand (Lsyl natvNat ,(pth 'anr 'anl 'anl)) (Lsyl natvNat ,(k-ty 4))))
										(pth 'anr 'anl 'anr)
										(tr `(Lsyl natvEq ,(at 4 2)) `(Lsyl sxa_incV ,(i-ty 4)))
										(tr `(Lsyl cgx_threeV ,(j-ty 4)) `(Lsyl natvEq ,(sym '(Lsyl anr anl))))))
								,(pth 'anr 'anr)))))))))))))))))
		(theorem F cgx_foundAll ((Z N P X class) (bound h l u v set)) "sx_isList sxt_Pair X -> cgx_found Z N P X"
			(by-list 'cgx_foundCg 'cgx_foundNil 'sx_isPair_elE 'cgx_foundStep))

		(theorem F cgx_countAll ((B I J K C S M class)) (str #"((pNat B /\ pNat J) /\ pNat K) -> pAdd B (pMul (Tb1 u1) I) = pAdd J (pMul (Tb1 u1) K) -> I = mz -> "
				"C = Tb1 u1 -> M = pMul C K -> S = pAdd J M -> B = S")
			`(exp (exp (exp (exp (exp ,(tr (sym `(sylc cgx_plusZero ,(pth (up 5) 'anl 'anl) (mEqTrd (sylc pMulEq ,same ,(at 5 2)) (La1i (ax_mp ,(bkM-nat 3) pMul0)))))
				(at 5 1) (sym `(mEqTrd anr (sylc pAddEq ,same (mEqTrd anlr (sylc pMulEq ,(at 5 3) ,same))))))))))))
		(theorem F cgx_indexNat ((P X K class)) #"(sx_isPair P /\ sx_isList sxt_Pair X) /\ cg_index P X sx_Z = sx_Some K -> sx_isNat K"
			`(Lsyl sx_isNat_elE (Lmpd (Lsyl sx_isOptionInv ,(mps 'cg_indexTy 'anll 'anlr '(La1i sx_isNat_Z))) (eord
				(exp (sylc absurd (Lsyl ,(is-some 'anr) anl) ,(no-index 'anr)))
				(exp (sylc xElL (mEqTrd (Lsyl sxx_arg1Eq anlr) (La1i sx_arg1Node)) anrr))))))
		(define tripled (str "(nat_mul " three " K)"))
		(theorem F pub cgx_pairAt ((Z N P X J K class))
			(str #"((sx_isPair P /\ sx_isNat N) /\ (sx_isList sxt_Pair X /\ sx_isNat J)) /\ (cg_index P X sx_Z = sx_Some K /\ cgm_blocksAt Z (natv J) (cg_triples X J N)) -> "
				"cgx_triple Z N (sx_arg1 P) (sx_arg2 P) (nat_add J " tripled ")")
			(let* ((ty (λ (d . path) (apply pth (append (list (up d) 'anl) path)))) (j-ty (λ (d) (ty d 'anr 'anr))) (index (λ (d) (pth (up d) 'anr 'anl)))
					(k-ty (λ (d) `(Lsyl cgx_indexNat (iand (iand ,(ty d 'anl 'anl) ,(ty d 'anr 'anl)) ,(index d))))) (m-ty `(sylc nat_mulTy ,three-ty ,(k-ty 4)))
					(is (λ (ty x) `(mpbird (Lsyl sx_indCong ,x) ,ty)))
					(count (tr (pth 'anr 'anl 'anr) `(sylc pAddEq (Lsyl natvEq ,(at 4 2)) (sylc pMulEq ,same (Lsyl natvEq ,(at 4 3)))))))
				(named `(!! opsUse i1 (Lsyl sx_indSet (La1i sx_isNat_Z)) (!! opsUse j1 (Lsyl sx_indSet ,(j-ty 1)) (!! opsUse k1 (Lsyl sx_indSet ,(k-ty 2))
					(Lmpd (Lmpd
							(iand (iand (iand ,(is '(La1i sx_isNat_Z) (at 3 1)) ,(is (j-ty 3) (at 3 2))) ,(is (k-ty 3) (at 3 3)))
								(iand ,(tr (mps 'cg_indexEq same same (at 3 1)) (index 3) `(Lsyl sx_Some_eq ,(sym (at 3 3))))
									(mpbird (Lsyl cgx_blocksCg (iand (Lsyl natvEq ,(at 3 2)) ,(mps 'cg_triplesEq same (at 3 2) same))) ,(pth (up 3) 'anr 'anr))))
							(Lsyl (!! eal k1) (Lsyl (!! eal j1) (Lsyl (!! eal i1) (Lmpd ,(ty 3 'anl) (Lsyl cgx_foundAll ,(ty 3 'anr 'anl)))))))
						(!! opsElim b1 (exp ,(moved same same
								(mps 'natvInj (pth 'anr 'anl 'anl) `(sylc nat_addTy ,(j-ty 4) ,m-ty)
									(mps 'cgx_countAll `(iand (iand (Lsyl natvNat ,(pth 'anr 'anl 'anl)) (Lsyl natvNat ,(j-ty 4))) (Lsyl natvNat ,(k-ty 4)))
										count (tr `(Lsyl natvEq ,(at 4 1)) '(La1i natv_Z)) (sxb-natv 3)
										`(sylc sxa_mulV ,three-ty ,(k-ty 4)) `(sylc sxa_addV ,(j-ty 4) ,m-ty)))
							(pth 'anr 'anr)))))))))))
		(theorem F pub cgx_fullBlock ((X Y Z R G A B N E O F I class))
			(str #"(cgx_typed Y A B N E O F /\ cgm_compiled X Y Z R G) /\ cgx_index Y N O = sx_Some I -> "
				#"sx_isNat (cgx_block Y I) /\ cgx_triple Z G (cg_types (sx_arg2 Y) N) (cg_types (sx_arg2 Y) O) (cgx_block Y I)")
			(let* ((program (λ path (apply pth (cons '(Lsyl sx_isProgramInv (Lsyl anll anll)) (cons 'anr path))))) (j-ty `(Lsyl nat_incTy ,(program 'anl)))
					(types (λ (which) `(sylc cg_typesTy ,(program 'anr 'anl) ,(pth 'anll 'anr which 'anl)))) (pair-ty `(sylc sx_isPair_pair ,(types 'anl) ,(types 'anr))))
				`(iand (sylc nat_addTy ,j-ty (sylc nat_mulTy ,three-ty (Lsyl cgx_indexNat (iand (iand ,pair-ty ,(program 'anr 'anr)) anr))))
					,(moved '(La1i sx_arg1Node) '(La1i sx_arg2Node) same
						`(Lsyl cgx_pairAt (iand (iand (iand ,pair-ty ,(pth 'anlr 'anr 'anl 'anr)) (iand ,(program 'anr 'anr) ,j-ty)) (iand anr ,(pth 'anlr 'anr 'anr 'anl))))))))
		))
