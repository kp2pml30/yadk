# The relation of the states of the output to those of the program
(define-library (backend object proof rel)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof slots) F) backend/object/proof/slots:)
		(prefix (only (backend object proof stepinv) F) backend/object/proof/stepinv:)
		(prefix (only (backend object proof forms) F) backend/object/proof/forms:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/rel"))
		(import-unit F backend/object/proof/slots:F)
		(import-unit F backend/object/proof/stepinv:F)
		(import-unit F backend/object/proof/forms:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(theorem F congr_sx_head ((A1 B1 class)) #"A1 = B1 -> sx_head A1 = sx_head B1" 'sx_headEq)
		(theorem F congr_sx_kNum ((A1 B1 class)) #"A1 = B1 -> sx_kNum A1 = sx_kNum B1" 'sx_kNum_eq)
		(theorem F congr_ol_known ((A1 A2 B1 B2 class)) #"A1 = B1 /\ A2 = B2 -> ol_known A1 A2 = ol_known B1 B2" '(sylc ol_knownEq anl anr))
		(theorem F congr_ol_term ((A1 A2 B1 B2 class)) #"A1 = B1 /\ A2 = B2 -> ol_term A1 A2 = ol_term B1 B2" '(sylc ol_termEq anl anr))
		(theorem F congr_ol_fits ((A1 B1 class)) #"A1 = B1 -> ol_fits A1 = ol_fits B1" 'ol_fitsEq)
		(theorem F congr_sx_isOTerm ((A1 B1 class)) #"A1 = B1 -> (sx_isOTerm A1 <-> sx_isOTerm B1)" 'sx_indCong)
		(theorem F congr_sxd_term ((A1 B1 class)) #"A1 = B1 -> sxd_term A1 = sxd_term B1" 'sxb_trEq)
		(theorem F congr_yod_term ((A1 B1 class)) #"A1 = B1 -> yod_term A1 = yod_term B1" 'sxb_trEq)
		(theorem F obl_isBinds ((A1 B1 class)) #"A1 = B1 -> (sx_isList sxt_OBind A1 <-> sx_isList sxt_OBind B1)" 'sx_indCong)

		(def F obl_knownAt ((K T V class) (dummy c set)) wff #"(sx_head K = sym_kAny <-> T = yo_any) /\ A. c (K = sx_kNum c -> V = natv c)")
		(define F (congr-lemmas F '((obl_knownAt 3 #t))))
		(def F obl_known ((E G class) (dummy y t x set)) wff
			#"A. y A. t A. x (sx_isNat y -> pr (natv y) (pr t x) e. G -> obl_knownAt (ol_known y E) t x)")
		(def F obl_fitsVal ((W class) (dummy n x set)) wff #"A. n A. x (W = pr (yb_bv n) x -> yb_bits n x)")
		(def F obl_fitsEnv ((G class) (dummy y v set)) wff #"A. y A. v (pr y v e. G -> obl_fitsVal v)")
		(def F obl_source ((E G class)) wff #"sx_isList sxt_OBind E /\ (obl_known E G /\ obl_fitsEnv G)")
		(def F obl_inBody ((S E G class)) wff #"(sx_isOTerm S /\ ol_fits S = sx_True) /\ obl_source E G")
		(define F (congr-lemmas F '((obl_known 2 #t) (obl_fitsVal 1 #t) (obl_fitsEnv 1 #t))))
		(theorem F congr_obl_source ((A1 A2 B1 B2 class)) #"A1 = B1 /\ A2 = B2 -> (obl_source A1 A2 <-> obl_source B1 B2)"
			'(aneqd (Lsyl obl_isBinds anl) (aneqd congr_obl_known (Lsyl congr_obl_fitsEnv anr))))
		(theorem F congr_obl_inBody ((A1 A2 A3 B1 B2 B3 class)) #"A1 = B1 /\ (A2 = B2 /\ A3 = B3) -> (obl_inBody A1 A2 A3 <-> obl_inBody B1 B2 B3)"
			`(aneqd (aneqd (Lsyl congr_sx_isOTerm anl) (Teqeqd (Lsyl congr_ol_fits anl) ,same)) (Lsyl congr_obl_source anr)))

		(theorem F obl_knownIs1 ((E class) (g set) (bound y t x set))#"obl_known E g /\ sx_isNat y -> pr (natv y) (pr t x) e. g -> obl_knownAt (ol_known y E) t x"
			'(Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal t) (Lsyl (!! eal y) anl)))))
		(theorem F pub obl_knownIs ((E T X class) (g y set) (hT #"xSet T") (hX #"xSet X"))
			#"obl_known E g /\ sx_isNat y -> pr (natv y) (pr T X) e. g -> obl_knownAt (ol_known y E) T X"
			(of-names `((y1 ,V) (t1 hT) (x1 hX))
				'(imp (and (obl_known E g) (sx_isNat y1)) (imp (wcel (pr (natv y1) (pr t1 x1)) g) (obl_knownAt (ol_known y1 E) t1 x1))) '(!! obl_knownIs1 y1 t1 x1)))
		(theorem F pub obl_knownNum ((K T W C class)) #"obl_knownAt K T W -> sx_isNat C /\ K = sx_kNum C -> W = natv C"
			'(exp (!! opsUse c1 (Lsyl sx_indSet anrl) (mEqTrd
				(Lmpd (mEqTrd (Lsyl anrr anl) (Lsyl sx_kNum_eq (opsSym anr))) (Lsyl (!! eal c1) (Lsyl anr (Lsyl anl anl))))
				(Lsyl natvEq anr)))))

		# A new name: the last entry is the one that is found, and the others stay
		(theorem F obl_knownSet ((E K T W X class) (g set) (hT #"xSet T") (hV #"xSet W"))
			#"(sx_isList sxt_OBind E /\ obl_known E g) /\ ((sx_isNat X /\ sx_isOKnown K) /\ obl_knownAt K T W) -> obl_known (sx_Cons (sx_kBind X K) E) (yb_set g (natv X) (pr T W))"
			(let* ((ty (at 3 1)) (x-ty (pth (up 3) 'anr 'anl 'anl)) (k-ty (pth (up 3) 'anr 'anl 'anr)) (e-ty (pth (up 3) 'anl 'anl))
					(binds `(sylc sx_isList_Cons (Lsyl sx_isOBind_el (sylc sx_isOBind_kBind ,x-ty ,k-ty)) ,e-ty))
					(eq-true `(mpbird ,(mps 'sxa_eqV x-ty ty) ,(mps 'natvInj x-ty ty '(opsSym anrl))))
					(typed `(xInjD ,V ,V hT hV anrr)))
				`(!! iald y1 (!! iald t1 (!! iald x1 (exp (exp (Lmpd (Lsyl (bi1i (obl_setAt sxd_natvSet (xSetP ,V ,V))) anr) (eord
					(exp (mpbird (Lsyl congr_obl_knownAt (iand ,(mps 'obq_knownYes binds ty eq-true) (iand ,(fst typed) ,(snd typed)))) ,(pth (up 3) 'anr 'anr)))
					(exp (Lmpd (Lsyl sx_isBoolInv ,(mps 'nat_eqTy x-ty ty)) (eord
						(exp (sylc absurd ,(pth (at 4 3) 'anl)
							(Lsyl natvEq (opsSym (mpbid (Lsyl ,(mps 'sxa_eqV x-ty ty) anl) anr)))))
						(exp (mpbird (Lsyl congr_obl_knownAt (iand (Lmpd anr (Lsyl ,(mps 'obq_knownNo binds ty) anl)) (iand ,same ,same)))
							,(mps `(obl_knownIs ,V ,V) `(iand ,(pth (up 4) 'anl 'anr) (Lsyl ,ty anl)) (pth (at 4 3) 'anr))))))))))))))))
		(theorem F obl_fitsSet ((T W X class) (g set) (hT #"xSet T") (hV #"xSet W"))
			#"obl_fitsEnv g /\ obl_fitsVal (pr T W) -> obl_fitsEnv (yb_set g (natv X) (pr T W))"
			`(!! iald y1 (!! iald v1 (exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anr) (eord
				(exp (mpbird (Lsyl congr_obl_fitsVal anrr) ,(pth (up 2) 'anr)))
				(exp (Lmpd anrr (Lsyl (!! eal v1) (Lsyl (!! eal y1) ,(pth (up 2) 'anl)))))))))))
		(theorem F pub obl_sourceSet ((E K T W X class) (g set) (hT #"xSet T") (hV #"xSet W"))
			#"obl_source E g /\ ((sx_isNat X /\ sx_isOKnown K) /\ (obl_knownAt K T W /\ obl_fitsVal (pr T W))) -> obl_source (sx_Cons (sx_kBind X K) E) (yb_set g (natv X) (pr T W))"
			`(iand (sylc sx_isList_Cons (Lsyl sx_isOBind_el (sylc sx_isOBind_kBind ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr))) ,(pth 'anl 'anl))
				(iand (Lsyl (obl_knownSet hT hV) (iand (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl)) (iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anl))))
					(Lsyl (obl_fitsSet hT hV) (iand ,(pth 'anl 'anr 'anr) ,(pth 'anr 'anr 'anr))))))

		(theorem F obl_ifNot ((P wff) (D class)) #"ws_if P sx_False D = sx_True -> ~ P /\ D = sx_True"
			`(casesd (exp (sylc absurd (La1i obq_neFT) (mEqTrd (opsSym (Lsyl ws_ifT anr)) anl)))
				(exp (iand anr (mEqTrd (opsSym (Lsyl ws_ifF anr)) anl)))))
		(theorem F obl_ifThen ((P wff) (D class)) #"ws_if P D sx_False = sx_True -> P /\ D = sx_True"
			`(casesd (exp (iand anr (mEqTrd (opsSym (Lsyl ws_ifT anr)) anl)))
				(exp (sylc absurd (La1i obq_neFT) (mEqTrd (opsSym (Lsyl ws_ifF anr)) anl)))))
		(theorem F obl_headZero ((X class)) #"sx_isNat X -> natv X = mz -> sx_head X = sym_Z"
			`(exp (mEqTrd (Lsyl sx_headEq ,(mps 'natvInj 'anl '(La1i sx_isNat_Z) '(mEqTrd anr (La1i (ax_mp natv_Z Teqcom))))) (La1i sx_headNode))))
		(theorem F pub obl_fitsLet ((X P K class))
			#"sx_isOTerm (sx_oLet X P K) /\ ol_fits (sx_oLet X P K) = sx_True -> ~ natv X = mz /\ ol_fits K = sx_True"
			`(Lmpd (Lsyl obl_ifNot (mEqTrd (opsSym (Lsyl obq_fitsLet anl)) anr)) (exp (iand
				(mtd anrl (exp (Lmpd anr (Lsyl obl_headZero (Lsyl anl (Lsyl obl_formLet (Lsyl anl anll)))))))
				(Lsyl anr (Lsyl obl_ifThen anrr))))))

		(def F obl_rels ((L A B class) (dummy e s m t h n g v p q set)) wff
			#"A = mz /\ B = mz \/ E. e E. s E. m E. t E. h E. n E. g E. v E. p E. q (((obl_inBody s e g /\ (obl_store m n h L v p q /\ obl_env L v g t p q)) /\ A = yb_state m t (sxd_term (ol_term s e))) /\ B = yo_state h n g (yod_term s))")
		(define F (congr-lemmas F '((obl_rels 3 #t))))
		(def F obl_rel ((L class) (dummy a b set)) class #"relationClass a b (obl_rels L a b)")
		(theorem F obl_relsI ((L H M G A P Q S E class) (m t set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hA #"xSet A") (hP #"xSet P") (hQ #"xSet Q"))
			#"obl_inBody S E G /\ (obl_store m M H L A P Q /\ obl_env L A G t P Q) -> obl_rels L (yb_state m t (sxd_term (ol_term S E))) (yo_state H M G (yod_term S))"
			`(!! opsUse e1 (Lsyl sx_indSet ,(pth 'anl 'anr 'anl)) (!! opsUse s1 (Lsyl sx_indSet ,(pth 'anl 'anl 'anl 'anl)) (orrd ,(ex '(e1 s1)
				(put-names '((e1 . anlr) (s1 . anr)) `((m1 ,V) (t1 ,V) (h1 hH) (n1 hM) (g1 hG) (v1 hA) (p1 hP) (q1 hQ)) (λ (lf eq)
					`(iand (iand (iand ,(lf '(obl_inBody s1 e1 g1) (pth (up 2) 'anl))
						(iand ,(lf '(obl_store m1 n1 h1 L v1 p1 q1) (pth (up 2) 'anr 'anl)) ,(lf '(obl_env L v1 g1 t1 p1 q1) (pth (up 2) 'anr 'anr))))
						,(eq #f '(yb_state m1 t1 (sxd_term (ol_term s1 e1))))) ,(eq #f '(yo_state h1 n1 g1 (yod_term s1)))))))))))
		(theorem F pub obl_relI ((L H M G A P Q S E class) (m t set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hA #"xSet A") (hP #"xSet P") (hQ #"xSet Q"))
			#"obl_inBody S E G /\ (obl_store m M H L A P Q /\ obl_env L A G t P Q) -> pr (yb_state m t (sxd_term (ol_term S E))) (yo_state H M G (yod_term S)) e. obl_rel L"
			(let ((out (pS V V 'sxd_trSet)) (of (pS 'hH 'hM 'hG 'sxd_trSet)))
				`(Lsyl (!! xRelI a1 b1 ,out ,of) (!! xPut a1 ,out (!! xPut b1 ,of (iand (iand anlr anr)
					(mpbird (Lsyl congr_obl_rels (iand ,same (iand anlr anr))) (Lsyl (obl_relsI hH hM hG hA hP hQ) ,(up 2)))))))))
		(theorem F pub obl_relGood ((T L H M G A P Q S E class) (b set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hA #"xSet A") (hP #"xSet P") (hQ #"xSet Q"))
			#"obl_inBody S E G /\ b = yo_state H M G (yod_term S) -> obl_good T (obl_rel L) M H L A G P Q (sxd_term (ol_term S E)) b"
			`(!! iald n1 (!! iald g1 (exp (Lsyl (obl_runEnd ,(pS V V 'sxd_trSet)) (sylc xElL (Lsyl xEq2 (opsSym (Lsyl anr anl)))
				(Lsyl (obl_relI hH hM hG hA hP hQ) (iand (Lsyl anl anl) anr))))))))

		# --The output at any text J and the program at K, both with the objects A in the same arena, and E known of the environment
		(def F local obl_afters ((L A P Q E J K C D class) (dummy m t h n g set)) wff
			#"E. m E. t E. h E. n E. g ((obl_source E g /\ (obl_store m n h L A P Q /\ obl_env L A g t P Q)) /\ (C = yb_state m t (sxd_term J) /\ D = yo_state h n g (yod_term K)))")
		(define F (congr-lemmas F '((obl_afters 9 #t))))
		(def F local obl_after ((L A P Q E J K class) (dummy c d set)) class #"relationClass c d (obl_afters L A P Q E J K c d)")
		(define (after-is c d) `(Lsyl congr_obl_afters ,(foldr (λ (p q) `(iand ,p ,q)) `(iand ,c ,d) (list same same same same same same same))))
		(theorem F obl_aftersI ((L H M G A P Q E J K class) (m t set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G"))
			#"obl_source E G /\ (obl_store m M H L A P Q /\ obl_env L A G t P Q) -> obl_afters L A P Q E J K (yb_state m t (sxd_term J)) (yo_state H M G (yod_term K))"
			(put-names '() `((m1 ,V) (t1 ,V) (h1 hH) (n1 hM) (g1 hG)) (λ (lf eq)
				`(iand (iand ,(lf '(obl_source E g1) 'anl) (iand ,(lf '(obl_store m1 n1 h1 L A P Q) 'anrl) ,(lf '(obl_env L A g1 t1 P Q) 'anrr)))
					(iand ,(eq #f '(yb_state m1 t1 (sxd_term J))) ,(eq #f '(yo_state h1 n1 g1 (yod_term K))))))))
		(theorem F obl_afterI ((L H M G A P Q E J K class) (m t set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G"))
			#"obl_source E G /\ (obl_store m M H L A P Q /\ obl_env L A G t P Q) -> pr (yb_state m t (sxd_term J)) (yo_state H M G (yod_term K)) e. obl_after L A P Q E J K"
			(let ((out (pS V V 'sxd_trSet)) (of (pS 'hH 'hM 'hG 'sxd_trSet)))
				`(Lsyl (!! xRelI a1 b1 ,out ,of) (!! xPut a1 ,out (!! xPut b1 ,of (iand (iand anlr anr)
					(mpbird ,(after-is 'anlr 'anr) (Lsyl (obl_aftersI hH hM hG) ,(up 2)))))))))
		(theorem F obl_afterE ((L A P Q E J K class) (c d set) (bound a1 b1 set)) #"pr c d e. obl_after L A P Q E J K -> obl_afters L A P Q E J K c d"
			`(Lsyl (!! eex a1 (!! eex b1 (mpbid ,(after-is 'anll 'anlr) anr))) (!! xRelE a1 b1 ,V ,V)))
		(theorem F obl_afterGood ((T L H M G A P Q E J K class) (b set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G"))
			#"obl_source E G /\ b = yo_state H M G (yod_term K) -> obl_good T (obl_after L A P Q E J K) M H L A G P Q (sxd_term J) b"
			`(!! iald n1 (!! iald g1 (exp (Lsyl (obl_runEnd ,(pS V V 'sxd_trSet)) (sylc xElL (Lsyl xEq2 (opsSym (Lsyl anr anl)))
				(Lsyl (obl_afterI hH hM hG) (iand (Lsyl anl anl) anr))))))))
		# The arena's relation is that at the lowered body
		(theorem F obl_afterRel1 ((L A P Q E k class) (c d set) (bound m t h n g set) (hA #"xSet A") (hP #"xSet P") (hQ #"xSet Q"))
			#"(sx_isOTerm k /\ ol_fits k = sx_True) /\ pr c d e. obl_after L A P Q E (ol_term k E) k -> pr c d e. obl_rel L"
			`(Lmpd (Lsyl (!! obl_afterE a1 b1) anr) ,(foldr (λ (x p) `(!! opsElim ,x ,p))
				`(exp (sylc xElL (sylc xPairEq (opsSym ,(pth 'anr 'anr 'anl)) (opsSym ,(pth 'anr 'anr 'anr)))
					(Lsyl (obl_relI ,V ,V ,V hA hP hQ) (iand (iand (Lsyl anl anl) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr))))) '(m t h n g))))
		(theorem F obl_afterRel ((L A P Q E k class) (c d set) (hA #"xSet A") (hP #"xSet P") (hQ #"xSet Q"))
			#"(sx_isOTerm k /\ ol_fits k = sx_True) /\ pr c d e. obl_after L A P Q E (ol_term k E) k -> pr c d e. obl_rel L"
			(named '(obl_afterRel1 hA hP hQ)))
		(theorem F obl_expandMore ((G wff) (S R R2 class) (c b set) (bound a set) (h #"G /\ pr a b e. R -> pr a b e. R2"))
			#"G -> pr c b e. obl_expand S R -> pr c b e. obl_expand S R2"
			'(exp (Lsyl (bi2i (!! obl_expandAt a)) (Lmpd (Lsyl (bi1i (!! obl_expandAt a)) anr) (Lsyl (!! eximd a (exp (iand anrl (Lsyl h (iand anl anrr))))) anl)))))
		(theorem F obl_goesMore ((G wff) (S R R2 class) (a b set) (bound a1 set) (h #"G /\ pr a1 b e. R -> pr a1 b e. R2"))
			#"G -> obl_goes S R a b -> obl_goes S R2 a b"
			(named '(!! eximd c (exp (iand anrl (Lmpd anrr (Lsyl (!! obl_expandMore a1 h) anl)))))))
		(theorem F obl_termText ((e x k set) (f class))
			#"sx_isOTerm (sx_oLet x f k) /\ sx_isList sxt_OBind e -> sxd_term (ol_term (sx_oLet x f k) e) = sxd_term (ol_let (ol_x x) f e (ol_term k (sx_Cons (sx_kBind x (ol_result f)) e))) /\ sx_isBTerm (ol_term k (sx_Cons (sx_kBind x (ol_result f)) e))"
			(let ((form (λ path (apply pth (cons '(Lsyl obl_formLet anl) path)))))
				`(iand (Lsyl congr_sxd_term (sylc obq_termLet anl anr))
					(sylc ol_termTy ,(form 'anr 'anr) (sylc sx_isList_Cons (Lsyl sx_isOBind_el (sylc sx_isOBind_kBind ,(form 'anl) (Lsyl ol_resultTy ,(form 'anr 'anl)))) anr)))))
		))
