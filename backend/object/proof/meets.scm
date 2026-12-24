# How the output meets a step of the program, at a let and a do in general
(define-library (backend object proof meets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof get) F) backend/object/proof/get:)
		(prefix (only (backend object proof simjump) F) backend/object/proof/simjump:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/meets"))
		(import-unit F backend/object/proof/get:F)
		(import-unit F backend/object/proof/simjump:F)
		(define V 'xSetS)
		(define str string-append)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))

		(def F obl_meets ((P D Q L class) (a b set) (dummy e c d set)) wff
			#"~ run_ub (yb_step P D) a /\ A. e A. c (pr a (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) (obl_rel L)))")
		# The same up to any relation R
		(def F local obl_metBy ((P D Q R class) (a b set) (dummy e c d set)) wff
			#"~ run_ub (yb_step P D) a /\ A. e A. c (pr a (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) R))")
		(theorem F obl_metUb ((P D Q R class) (a b set)) #"obl_metBy P D Q R a b -> ~ run_ub (yb_step P D) a" (named 'anl))
		(theorem F obl_metE ((P D Q R class) (a b set) (bound e c d set))
			#"obl_metBy P D Q R a b -> pr a (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) R)"
			'(Lsyl (!! eal c) (Lsyl (!! eal e) anr)))
		(theorem F obl_metMore ((G wff) (P D Q R R2 class) (a b set) (bound a1 d1 set) (h #"G /\ pr a1 d1 e. R -> pr a1 d1 e. R2"))
			#"G -> obl_metBy P D Q R a b -> obl_metBy P D Q R2 a b"
			(named `(exp (iand (Lsyl obl_metUb anr) (!! iald e1 (!! iald c1 (exp (Lmpd (Lmpd anr (Lsyl (!! obl_metE e1 c1 d1) anlr))
				(!! eximd d1 (exp (iand anrl (Lmpd anrr (Lsyl (!! obl_expandMore a1 h) (Lsyl anl ,(up 2)))))))))))))))
		(theorem F obl_metGoes ((P D Q R class) (a b d set))
			#"obl_goes (yb_step P D) R a d -> pr b (pr mz d) e. yo_step Q -> obl_metBy P D Q R a b"
			(let ((out `(sylc obl_goesStep ,(pth 'anl 'anl) anr)))
				(named `(exp (iand (Lsyl obl_goesUb anl) (!! iald e1 (!! iald c1 (exp ,(put-names '() `((d1 ,V)) (λ (lf eq)
					(lf '(and (wcel (pr b (pr e1 d1)) (yo_step Q)) (wcel (pr c1 d1) R))
						`(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst out)))) anlr) ,(snd out)))))))))))))
		(theorem F pub obl_meetsGoes ((P D Q L class) (a b d set))
			#"obl_goes (yb_step P D) (obl_rel L) a d -> pr b (pr mz d) e. yo_step Q -> obl_meets P D Q L a b" 'obl_metGoes)
		# At the lowered body it is the relation of the arena
		(theorem F obl_metLetRel ((P D Q L A V W f k class) (a b e g x set) (hA #"xSet A") (hV #"xSet V") (hW #"xSet W"))
			#"obl_inBody (sx_oLet x f k) e g -> obl_metBy P D Q (obl_after L A V W (sx_Cons (sx_kBind x (ol_result f)) e) (ol_term k (sx_Cons (sx_kBind x (ol_result f)) e)) k) a b -> obl_meets P D Q L a b"
			(let ((good `(iand ,(pth `(Lsyl obl_formLet ,(pth 'anl 'anl)) 'anr 'anr) (Lsyl anr (Lsyl obl_fitsLet anl)))))
				`(Lsyl (!! obl_metMore a1 d1 (obl_afterRel hA hV hW)) ,good)))
		(theorem F pub obl_letGood ((S E T W L M H A P Q f class) (g x k d set) (hT #"xSet T") (hV #"xSet W") (hH #"xSet H") (hM #"xSet M") (hA #"xSet A") (hP #"xSet P") (hQ #"xSet Q"))
			#"obl_inBody (sx_oLet x f k) E g /\ (obl_knownAt (ol_result f) T W /\ obl_fitsVal (pr T W)) -> d = yo_state H M (yb_set g (natv x) (pr T W)) (yod_term k) -> obl_good S (obl_rel L) M H L A (yb_set g (natv x) (pr T W)) P Q (sxd_term (ol_term k (sx_Cons (sx_kBind x (ol_result f)) E))) d"
			'(exp (Lsyl (obl_relGood hH hM (abp_setSet xSetS (xSetP sxd_natvSet (xSetP hT hV))) hA hP hQ) (iand (Lsyl (obl_inNext hT hV) anl) anr))))
		(theorem F obl_letGoodAt ((S E T W L M H A P Q f J class) (g x k d set) (hT #"xSet T") (hV #"xSet W") (hH #"xSet H") (hM #"xSet M"))
			#"obl_inBody (sx_oLet x f k) E g /\ (obl_knownAt (ol_result f) T W /\ obl_fitsVal (pr T W)) -> d = yo_state H M (yb_set g (natv x) (pr T W)) (yod_term k) -> obl_good S (obl_after L A P Q (sx_Cons (sx_kBind x (ol_result f)) E) J k) M H L A (yb_set g (natv x) (pr T W)) P Q (sxd_term J) d"
			'(exp (Lsyl (obl_afterGood hH hM (abp_setSet xSetS (xSetP sxd_natvSet (xSetP hT hV)))) (iand (Lsyl anr (Lsyl (obl_inNext hT hV) anl)) anr))))
		(theorem F pub obl_inDo ((E G f k class)) #"obl_inBody (sx_oDo f k) E G -> obl_inBody k E G"
			`(iand (iand (Lsyl anr (Lsyl obl_formDo ,(pth 'anl 'anl))) (Lsyl anr (Lsyl obl_ifThen (mEqTrd (opsSym (Lsyl obq_fitsDo ,(pth 'anl 'anl))) ,(pth 'anl 'anr))))) anr))
		(theorem F obl_metDoRel ((P D Q L A V W f k class) (a b e g set) (hA #"xSet A") (hV #"xSet V") (hW #"xSet W"))
			#"obl_inBody (sx_oDo f k) e g -> obl_metBy P D Q (obl_after L A V W e (ol_term k e) k) a b -> obl_meets P D Q L a b"
			'(Lsyl (!! obl_metMore a1 d1 (obl_afterRel hA hV hW)) (Lsyl anl obl_inDo)))
		(theorem F pub obl_inBranch ((E G c k j class)) #"obl_inBody (sx_oBranch c k j) E G -> obl_inBody k E G /\ obl_inBody j E G"
			(let ((form `(Lsyl obl_formBranch ,(pth 'anl 'anl))) (fits `(Lsyl obl_ifThen (mEqTrd (opsSym (Lsyl obq_fitsBranch ,(pth 'anl 'anl))) ,(pth 'anl 'anr)))))
				`(iand (iand (iand ,(pth form 'anr 'anl) ,(fst fits)) anr) (iand (iand ,(pth form 'anr 'anr) ,(snd fits)) anr))))

		(theorem F obl_textLetAt ((B J f class) (e x k set))
			#"sx_isOTerm (sx_oLet x f k) /\ sx_isBTerm J -> ol_let (ol_x x) f e J = sx_bLet (ol_x x) B J /\ sx_isBOp B -> sxd_term (ol_let (ol_x x) f e J) = yb_let (ms (ms (natv x))) (sxd_op B) (sxd_term J)"
			(let ((x-ty (fst '(Lsyl obl_formLet anll))))
				`(exp (mEqTrd (Lsyl congr_sxd_term anrl)
					(mEqTrd ,(mps 'sxd_termLet `(Lsyl ol_xTy ,x-ty) 'anrr 'anlr) (sylc xPairEq ,same (sylc xPairEq (Lsyl obl_xVal ,x-ty) ,same)))))))
		(theorem F obl_textDoAt ((B J f class) (e set))
			#"sx_isBTerm J -> ol_do f e J = sx_bDo B J /\ sx_isBOp B -> sxd_term (ol_do f e J) = yb_do (sxd_op B) (sxd_term J)"
			`(exp (mEqTrd (Lsyl congr_sxd_term anrl) ,(mps 'sxd_termDo 'anrr 'anl))))
		(theorem F obl_termTextDo ((f class) (e k set))
			#"sx_isOTerm (sx_oDo f k) /\ sx_isList sxt_OBind e -> sxd_term (ol_term (sx_oDo f k) e) = sxd_term (ol_do f e (ol_term k e)) /\ sx_isBTerm (ol_term k e)"
			'(iand (Lsyl congr_sxd_term (imp obq_termDo)) (sylc ol_termTy (Lsyl anr (Lsyl obl_formDo anl)) anr)))
		(theorem F pub obl_textLet ((B K f class) (e x k set))
			#"(sx_isOTerm (sx_oLet x f k) /\ sx_isList sxt_OBind e) /\ K = ol_term k (sx_Cons (sx_kBind x (ol_result f)) e) -> ol_let (ol_x x) f e K = sx_bLet (ol_x x) B K /\ sx_isBOp B -> sxd_term (ol_term (sx_oLet x f k) e) = yb_let (ms (ms (natv x))) (sxd_op B) (sxd_term K)"
			(let ((text '(Lsyl obl_termText anll)))
				`(exp (mEqTrd (mEqTrd ,(fst text) (Lsyl congr_sxd_term ,(mps 'ol_letEq same same same '(opsSym anlr))))
					,(mps 'obl_textLetAt `(iand (Lsyl anl anll) (mpbird (Lsyl sx_indCong anlr) ,(snd text))) 'anr)))))
		(theorem F pub obl_textDo ((B f class) (e k set))
			#"sx_isOTerm (sx_oDo f k) /\ sx_isList sxt_OBind e -> ol_do f e (ol_term k e) = sx_bDo B (ol_term k e) /\ sx_isBOp B -> sxd_term (ol_term (sx_oDo f k) e) = yb_do (sxd_op B) (sxd_term (ol_term k e))"
			`(exp (mEqTrd ,(fst '(Lsyl obl_termTextDo anl)) ,(mps 'obl_textDoAt (snd '(Lsyl obl_termTextDo anl)) 'anr))))

		(theorem F obl_doStep1 ((Q O J class) (h n g r set) (bound f1 j1 k1 v2 n2 i2 e2 set) (hO #"xSet O") (hJ #"xSet J"))
			#"T. -> pr (yo_state h n g (yb_do O J)) r e. yo_step Q -> E. v2 E. n2 E. i2 E. e2 (yo_op Q O h n g v2 i2 n2 e2 /\ (v2 = mz /\ r = pr e2 (yo_state i2 n2 g J)))"
			`(La1i (ax_mp mEqId ,(of-names `((f1 hO) (j1 hJ) (k1 ,(pS (num 6) 'hO 'hJ)))
				'(imp (= k1 (yb_do f1 j1)) (imp (wcel (pr (yo_state h n g k1) r) (yo_step Q))
					(ex v2 (ex n2 (ex i2 (ex e2 (and (yo_op Q f1 h n g v2 i2 n2 e2) (and (= v2 mz) (= r (pr e2 (yo_state i2 n2 g j1)))))))))))
				'(!! obp_doE v2 n2 i2 e2)))))
		(theorem F pub obl_doStep ((Q O f class) (h n g k r set) (bound v2 n2 i2 e2 set) (hO #"xSet O"))
			#"sx_isOTerm (sx_oDo f k) /\ yod_op f = O -> pr (yo_state h n g (yod_term (sx_oDo f k))) r e. yo_step Q -> E. v2 E. n2 E. i2 E. e2 (yo_op Q O h n g v2 i2 n2 e2 /\ (v2 = mz /\ r = pr e2 (yo_state i2 n2 g (yod_term k))))"
			(let ((form '(Lsyl obl_formDo anll)))
				`(exp ,(mps '(!! obl_doStep1 f1 j1 k1 v2 n2 i2 e2 hO sxd_trSet) '(La1i tru)
					`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same
						`(mEqTrd ,(mps 'yod_termDo (fst form) (snd form)) (sylc xPairEq ,same (sylc xPairEq anlr ,same))))) anr)))))

		(theorem F obl_nextG ((S R L A G P Q K G2 class) (m b set)) #"G2 = G -> obl_next S R L A G P Q K m b -> obl_next S R L A G2 P Q K m b"
			(named `(exp (!! iald g1 (exp (Lmpd (mpbid ,(congr 'congr_obl_env same same 'anll same same same) anr) (Lsyl (!! eal g1) anlr)))))))
		(theorem F obl_goodG ((S R M H L A G P Q K G2 class) (b set)) #"G2 = G -> obl_good S R M H L A G P Q K b -> obl_good S R M H L A G2 P Q K b"
			(named `(exp (!! iald n1 (!! iald g1 (exp (Lmpd (iand anrl (mpbid ,(congr 'congr_obl_env same same 'anll same same same) anrr))
				(Lsyl (!! eal g1) (Lsyl (!! eal n1) anlr)))))))))
		# the state after an op, with the equations of what it gives
		(theorem F obl_letEnd ((Q W X K H M class) (b g r v2 n2 i2 e2 d set))
			#"pr b r e. yo_step Q /\ r = pr e2 (yo_state i2 n2 (yb_set g X v2) K) -> v2 = W /\ (i2 = H /\ (n2 = M /\ e2 = mz)) -> d = yo_state H M (yb_set g X W) K -> pr b (pr mz d) e. yo_step Q"
			`(exp (exp (sylc xElL (Lsyl xEq2 (mEqTrd ,(pth (up 2) 'anr) (sylc xPairEq ,(pth 'anlr 'anr 'anr 'anr)
				(mEqTrd ,(congr 'congr_yo_state (pth 'anlr 'anr 'anl) (pth 'anlr 'anr 'anr 'anl) (congr 'congr_yb_set same same (pth 'anlr 'anl)) same) (opsSym anr)))))
				,(pth (up 2) 'anl)))))
		(theorem F obl_doEnd ((Q K H M class) (b g r n2 i2 e2 d set))
			#"pr b r e. yo_step Q /\ r = pr e2 (yo_state i2 n2 g K) -> i2 = H /\ (n2 = M /\ e2 = mz) -> d = yo_state H M g K -> pr b (pr mz d) e. yo_step Q"
			`(exp (exp (sylc xElL (Lsyl xEq2 (mEqTrd ,(pth (up 2) 'anr) (sylc xPairEq ,(pth 'anlr 'anr 'anr)
				(mEqTrd ,(congr 'congr_yo_state (pth 'anlr 'anl) (pth 'anlr 'anr 'anl) same same) (opsSym anr)))))
				,(pth (up 2) 'anl)))))
		(define (let-to J met)
			(str "(yb_layout P D /\\ (obl_inBody (sx_oLet x f k) e g /\\ (obl_store m n h L v p q /\\ obl_env L v g t p q))) /\\ a = yb_state m t (yb_let (ms (ms (natv x))) F (sxd_term " J ")) -> "
				"pr b r e. yo_step Q /\\ r = pr e2 (yo_state i2 n2 (yb_set g (natv x) v2) (yod_term k)) -> v2 = pr T Y /\\ (i2 = h /\\ (n2 = n /\\ e2 = mz)) -> "
				"(obl_knownAt (ol_result f) T Y /\\ obl_fitsVal (pr T Y)) /\\ (obl_does P D F t m U Z /\\ obl_val L v (pr T Y) (pr U Z)) -> " met))
		(theorem F obl_letToAt ((P D L Q F T Y U Z f J class) (a b e m t h n g v p q x k r v2 n2 i2 e2 set) (hF #"xSet F") (hT #"xSet T") (hY #"xSet Y") (hU #"xSet U") (hZ #"xSet Z"))
			(let-to "J" "obl_metBy P D Q (obl_after L v p q (sx_Cons (sx_kBind x (ol_result f)) e) J k) a b")
			(let* ((first (λ (d . path) (apply pth (cons (up d) (cons 'anll path))))) (env-set `(abp_setSet ,V (xSetP sxd_natvSet (xSetP hT hY)))))
				`(exp (exp (exp (!! opsUse d1 (La1i ,(pS V V env-set 'sxd_trSet)) ,(mps 'obl_metGoes
					(with-names '((x1 sxd_natvSet)) (λ (lf eq)
						(mps `(obl_letGoes hF sxd_trSet (xSetP hT hY) hU hZ ,V ,V)
							(lf '(= a (yb_state m t (yb_let (ms (ms x1)) F K))) (first 2 'anr))
							(lf '(and (yb_layout P D) (and (obl_env L v g t p q) (not (= x1 mz))))
								`(iand ,(first 2 'anl 'anl) (iand ,(first 2 'anl 'anr 'anr 'anr) ,(fst `(Lsyl obl_fitsLet ,(first 2 'anl 'anr 'anl 'anl))))))
							(snd (at 3 1))
							(mps 'obl_nextG `(opsSym ,(eq #f '(yb_set g x1 VAL)))
								`(Lsyl ,(mps 'obl_goodNext (mps `(obl_letGoodAt hT hY ,V ,V) `(iand ,(first 2 'anl 'anr 'anl) ,(fst (at 2 1))) 'anr)
									(first 2 'anl 'anr 'anr 'anl)) anl)))))
					(mps 'obl_letEnd `(Lsyl anlr ,(up 2)) `(Lsyl anr ,(up 2)) 'anr))))))))
		(theorem F pub obl_letTo ((P D L Q F T Y U Z f class) (a b e m t h n g v p q x k r v2 n2 i2 e2 set) (hF #"xSet F") (hT #"xSet T") (hY #"xSet Y") (hU #"xSet U") (hZ #"xSet Z"))
			(let-to "(ol_term k (sx_Cons (sx_kBind x (ol_result f)) e))" "obl_meets P D Q L a b")
			`(exp (exp (exp (Lmpd ,(mps '(obl_letToAt hF hT hY hU hZ) (up 3) (at 3 1) (at 3 2) 'anr) (Lsyl (obl_metLetRel ,V ,V ,V) ,(pth (up 3) 'anl 'anr 'anl)))))))
		))
