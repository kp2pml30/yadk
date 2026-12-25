# The roots after a collection by the names of the ghost behind it
(define-library (backend collector proof renames)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym meet any-set halves)
		(prefix (only (backend collector proof picks) F) backend/collector/proof/picks:)
		(prefix (only (backend collector proof rooted) F) backend/collector/proof/rooted:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/renames"))
		(import-unit F backend/collector/proof/rooted:F)
		(import-unit F backend/collector/proof/picks:F)
		(define str string-append)
		(define tag-obj (num 1))
		(define tag-code (num 0))

		# --A content has 1 new name
		(theorem F cge_anyFun ((F class) (x y z set)) #"cgf_names F /\ (cgf_any F x y /\ cgf_any F x z) -> y = z"
			(let* ((one (at 2 1)) (two (at 2 2)) (o=p (snd `(xInjD ,tag-obj ,V ,tag-obj ,V ,(meet (pth one 'anr 'anl) (pth two 'anr 'anl)))))
					(v=w (mps '(!! cgf_namesFun o v w) (pth (up 2) 'anl) (fst one) `(sylc xElL (Lsyl xEq1 ,(sym o=p)) ,(fst two))))
					(obj-obj `(mEqTrd ,(pth one 'anr 'anr) (mEqTrd (Lsyl xEq2 ,v=w) ,(sym (pth two 'anr 'anr)))))
					(code-code `(mEqTrd (mEqTrd ,(snd one) ,(sym (fst one))) (mEqTrd ,(fst two) ,(sym (snd two)))))
					(cases-of (λ (obj code) `(Lmpd (Lsyl (!! cgf_anyE p w t c) ,(pth (up 1) 'anr 'anr)) (eord ,(elim '(p w) obj) ,(elim '(t c) code))))))
				`(Lmpd (Lsyl (!! cgf_anyE o v s b) anrl) (eord
					,(elim '(o v) (cases-of obj-obj `(xTag ,tag-obj ,tag-code ,(ne 1 0) ,(pth one 'anr 'anl) ,(fst two))))
					,(elim '(s b) (cases-of `(xTag ,tag-code ,tag-obj ,(ne 0 1) ,(fst one) ,(pth two 'anr 'anl)) code-code))))))
		(theorem F cge_addrAt ((I A class) (bound o w e set)) #"cgc_addrs I A -> o = w /\ E. e pr o e e. I -> pr o w e. A" (named `(bi2d (Lsyl ,(inst '(o w)) anr))))
		(theorem F cge_addrSame ((I A class) (y set) (bound e set)) #"cgc_addrs I A -> E. e pr y e e. I -> pr y y e. A"
			`(exp ,(mps (of-names `((o ,V) (w ,V)) '(imp (cgc_addrs I A) (imp (and (= o w) (ex e (wcel (pr o e) I))) (wcel (pr o w) A))) '(!! cge_addrAt o w e))
				'anl `(iand ,same anr))))
		(define given #"(cgf_heap F I V /\ cgc_addrs V A)")
		(theorem F cge_newOf ((F I V A L class) (bound x y z set)) (str given #" /\ obl_any L F x y -> E. z (cgf_any F x z /\ obl_any L A z y)")
			(let ((bits (λ (d) (fst `(Lsyl (!! cgs_anyE o s b) (Lsyl anr ,(up d)))))))
				`(Lmpd ,(snd '(Lsyl (!! cgs_anyE o s b) anr)) (eord
					,(elim '(o) `(!! xPut z ,(pS (num 1) V) (iand (Lsyl (!! cgf_anyObj o y) (iand ,(fst (at 2 1)) (iand ,(snd (at 2 1)) anr)))
						(Lsyl cgs_anyObj (iand ,(bits 2) (iand
							,(mps '(!! cge_addrSame e) (pth (up 2) 'anl 'anr) (snd (mps '(!! cgf_heapIn o y e) (pth (up 2) 'anl 'anl) (fst (at 2 1))))) anr))))))
					,(elim '(s b) `(!! xPut z ,V (iand (Lsyl (!! cgf_anyCode s b) (iand ,(snd (at 2 1)) (mEqTrd anr ,(snd (at 2 1)))))
						(Lsyl cgs_anyCode (iand ,(bits 2) (iand ,(fst (at 2 1)) (mEqTrd anr ,(snd (at 2 1)))))))))))))

		# --What the new roots are, place by place
		(define word-at #"cgc_word W (pAdd X (pMul u8 i)) w")
		(define (new-at i y) (str "E. x (pr " i #" x e. Z /\ (cgf_any F x " y #" /\ E. w (obl_any L A " y #" w /\ cgc_word W (pAdd X (pMul u8 " i ")) w)))"))
		(def F local cge_new ((W L F A X Z class) (dummy i y x w set)) class (str "relationClass i y (" (new-at "i" "y") ")"))
		(theorem F cge_newC ((W L F A X Z class) (a b i y set) (bound x w set)) (str #"a = i /\ b = y -> (" (new-at "a" "b") " <-> " (new-at "i" "y") ")") (proof (by congr)))
		(theorem F cge_newAt ((W L F A X Z class) (i y set) (bound x w set)) (str "pr i y e. cge_new W L F A X Z <-> " (new-at "i" "y"))
			(named '(ax_mp (!! relationAt a b (exp (Lsyl (!! cge_newC x w) (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))) (ax_mp (ax_mp xEdge bicom) bitr))))
		(theorem F cge_sentAt ((U L F D Z J class) (bound i x y set))
			#"cgc_sent U L F D Z J -> pr i x e. Z /\ paLT i J -> E. y (obl_any L F x y /\ cgc_word U (pAdd D (pMul u8 i)) y)" (named (inst '(i x))))
		(define whole (str #"((cgc_sent W L F X Z R /\ cgc_fills Z R) /\ " given ")"))
		(theorem F cge_newSome ((W L F I V A X Z R class) (bound i y set)) (str whole #" -> A. i (word_below R i -> E. y pr i y e. cge_new W L F A X Z)")
			(all '(i) `(exp (Lmpd (mpbird (Lsyl (!! cge_fillsAt i x) ,(pth (up 1) 'anl 'anr)) anr) (!! opsElim x (exp
				(Lmpd ,(mps '(!! cge_sentAt i x w) (pth (up 2) 'anl 'anl) `(iand anr (Lsyl anr anlr))) (!! opsElim w (exp
					(Lmpd (Lsyl (!! cge_newOf x w y) (iand ,(pth (up 3) 'anr) anrl)) (!! eximd y (exp
						(mpbird (La1i (!! cge_newAt x w)) (Lsyl (!! iex x) (iand ,(at 3 1) (iand anrl (Lsyl (!! iex w) (iand anrr ,(snd (at 2 1))))))))))))))))))))
		(theorem F cge_newIs ((W L F I V A X Z R Y class))
			(str whole #" /\ (cgc_fills Y R /\ obl_more Y (cge_new W L F A X Z)) -> cgf_slots F Z Y /\ (cgc_sent W L A X Y R /\ cgc_fills Y R)")
			(let* ((fills (λ (d) (pth (up d) 'anl 'anl 'anr))) (names (λ (d) `(Lsyl cgf_heapNames ,(pth (up d) 'anl 'anr 'anl))))
					# for the pair P of the new roots, the old content U and its word
					(new (λ (d p) `(Lsyl (bi1i (!! cge_newAt u w)) ,(mps '(!! obl_moreAt i y) (pth (up d) 'anr 'anr) p)))))
				(named `(iand
					,(halves 'i 'x 'y
						`(Lmpd (mpbird (Lsyl (!! cge_fillsAt i y) ,(pth (up 1) 'anr 'anl)) ,(mps '(!! cgs_fillsBelow i x) (fills 1) 'anr)) (!! eximd y (exp (iand
							(Lmpd ,(new 2 'anr) (!! opsElim u (exp (mpbird
								,(congr 'congr_cgf_any same (mps '(!! cgs_fillsFun i x u) (fills 3) (at 3 1) 'anrl) same) (Lsyl anl anrr)))))
							anr))))
						`(Lmpd ,(new 1 'anr) (!! opsElim u (exp (!! xPut x ,V (iand
							(mpbird ,(congr 'congr_cgf_any same 'anr same) ,(pth (at 2 1) 'anr 'anl)) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(fst (at 2 1)))))))))
					(iand ,(all '(i y) `(exp (Lmpd ,(new 1 'anrl) (La1i (!! eex u anrr))))) anrl)))))
		(theorem F pub cgr_rootsNew ((W L F I V A X Z R class) (bound z set))
			(str #"(cgc_sent W L F X Z R /\ cgc_fills Z R) /\ " given #" -> E. z (cgf_slots F Z z /\ (cgc_sent W L A X z R /\ cgc_fills z R))")
			'(Lmpd (Lsyl (!! cge_picks i y z) (!! cge_newSome i y)) (!! eximd z (exp cge_newIs))))

		# --The values of a target
		(theorem F cge_slotsTo ((A S T K class) (bound x y set) (hK #"xSet K")) #"cgf_slots A S T -> pr K x e. S -> E. y (cgf_any A x y /\ pr K y e. T)"
			(of-names '((i hK)) '(imp (cgf_slots A S T) (imp (wcel (pr i x) S) (ex y (and (cgf_any A x y) (wcel (pr i y) T))))) '(!! cgf_slotsTo i x y)))
		(theorem F cge_rootedAt ((Z J F E class) (bound j x k set)) #"cgr_rooted Z J F E -> pr j (pr yo_any x) e. E /\ pr j k e. F -> pr (pAdd J k) x e. Z" (named (inst '(j x k))))
		(theorem F pub cgr_rootedNew ((F I V Z Y J K E G class))
			#"(cgf_heap F I V /\ cgf_slots F Z Y) /\ (cgf_env F E G /\ cgr_rooted Z J K E) -> cgr_rooted Y J K G"
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (v=any (pth (at 4 3) 'anr 'anl)) (y=y1 (snd `(xInjD ,any-set ,V ,any-set ,V ,(pth (at 4 3) 'anr 'anr)))))
				(named (all '(j y k) `(exp (Lmpd ,(mps `(!! cgf_envFrom v ,V ,(pS any-set V)) (g 1 'anr 'anl) 'anrl) (!! opsElim v (exp
					(Lmpd (Lsyl (!! cgf_valE x y1) anrl) (eord
						(!! opsElim x (!! opsElim y1 (exp (Lmpd
							,(mps '(!! cge_slotsTo x z cge_sumSet) (g 3 'anl 'anr) (mps '(!! cge_rootedAt j x k) (g 3 'anr 'anr)
								`(iand (sylc xElL (Lsyl xEq2 ,(pth 'anr 'anr 'anl)) ,(snd (at 2 1))) ,(pth (up 2) 'anr 'anr))))
							(!! opsElim z (exp (sylc xElL (Lsyl xEq2 (mEqTrd
								(Lsyl cge_anyFun (iand (Lsyl cgf_heapNames ,(g 4 'anl 'anl)) (iand anrl ,(fst (at 2 1)))))
								,(sym (snd `(xInjD ,any-set ,V ,any-set ,V ,(pth (at 2 1) 'anr 'anr)))))) anrr)))))))
						(exp (sylc absurd anrl (Lsyl (!! cgf_isAny x) (opsSym anrr))))))))))))))
		(theorem F cge_isObj ((V class) (o set) (bound k set)) #"V = pr yo_any (yo_ofObj o) -> E. k V = pr yo_any k" `(!! xPut k ,(pS (num 1) V) (mEqTrd anl (Lsyl xEq2 (opsSym anr)))))
		(theorem F cge_valOther ((L A B V W class) (bound x set)) #"~ E. x V = pr yo_any x -> obl_val L A V W -> obl_val L B V W"
			(named `(eord (eord (exp (orld (orld anr)))
				(!! opsElim o (!! opsElim w (exp (sylc absurd anl (Lsyl (!! cge_isObj x) (Lsyl anl anrr)))))))
				(exp (orrd anr)))))
		(theorem F pub cgr_othersNew ((L A F B E G H class)) #"cgr_shown L A E H /\ cgf_env F E G -> cgr_others L B G H"
			(named (all '(j v) `(exp (Lmpd ,(mps `(!! cgf_envFrom u ,V ,V) (pth (up 1) 'anr) 'anrl) (!! opsElim u (exp
				(Lmpd (Lsyl (!! cgf_valE a b) anrl) (eord
					,(elim '(a b) `(sylc absurd ,(pth (up 2) 'anr 'anr) (Lsyl (!! cgf_isAny x) (Lsyl anr anrr))))
					(exp (Lmpd ,(mps `(Lsyl ,(inst '(j u)) anl) (pth (up 3) 'anl) (snd (at 2 1))) (!! eximd w (exp (iand
						(sylc (!! cge_valOther x) ,(pth (up 3) 'anr 'anr) (mpbird ,(congr 'congr_obl_val same same `(Lsyl anr (Lsyl anr anl)) same) anrl)) anrr))))))))))))))
		))
