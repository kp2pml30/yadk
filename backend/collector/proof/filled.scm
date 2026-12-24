# The values behind a collection: a root for each `any`, and what the target had for all else
(define-library (backend collector proof filled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof rooted) F) backend/collector/proof/rooted:)
		(prefix (only (backend collector proof picks) F) backend/collector/proof/picks:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/filled"))
		(import-unit F backend/collector/proof/rooted:F)
		(import-unit F backend/collector/proof/picks:F)
		(define str string-append)
		(define word (list 'xSetP (pS (num 0) (num 64)) V))
		(define an-any (list 'xSetP (pS (num 2) (num 0)) V))
		(define pair (pS V V))

		# --What `h` may have at a position
		(def F local cgr_anyOf ((N Y F J P class) (dummy k y set)) wff #"E. k E. y (pr J k e. F /\ (P = pr (yb_bv u40) y /\ cgc_word N (pAdd Y (pMul u8 k)) y))")
		(def F local cgr_found ((N L A Y E T F H J P class) (dummy v set)) wff
			#"E. v (pr J v e. E /\ obl_val L A v P) /\ (pr J yo_any e. T /\ cgr_anyOf N Y F J P \/ ~ pr J yo_any e. T /\ pr J P e. H)")
		(def F local cgr_founds ((N L A Y E T F H class) (dummy j p set)) class #"relationClass j p (cgr_found N L A Y E T F H j p)")
		(define F (congr-lemmas F '((cgr_found 10 #t))))
		(define found "cgr_found N L A Y E T F H j ")
		(theorem F cgr_foundAt ((N L A Y E T F H class) (j p set) (bound a b set)) (str "pr j p e. cgr_founds N L A Y E T F H <-> " found "p")
			(let ((is (λ (j p) (congr 'congr_cgr_found same same same same same same same same j p))))
				`(ibii
					(Lsyl (!! eex a (!! eex b (mpbid (Lsyl ,(is 'anl 'anr) anl) anr))) (!! xRelE a b ,V ,V))
					(Lsyl (!! xRelI a b ,V ,V) (!! xPut a ,V (!! xPut b ,V (iand (iand anlr anr) (mpbird ,(is 'anlr 'anr) anll))))))))
		(theorem F cgr_foundAny ((N L A Y E T F H P class) (j x set) (bound k y v set))
			(str #"((pr j (pr yo_any x) e. E /\ obl_val L A (pr yo_any x) P) /\ pr j yo_any e. T) /\ (pr j k e. F /\ (P = pr (yb_bv u40) y /\ cgc_word N (pAdd Y (pMul u8 k)) y)) -> " found "P")
			(named `(iand
				(!! xPut v ,an-any (iand (sylc xElL (sylc xPairEq ,same (opsSym anr)) ,(pth 'anl 'anl 'anl 'anl)) (mpbird ,(congr 'congr_obl_val same same 'anr same) ,(pth 'anl 'anl 'anl 'anr))))
				(orld (iand anlr (Lsyl (!! iex k) (Lsyl (!! iex y) anr)))))))
		(theorem F cgr_foundOther ((N L A Y E T F H class) (j p set) (bound v set))
			(str #"((pr j v e. E /\ obl_val L A v p) /\ ~ pr j yo_any e. T) /\ pr j p e. H -> " found "p")
			(named `(iand (Lsyl (!! iex v) anll) (orrd (iand anlr anr)))))
		(theorem F cgr_foundHas ((N L A Y E T F H P class) (j set) (bound v set)) (str found #"P -> E. v (pr j v e. E /\ obl_val L A v P)") (named 'anl))
		(theorem F cgr_foundOf ((N L A Y E T F H P class) (j set) (bound k y set))
			(str found #"P -> E. k E. y (pr j yo_any e. T /\ (pr j k e. F /\ (P = pr (yb_bv u40) y /\ cgc_word N (pAdd Y (pMul u8 k)) y))) \/ ~ pr j yo_any e. T /\ pr j P e. H")
			(named `(Lsyl (eori (orld (imp (!! eximd k (!! eximd y (exp Lid))))) (orrd Lid)) anr)))

		# --The parts of what is known
		(theorem F cgr_rootedAt ((Z J F E class) (bound j x k set)) #"cgr_rooted Z J F E -> pr j (pr yo_any x) e. E /\ pr j k e. F -> pr (pAdd J k) x e. Z" (named (inst '(j x k))))
		(theorem F cgr_coversAt ((T F class) (bound j t k set)) #"cgr_covers T F -> pr j t e. T -> E. k pr j k e. F" (named (inst '(j t))))
		(theorem F cgr_othersAt ((L A E H class) (bound j v x w set)) #"cgr_others L A E H -> pr j v e. E /\ ~ E. x v = pr yo_any x -> E. w (obl_val L A v w /\ pr j w e. H)" (named (inst '(j v))))
		(theorem F cgr_sentAt ((U L G D Z J class) (bound i x y set))
			#"cgc_sent U L G D Z J -> pr i x e. Z /\ paLT i J -> E. y (obl_any L G x y /\ cgc_word U (pAdd D (pMul u8 i)) y)" (named (inst '(i x))))
		(theorem F cgr_typeOf ((E T class) (bound j t x set)) #"yb_types E = T -> pr j t e. T -> E. x pr j (pr t x) e. E"
			'(exp (Lsyl (bi1i (!! cgr_typesAt x)) (sylc xElR (opsSym anl) anr))))
		(theorem F cgr_typeHas ((E T class) (bound j t x set)) #"yb_types E = T -> pr j (pr t x) e. E -> pr j t e. T"
			'(exp (sylc xElR anl (Lsyl (bi2i (!! cgr_typesAt x)) (Lsyl (!! iex x) anr)))))
		(theorem F cgr_hasType ((E T class) (bound j t v x set)) #"yb_types E = T -> pr j t e. T -> E. v pr j v e. E"
			`(exp (Lmpd (imp (!! cgr_typeOf j t x)) (!! opsElim x (exp (!! xPut v ,pair (sylc xElL (sylc xPairEq ,same (opsSym anr)) anlr)))))))
		(define any-ty (pS (num 2) (num 0)))
		(theorem F cgr_typeAny ((E T class) (bound j t x set)) #"yb_types E = T -> pr j yo_any e. T -> E. x pr j (pr yo_any x) e. E"
			(of-names `((t ,any-ty)) '(imp (= (yb_types E) T) (imp (wcel (pr j t) T) (ex x (wcel (pr j (pr t x)) E)))) '(!! cgr_typeOf j t x)))
		(theorem F cgr_typeHasAny ((E T class) (bound j t x set)) #"yb_types E = T -> pr j (pr yo_any x) e. E -> pr j yo_any e. T"
			(of-names `((t ,any-ty)) '(imp (= (yb_types E) T) (imp (wcel (pr j (pr t x)) E) (wcel (pr j t) T))) '(!! cgr_typeHas j t x)))
		(theorem F cgr_coverAny ((T F class) (bound j t k set)) #"cgr_covers T F -> pr j yo_any e. T -> E. k pr j k e. F"
			(of-names `((t ,any-ty)) '(imp (cgr_covers T F) (imp (wcel (pr j t) T) (ex k (wcel (pr j k) F)))) '(!! cgr_coversAt j t k)))
		(theorem F cgr_belowLt ((R class) (i set)) #"word_below R i -> paLT i R" (proof (by lia :cert ((0 1)))))
		(theorem F cgr_slotSum ((X J K I class)) #"(pNat X /\ pNat J) /\ (pNat K /\ I = pAdd J K) -> pAdd X (pMul u8 I) = pAdd (pAdd X (pMul u8 J)) (pMul u8 K)" (proof (by lia :cert ((0 8)))))
		(theorem F cgr_slotNat ((X J K I class)) #"(pNat X /\ pNat J) /\ (pNat K /\ I = pAdd J K) -> pNat (pAdd X (pMul u8 I))" (proof (by lia)))
		(theorem F cgr_wordC ((N Y A B V W class)) #"A = B /\ V = W -> (mem_raw_loadRel N (pAdd Y (pMul u8 A)) u8 V <-> mem_raw_loadRel N (pAdd Y (pMul u8 B)) u8 W)" (proof (by congr)))

		# --Something for each position
		(theorem F cgr_anyRoot ((N M W L A X J Z R F E class) (bound j x k i y a b set))
			(str #"((obl_split N M W /\ (pNat X /\ pNat J)) /\ ((cgc_sent W L A X Z R /\ cgc_fills Z R) /\ (cgr_spots (pAdd X (pMul u8 J)) F /\ cgr_rooted Z J F E))) /\ "
				#"(pr j (pr yo_any x) e. E /\ pr j k e. F) -> E. y (obl_val L A (pr yo_any x) (pr (yb_bv u40) y) /\ cgc_word N (pAdd (pAdd X (pMul u8 J)) (pMul u8 k)) y)")
			(let* ((g (λ (d . path) (apply pth (cons (up d) (cons 'anl path)))))
					(root `(sylc xElL (sylc xPairEq (opsSym anr) ,same) ,(mps '(!! cgr_rootedAt j x k) (g 1 'anr 'anr 'anr) 'anlr)))
					(sum (λ (d) `(iand ,(g d 'anl 'anr) (iand (Lsyl anl (Lsyl anr (Lsyl (!! cgr_spotsAt a b ,V ,V) (iand ,(g d 'anr 'anr 'anl) ,(pth (up d) 'anr 'anr))))) ,(at d 1))))))
				(named `(!! opsUse i (La1i cge_sumSet)
					(Lmpd ,(mps '(!! cgr_sentAt i x y) (g 1 'anr 'anl 'anl) `(iand ,root (Lsyl cgr_belowLt ,(mps '(!! cgs_fillsBelow i x) (g 1 'anr 'anl 'anr) root))))
						(!! eximd y (exp (iand anrl (mpbid (Lsyl cgr_loadC (Lsyl cgr_slotSum ,(sum 2)))
							,(mps 'obl_loaded (g 2 'anl 'anl) `(iand (Lsyl cgr_slotNat ,(sum 2)) anrr)))))))))))
		(define given
			(str #"(((obl_split N M W /\ cgr_values P D T H) /\ ((cgr_rank cgr_isAny T F /\ cgr_rank cgr_notAny T K) /\ ((abp_ybMap E /\ yb_types E = T) /\ cgc_fills T I))) /\ "
				#"(((cgc_sent W L A X Z R /\ cgc_fills Z R) /\ ((pNat X /\ pNat J) /\ ((cgr_spots (pAdd X (pMul u8 J)) F /\ cgr_covers T F) /\ cgr_rooted Z J F E))) /\ "
				#"((cgr_spots O K /\ cgr_filed W O cgr_notAny T K H) /\ cgr_others L A E H)))"))
		(define at-roots "cgr_found N L A (pAdd X (pMul u8 J)) E T F H j ")
		(define founds "(cgr_founds N L A (pAdd X (pMul u8 J)) E T F H)")
		# the part NAME of GIVEN, which FROM proves
		(define (part from name)
			(apply pth (cons from (cdr (assq name '(
				(split anl anl anl) (values anl anl anr) (any-rank anl anr anl anl) (rank anl anr anl anr) (args anl anr anr anl anl) (types anl anr anr anl anr) (list anl anr anr anr)
				(roots anr anl anl) (nats anr anl anr anl) (any-spots anr anl anr anr anl anl) (covers anr anl anr anr anl anr) (rooted anr anl anr anr anr)
				(spots anr anr anl anl) (filed anr anr anl anr) (others anr anr anr)))))))
		(theorem F cgr_anyHas ((P D L M N W A X J R O T F K Z E H I class) (bound j x k y p i a b v t set))
			(str given #" /\ pr j yo_any e. T -> E. p " at-roots "p")
			(let ((g (λ (d name) (part (up d) name))))
				`(Lmpd ,(mps '(!! cgr_typeAny j t x) (g 1 'types) 'anr) (!! opsElim x (exp
					(Lmpd ,(mps '(!! cgr_coverAny j t k) (g 2 'covers) 'anlr) (!! opsElim k (exp
						(Lmpd (Lsyl (!! cgr_anyRoot j x k i y a b) (iand (iand (iand ,(g 3 'split) ,(g 3 'nats)) (iand ,(g 3 'roots) (iand ,(g 3 'any-spots) ,(g 3 'rooted)))) (iand anlr anr)))
							(!! opsElim y (exp (!! xPut p ,word (Lsyl (!! cgr_foundAny k y v) (iand
								(iand (iand ,(at 5 2) (mpbird ,(congr 'congr_obl_val same same same 'anr) ,(fst (at 5 4)))) ,(at 5 1))
								(iand ,(at 5 3) (iand anr ,(snd (at 5 4))))))))))))))))))
		(theorem F cgr_otherHas ((P D L M N W A X J R O T F K Z E H I class) (bound j t x v z p s set))
			(str "(" given #" /\ pr j t e. T) /\ ~ pr j yo_any e. T -> E. p " at-roots "p")
			(let ((g (λ (d name) (part (up d) name))))
				`(Lmpd ,(mps '(!! cgr_hasType j t v x) (g 2 'types) 'anlr) (!! opsElim v (exp
					(Lmpd ,(mps '(!! cgr_othersAt j v z p) (g 3 'others) `(iand anr (mtd anlr (!! opsElim z (exp ,(mps '(!! cgr_typeHasAny j s z) (g 4 'types) `(sylc xElL (sylc xPairEq ,same anr) anlr)))))))
						(!! eximd p (exp (Lsyl (!! cgr_foundOther v) (iand (iand (iand anlr anrl) ,(pth (up 2) 'anr)) anrr))))))))))
		(theorem F cgr_allHave ((P D L M N W A X J R O T F K Z E H I class) (bound j t p k x y i a b v z s set)) (str given #" -> A. j (word_below I j -> E. p pr j p e. " founds ")")
			`(!! iald j (exp (Lmpd (mpbird (Lsyl (!! cge_fillsAt j t) ,(part (up 1) 'list)) anr) (!! opsElim t (exp
				(Lsyl (!! eximi p (bi2i (!! cgr_foundAt a b))) (casesd
					(exp (Lsyl (!! cgr_anyHas j x k y p i a b v s) (iand ,(up 3) anr)))
					(exp (Lsyl (!! cgr_otherHas j t x v z p s) (iand (iand ,(up 3) anlr) anr)))))))))))

		# --What `h` has
		(define has (str "(" given #" /\ (cgc_fills h I /\ obl_more h " founds "))"))
		(theorem F cgr_hFound ((P D L M N W A X J R O T F K Z E H I V class) (h set) (bound j p a b set) (hV #"xSet V")) (str has #" /\ pr j V e. h -> " at-roots "V")
			`(!! opsUse p (La1i hV) (mpbid ,(congr 'congr_cgr_found same same same same same same same same same 'anr)
				(Lsyl (bi1i (!! cgr_foundAt a b)) ,(mps '(!! obl_moreAt j p) (pth (up 2) 'anr 'anr) `(sylc xElL (sylc xPairEq ,same (opsSym anr)) anlr))))))
		(theorem F cgr_hAt ((P D L M N W A X J R O T F K Z E H I class) (t h set) (bound j p x set)) (str has #" /\ pr j t e. T -> E. p pr j p e. h")
			`(mpbird (Lsyl (!! cge_fillsAt j p) ,(pth (up 1) 'anr 'anl)) (mpbid (Lsyl (!! cge_fillsAt j x) ,(part (pth (up 1) 'anl) 'list)) (!! xPut x ,V (sylc xElL (sylc xPairEq ,same (opsSym anr)) anlr)))))
		(theorem F cgr_hType ((P D L M N W A X J R O T F K Z E H I class) (v h set) (bound j t x set)) (str has #" /\ pr j v e. h -> E. t pr j t e. T")
			`(mpbird (Lsyl (!! cge_fillsAt j t) ,(part (pth (up 1) 'anl) 'list)) (mpbid (Lsyl (!! cge_fillsAt j x) ,(pth (up 1) 'anr 'anl)) (!! xPut x ,V (sylc xElL (sylc xPairEq ,same (opsSym anr)) anlr)))))
		(theorem F cgr_fillsMap ((S R class)) #"cgc_fills S R -> abp_ybMap S" (named 'anl))
		(theorem F cgr_valuesOnce ((P L T H class)) #"cgr_values P L T H -> abp_ybMap H" (named (pth 'anl 'anl)))
		(theorem F cgr_rankMap ((Q T F class)) #"cgr_rank Q T F -> abp_ybMap F" (named 'anl))
		(define (known d name) (part (pth (up d) 'anl) name))
		# the 1 type of a position, by its types P and Q
		(define (same-type d q-set p q) (mps `(abpD_mapAt ,V ,V ,q-set) `(Lsyl cgr_fillsMap ,(known d 'list)) p q))
		# the value V at a position is a root, with the names k and y, or that of before, 1 fact
		(define (kinds v-set d p names root other)
			`(Lmpd (Lsyl (!! cgr_foundOf ,(car names) ,(cadr names)) (Lsyl (!! cgr_hFound j q a b ,v-set) (iand ,(up d) ,p))) (eord ,(elim names root) (exp ,other))))
		(theorem F cgr_hForward ((P D L M N W A X J R O T F K Z E H I class) (h set) (bound j t p q a b x k y u w set))
			(str has #" /\ pr j t e. T -> E. u E. w (pr j (pr u w) e. h /\ obl_low t u)")
			`(Lmpd (!! cgr_hAt j p x) (!! opsElim p (exp ,(kinds V 2 'anr '(k y)
				`(!! xPut u ,(pS (num 0) (num 64)) (!! xPut w ,V (iand
					(sylc xElL (sylc xPairEq ,same (mEqTrd ,(pth (at 3 1) 'anr 'anr 'anl) (sylc xPairEq (opsSym ,(at 3 2)) (opsSym ,(at 3 3))))) ,(at 4 1))
					(mpbird ,(congr 'congr_obl_low (same-type 5 any-ty (at 5 1) (pth (at 3 1) 'anl)) (at 3 2)) (La1i obl_lowAnyI)))))
				`(Lmpd (Lsyl (!! cgr_valueAt j t u w) (iand ,(known 3 'values) ,(at 3 1))) (!! eximd u (!! eximd w (exp (iand
					(sylc xElL (sylc xPairEq ,same ,(mps `(abpD_mapAt ,V ,V ,pair) `(Lsyl cgr_valuesOnce ,(known 4 'values)) '(Lsyl anr anlr) 'anrl)) ,(at 3 1)) anrr))))))))))
		(define content #"yb_bits u40 w /\ (A. n (u = yb_bv n -> yb_bits n w) /\ A. s (u = yb_code s -> E. k yb_blockAt P D s w k))")
		(theorem F cgr_wordIs ((P D class) (u w set) (bound n s k set)) (str #"u = yb_bv u40 /\ yb_bits u40 w -> " content)
			`(iand anr (iand
				(!! iald n (exp (mpbid ,(congr 'congr_yb_bits (snd `(xInjD ,(num 0) ,(num 64) ,(num 0) ,V (mEqTrd (opsSym anll) anr))) same) anlr)))
				(!! iald s (exp (sylc absurd (La1i (obl_tagNe ,(num 1) ,V ,(num 0) ,(num 64) ,(ne 1 0))) (mEqTrd (opsSym anr) anll)))))))
		(theorem F cgr_valueIs ((P D T H class) (bound j u w n s k set)) (str #"cgr_values P D T H -> pr j (pr u w) e. H -> " content) (named `(Lsyl ,(inst '(j u w)) anr)))
		(define (halves eq) `(xInjD ,V ,V ,(pS (num 0) (num 64)) ,V ,eq))
		(theorem F cgr_hContent ((P D L M N W A X J R O T F K Z E H I class) (h set) (bound j q a b i y u w n s k set)) (str has #" /\ pr j (pr u w) e. h -> " content)
			(kinds pair 1 'anr '(i y)
				(let ((is (halves (pth 'anr 'anr 'anr 'anl))))
					`(Lsyl (!! cgr_wordIs n s k) (iand ,(fst is) (mpbird ,(congr 'congr_yb_bits same (snd is)) (Lsyl cgs_wordBits (Lsyl anr (Lsyl anr (Lsyl anr anr))))))))
				(mps '(!! cgr_valueIs j u w n s k) (known 2 'values) 'anrr)))
		(theorem F cgr_hValues ((P D L M N W A X J R O T F K Z E H I class) (h set) (bound j t p q a b i x k y u w v n s set)) (str has " -> cgr_values P D T h")
			(named `(iand
				(iand (Lsyl cgr_fillsMap anrl) (iand ,(all '(j t) '(exp (!! cgr_hForward j t p q a b x k y u w))) ,(all '(j v) '(exp (!! cgr_hType j t x)))))
				,(all '(j u w) '(exp (!! cgr_hContent j q a b i y u w n s k))))))
		(define at-place (λ (q f y) (str has #" /\ ((pr j t e. T /\ t e. " q #") /\ (pr j x e. " f #" /\ pr j (pr u w) e. h)) -> mem_raw_loadRel N (pAdd " y " (pMul u8 x)) u8 w")))
		(theorem F cgr_hRoot ((P D L M N W A X J R O T F K Z E H I class) (h set) (bound j q a b k y t x u w set)) (at-place "cgr_isAny" "F" "(pAdd X (pMul u8 J))")
			(kinds pair 1 (pth 'anr 'anr 'anr) '(k y)
				`(mpbird (Lsyl cgr_wordC (iand ,(mps `(abpD_mapAt ,V ,V ,V) `(Lsyl cgr_rankMap ,(known 2 'any-rank)) (pth (at 2 1) 'anr 'anl) (pth 'anr 'anr 'anl)) ,(snd (halves (pth 'anr 'anr 'anr 'anl)))))
					,(pth 'anr 'anr 'anr 'anr))
				`(sylc absurd anrl (sylc xElL (sylc xPairEq ,same (Lsyl cgr_anyE ,(pth (at 2 1) 'anl 'anr))) ,(pth (at 2 1) 'anl 'anl)))))
		(theorem F cgr_hOther ((P D L M N W A X J R O T F K Z E H I class) (h set) (bound j q a b k y t x u w set)) (at-place "cgr_notAny" "K" "O")
			(let ((at-t (λ path (apply pth (cons (at 2 1) path)))))
				(kinds pair 1 (pth 'anr 'anr 'anr) '(k y)
					`(sylc absurd (Lsyl cgr_notE ,(at-t 'anl 'anr)) ,(same-type 2 any-ty (at-t 'anl 'anl) 'anrl))
					(mps 'obl_loaded (known 2 'split) `(iand
						,(pth `(Lsyl (!! cgr_spotsAt a b ,V ,V) (iand ,(known 2 'spots) ,(at-t 'anr 'anl))) 'anr 'anr 'anr 'anl)
						,(mps '(!! cgr_filedAt j t x u w) (known 2 'filed) `(iand ,(at-t 'anl) (iand ,(at-t 'anr 'anl) anrr))))))))
		(theorem F cgr_hStored ((P D L M N W A X J R O T F K Z E H I class) (h set) (bound j t p q a b i x k y u w v n s set))
			(str has " -> cgr_stored P D N (pAdd X (pMul u8 J)) O T F K h")
			(let ((filed (λ (name) (all '(j t x u w) `(exp (!! ,name j q a b k y t x u w))))))
				(named `(iand (!! cgr_hValues j t p q a b i x k y u w v n s) (iand
					(iand ,(known 0 'any-rank) (iand ,(known 0 'any-spots) ,(filed 'cgr_hRoot)))
					(iand ,(known 0 'rank) (iand ,(known 0 'spots) ,(filed 'cgr_hOther))))))))

		# --What `h` shows
		(theorem F cgr_isPair ((L A E H class) (bound j v x w t z u y set)) #"cgr_others L A E H /\ pr j v e. E -> E. t E. z v = pr t z"
			`(casesd
				(exp (Lsyl (!! eex x (!! xPut t ,any-ty (!! xPut z ,V (mEqTrd ,(up 2) (sylc xPairEq (opsSym anlr) (opsSym anr)))))) anr))
				(exp (Lmpd ,(mps '(!! cgr_othersAt j v x w) 'anll '(iand anlr anr)) (!! opsElim w (exp
					(Lsyl (!! eximi t (!! eximi z (!! eex u (!! eex y anll)))) (Lsyl (!! obl_valPair t z u y) anrl))))))))
		(theorem F cgr_hShows ((P D L M N W A X J R O T F K Z E H I class) (h set) (bound j v t z q a b i x w u y s set)) (str has #" /\ pr j v e. E -> E. w (obl_val L A v w /\ pr j w e. h)")
			`(Lmpd (Lsyl (!! cgr_isPair j v x w t z u y) (iand ,(known 1 'others) anr)) ,(elim '(t z)
				`(Lmpd (Lsyl (!! cgr_hAt j w x) (iand ,(up 2) ,(mps '(!! cgr_typeHas j t z) (known 2 'types) `(sylc xElL (sylc xPairEq ,same anr) anlr)))) (!! eximd w (exp (iand
					(Lmpd (Lsyl (!! cgr_foundHas i) (Lsyl (!! cgr_hFound j q a b ,V) (iand ,(up 3) anr))) (!! opsElim i (exp
						(mpbird ,(congr 'congr_obl_val same same (mps `(abpD_mapAt ,V ,V ,V) (known 4 'args) (at 4 1) 'anrl) same) anrr))))
					anr)))))))
		(theorem F cgr_hShown ((P D L M N W A X J R O T F K Z E H I class) (h set) (bound j v t z q a b i x w u y s set)) (str has " -> cgr_shown L A E h")
			(named `(iand ,(all '(j v) '(exp (!! cgr_hShows j v t z q a b i x w u y s)))
				,(all '(j w) `(exp (Lmpd (Lsyl (!! cgr_foundHas v) (!! cgr_hFound j q a b ,V)) (!! eximd v (exp (iand anrr anrl)))))))))
		(theorem F pub cgr_rootsStored ((P D L M N W A X J R O T F K Z E H I class) (bound h set))
			(str given #" -> E. h (cgr_stored P D N (pAdd X (pMul u8 J)) O T F K h /\ cgr_shown L A E h)")
			(named `(Lmpd (Lsyl (!! cge_picks c p h) (!! cgr_allHave c t p k x y i a b v z s))
				(!! eximd h (exp (iand (!! cgr_hStored j t p q a b i x k y u w v n s) (!! cgr_hShown j v t z q a b i x w u y s)))))))
		))
