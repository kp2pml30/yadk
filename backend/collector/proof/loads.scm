# The ops that load the roots after a collection
(define-library (backend collector proof loads)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (backend object proof text) decoder numeral)
		(only (backend object proof eval) equation)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof holds) F) backend/collector/proof/holds:)
		(prefix (only (backend collector proof places) F) backend/collector/proof/places:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/loads"))
		(import-unit F backend/collector/proof/holds:F)
		(import-unit F backend/collector/proof/places:F)
		(define str string-append)
		(define bv64 (pS (num 0) (num 64)))
		(define (word s) (list 'xSetP bv64 s))
		(def F cgr_stored ((P L U X O T F K H class)) wff
			#"cgr_values P L T H /\ ((cgr_rank cgr_isAny T F /\ (cgr_spots X F /\ cgr_filed U X cgr_isAny T F H)) /\ (cgr_rank cgr_notAny T K /\ (cgr_spots O K /\ cgr_filed U O cgr_notAny T K H)))")
		(def F cgr_spot ((F X D Y class) (dummy x set)) wff #"E. x (pr D x e. F /\ Y = pAdd X (pMul u8 x))")
		(def F cgr_points ((G Z F X D class) (dummy y set)) wff #"E. y (yb_at G Z (yb_bv u40) y /\ cgr_spot F X D y)")
		(def F cgr_loading ((G D I X O F K H A B W class) (dummy j k v set)) wff
			#"((pNat D /\ (sx_isNat I /\ natv I = pAdd (Tb0 (Tb1 u1)) D)) /\ (cgr_points G (Tb1 u1) F X D /\ cgr_points G u4 K O D)) /\ (((yb_at G u1 (yb_bv u40) A /\ yb_at G u2 (yb_bv u40) B) /\ (yb_at G (Tb1 u2) (yb_bv u40) W /\ yb_at G mz (yb_bv u40) u8)) /\ A. j A. k A. v (((pNat j /\ paLT j D) /\ k = pAdd (Tb0 (Tb1 u1)) j) /\ pr j v e. H -> pr k v e. G))")
		# `N` is `G` after a load to `I`, now with the value `V`, from the place that the name `P` had, which has the next one `Y`
		(def F local cgr_loaded ((G N I V P Y class) (dummy b v set)) wff
			#"(pr I V e. N /\ pr P Y e. N) /\ A. b A. v ((~ b = I /\ ~ b = P) /\ pr b v e. G -> pr b v e. N)")
		(def F cgr_loadsGo ((P L R M X O T F K H A B W J C S class) (dummy d i g set)) wff
			#"A. d A. i A. g (cgr_loading g d i X O F K H A B W /\ cgr_tail (yod_ty S) T d -> cgr_goes P L R M g (sxd_term (cg_loads S i J)) C)")
		(define F (congr-lemmas F '((cgr_loadsGo 16 #t) (cgr_tail 3 #t))))

		# --The next place
		(theorem F cgr_loadC ((U A B W class)) #"A = B -> (mem_raw_loadRel U A u8 W <-> mem_raw_loadRel U B u8 W)" (proof (by congr)))
		(theorem F cgr_spotI ((F X D Y K class) (bound x set) (hK #"xSet K")) #"pr D K e. F /\ Y = pAdd X (pMul u8 K) -> cgr_spot F X D Y"
			(put-names '() '((x hK)) (λ (lf eq) (lf '(and (wcel (pr D x) F) (= Y (pAdd X (pMul (u8) x)))) 'Lid))))
		(theorem F cgr_spotsNat ((X F class)) #"cgr_spots X F -> pNat X" (named 'anl))
		(theorem F cgr_spotsHas ((X F J K class) (bound j x set) (hJ #"xSet J") (hK #"xSet K")) #"cgr_spots X F -> pr J K e. F -> pNat K /\ yb_bits u40 (pAdd X (pMul u8 K))"
			(of-names '((j hJ) (x hK)) '(imp (cgr_spots X F) (imp (wcel (pr j x) F) (and (pNat x) (yb_bits (u40) (pAdd X (pMul (u8) x)))))) `(Lsyl ,(inst '(j x)) anr)))
		(theorem F cgr_spotsAt((X F J K class) (bound j x set) (hJ #"xSet J") (hK #"xSet K"))
			#"cgr_spots X F /\ pr J K e. F -> pNat X /\ (pNat K /\ yb_bits u40 (pAdd X (pMul u8 K)))"
			'(iand (Lsyl cgr_spotsNat anl) (sylc (!! cgr_spotsHas j x hJ hK) anl anr)))
		(theorem F cgr_pointSum ((X K Y class)) #"(pNat X /\ pNat K) /\ Y = pAdd X (pMul u8 K) -> pAdd Y u8 = pAdd X (pMul u8 (ms K))" (proof (by lia :cert ((0 1)))))
		(theorem F cgr_filedAt ((U X Q T F H class) (bound d t x u w set))
			#"cgr_filed U X Q T F H -> (pr d t e. T /\ t e. Q) /\ (pr d x e. F /\ pr d (pr u w) e. H) -> mem_raw_loadRel U (pAdd X (pMul u8 x)) u8 w" (inst '(d t x u w)))
		(theorem F cgr_pointIn ((U X Q T F H Z G class) (bound d t u w x y z i j k set))
			(str #"((cgr_rank Q T F /\ (cgr_spots X F /\ cgr_filed U X Q T F H)) /\ cgr_points G Z F X d) /\ ((pr d t e. T /\ t e. Q) /\ pr d (pr u w) e. H) -> "
				#"E. y E. z ((yb_at G Z (yb_bv u40) y /\ mem_raw_loadRel U y u8 w) /\ ((pAdd y u8 = z /\ yb_bits u40 z) /\ cgr_spot F X (ms d) z))")
			(let* ((g (λ (k . path) (apply pth (cons (up k) path)))) (at-d (λ (k) (fst (at k 2)))) (y-is (snd (at 3 2))) (of-t (λ (k) (g k 'anr 'anl)))
					(spots (λ (k d x p) `(Lsyl (!! cgr_spotsAt j i ,d ,x) (iand ,(g k 'anl 'anl 'anr 'anl) ,p)))) (here (spots 3 V V (at-d 3)))
					(next (λ (k) (mps '(!! cgr_rankIn d t x) (g k 'anl 'anl 'anl) `(iand (iand ,(fst (of-t k)) ,(at-d k)) ,(snd (of-t k))))))
					(bits (λ (k) (snd (snd (spots k 'obl_msSet 'obl_msSet (next k)))))))
				`(Lmpd ,(pth 'anl 'anr) (!! eximd y (exp (Lmpd anrr (!! opsElim x (exp
					(Lmpd (Lsyl abpD_natSet (Lsyl (Lsyl anl anr) ,(bits 2)))
						(!! eximd z (exp (iand
							(iand ,(fst (at 3 1)) (mpbird (Lsyl cgr_loadC ,y-is) ,(mps '(!! cgr_filedAt d t x u w) (g 3 'anl 'anl 'anr 'anr) `(iand ,(of-t 3) (iand ,(at-d 3) ,(g 3 'anr 'anr))))))
							(iand
								(iand (mEqTrd (Lsyl cgr_pointSum (iand (iand ,(fst here) ,(fst (snd here))) ,y-is)) (opsSym anr)) (mpbird ,(congr 'congr_yb_bits same 'anr) ,(bits 3)))
								(Lsyl (!! cgr_spotI k obl_msSet) (iand ,(next 3) anr)))))))))))))))
		(theorem F cgr_pointOut ((Q T F X Z G class) (bound d t x y k set))
			#"(cgr_rank Q T F /\ cgr_points G Z F X d) /\ (pr d t e. T /\ ~ t e. Q) -> cgr_points G Z F X (ms d)"
			`(Lmpd ,(pth 'anl 'anr) (!! eximd y (exp (iand anrl (Lmpd anrr (!! opsElim x (exp (Lsyl (!! cgr_spotI k ,V) (iand
				,(mps '(!! cgr_rankOut d t x) (pth (up 2) 'anl 'anl) `(iand (iand ,(pth (up 2) 'anr 'anl) anrl) ,(pth (up 2) 'anr 'anr))) anrr))))))))))
		(theorem F cgr_anyOut ((T class)) #"T = yo_any -> ~ T e. cgr_notAny" '(mtd notnot1 (La1i cgr_notE)))
		(theorem F cgr_valuesHas ((P L T H class) (bound d t u w set)) #"cgr_values P L T H -> A. d A. t (pr d t e. T -> E. u E. w (pr d (pr u w) e. H /\ obl_low t u))" (named (pth 'anl 'anr 'anl)))
		(theorem F cgr_valueAt((P L T H class) (bound d t u w set)) #"cgr_values P L T H /\ pr d t e. T -> E. u E. w (pr d (pr u w) e. H /\ obl_low t u)"
			`(Lmpd anr (Lsyl ,(inst '(d t)) (Lsyl (!! cgr_valuesHas d t u w) anl))))
		(define base #"((yb_layout P L /\ cgr_stored P L m X O T F K H) /\ (cgr_loading g d i X O F K H A B W /\ pr d t e. T))")
		(theorem F cgr_loadingAt ((G D I X O F K H A B W class))
			#"cgr_loading G D I X O F K H A B W -> (pNat D /\ (sx_isNat I /\ natv I = pAdd (Tb0 (Tb1 u1)) D)) /\ (cgr_points G (Tb1 u1) F X D /\ cgr_points G u4 K O D)" (named 'anl))
		(theorem F cgr_loadingEnv ((G D I X O F K H A B W class))
			#"cgr_loading G D I X O F K H A B W -> (yb_at G u1 (yb_bv u40) A /\ yb_at G u2 (yb_bv u40) B) /\ (yb_at G (Tb1 u2) (yb_bv u40) W /\ yb_at G mz (yb_bv u40) u8)" (named 'anrl))
		(theorem F cgr_loadingHas ((G D I X O F K H A B W class) (bound j k v set))
			#"cgr_loading G D I X O F K H A B W -> ((pNat j /\ paLT j D) /\ k = pAdd (Tb0 (Tb1 u1)) j) /\ pr j v e. H -> pr k v e. G" (named `(Lsyl ,(inst '(j k v)) anrr)))
		# under the quantifiers of NAMES on both sides
		(define (keep names p) (foldr (λ (x p) `(!! eximd ,x ,p)) `(exp ,p) names))
		(define (stored k . more) (apply pth (append (list (up k) 'anl 'anl 'anr) more)))
		# the word at the position `d` and the next places, if its type is by IN of the side whose facts are at MINE, by OUT not of that at THEIRS
		(define (facts mine theirs in out)
			(let ((st stored) (load (λ (k . more) (apply pth (cons `(Lsyl cgr_loadingAt ,(pth (up k) 'anl 'anr 'anl)) more)))) (of-t (λ (k) (pth (up k) 'anl 'anr 'anr))))
				`(Lmpd (Lsyl (!! cgr_valueAt d t u w) (iand ,(st 0 'anl) ,(of-t 0))) ,(keep '(u w)
					`(Lmpd (Lsyl (!! cgr_pointIn d t u w x y z i j k) (iand (iand ,(st 1 'anr mine) ,(load 1 'anr mine)) (iand (iand ,(of-t 1) (Lsyl ,in ,(pth (up 1) 'anr))) anrl)))
						,(keep '(y z) `(iand ,(at 2 2) (iand ,(at 2 1)
							(Lsyl (!! cgr_pointOut d t x y k) (iand (iand ,(st 2 'anr theirs 'anl) ,(load 2 'anr theirs)) (iand ,(of-t 2) (Lsyl ,out ,(pth (up 2) 'anr)))))))))))))
		(define (facts-stmt is z f x zo fo xo)
			(str base #" /\ " is #" -> E. u E. w E. y E. z (((yb_at g " z #" (yb_bv u40) y /\ mem_raw_loadRel m y u8 w) /\ ((pAdd y u8 = z /\ yb_bits u40 z) /\ cgr_spot " f " " x #" (ms d) z)) /\ ((pr d (pr u w) e. H /\ obl_low t u) /\ cgr_points g " zo " " fo " " xo " (ms d)))"))
		(theorem F cgr_anyFacts ((P L X O T F K H A B W class) (m g set) (bound i d t u w x y z i1 j k set)) (facts-stmt "t = yo_any" "(Tb1 u1)" "F" "X" "u4" "K" "O")
			(facts 'anl 'anr `(cgr_anyI ,V) 'cgr_anyOut))
		(theorem F cgr_otherFacts ((P L X O T F K H A B W class) (m g set) (bound i d t u w x y z i1 j k set)) (facts-stmt "~ t = yo_any" "u4" "K" "O" "(Tb1 u1)" "F" "X")
			(facts 'anr 'anl `(cgr_notI ,V) '(ax_mp cgr_anyE con3)))

		# --The environment after a load and the next place
		(theorem F cgr_namedHere ((G N A V class)) #"cgr_named G N A V -> pr A V e. N" (named 'anl))
		(theorem F cgr_loadedHere ((G N I V P Y class)) #"cgr_loaded G N I V P Y -> pr I V e. N /\ pr P Y e. N" (named 'anl))
		(theorem F cgr_loadedKeeps ((G N I V P Y class) (bound b v set)) #"cgr_loaded G N I V P Y -> (~ b = I /\ ~ b = P) /\ pr b v e. G -> pr b v e. N" (named `(Lsyl ,(inst '(b v)) anr)))
		(theorem F cgr_loadedAt ((G N I V P Y A W class) (bound b v set) (hA #"xSet A") (hW #"xSet W")) #"cgr_loaded G N I V P Y -> (~ A = I /\ ~ A = P) /\ pr A W e. G -> pr A W e. N"
			(of-names '((b hA) (v hW)) '(imp (cgr_loaded G N I V P Y) (imp (and (and (not (= b I)) (not (= b P))) (wcel (pr b v) G)) (wcel (pr b v) N))) '(!! cgr_loadedKeeps b v)))
		(define (other-way p) `(Lsyl (ax_mp Teqcom con3) ,p))
		(define (keeps hb hw step ne has) (mps `(!! cgr_namedAt b v ,hb ,hw) step `(iand ,ne ,has)))
		(theorem F cgr_namedKeeps ((G N A V class) (bound b v set)) #"cgr_named G N A V -> ~ b = A /\ pr b v e. G -> pr b v e. N" (named `(Lsyl ,(inst '(b v)) anr)))
		(define (keeps-all step ne has) (mps '(!! cgr_namedKeeps b v) step `(iand ,ne ,has)))
		(theorem F cgr_loadedBy ((G N M I V P Y class) (bound b v set) (hI #"xSet I") (hV #"xSet V")) #"~ P = I /\ (cgr_named G M I V /\ cgr_named M N P Y) -> cgr_loaded G N I V P Y"
			(named `(iand (iand ,(keeps 'hI 'hV 'anrr (other-way 'anl) '(Lsyl cgr_namedHere anrl)) (Lsyl cgr_namedHere anrr))
				,(all '(b v) `(exp ,(keeps-all '(Lsyl anrr anl) (pth 'anr 'anl 'anr) (keeps-all '(Lsyl anrl anl) (pth 'anr 'anl 'anl) 'anrr)))))))
		(theorem F cgr_loadedAgain ((G N M I V P Y W class) (bound b v set) (hP #"xSet P") (hY #"xSet Y")) #"(~ P = I /\ cgr_loaded G M I V P Y) /\ cgr_named M N I W -> cgr_loaded G N I W P Y"
			(named `(iand (iand (Lsyl cgr_namedHere anr) ,(keeps 'hP 'hY 'anr 'anll '(Lsyl anr (Lsyl cgr_loadedHere anlr))))
				,(all '(b v) `(exp ,(keeps-all '(Lsyl anr anl) (pth 'anr 'anl 'anl) (mps '(!! cgr_loadedKeeps b v) (pth 'anl 'anl 'anr) 'anr)))))))

		# --The next position
		(theorem F cgr_nextName ((D I class)) #"pNat D /\ I = pAdd (Tb0 (Tb1 u1)) D -> ms I = pAdd (Tb0 (Tb1 u1)) (ms D)" (proof (by lia :cert ((0 1)))))
		(theorem F cgr_beforeNext ((J D class)) #"(pNat J /\ pNat D) /\ paLT J (ms D) -> ~ paLT J D -> J = D"
			'(Lmpd (sylc ordSuccBound anll anr) (eord (exp (Lsyl ax_1 (mpbid (Lsyl (imp pPeano2) anll) anr)))
				(exp (exp (sylc absurd anr (mpbid (Lsyl (imp ordSucc) (Lsyl anll anl)) anlr)))))))
		(theorem F cgr_lowName ((B D I class)) #"(pNat B /\ paLT B (Tb0 (Tb1 u1))) /\ (pNat D /\ I = pAdd (Tb0 (Tb1 u1)) D) -> paLT B I" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgr_nameNat ((D I class)) #"pNat D /\ I = pAdd (Tb0 (Tb1 u1)) D -> pNat I" (proof (by lia)))
		(theorem F cgr_nameNe ((B D I class)) #"(pNat B /\ paLT B (Tb0 (Tb1 u1))) /\ (pNat D /\ I = pAdd (Tb0 (Tb1 u1)) D) -> ~ B = I"
			'(Lsyl cgr_neLt (iand (Lsyl cgr_nameNat anr) (orld cgr_lowName))))
		(theorem F cgr_mapFun ((H class) (bound j v u set)) #"abp_ybMap H -> pr j v e. H -> pr j u e. H -> v = u" (named (inst '(j v u))))
		(theorem F cgr_pointsI ((G Z F X D class) (bound y set)) #"yb_at G Z (yb_bv u40) y /\ cgr_spot F X D y -> cgr_points G Z F X D" (named (ex '(y) 'Lid)))
		))
