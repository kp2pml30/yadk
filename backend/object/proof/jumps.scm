# A jump of the output to the block for that of the program
(define-library (backend object proof jumps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof leave) F) backend/object/proof/leave:)
		(prefix (only (backend object proof lets) F) backend/object/proof/lets:)
		(prefix (only (backend amd64-bootstrap proof sitejump) F) backend/amd64-bootstrap/proof/sitejump:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/jumps"))
		(import-unit F backend/object/proof/leave:F)
		(import-unit F backend/object/proof/lets:F)
		(import-unit F backend/amd64-bootstrap/proof/sitejump:F)
		(define V 'xSetS)
		(define word (pS (num 0) (num 64)))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		(define one '(La1i (ax_mp tru obl_one)))
		(define two '(La1i (ax_mp tru obl_two)))

		# --The step
		(theorem F obl_argsSetC ((G B class) (hG #"xSet G") (hB #"xSet B")) #"xSet (yb_args G B)"
			(of-names '((g hG) (a hB)) '(ex x (= x (yb_args g a))) '(!! eximi x Lid abp_sjSetArgs)))
		(theorem F obl_detJump ((P L K B class) (m g set) (hK #"xSet K") (hB #"xSet B")) #"T. -> abp_ybDet P L g m (yb_jump K B)"
			(named (dis 4 6 (put-names '() '((k hK) (a hB)) (λ (lf eq) (lf '(= (yb_jump K B) (yb_jump k a)) same))))))
		(theorem F obl_stepJump ((P L K B J class) (m g set) (hK #"xSet K") (hB #"xSet B") (hJ #"xSet J"))
			#"yb_argsOk g B /\ pr K (pr (yb_types (yb_args g B)) J) e. P -> pr (yb_state m g (yb_jump K B)) (pr mz (yb_state m (yb_args g B) J)) e. yb_step P L"
			(of-names '((m1 xSetS) (g1 xSetS) (k hK) (a hB) (j hJ))
				'(imp (and (yb_argsOk g1 a) (wcel (pr k (pr (yb_types (yb_args g1 a)) j)) P))
					(wcel (pr (yb_state m1 g1 (yb_jump k a)) (pr mz (yb_state m1 (yb_args g1 a) j))) (yb_step P L)))
				'(!! abp_ybJump m1 g1 k a j abp_sjSetArgs)))

		(def F obl_enters ((R L A E P Q K J G B class)) wff
			#"yb_argsOk G B /\ (pr K (pr (yb_types (yb_args G B)) J) e. R /\ obl_env L A E (yb_args G B) P Q)")
		(theorem F pub obl_entersRun ((R D S L A E P Q K J B class) (m g b set) (hK #"xSet K") (hJ #"xSet J") (hB #"xSet B"))
			#"(yb_layout R D /\ abp_ybEnv g) /\ obl_enters R L A E P Q K J g B -> obl_next (yb_step R D) S L A E P Q J m b -> pr (yb_state m g (yb_jump K B)) b e. obl_expand (yb_step R D) S"
			(let ((args '(obl_argsSetC xSetS hB)))
				`(exp ,(mps `(obl_runDet ,(pS (num 8) 'hK 'hB) ,(pS V args 'hJ))
					`(iand anll (iand (La1i (ax_mp tru (obl_detJump hK hB))) (Lsyl (obl_stepJump hK hB hJ) (Lsyl (iand anl (Lsyl anl anr)) anlr))))
					`(!! opsUse g1 (La1i ,args) (sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same 'anr same))
						(Lmpd (mpbird ,(congr 'congr_obl_env same same same 'anr same same) (Lsyl (Lsyl anr anr) anllr)) (Lsyl (!! eal g1) anlr))))))))

		# --The arguments
		(theorem F obl_frontArg ((G B X V I class) (hI #"xSet I") (hX #"xSet X") (hV #"xSet V")) #"pr I X e. B /\ pr X V e. G -> pr I V e. yb_args G B"
			`(Lsyl (bi2i (!! obl_argsAt x hI hV)) ,(put-names '() '((x hX)) (λ (lf eq) (lf '(and (wcel (pr I x) B) (wcel (pr x V) G)) 'Lid)))))
		(theorem F obl_front1 ((X Y M class) (hX #"xSet X") (hI #"xSet u1")) #"T. -> pr u1 X e. obl_front X Y M"
			(with-names '((x hX) (i hI)) (λ (lf eq)
				`(sylc xElL (sylc xPairEq ,(eq 'i #f) ,(eq 'x #f)) (Lsyl (!! obl_frontI j) (orld (orld (iand (mEqTrd ,(eq 'i #f) (opsSym ,one)) ,(eq 'x #f)))))))))
		(theorem F obl_front2 ((X Y M class) (hY #"xSet Y") (hI #"xSet u2")) #"T. -> pr u2 Y e. obl_front X Y M"
			(with-names '((x hY) (i hI)) (λ (lf eq)
				`(sylc xElL (sylc xPairEq ,(eq 'i #f) ,(eq 'x #f)) (Lsyl (!! obl_frontI j) (orld (orrd (iand
					(mEqTrd ,(eq 'i #f) (opsSym (mEqTrd (Lsyl Tsuceq ,one) ,two))) ,(eq 'x #f)))))))))
		(theorem F congr_abp_ybEnv ((A1 B1 class)) #"A1 = B1 -> (abp_ybEnv A1 <-> abp_ybEnv B1)" 'abpD_envC)
		(theorem F obl_envArgs ((B class) (g set) (hB #"xSet B")) #"abp_ybEnv g /\ yb_argsOk g B -> abp_ybEnv (yb_args g B)"
			(of-names '((a hB)) '(imp (and (abp_ybEnv g) (yb_argsOk g a)) (abp_ybEnv (yb_args g a))) 'abpD_envArgs))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define front-set `(ax_mp ,(cons-set 'hX (cons-set 'hY 'hB)) sxd_from1Set))
		(theorem F pub obl_entersOf ((R L A G M M2 S P Q K J X Y class) (g set) (hB #"xSet M2") (hX #"xSet X") (hY #"xSet Y") (hP #"xSet P") (hQ #"xSet Q"))
			#"((obl_names L A G g /\ obl_up M M2) /\ (yb_argsOk G (sxd_from1 M) /\ abp_ybEnv g)) /\ ((yb_at g X (yb_bv u40) P /\ yb_at g Y (yb_bv u40) Q) /\ (sx_isList__OTy S /\ yb_types (yb_args G (sxd_from1 M)) = sxd_from1 (yod_ty S))) -> pr K (pr (sxd_from1 (sxd_ty (obl_sig S))) J) e. R -> obl_enters R L A (yb_args G (sxd_from1 M)) P Q K J g (obl_front X Y M2)"
			(let* ((given 'anl) (up-names (pth given 'anl 'anl)) (ok (pth given 'anl 'anr 'anl)) (env (pth given 'anl 'anr 'anr)) (ats (pth given 'anr 'anl))
					(vp (pS word 'hP)) (vq (pS word 'hQ)) (ok2 `(Lsyl (obl_argsOk ,vp ,vq) (iand (iand ,up-names ,ok) ,ats)))
					(at-end (λ (x v i there side) `(Lsyl (obl_frontArg ,(num i) ,x ,v) (iand (La1i (ax_mp tru (,there ,x ,(num i)))) ,(side ats))))))
				`(exp (iand ,ok2 (iand
					(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym (Lsyl (obl_argsTypes hX hY hP hQ)
						(iand (iand ,up-names (iand ,ok (Lsyl anl ,env))) (Lsyl anr ,given)))))) anr)
					(iand (iand (Lsyl (obl_envArgs ,front-set) (iand ,env ,ok2)) (Lsyl obl_argsNames ,up-names))
						(iand ,(at-end 'hX vp 1 'obl_front1 fst) ,(at-end 'hY vq 2 'obl_front2 snd))))))))

		# --Another name for the 3rd argument. An argument is that one, or another one, which has not the name K
		(def F local obl_other ((X Y M class) (x set) (dummy l set)) wff #"(x = X \/ x = Y) \/ E. l pr l x e. M")
		(theorem F obl_third ((X Y O K M class) (i x set))
			#"pr i x e. obl_front X Y (sxd_cons O M) -> (i = ms (ms (ms mz)) /\ x = O) \/ (pr i x e. obl_front X Y (sxd_cons K M) /\ obl_other X Y M x)"
			(named `(Lmpd (bi1i (!! obl_frontAt j)) (eord
				(eord
					(exp (orrd (iand (Lsyl (!! obl_frontI j) (orld (orld anr))) (orld (orld anrr)))))
					(exp (orrd (iand (Lsyl (!! obl_frontI j) (orld (orrd anr))) (orld (orrd anrr))))))
				(!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt l)) anrr) (eord
					(exp (orld (iand (mEqTrd (Lsyl anrl anl) (Lsyl Tsuceq (Lsyl Tsuceq (Lsyl Tsuceq anrl)))) anrr)))
					(!! opsElim l (exp (orrd (iand
						(Lsyl (!! obl_frontI j) (orrd (Lsyl (!! iex j) (iand (Lsyl anrl anl) (mpbird (Lsyl obl_consUp anrl) anrr)))))
						(orrd (Lsyl (!! iex l) anrr))))))))))))))
		(theorem F obl_thirdI ((X Y O M class) (i x set)) #"i = ms (ms (ms mz)) /\ x = O -> pr i x e. obl_front X Y (sxd_cons O M)"
			`(!! opsUse j (La1i ,(num 0)) (Lsyl (!! obl_frontI j) (orrd (Lsyl (!! iex j) (iand
				(mEqTrd anll (Lsyl Tsuceq (Lsyl Tsuceq (Lsyl Tsuceq (opsSym anr))))) (mpbird (Lsyl obl_consZero anr) anlr)))))))
		(theorem F obl_otherNe ((X Y M K class) (bound x set)) #"obl_avoid M K /\ (~ X = K /\ ~ Y = K) -> obl_other X Y M x -> ~ x = K"
			(named `(eord
				(eord (exp (mpbird (noteqd (Lsyl Teqeq1 anr)) (Lsyl anrl anl))) (exp (mpbird (noteqd (Lsyl Teqeq1 anr)) (Lsyl anrr anl))))
				(!! opsElim l (exp (sylc (!! obl_avoidAt l x) anll anr))))))
		# the name X has in G with K set what it has in G, for another
		(theorem F obl_setOther ((G W K class) (x v set)) #"~ x = K -> (pr x v e. yb_set G K W <-> pr x v e. G)"
			`(bitrd (La1i (obl_setAt ,V ,V)) (ibid (eord (exp (sylc absurd anl anrl)) (La1i anr)) (exp (orrd Lid)))))
		(theorem F obl_mapUncons ((V M class)) #"abp_ybMap (sxd_cons V M) -> abp_ybMap M"
			(all '(i v u) `(exp (exp (!! opsUse k (La1i obl_msSet) ,(mps '(!! obl_mapAt k v u) (up 3) '(mpbird (Lsyl obl_consUp anr) (Lsyl anr anll)) '(mpbird (Lsyl obl_consUp anr) anlr)))))))
		(define given-swap #"((abp_ybMap G /\ pr O W e. G) /\ (obl_avoid M k /\ (~ X = k /\ ~ Y = k)))")
		(define (third d p) `(Lmpd (Lsyl (obl_third) ,p) ,d))
		# from P and Q about the name x, that there is such a name y
		(define (same-name p q)
			`(!! xPut y ,V (iand (sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl ,p anl)) (sylc xElL (Lsyl xEq1 (opsSym anr)) (Lsyl ,q anl)))))
		(theorem F obl_swapTo ((X Y O M W G class) (k set) (bound i v x y set) (hO #"xSet O") (hW #"xSet W"))
			(string-append given-swap " -> E. x (pr i x e. obl_front X Y (sxd_cons O M) /\\ pr x v e. G) -> E. y (pr i y e. obl_front X Y (sxd_cons k M) /\\ pr y v e. yb_set G k W)")
			`(!! opsElim x (exp (Lmpd (Lsyl obl_third anrl) (eord
				(exp (!! xPut y ,V (iand (Lsyl obl_thirdI (iand (Lsyl anrl anl) anr)) (mpbird (La1i (obl_setAt ,V ,V)) (orld (iand anr
					(Lsyl ,(mps `(abpD_mapAt hO ,V hW) '(Lsyl anll anll) '(sylc xElL (Lsyl xEq1 anrr) (Lsyl anrr anl)) '(Lsyl anlr anll)) anl)))))))
				(exp ,(same-name 'anrl '(mpbird (Lsyl obl_setOther (sylc obl_otherNe (Lsyl anr anll) anrr)) (Lsyl anrr anl)))))))))
		(theorem F obl_swapFrom ((X Y O M W G class) (k set) (bound i v x y set) (hO #"xSet O"))
			(string-append given-swap " -> E. x (pr i x e. obl_front X Y (sxd_cons k M) /\\ pr x v e. yb_set G k W) -> E. y (pr i y e. obl_front X Y (sxd_cons O M) /\\ pr y v e. G)")
			`(!! opsElim x (exp (Lmpd (Lsyl obl_third anrl) (eord
				(exp (!! xPut y hO (iand (Lsyl obl_thirdI (iand (Lsyl anrl anl) anr)) (sylc xElL
					(Lsyl congr_pr (iand (opsSym anr) (opsSym (Lsyl (mpbid (Lsyl obl_newHere anrr) (Lsyl anrr anl)) anl)))) (Lsyl (Lsyl anlr anll) anl)))))
				(exp ,(same-name 'anrl '(mpbid (Lsyl obl_setOther (sylc obl_otherNe (Lsyl anr anll) anrr)) (Lsyl anrr anl)))))))))
		(theorem F obl_swapArgs ((X Y O M W G class) (k set) (hO #"xSet O") (hW #"xSet W"))
			(string-append given-swap " -> yb_args (yb_set G k W) (obl_front X Y (sxd_cons k M)) = yb_args G (obl_front X Y (sxd_cons O M))")
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) `(bitrd (La1i (!! obl_argsAt x ,V ,V))
				(bitrd (ibid (!! obl_swapFrom i v x y hO) (!! obl_swapTo i v y x hO hW)) (bicomd (La1i (!! obl_argsAt y ,V ,V)))))))))
		(theorem F obl_swapOk ((X Y O M W G class) (k set) (hW #"xSet W"))
			(string-append given-swap " -> yb_argsOk (yb_set G k W) (obl_front X Y (sxd_cons k M)) -> yb_argsOk G (obl_front X Y (sxd_cons O M))")
			(named `(exp (iand
				,(all '(i x) `(exp (Lmpd (Lsyl obl_third anr) (eord
					(exp (!! xPut v hW (sylc xElL (Lsyl congr_pr (iand (opsSym (Lsyl anrr anl)) (opsSym anr))) (Lsyl anlr (Lsyl anll anll)))))
					(exp (Lmpd (sylc (!! obl_okHas i x v) (Lsyl anlr anl) anrl) (!! eximd v (exp
						(mpbid (Lsyl obl_setOther (Lsyl (sylc obl_otherNe (Lsyl anr (Lsyl anl anll)) anrr) anl)) anr)))))))))
				(Lsyl obl_mapFrom1 (Lsyl obl_mapCons (Lsyl obl_mapCons (Lsyl obl_mapCons (Lsyl obl_mapUncons
					(Lsyl obl_mapUncons (Lsyl obl_mapUncons (Lsyl obl_mapOf1 (Lsyl obl_okMap anr)))))))))))))
		(theorem F pub obl_entersSwap ((R L A E P Q K J X Y O M W G class) (k set) (hO #"xSet O") (hW #"xSet W") (hX #"xSet X") (hY #"xSet Y"))
			(string-append given-swap " -> obl_enters R L A E P Q K J (yb_set G k W) (obl_front X Y (sxd_cons k M)) -> obl_enters R L A E P Q K J G (obl_front X Y (sxd_cons O M))")
			(let ((eq '(Lsyl (obl_swapArgs hO hW) anl)))
				`(exp (iand (sylc (obl_swapOk hW) anl anrl) (iand
					(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl abp_sjTyC ,eq))) (Lsyl anrl anr))
					(mpbid ,(congr 'congr_obl_env same same same eq same same) (Lsyl anrr anr)))))))
		))
