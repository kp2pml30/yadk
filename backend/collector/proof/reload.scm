# The block that loads the roots of a target after a collection and goes on there
(define-library (backend collector proof reload)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend object proof text) decoder numeral)
		(only (backend object proof eval) equation)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr)
		(only (backend collector proof kept) all)
		(only (backend collector proof walktac) bv64 small look env-set types-are words-of)
		(prefix (only (backend collector proof loadall) F) backend/collector/proof/loadall:)
		(prefix (only (backend collector proof seqs) F) backend/collector/proof/seqs:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/reload"))
		(import-unit F backend/collector/proof/loadall:F)
		(import-unit F backend/collector/proof/seqs:F)
		(define str string-append)
		(define (is n) `(La1i ,(sxb-isnat n)))
		(define val sxb-natv)
		(define (pairs . ps) (foldr (λ (p rest) (if rest `(sylc xPairEq ,p ,rest) p)) #f ps))

		# --The text, in the context sx_isList sxt_OTy S
		(define seq `(cg_seq S ,(numeral 6)))
		(define last-args `(sx_Cons ,(numeral 1) (sx_Cons ,(numeral 2) ,seq)))
		(define last `(sx_bLet (sx_Z) (sx_bCode (cg_code S) ,(numeral 5)) (sx_bJumpInd (sx_Z) ,last-args)))
		(define last-text "(sx_bLet sx_Z (sx_bCode (cg_code S) (sx_B1 (sx_B0 (sx_B1 sx_Z)))) (sx_bJumpInd sx_Z (sx_Cons (sx_B1 sx_Z) (sx_Cons (sx_B0 (sx_B1 sx_Z)) (cg_seq S (sx_B0 (sx_B1 (sx_B1 sx_Z))))))))")
		(define seq-is (mps 'cg_seqTy 'Lid (is 6) '(La1i sxt_OTySized)))
		(define (cons-is n p) `(sylc sx_isList_Cons (La1i (ax_mp ,(sxb-isnat n) sx_isNat_el)) ,p))
		(define op-is (mps 'sx_isBOp_bCode 'cg_codeTy (is 5)))
		(define jump-is (mps 'sx_isBTerm_bJumpInd (is 0) (cons-is 1 (cons-is 2 seq-is))))
		(theorem F cgr_lastTy ((S class)) (str "sx_isList sxt_OTy S -> sx_isBTerm " last-text) (mps 'sx_isBTerm_bLet (is 0) op-is jump-is))
		(define names-text "(sxd_from1 (sxd_cons u1 (sxd_cons u2 (sxd_nats (cg_seq S (sx_B0 (sx_B1 (sx_B1 sx_Z))))))))")
		(theorem F cgr_lastText ((S class))
			(str "sx_isList sxt_OTy S -> sxd_term " last-text " = yb_let mz (code_ptr_code (sxd_from1 (sxd_ty (cg_code S))) (Tb1 u2)) (yb_jumpInd mz " names-text ")")
			`(mEqTrd ,(mps 'sxd_termLet (is 0) op-is jump-is) ,(pairs same (val 0) `(mEqTrd (La1i sxd_opCode) ,(pairs same same same (val 5)))
				`(mEqTrd ,(mps 'sxd_termJumpInd (is 0) (cons-is 1 (cons-is 2 seq-is))) ,(pairs same (val 0) `(Lsyl sxd_from1Eq
					(mEqTrd ,(mps 'sxd_natsCons (is 1) (cons-is 2 seq-is)) (sylc sxd_consEq ,(val 1)
						(mEqTrd ,(mps 'sxd_natsCons (is 2) seq-is) (sylc sxd_consEq ,(val 2) ,same))))))))))
		(define loads `(cg_loads S ,(numeral 6) ,last))
		(define loads-is (mps 'cg_loadsTy 'Lid (is 6) 'cgr_lastTy))
		(define loads-text (str "(sxd_term (cg_loads S (sx_B0 (sx_B1 (sx_B1 sx_Z))) " last-text "))"))
		(define words `(cg_words ,(numeral 5)))
		(generate F (λ (env mutation) (list
			(equation env '(cgr_reloadEq (S) ((sx_isList (sxt_OTy) S)) (cg_reload S)) 'cg_words 'cg_loads 'cg_seq 'cg_code))))
		(define types-text "(sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))))")
		(generate F (λ (env mutation) (let ((w (words-of env words))) (list
			(list 'local (list 'theorem 'cgr_words5 '() '() `(wceq (sxd_ty ,words) ,(car w))) `(ax_mp tru ,(cdr w)))))))
		(theorem F cgr_reloadText ((S class))
			(str "sx_isList sxt_OTy S -> sxd_block (cg_reload S) = pr (sxd_from1 " types-text ") (yb_let mz (yb_const u40 u8) " loads-text ")")
			`(mEqTrd (Lsyl sxd_blockEq cgr_reloadEq) (mEqTrd (La1i sxd_blockBlock) (sylc xPairEq (La1i (ax_mp cgr_words5 sxd_from1Eq))
				,(cdr ((decoder `((,loads . ,loads-is))) `(sx_bLet (sx_Z) (sx_bConst ,(numeral 64) ,(numeral 8)) ,loads)))))))

		# --The end: no type is left
		(define ty-set 'sxd_trSet)
		(define two-is '(Lsyl sx_isList__BTyMem ol_typesTy))
		(theorem F cgr_codeTypes ((S class)) #"sx_isList sxt_OTy S -> sxd_ty (obl_sig S) = sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_ty (ol_types S)))"
			`(mEqTrd ,(mps 'sxd_tyCons '(La1i obl_isTy64) `(sylc sx_isList__BTy_Cons (La1i obl_isTy64) ,two-is)) (sylc sxd_consEq (La1i obl_ty64)
				(mEqTrd ,(mps 'sxd_tyCons '(La1i obl_isTy64) two-is) (sylc sxd_consEq (La1i obl_ty64) ,same)))))
		(theorem F pub cgr_endTypes ((P L S H A B class) (hA #"xSet A") (hB #"xSet B"))
			#"sx_isList sxt_OTy S /\ cgr_values P L (yod_ty S) H -> yb_types (sxd_from1 (cgr_w A (cgr_w B H))) = sxd_from1 (sxd_ty (obl_sig S))"
			`(Lsyl cgr_typesFrom (mEqTrd (Lsyl (cgr_typesCons ,bv64 hA) (Lsyl (cgr_typesCons ,bv64 hB) ,same))
				(mEqTrd (sylc sxd_consEq ,same (Lsyl cgr_consSame (Lsyl cgr_valuesTypes (iand anr (Lsyl obl_typesLow anl))))) (opsSym (Lsyl cgr_codeTypes anl))))))
		(theorem F cgr_nameNotZero ((K J class)) #"pNat J /\ K = pAdd (Tb0 (Tb1 u1)) J -> ~ K = mz" (proof (by lia :cert (gt ((0 -1))))))
		# a name that is not 0 keeps its value
		(define (kept hv ne has) `(Lsyl (bi2i (obl_setAt ,V ,hv)) (orrd (iand ,ne ,has))))
		(theorem F cgr_endHas ((P L X O T F K H A B W U I class) (d g set) (bound j k v t i a b set))
			#"cgr_values P L T H /\ (cgr_tail mz T d /\ cgr_loading g d I X O F K H A B W) -> cgr_shifted (yb_set g mz U) (Tb0 (Tb1 u1)) H"
			(all '(j k v) `(exp (Lmpd ,(mps `(!! cgr_valuesOf j a t ,V) 'anll 'anrr) (!! opsElim t (exp
				,(kept V '(Lsyl cgr_nameNotZero (Lsyl anl anlr)) (mps '(!! cgr_loadingHas j k v) (pth (up 2) 'anr 'anr)
					`(iand (iand (iand (Lsyl anl (Lsyl anl anlr)) (Lsyl (!! cgr_tailEnd i) (iand
							(iand ,(pth (up 2) 'anr 'anl) (Lsyl anl (Lsyl anl (Lsyl cgr_loadingAt ,(pth (up 2) 'anr 'anr)))))
							(iand (Lsyl anl (Lsyl anl anlr)) anr))))
						(Lsyl anr (Lsyl anl anlr))) (Lsyl anr anlr))))))))))
		(define ended #"(sx_isList sxt_OTy S /\ cgr_values P L (yod_ty S) H) /\ (cgr_tail mz (yod_ty S) d /\ cgr_loading g d I X O F K H A B W)")
		(theorem F cgr_endArgs ((P L S X O F K H A B W U I class) (d g set) (hA #"xSet A") (hB #"xSet B"))
			(str ended " -> abp_ybEnv (yb_set g mz U) -> cgr_args (yb_set g mz U) " names-text " (sxd_from1 (cgr_w A (cgr_w B H)))")
			(let*
				((env (λ (path) `(Lsyl cgr_loadingEnv ,(pth (up 1) 'anr 'anr))))
					(seq-args `(Lsyl cgr_seqArgs (iand (iand (Lsyl anl anr) ,(pth (up 1) 'anl 'anr)) (iand
						(mpbid ,(congr 'congr_cgr_seqFits same same (val 6)) (Lsyl cgr_seqAll (iand ,(pth (up 1) 'anl 'anl) ,(is 6))))
						(Lsyl (!! cgr_endHas j k v t i a b) (iand ,(pth (up 1) 'anl 'anr) ,(pth (up 1) 'anr)))))))
					(cell (λ (n h) (list 'xSetP bv64 h)))
					(front (λ (n h side rest) (mps `(cgr_argsCons ,(num n) ,(cell n h))
						`(iand anr (Lsyl (bi2i (obl_setAt ,(num n) ,(cell n h))) (orrd (iand (La1i ,(ne n 0)) ,(pth (env #t) 'anl side))))) rest))))
				(named `(exp (Lsyl cgr_argsFrom ,(front 1 'hA 'anl
					`(mpbid ,(congr 'congr_cgr_args same same `(Lsyl cgr_consSame ,(snd seq-args))) ,(front 2 'hB 'anr `(iand ,(fst seq-args) ,same)))))))))
		(define names-set `(ax_mp (ax_mp (ax_mp sxd_spSet (ax_mp ,(num 2) sxd_consSet)) (ax_mp ,(num 1) sxd_consSet)) sxd_from1Set))
		(define base #"(yb_layout P L /\ sx_isList sxt_OTy S) /\ (cgr_stored P L m X O (yod_ty S) F K H /\ cgr_leads P L R W m (sxd_from1 (cgr_w A (cgr_w B H))) c)")
		(define after (str "cgr_loadsGo P L R m X O (yod_ty S) F K H A B W " last-text " c "))
		(theorem F cgr_reloadEnd ((P L R X O S F K H A B W class) (m c set) (hA #"xSet A") (hB #"xSet B") (hW #"xSet W")) (str base " -> " after "sx_Nil")
			(let* ((list-is '(Lsyl anr anll)) (values '(Lsyl anl (Lsyl anl (Lsyl anr anl)))) (typed `(iand ,list-is ,values)) (loading '(Lsyl anl anr)))
				(named (all '(d i g) `(exp (mpbird
					,(congr 'congr_cgr_goes same same same same same
						`(mEqTrd (Lsyl congr_sxd_term ,(mps 'cgr_loadsNilEq '(La1i sx_isList_Nil) `(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl cgr_loadingAt ,loading)))) `(Lsyl sx_indSet (Lsyl cgr_lastTy ,list-is))))
							(Lsyl cgr_lastText ,list-is)) same)
					,(mps `(cgr_codeJump ,V ,V ,(num 0) ,(num 5) (ax_mp ,ty-set sxd_from1Set) ,names-set hW)
						`(iand (Lsyl anl anll) (iand (Lsyl anl (Lsyl anr (Lsyl cgr_loadingEnv ,loading))) (Lsyl (cgr_endTypes hA hB) ,typed)))
						`(Lsyl (cgr_endArgs hA hB) (iand ,typed (iand (mpbid ,(congr 'congr_cgr_tail '(La1i yod_tyNil) same same) anrr) ,loading)))
						'(Lsyl anr (Lsyl anr anl)))))))))

		# --The start
		(define F (congr-lemmas F '((cgr_spot 4 #t))))
		(theorem F cgr_pointsC ((G Z F X D Y class) (bound y set) (hY #"xSet Y")) #"yb_at G Z (yb_bv u40) Y /\ cgr_spot F X D Y -> cgr_points G Z F X D"
			(of-names '((y hY)) '(imp (and (yb_at G Z (yb_bv (u40)) y) (cgr_spot F X D y)) (cgr_points G Z F X D)) '(!! cgr_pointsI y)))
		(theorem F cgr_firstPlace ((X class)) #"pNat X -> X = pAdd X (pMul u8 mz)" (proof (by lia)))
		(theorem F cgr_noneBelow ((J class)) #"pNat J -> ~ paLT J mz" (proof (by lia)))
		(define env-is `((0 ,bv64 ,(num 8)) (params hA hB hX hO hW)))
		(define env-text "(yb_set (sxd_from1 (cgr_w A (cgr_w B (cgr_w X (cgr_w O (cgr_w W mz)))))) mz (pr (yb_bv u40) u8))")
		(theorem F cgr_reloadStart ((P L U X O T F K H A B W class) (hX #"xSet X") (hO #"xSet O") (hA #"xSet A") (hB #"xSet B") (hW #"xSet W"))
			(str #"cgr_stored P L U X O T F K H /\ (pr mz mz e. F /\ pr mz mz e. K) -> cgr_loading " env-text " mz (sx_B0 (sx_B1 (sx_B1 sx_Z))) X O F K H A B W")
			(let*
				((has (λ (n) `(La1i ,(cdr (look env-is n)))))
					(points (λ (n h first side) `(Lsyl (!! cgr_pointsC y ,h) (iand ,(has n) (Lsyl (!! cgr_spotI x ,(num 0)) (iand ,first
						(Lsyl cgr_firstPlace ,(pth 'anl 'anr side 'anr 'anl 'anl)))))))))
				(named `(iand
					(iand (iand (La1i pZeroNat) (iand ,(is 6) (mEqTrd ,(val 6) (opsSym (Dadd02 (La1i ,(bkM-nat 6)))))))
						(iand ,(points 3 'hX 'anrl 'anl) ,(points 4 'hO 'anrr 'anr)))
					(iand (iand (iand ,(has 1) ,(has 2)) (iand ,(has 5) ,(has 0)))
						,(all '(j k v) '(exp (sylc absurd (Lsyl cgr_noneBelow (Lsyl anl (Lsyl anl anrl))) (Lsyl anr (Lsyl anl anrl))))))))))
		(theorem F pub cgr_reload ((P L R I X O S F K H A B W class) (m c set) (hX #"xSet X") (hO #"xSet O") (hA #"xSet A") (hB #"xSet B") (hW #"xSet W"))
			(str #"((yb_layout P L /\ sx_isList sxt_OTy S) /\ (cgr_stored P L m X O (yod_ty S) F K H /\ (pr mz mz e. F /\ pr mz mz e. K))) /\ "
				#"(pr I (sxd_block (cg_reload S)) e. P /\ cgr_leads P L R W m (sxd_from1 (cgr_w A (cgr_w B H))) c) -> "
				"cgr_ok P L R I m (sxd_from1 (cgr_w A (cgr_w B (cgr_w X (cgr_w O (cgr_w W mz)))))) c")
			(let*
				((hs '(hA hB hX hO hW)) (layout '(Lsyl anl anll)) (list-is '(Lsyl anr anll)) (stored '(Lsyl anr anl)) (const (pS (num 0) (num 0) (num 64) (num 8)))
					(go (mps '(cgr_loadsAll hA hB hW) `(iand (iand ,layout (Lsyl anl ,stored)) (iand (Lsyl cgr_lastTy ,list-is)
						(Lsyl (cgr_reloadEnd hA hB hW) (iand anll (iand (Lsyl anl ,stored) anrr))))) list-is)))
				(named (mps `(cgr_enter ,(pS (num 5) (num 0) const ty-set))
					`(sylc xElL (sylc xPairEq ,same (mEqTrd (Lsyl cgr_reloadText ,list-is) (sylc xPairEq (opsSym ,(types-are hs)) ,same))) anrl)
					(mps `(cgr_let ,V ,(env-set `((params ,@hs))) ,(num 0) ,const ,ty-set ,bv64 ,(num 8))
						`(iand ,layout (La1i (ax_mp ,(small 8) (obl_doesConst ,(num 64) ,(num 8)))))
						`(!! opsUse g (La1i ,(env-set env-is)) (!! opsUse d (La1i ,(num 0)) (!! opsUse i (La1i (ax_mp ,(sxb-isnat 6) sx_indSet))
							(mpbid ,(congr 'congr_cgr_goes same same same same (at 3 1) `(Lsyl congr_sxd_term ,(mps 'cg_loadsEq same (at 3 3) same)) same)
								,(mps '(!! cgr_goAt d i g) `(Lsyl ,go ,(up 3)) `(iand
									(mpbird ,(congr 'congr_cgr_loading (at 3 1) (at 3 2) (at 3 3) same same same same same same same same)
										(Lsyl (cgr_reloadStart hX hO hA hB hW) (Lsyl ,stored ,(up 3))))
									(mpbird ,(congr 'congr_cgr_tail same same (at 3 2)) (La1i cgr_tailAll)))))))))))))
		))
