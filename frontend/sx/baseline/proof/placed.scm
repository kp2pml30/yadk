# What the simulation needs of a placed block: its body is the only one with the number, and the functions of the program are placed
(define-library (frontend sx baseline proof placed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx baseline proof queue-loop) by facts at-part clash-nodes)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof queue-lists) by-list for-y hyp sx sl equal-of step-in all-in)
		(prefix (only (frontend sx baseline proof sim) F) frontend/sx/baseline/proof/sim:))
	(export F power-ty power-is)
	(begin
		(define F (unit "frontend/sx/baseline/proof/placed"))
		(import-unit F frontend/sx/baseline/proof/sim:F)
		(define any '(La1i xSetS))
		(define (set-of p) `(Lsyl sx_indSet ,p))

		# -- The block with the number

		(theorem F skqSameBlock ((X N class) (p q set))
			#"(sx_isList sxt_OBlock X /\ pNat N) /\ (pr N p e. yod_prog X /\ pr N q e. yod_prog X) -> p = q"
			(let ((at (λ (x d) `(sylc (!! skqSpec y (imeqd skqPosC (!! exeqd ,x (aneq1d skqPosC)))) ,(downs d '(Lsyl ws_natSet (Lsyl anr anl)))
						,(downs d `(Lsyl (!! skqBlocks y u ,x) (Lsyl anl anl)))))))
				(open `(Lmpd ,(fst 'anr) ,(at 'e 0))
					(list '(e) (open `(Lmpd ,(downs 1 (snd 'anr)) ,(at 'g 1))
						(list '(g) (tr '(Lsyl anr (Lsyl anr anl)) (to `(Lsyl yod_blockEq (Lmpd (iand (Lsyl anl (Lsyl anr anl)) (Lsyl anl anr))
								(sylc (!! skqSpec y (imeqd (aneqd skqPosC skqPosC) biidd)) ,(downs 2 '(Lsyl ws_natSet (Lsyl anr anl))) ,(downs 2 '(Lsyl (!! skqSame y u) (Lsyl anl anl))))))
							'(Lsyl anr anr)))))))))
		(define ends "sxd_from1 (yod_ty sk_state)")
		# the type and the value of 2 to K
		(define (digit k) `(ax_mp skqDigitNe ,(if (= k 1) 'anr 'anl)))
		(define (power-ty k) (if (= k 0) '(ax_mp sx_isNat_Z sx_isNat_B1) `(ax_mp ,(digit k) (ax_mp ,(power-ty (- k 1)) sx_isNat_B0))))
		(define (power-is k)
			(if (= k 0) '(mEqTr (ax_mp sx_isNat_Z natv_B1) (ax_mp natv_Z Tb1eq))
				`(mEqTr (ax_mp ,(digit k) (ax_mp ,(power-ty (- k 1)) natv_B0)) (ax_mp ,(power-is (- k 1)) Tb0eq))))
		(theorem F skqWidth () "natv (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) = u40" (power-is 6))
		(theorem F skqState () (str ends " = skl_ends")
			(let* ((word `(ax_mp ,(power-ty 6) sx_isOTy_oBv)) (nil 'sx_isList__OTy_Nil)
					(types (λ (h l h-is l-is) `(mEqTr (ax_mp ,l (ax_mp ,h yod_tyCons)) (ax_mp ,l-is (ax_mp ,h-is sxd_consEq))))))
				`(ax_mp ,(types 'sx_isOTy_oAny `(ax_mp ,nil (ax_mp ,word sx_isList__OTy_Cons)) 'yod_tyAny
						(types word nil `(mEqTr (ax_mp ,(power-ty 6) yod_tyBv) (ax_mp skqWidth (ax_mp mEqId xPairEq))) 'yod_tyNil))
					sxd_from1Eq)))
		(theorem F pub skq_body ((Q A N D L U J class))
			#"skq_placed Q A N D L /\ sk_step D L A = sx_mEnd U J -> skv_is (yod_prog Q) N (pr skl_ends (yod_term U))"
			(note 'skq_block
				(let ((n-ty '(Lsyl anl (Lsyl anr (Lsyl skq_type (Lsyl anl anl))))) (q-ty '(Lsyl anr (Lsyl anr (Lsyl skq_type (Lsyl anl anl)))))
						(v-set '(La1i (mpbi (ax_mp yod_blockBlock skvSetEq) yod_blockSet))))
					`(Lmpd (iand (iand (Lsyl ws_natSet ,n-ty) ,v-set) (!! iald w (ibid
							(exp ,(gets 0 `((v ,v-set)) (tr `(Lsyl skqSameBlock (iand (iand ,(downs 2 q-ty) ,(downs 2 n-ty))
								(iand (Lsyl anr anl) (mpbird (Lsyl skqElC anr) (Lsyl anr (Lsyl anl anl)))))) 'anr)))
							(exp (mpbird (Lsyl skqElC anr) (Lsyl anr anl))))))
						(Lsyl skv_isEq (iand (iand ,refl ,refl) (sylc xPairEq (La1i skqState) ,refl)))))))

		# -- Induction over the moves of a block

		(def F local skqRun ((M Q A N D L class) (dummy f x y o q set)) wff #"E. f E. x E. y E. o E. q (natv f = M /\ skqAt f Q A N D L x y o q)")
		(theorem F skqRunAtC ((M Q A N D L F X Y O R G V W P S class))
			#"(((F = G /\ X = V) /\ Y = W) /\ O = P) /\ R = S -> ((natv F = M /\ skqAt F Q A N D L X Y O R) <-> (natv G = M /\ skqAt G Q A N D L V W P S))"
			(proof (by congr)))
		(theorem F skqRunI ((M Q A N D L F X Y O R class)) #"natv F = M /\ skqAt F Q A N D L X Y O R -> skqRun M Q A N D L"
			(exists '(f x y o q) 'skqRunAtC (append (map (λ (x) (set-of (at-part x '(Lsyl Lid anr)))) '(f x y o)) (list (set-of '(Lsyl skqResult anr)))) 'Lid))
		(def F local skqRuns ((M Q A N P class) (dummy d l set)) wff #"A. d A. l (skqRun M Q A N d l -> pr d l e. P)")
		(theorem F skqRunsC ((M K Q A N P class)) #"M = K -> (skqRuns M Q A N P <-> skqRuns K Q A N P)" (proof (by congr)))
		(theorem F skqRunC ((M Q A N P D L E K class)) #"D = E /\ L = K -> ((skqRun M Q A N D L -> pr D L e. P) <-> (skqRun M Q A N E K -> pr E K e. P))"
			(proof (by congr)))
		(theorem F skqRunsE ((M Q A N P D L class)) #"skqRuns M Q A N P /\ (xSet D /\ xSet L) -> skqRun M Q A N D L -> pr D L e. P"
			`(sylc (!! skqSpec l (Lsyl skqRunC (iand ,refl Lid))) (Lsyl anr anr)
				(sylc (!! skqSpec d (!! aleqd l (Lsyl skqRunC (iand Lid ,refl)))) (Lsyl anl anr) (Lsyl Lid anl))))
		(define fuel-ty (at-part 'f '(Lsyl Lid (Lsyl anr anr))))
		(theorem F skqRunsZ ((Q A N P class)) "skqRuns mz Q A N P"
			`(!! ax_gen d (!! ax_gen l ,(open '(Lsyl Lid Lid) (list '(f x y o q)
				`(sylc absurd (Lsyl pPeano1 (Lsyl natvNat (Lsyl nat_predTy ,fuel-ty))) ,(tr '(Lsyl skqPred (Lsyl anr anr)) '(Lsyl anl anr))))))))
		(theorem F skqRunsS ((bound d l c j set) (Q A N P K class)
				(s #"skq_placed Q A N d l /\ A. c A. j (sk_step d l A = sx_mGo c j -> pr c (nat_add l (list_len j)) e. P) -> pr d l e. P"))
			#"pNat K /\ skqRuns K Q A N P -> skqRuns (ms K) Q A N P"
			`(!! iald d (!! iald l (exp ,(open '(Lsyl Lid anr) (list '(f x y o q)
				(let ((next '(Lsyl skqGo (iand (Lsyl anr (Lsyl anr anl)) anr))))
					`(Lsyl s (iand (Lsyl skqPlacedI (Lsyl anr anr)) (!! iald c (!! iald j (exp
						(Lmpd (Lsyl skqRunI (iand (Lsyl skqPredN (iand (iand ,(downs 1 fuel-ty) ,(downs 3 'anl)) (iand (Lsyl skqPred (Lsyl anr (Lsyl anr anl))) (Lsyl anl (Lsyl anr anl))))) ,next))
							(Lsyl skqRunsE (iand ,(downs 3 'anr) (iand ,any ,(set-of (at-part 'l next))))))))))))))))))
		(theorem F pub skq_ind ((Q A N D L P class) (bound d l c j set)
				(s #"skq_placed Q A N d l /\ A. c A. j (sk_step d l A = sx_mGo c j -> pr c (nat_add l (list_len j)) e. P) -> pr d l e. P"))
			"skq_placed Q A N D L -> pr D L e. P"
			(open '(Lsyl Lid Lid) (list '(f x y o q)
				`(Lmpd (Lsyl skqRunI (iand ,refl anr)) (Lsyl skqRunsE (iand
					(Lsyl (ax_mp tru (!! interpIndD q w skqRunsC skqRunsC skqRunsC skqRunsC (La1i skqRunsZ) (exp (Lsyl (!! skqRunsS d l c j s) (iand (Lsyl anr anl) anr)))))
						(Lsyl natvNat ,(at-part 'f 'anr)))
					(iand ,(set-of (at-part 'd 'anr)) ,(set-of (at-part 'l 'anr)))))))))

		# -- A placed block is there

		(define there "skv_is (yod_prog Q) N (pr skl_ends k)")
		(define has (str "{z | E. k " there "}"))
		(theorem F skqThereC ((Q N K M class)) #"K = M -> (skv_is (yod_prog Q) N (pr skl_ends K) <-> skv_is (yod_prog Q) N (pr skl_ends M))" (proof (by congr)))
		(theorem F skqGoesC ((E L A P C D J K class))
			#"C = D /\ J = K -> ((sk_step E L A = sx_mGo C J -> pr C (nat_add L (list_len J)) e. P) <-> (sk_step E L A = sx_mGo D K -> pr D (nat_add L (list_len K)) e. P))"
			(proof (by congr)))
		(theorem F skqHas ((bound k z c j set) (Q A N class) (d l set))
			(str "skq_placed Q A N d l /\\ A. c A. j (sk_step d l A = sx_mGo c j -> pr c (nat_add l (list_len j)) e. " has ") -> pr d l e. " has)
			(open '(Lsyl Lid anl) (list '(f x y o p)
				(let ((step '(Lsyl anr anr)) (in (λ (p) `(sylc (!! sx_abI z v biidd) (La1i (xSetP xSetS xSetS)) ,p))))
					(open '(Lsyl (!! skqMoves a b u v) (Lsyl skqMoveTy anr))
						(list '() '(Lsyl skqNever (iand (Lsyl anr anl) anr)))
						(list '(a b) (in `(Lsyl (!! sx_abE z v biidd) (Lmpd ,step (sylc (!! skqSpec j (Lsyl skqGoesC (iand ,refl Lid))) ,any
							(sylc (!! skqSpec c (!! aleqd j (Lsyl skqGoesC (iand Lid ,refl)))) ,any ,(downs 2 'anr)))))))
						(list '(a b) (in `(Lsyl (!! skqWith k skqThereC) (iand (La1i sxd_trSet) (Lsyl skq_body (iand ,(downs 2 'anl) ,step)))))))))))
		(theorem F pub skq_there ((bound k set) (Q A N D L class)) (str "skq_placed Q A N D L -> E. k " there)
			'(Lsyl (!! sx_abE z v biidd) (!! skq_ind d l c j (!! skqHas k z c j))))

		# -- The functions by their numbers, as the calls have them

		(define (count p) `(Lsyl sk_countEq (Lsyl ws_fstEq (Lsyl ws_sndEq ,p))))
		(define (p-nth x)
			(str "A. y (sx_isNat y /\\ sk_nth (sk_arities " x ") y = sx_Some a -> E. e (pr (natv y) e e. sxd_elems " x " /\\ a = sk_count (sx_arg1 e)))"))
		(define (nth-cong e) `(imeqd (aneqd sx_indCong (Teqeqd (sylc sk_nthEq ,refl Lid) ,refl)) (!! exeqd ,e (aneq1d (Lsyl skqPosC natvEq)))))
		(define (sized-by t p) `(Lsyl (ax_mp ,t sx_isListSized) ,p))
		(theorem F skqNthOfC ((bound y e set) (a set) (X Y class)) (equal-of p-nth) (proof (by congr)))
		(theorem F skqNthOfZ ((bound y e set) (a set)) (p-nth "sx_Nil")
			(let ((nil '(ax_mp sx_isList_Nil (ax_mp sxt_NatSized sx_isListSized))))
				`(!! ax_gen y ,(clash-nodes 'Some 'None (tr2 'anr (tr `(sylc sk_nthEq (La1i (ax_mp ,nil skqAritiesN)) ,refl) `(Lsyl skqNthN (iand (La1i ,nil) ,any))))))))
		(theorem F skqNthNext ((bound e set) (a u set) (X L class))
			#"(X e. sxt_SFun /\ sx_isList sxt_SFun L) /\ (sx_isNat u /\ ~u = sx_Z) -> E. e (pr (natv (nat_pred u)) e e. sxd_elems L /\ a = sk_count (sx_arg1 e)) -> E. e (pr (natv u) e e. sxd_elems (sx_Cons X L) /\ a = sk_count (sx_arg1 e))"
			(let ((u-ty '(Lsyl anl (Lsyl anr anl))))
				`(!! eximd e (exp (iand (mpbid (Lsyl skqPosC (sylc sxa_predV ,u-ty (Lsyl anr (Lsyl anr anl)))) (mpbird (Lsyl skqIn (Lsyl skqElemsCons (Lsyl anl anl)))
					(Lsyl skqNext (iand (iand (Lsyl natvNat (Lsyl nat_predTy ,u-ty)) ,any) (Lsyl anl anr))))) (Lsyl anr anr))))))
		(theorem F skqNthOfS ((bound y u e set) (a set) (X L class)) (step-in "sxt_SFun" p-nth)
			(let* ((count-ty (λ (d) `(Lsyl sk_countTy (Lsyl anl (Lsyl anr (Lsyl sx_isSFunInv (Lsyl sx_isSFun_elE ,(sx d)))))))) (rest-ty (λ (d) `(Lsyl sk_aritiesTy ,(sl d))))
					(list-facts (λ (d) (list (sized-by 'sxt_NatSized `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(count-ty d)) ,(rest-ty d))) (set-of (count-ty d)) (set-of (rest-ty d)))))
					(arities `(Lsyl skqAritiesC ,(facts (sized-by 'sxt_SFunSized `(sylc sx_isList_Cons ,(sx 1) ,(sl 1))) `(Lsyl sxx_elSet ,(sx 1)) (set-of (sl 1)))))
					(u-ty (downs 2 '(Lsyl anl anr))) (given '(Lsyl anr anl)) (nth (λ (thm . more) `(Lsyl ,thm ,(apply facts (append (list-facts 3) more))))))
				(for-y (nth-cong 'e) (note (tr2 `(sylc sk_nthEq ,arities ,refl) '(Lsyl anr anr))
					`(Lmpd (La1i em) (eord
						(exp (Lsyl (!! skqWith e (aneqd skqElC (Teqeqd ,refl ,(count 'Lid)))) (iand (Lsyl sxx_elSet ,(sx 3)) (iand
							(mpbird (Lsyl skqPosC ,(tr '(Lsyl natvEq anr) '(La1i natv_Z))) (mpbird (Lsyl skqIn (Lsyl skqElemsCons (iand ,(sx 3) ,(sl 3)))) (Lsyl skqFirst (Lsyl sxx_elSet ,(sx 3)))))
							,(sym `(Lsyl sx_Some_inj1 ,(tr2 (tr `(sylc sk_nthEq ,refl anr) (nth 'skqNthZ '(La1i sx_isNat_Z))) given)))))))
						(exp (Lmpd (Lmpd (iand (Lsyl nat_predTy ,u-ty) ,(tr2 (nth 'skqNthS (set-of u-ty) `(Lsyl skqHeadZ (iand ,u-ty anr))) given))
								,(hyp (nth-cong 'e) (set-of `(Lsyl nat_predTy ,u-ty)) (downs 3 'anr)))
							(Lsyl (!! skqNthNext e) (iand (iand ,(sx 3) ,(sl 3)) (iand ,u-ty anr)))))))))))
		(theorem F skqNthOf ((bound y u e set) (a set) (X class)) (all-in "sxt_SFun" p-nth)
			(by-list '(!! skqNthOfC y e) '(!! skqNthOfZ y e) '(!! skqNthOfS y u e)))
		(define (function q e v l)
			(str "((sx_isSPat " q " /\\ sx_isSExp " e ") /\\ (pr (natv n) (srd_fun (sx_fun " q " " e ")) e. srd_prog P /\\ a = sk_count " q ")) /\\ (sk_params " q
				" (sx_vAnon sx_vNone) = sx_Some " v " /\\ skq_placed Q (sk_arities P) (pAdd (natv sk_first) (natv n)) (sx_dEval " e " " v " (sx_kRet (sx_B1 sx_Z))) " l ")"))
		(theorem F skqFunctionC ((P Q C E G K D H I L class) (n a set))
			(str "((C = D /\\ E = H) /\\ G = I) /\\ K = L -> (" (function "C" "E" "G" "K") " <-> " (function "D" "H" "I" "L") ")") (proof (by congr)))
		(theorem F pub skq_funs ((P Q class)) #"sx_isList sxt_SFun P /\ sk_compile P = sx_Some Q -> sks_funs P Q (sk_arities P)"
			`(!! iald n (!! iald a (exp ,(open `(Lmpd anr ,(hyp (nth-cong 'f) any '(Lsyl (!! skqNthOf y u f) (Lsyl anl anl)))) (list '(f)
				(let* ((nat '(Lsyl natvNat (Lsyl anl (Lsyl anr anl)))) (p-ty '(Lsyl anl (Lsyl anl anl))) (parts '(ax_mp xSetS sxx_sndSet)))
					(open `(Lsyl (!! skqFunction g k) (iand (iand (Lsyl anl anl) ,nat) (Lsyl anl anr))) (list '(g k)
						(exists '(q e v l) 'skqFunctionC (list `(La1i (ax_mp ,parts sxx_fstSet)) `(La1i (ax_mp (ax_mp ,parts sxx_sndSet) sxx_fstSet)) any any)
							`(iand (iand (Lsyl anr (Lsyl sx_isSFunInv (Lsyl sx_isSFun_elE (Lsyl anr (Lmpd (Lsyl anl (Lsyl anr anl))
										(sylc (!! skqSpec y (imeqd skqPosC (aneq1d bNatCong))) (Lsyl ws_natSet ,(down nat)) (Lsyl (!! skqTyped y u) ,(down p-ty)))))))) (iand
									(mpbird (Lsyl skqElC (La1i srd_funFun)) (Lmpd (Lsyl anl (Lsyl anr anl))
										(sylc (!! skqSpec y (imeqd skqPosC skqPosC)) (Lsyl ws_natSet ,(down nat)) (Lsyl (!! skqFunsMade y u) ,(down p-ty)))))
									(Lsyl anr (Lsyl anr anl))))
								anr)))))))))))))
