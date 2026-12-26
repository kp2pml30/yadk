# Each body of the Lisp's program that is valid gets the entries of all blocks that its records split off
(define-library (backend baseline proof codebooks)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(prefix (only (backend baseline proof opbooks) F) backend/baseline/proof/opbooks:)
		(prefix (only (backend baseline proof narrow) F) backend/baseline/proof/narrow:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/codebooks"))
		(import-unit F backend/baseline/proof/opbooks:F)
		(import-unit F backend/baseline/proof/narrow:F)
		(define (str . parts) (flat (apply string-append parts)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define (eals xs p) (foldr (λ (x p) `(Lsyl (!! eal ,x) ,p)) p (reverse xs)))
		(define (ialds xs p) (foldr (λ (x p) `(!! iald ,x ,p)) p xs))
		(define (elims xs p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) xs))
		(define let-set (pS (num 5) V V V))
		(define branch-set (pS (num 7) V V V))
		(define return-set (pS (num 13) V V))
		(define apply-set (pS (num 14) V V V))

		# --What each record of a body adds, 1 theorem for each of its rows
		(define next-types "(blr_lispTyped x (ms (ms n)) t)")
		(define let-given #"(blv_lispOp O C L n u f w /\ blp_opSplits E n x f a t c)")
		(define branch-given #"blv_record O u (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz y1 mz mz mz) mz w")
		(define return-given #"blv_record O u (blv_put (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz k y1 mz mz) mz v")
		(define apply-given #"(blv_record O u (blv_put (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz y1 k mz e) (pAdd e n) v /\ (blv_args O u e l /\ blv_zeros O u e n))")
		(define let-row (str "(" let-given #" /\ blp_isSplit w (ms n) k v " next-types #" c b e. I) /\ Y = blp_isSplit u n (yb_let n f k) v x a b"))
		(define branch-row (str "(" branch-given #" /\ (blp_isSplit w n k e x a c e. I /\ blp_isSplit e n j v x c b e. I)) /\ Y = blp_isSplit u n (yb_branch y1 k j) v x a b"))
		(define return-row (str "(" return-given #" /\ pNat a) /\ Y = blp_isSplit u n (ll_return k y1) v x a a"))
		(define apply-row (str "(" apply-given #" /\ (pNat a /\ blp_entry E a n x)) /\ Y = blp_isSplit u n (ll_apply y1 l k) v x a (ms a)"))
		(define (closed names text) (str (foldr (λ (x r) (str "E. " (symbol->string x) " " r)) "" names) "(" text ")"))
		(define let-names '(u n f k v w x t a b c))
		(define branch-names '(u n y1 k j v w e x a b c))
		(define return-names '(u n k y1 v x a))
		(define apply-names '(u n y1 l k e v x a))
		(def F local blp_splitRow ((O C L E I Y class) (dummy u v w n k j y1 f l e x t a b c set)) wff
			(str (closed let-names let-row) #" \/ (" (closed branch-names branch-row) #" \/ (" (closed return-names return-row) #" \/ " (closed apply-names apply-row) "))"))
		(theorem F blp_splitRowC ((O C L E I J X Y class)) #"I = J /\ X = Y -> (blp_splitRow O C L E I X <-> blp_splitRow O C L E J Y)" (proof (by congr)))
		(theorem F blp_splitAt ((O C L E class) (i y set)) "iterEdge i y (blp_splitRule O C L E) <-> blp_splitRow O C L E i y"
			(named `(!! relationAt i1 y9 (exp (Lsyl blp_splitRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define (split-set k-set b-set) `(xSetP (xSetP (xSetP ,V ,V) (xSetP ,k-set ,V)) (xSetP ,V (xSetP ,V ,b-set))))
		(define (body u n k v x a b) (str "blp_bodySplits O C L E " (foldr (λ (x r) (str x " " r)) "" (list u n k v x a)) b))
		(theorem F blp_splitLetRow ((O C L E I Y class) (bound u n f k v w x t a b c set)) (str let-row " -> blp_splitRow O C L E I Y") (named `(orld ,(ex let-names 'Lid))))
		(theorem F blp_splitBranchRow ((O C L E I Y class) (bound u n y1 k j v w e x a b c set)) (str branch-row " -> blp_splitRow O C L E I Y") (named `(orrd (orld ,(ex branch-names 'Lid)))))
		(theorem F blp_splitReturnRow ((O C L E I Y class) (bound u n k y1 v x a set)) (str return-row " -> blp_splitRow O C L E I Y") (named `(orrd (orrd (orld ,(ex return-names 'Lid))))))
		(theorem F blp_splitApplyRow ((O C L E I Y class) (bound u n y1 l k e v x a set)) (str apply-row " -> blp_splitRow O C L E I Y") (named `(orrd (orrd (orrd ,(ex apply-names 'Lid))))))
		(theorem F blp_splitLet ((O C L E class) (bound u n f k v w x t a b c set))
			(str let-given #" /\ " (body "w" "(ms n)" "k" "v" next-types "c" "b") " -> " (body "u" "n" "(yb_let n f k)" "v" "x" "a" "b"))
			(named `(Lmpd (La1i ,(split-set let-set V)) (Lmpd anr (!! sx_indI1c z1 y (exp (exp (!! iald i (exp (Lsyl (bi2i blp_splitAt) (Lsyl (!! blp_splitLetRow ,@let-names)
				(iand (iand ,(from 3 'anl) (Lsyl blt_mem (iand ,(from 2 'anr) anr))) ,(from 1 'anr)))))))))))))
		(theorem F blp_splitBranch ((O C L E class) (bound u n y1 k j v w e x a b c set))
			(str branch-given #" /\ (" (body "w" "n" "k" "e" "x" "a" "c") #" /\ " (body "e" "n" "j" "v" "x" "c" "b") ") -> " (body "u" "n" "(yb_branch y1 k j)" "v" "x" "a" "b"))
			(named `(Lmpd (La1i ,(split-set branch-set V)) (Lmpd ,(on 'anr 'anr) (Lmpd ,(on 'anr 'anl) (!! sx_indI2c z1 z2 y (exp (exp (exp (!! iald i (exp (exp (Lsyl (bi2i blp_splitAt) (Lsyl (!! blp_splitBranchRow ,@branch-names)
				(iand (iand ,(from 5 'anl) (iand (Lsyl blt_mem (iand ,(from 4 'anr) ,(from 1 'anr))) (Lsyl blt_mem (iand ,(from 3 'anr) anr)))) ,(from 2 'anr))))))))))))))))
		(theorem F blp_splitReturn ((O C L E class) (bound u n k y1 v x a set)) (str return-given #" /\ pNat a -> " (body "u" "n" "(ll_return k y1)" "v" "x" "a" "a"))
			(named `(Lmpd (La1i ,(split-set return-set V)) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i blp_splitAt) (!! blp_splitReturnRow ,@return-names))))))))
		(theorem F blp_isSplitToC ((U N K V X A B D class)) "B = D -> blp_isSplit U N K V X A B = blp_isSplit U N K V X A D" (proof (by congr)))
		(theorem F blp_splitApply ((O C L E class) (b set) (bound u n y1 l k e v x a set))
			(str "(" apply-given #" /\ (pNat a /\ blp_entry E a n x)) /\ b = ms a -> " (body "u" "n" "(ll_apply y1 l k)" "v" "x" "a" "b"))
			(named `(Lmpd (La1i ,(split-set apply-set V)) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i blp_splitAt) (Lsyl (!! blp_splitApplyRow ,@apply-names)
				(iand ,(on 'anl 'anl) (mEqTrd anr (Lsyl blp_isSplitToC ,(on 'anl 'anr))))))))))))

		# --The claim for a body, from any entries that were there before
		(def F pub blp_codeStart ((W N K class) (g x a e set)) wff
			#"((pNat a /\ blp_entries e a) /\ (blv_fine W N g K /\ (pNat N /\ ~ paLT blv_mostNames N))) /\ blp_hasAny x")
		(define (booked h b) (str #"((pNat " b #" /\ blp_entries " h " " b #") /\ blp_keeps e " h #") /\ A. f (blp_keeps " h " f -> blp_bodySplits O C L f U N K V x a " b ")"))
		(define claim (str "E. h E. b (" (booked "h" "b") ")"))
		(define all-claims (str "A. g A. x A. a A. e (blp_codeStart W N K g x a e -> " claim ")"))
		(def F local blp_codeBooked ((O C L W U N K V class) (dummy g x a e h b f set)) wff all-claims)
		(theorem F blp_bookedAll ((O C L W U N K V class) (bound g x a e h b f set)) (str "blp_codeBooked O C L W U N K V -> " all-claims) 'Lid)
		(theorem F blp_bookedMade ((O C L W U N K V class) (bound g x a e h b f set)) (str all-claims " -> blp_codeBooked O C L W U N K V") 'Lid)
		(theorem F blp_bookedAt ((O C L W U N K V class) (bound g x a e h b f set)) (str "blp_codeBooked O C L W U N K V -> blp_codeStart W N K g x a e -> " claim)
			(eals '(g x a e) '(!! blp_bookedAll g x a e h b f)))
		(define all-bound '(g x a e h b f))
		(define (claims body) `(Lsyl (!! blp_bookedMade ,@all-bound) ,(ialds '(g x a e) `(exp ,body))))

		# with B and H for the last number and the entries
		(theorem F blp_claimC ((O C L U N K V class) (e x a h g b d set) (bound f set)) (str #"h = g /\ b = d -> ((" (booked "h" "b") ") <-> (" (booked "g" "d") "))") (proof (by congr)))
		(theorem F blp_claimOf ((O C L U N K V class) (e x a g d set) (bound h b f set)) (str (booked "g" "d") " -> " claim)
			(named `(!! xPut h ,V (!! xPut b ,V (mpbird (Lsyl (!! blp_claimC f) (iand anlr anr)) ,(up 2))))))

		(theorem F blp_mostNext ((N class)) #"pNat N /\ paLT N (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))))) -> ~ paLT (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))))) (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F blp_mostFew ((N class)) #"pNat N /\ ~ paLT (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))))) N -> paLT N (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))" (proof (by lia :cert ((0 1)))))
		(theorem F blp_typedOf ((n x t set) (bound w k set)) (str "pNat n -> E. w w = " next-types)
			(named `(!! opsUse k (Lsyl abl_natSet (Lsyl pSuccNat (Lsyl pSuccNat Lid))) (mpbid (Lsyl blp_typedAtC anr) (La1i (blz_typedSet ,V ,V ,V))))))
		(theorem F blp_fineTypesC ((W N K class) (g d set)) "g = d -> (blv_fine W N g K <-> blv_fine W N d K)" (proof (by congr)))
		(theorem F blp_fineTypesIn ((W N K G class) (g set)) "g = G -> (blv_fine W N g K <-> blv_fine W N G K)" (proof (by congr)))
		(theorem F blp_anyIn ((X x class)) "x = X -> (blp_hasAny x <-> blp_hasAny X)" (proof (by congr)))
		(theorem F blp_bodyTypesC ((O C L E U N K V A B X Y class)) "X = Y -> (blp_bodySplits O C L E U N K V X A B <-> blp_bodySplits O C L E U N K V Y A B)" (proof (by congr)))
		(define (at-f d keeps) `(Lmpd ,keeps (Lsyl (!! eal f) ,d)))
		# the names of a let, with T for the type of what its op gives
		(theorem F blp_opBookedOut ((F class) (n x a e set) (bound t h b f set))
			#"blp_opBooked F n x a e -> E. t E. h E. b (((pNat b /\ blp_entries h b) /\ blp_keeps e h) /\ A. f (blp_keeps h f -> blp_opSplits f n x F a t b))" 'Lid)
		(theorem F blp_stepLet ((O C L W class) (bound u n f1 k v w set) (bound g x a e h b f t s h1 c g1 x1 set))
			#"blv_lispOp O C L n u f1 w /\ (xSet (ms n) -> blp_codeBooked O C L W w (ms n) k v) -> blp_codeBooked O C L W u n (yb_let n f1 k) v"
			(let* ((start (λ (d . st) (apply from (cons d (cons 'anr st))))) (nat-n (λ (d) (start d 'anl 'anr 'anr 'anl))) (few (λ (d) `(Lsyl (!! blp_narrowLet s) ,(start d 'anl 'anr 'anl)))))
				(named (claims
					`(Lmpd ,(snd (few 0)) (!! opsElim s (exp
						(Lmpd (Lsyl (Lsyl (!! blp_opBookedOut t h1 c f) blp_opBooks) (iand (iand (iand ,(start 1 'anl 'anl) (iand ,(nat-n 1) ,(fst (few 1)))) ,(start 1 'anr)) ,(from 2 'anl))) ,(elims '(t h1 c)
							`(!! opsUse g1 (La1i (yl_setSet ,V (xSetP ,V ,V))) (!! opsUse x1 (Lsyl (!! blp_typedOf x1 k9) ,(nat-n 3))
								(Lmpd (Lmpd
										(iand (iand ,(from 2 'anr 'anl 'anl) (iand (mpbird (Lsyl blp_fineTypesIn ,(from 1 'anr)) ,(from 3 'anr)) (iand (Lsyl pSuccNat ,(nat-n 4)) (Lsyl blp_mostNext (iand ,(nat-n 4) ,(fst (few 4)))))))
											(mpbird (Lsyl blp_anyIn anr) (Lsyl blp_anyMore ,(start 4 'anr))))
										(Lsyl (!! blp_bookedAt g1 x1 c h1 h b f) (Lmpd (Lsyl abl_natSet (Lsyl pSuccNat ,(nat-n 4))) ,(from 5 'anr))))
									(!! eximd h (!! eximd b (exp (iand
										(iand ,(from 0 'anr 'anl 'anl) (Lsyl blp_keepsTwo (iand ,(from 3 'anr 'anl 'anr) ,(from 0 'anr 'anl 'anr))))
										(!! iald f (exp (Lsyl (!! blp_splitLet u n f1 k v w x t a b c) (iand
											(iand ,(from 7 'anl) ,(at-f (from 4 'anr 'anr) `(Lsyl blp_keepsTwo (iand ,(from 1 'anr 'anl 'anr) anr))))
											(mpbid (Lsyl blp_bodyTypesC ,(from 2 'anr)) ,(at-f (from 1 'anr 'anr) 'anr))))))))))))))))))))))
		(theorem F blp_stepBranch ((O C L W class) (bound u n y1 k j v w e1 set) (bound g x a e h b f h1 c set))
			(str "blv_record O u (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz y1 mz mz mz) mz w /\\ "
				#"(blp_codeBooked O C L W w n k e1 /\ blp_codeBooked O C L W e1 n j v) -> blp_codeBooked O C L W u n (yb_branch y1 k j) v")
			(let* ((fine (λ (d) `(Lsyl blp_narrowBranch ,(from d 'anr 'anl 'anr 'anl))))
					(goes (λ (d has arm) `(iand (iand ,has (iand ,(arm (fine d)) ,(from d 'anr 'anl 'anr 'anr))) ,(from d 'anr 'anr)))))
				(named (claims
					`(Lmpd (Lmpd ,(goes 0 (from 0 'anr 'anl 'anl) fst) (Lsyl (!! blp_bookedAt g x a e h1 c f) ,(from 1 'anr 'anl))) ,(elims '(h1 c)
						`(Lmpd (Lmpd ,(goes 1 (from 0 'anr 'anl 'anl) snd) (Lsyl (!! blp_bookedAt g x c h1 h b f) ,(from 2 'anr 'anr)))
							(!! eximd h (!! eximd b (exp (iand
								(iand ,(from 0 'anr 'anl 'anl) (Lsyl blp_keepsTwo (iand ,(from 1 'anr 'anl 'anr) ,(from 0 'anr 'anl 'anr))))
								(!! iald f (exp (Lsyl (!! blp_splitBranch u n y1 k j v w e1 x a b c) (iand ,(from 4 'anl) (iand
									,(at-f (from 2 'anr 'anr) `(Lsyl blp_keepsTwo (iand ,(from 1 'anr 'anl 'anr) anr)))
									,(at-f (from 1 'anr 'anr) 'anr)))))))))))))))))
		(theorem F blp_stepReturn ((O C L W class) (bound u n k y1 v set) (bound g x a e h b f set)) (str return-given " -> blp_codeBooked O C L W u n (ll_return k y1) v")
			(named (claims `(Lsyl (!! blp_claimOf h b f) (iand (iand ,(from 0 'anr 'anl 'anl) (La1i blp_keepsSelf))
				(!! iald f (exp (Lsyl (!! blp_splitReturn u n k y1 v x a) (iand ,(from 2) ,(from 1 'anr 'anl 'anl 'anl))))))))))
		(define apply-of (str #"(blv_record O u (blv_put (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz y1 k mz e1) (pAdd e1 n) v /\ (blv_args O u e1 l /\ blv_zeros O u e1 n))"))
		(theorem F blp_stepApply ((O C L W class) (bound u n y1 l k e1 v set) (bound g x a e h b f h1 c set)) (str apply-of " -> blp_codeBooked O C L W u n (ll_apply y1 l k) v")
			(let ((nat-a (λ (d) (from d 'anr 'anl 'anl 'anl))))
				(named (claims `(Lmpd (Lsyl (!! blp_growOne h1 s1 b1 s2 n1 x1 i1 j1 ,V)
						(iand ,(from 0 'anr 'anl 'anl) (iand (iand ,(from 0 'anr 'anl 'anr 'anr 'anl) (Lsyl blp_mostFew ,(from 0 'anr 'anl 'anr 'anr))) ,(from 0 'anr 'anr))))
					(!! opsElim h1 (exp (!! opsUse c (Lsyl abl_natSet (Lsyl pSuccNat ,(nat-a 1))) (Lsyl (!! blp_claimOf h b f) (iand
						(iand (iand (mpbird (Lsyl bNatCong anr) (Lsyl pSuccNat ,(nat-a 2))) (mpbird (Lsyl blp_entriesC (iand ,same anr)) ,(from 1 'anr 'anl 'anl))) ,(from 1 'anr 'anl 'anr))
						(!! iald f (exp (Lsyl (!! blp_splitApply u n y1 l k e1 v x a) (iand
							(iand ,(from 4) (iand ,(nat-a 3) (Lsyl blp_keepsEntry (iand (iand anr (La1i (iani ,V (iani ,V ,V)))) ,(from 2 'anr 'anr))))) ,(from 1 'anr)))))))))))))))

		# --All bodies: a member of the relation is booked if those that it needs are
		(define (fine-row y) (str "A. u A. n A. k A. v (" y " = blv_isCode u n k v -> blp_codeBooked O C L W u n k v)"))
		(def F local blp_codeFine ((O C L W class) (dummy y u n k v set)) class (str "{y | " (fine-row "y") "}"))
		(theorem F blp_codeFineC ((O C L W X class) (y set) (bound u n k v set)) (str "y = X -> ((" (fine-row "y") ") <-> (" (fine-row "X") "))") (proof (by congr)))
		(theorem F blp_isCodeC ((U N K V u n k v class)) #"(u = U /\ n = N) /\ (k = K /\ v = V) -> blv_isCode U N K V = blv_isCode u n k v" (proof (by congr)))
		(theorem F blp_codeBookedC ((O C L W U N K V u n k v class)) #"(u = U /\ n = N) /\ (k = K /\ v = V) -> (blp_codeBooked O C L W u n k v <-> blp_codeBooked O C L W U N K V)" (proof (by congr)))
		(theorem F blp_codeFineIn ((O C L W X class) (bound u n k v set)) (str "X e. blp_codeFine O C L W -> " (fine-row "X")) (named '(!! sx_abE y z (!! blp_codeFineC u n k v))))
		(theorem F blp_codeFineE ((O C L W N class) (u1 k1 v1 set) (bound u n k v set)) "xSet N /\\ blv_isCode u1 N k1 v1 e. blp_codeFine O C L W -> blp_codeBooked O C L W u1 N k1 v1"
			(let ((alike `(iand (iand ,(from 2 'anr) ,(from 3 'anr)) (iand ,(from 1 'anr) ,(from 0 'anr)))))
				(named `(!! opsUse n anl (!! opsUse u (La1i ,V) (!! opsUse k (La1i ,V) (!! opsUse v (La1i ,V)
					(mpbid (Lsyl blp_codeBookedC ,alike) (Lmpd (Lsyl blp_isCodeC ,alike) ,(eals '(u n k v) `(Lsyl (!! blp_codeFineIn u n k v) ,(from 4 'anr))))))))))))
		(theorem F blp_codeFineMade ((O C L W K class) (y u1 n1 v1 set) (bound u n k v set) (hK "xSet K"))
			"blp_codeBooked O C L W u1 n1 K v1 /\\ y = blv_isCode u1 n1 K v1 -> y ec. blp_codeFine O C L W"
			(let ((halves `(xInjD (xSetP ,V ,V) (xSetP hK ,V) (xSetP ,V ,V) (xSetP ,V ,V) anr)))
				(named `(sylc sx_elEq anr (sylc (!! sx_abI y1 z1 (!! blp_codeFineC u n k v)) (La1i (xSetP (xSetP ,V ,V) (xSetP hK ,V)))
					(exp ,(ialds '(u n k v) `(exp (mpbid (Lsyl blp_codeBookedC (iand (xInjD ,V ,V ,V ,V (Lsyl anl ,halves)) (xInjD hK ,V ,V ,V (Lsyl anr ,halves)))) ,(from 2 'anl))))))))))
		(define code-let #"E. u E. n E. f E. k E. v E. w ((blv_lispOp O C L n u f w /\ blv_isCode w (ms n) k v e. i) /\ y = blv_isCode u n (yb_let n f k) v)")
		(define code-branch (str "E. u E. n E. x E. k E. j E. v E. w E. e ((blv_record O u (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x mz mz mz) mz w /\\ "
			#"(blv_isCode w n k e e. i /\ blv_isCode e n j v e. i)) /\ y = blv_isCode u n (yb_branch x k j) v)"))
		(define code-return #"E. u E. n E. k E. x E. v (blv_record O u (blv_put (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz k x mz mz) mz v /\ y = blv_isCode u n (ll_return k x) v)")
		(define code-apply (str "E. u E. n E. x E. l E. k E. e E. v ((blv_record O u (blv_put (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x k mz e) (pAdd e n) v /\\ "
			#"(blv_args O u e l /\ blv_zeros O u e n)) /\ y = blv_isCode u n (ll_apply x l k) v)"))
		(def F local blp_codeRow ((O C L class) (i y set) (dummy u v w n k j x f l e set)) wff (str code-let #" \/ " code-branch #" \/ " code-return #" \/ " code-apply))
		(theorem F blp_codeRowC ((O C L class) (i y j x set)) #"i = j /\ y = x -> (blp_codeRow O C L i y <-> blp_codeRow O C L j x)" (proof (by congr)))
		(theorem F blp_codeRowAt ((O C L class) (i y set)) "iterEdge i y (blv_codeRule O C L) <-> blp_codeRow O C L i y"
			(named `(!! relationAt i1 y1 (exp (Lsyl blp_codeRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F blp_inFine ((T P class) (i set) (bound z set)) #"A. z (z es. i -> z ec. P) /\ T e. i -> T e. P"
			(named `(!! opsUse t (Lsyl (bi1i (!! df_clel t)) anr)
				(sylc xElL ,(from 0 'anr 'anl) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(from 0 'anl 'anl) (Lsyl (bi1i mMember) ,(from 0 'anr 'anr))))))))
		(define (member-of d n-set p) `(Lsyl (!! blp_codeFineE u2 n2 k2 v2) (iand ,n-set (Lsyl (!! blp_inFine o1) (iand ,(from d 'anr) ,p)))))
		(define (row names k-set p) (el-ex names `(exp (Lsyl (!! blp_codeFineMade u3 n3 k3 v3 ,k-set) (iand ,p ,(from 0 'anl 'anr))))))
		(theorem F blp_codeFineRow ((O C L W class) (i y set) (bound o1 set)) "blp_codeRow O C L i y -> A. o1 (o1 es. i -> o1 ec. blp_codeFine O C L W) -> y ec. blp_codeFine O C L W"
			(named `(eori (eori (eori
				,(row '(u n f k v w) let-set `(Lsyl blp_stepLet (iand ,(from 1 'anl 'anl) (exp ,(member-of 1 'anr (from 2 'anl 'anr))))))
				,(row '(u n x k j v w e) branch-set `(Lsyl blp_stepBranch (iand ,(from 1 'anl 'anl) (iand ,(member-of 0 `(La1i ,V) (from 1 'anl 'anr 'anl)) ,(member-of 0 `(La1i ,V) (from 1 'anl 'anr 'anr)))))))
				,(row '(u n k x v) return-set `(Lsyl blp_stepReturn ,(from 1 'anl))))
				,(row '(u n x l k e v) apply-set `(Lsyl blp_stepApply ,(from 1 'anl))))))
		(theorem F blp_codeFineAll ((O C L W X class)) "sx_ind (blv_codeRule O C L) X -> X e. blp_codeFine O C L W"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! blp_codeFineRow o1) (bi1i blp_codeRowAt))))))
		(theorem F pub blp_codeBooks ((O C L W N class) (u k v set) (bound g x a e h b f set))
			(str #"blv_code O C L u N k v /\ blp_codeStart W N k g x a e -> E. h E. b (((pNat b /\ blp_entries h b) /\ blp_keeps e h) /\ "
				"A. f (blp_keeps h f -> blp_bodySplits O C L f u N k v x a b))")
			(named `(Lmpd anr (Lsyl (!! blp_bookedAt g x a e h b f) (Lsyl (!! blp_codeFineE u2 n2 k2 v2) (iand (Lsyl abl_natSet ,(on 'anr 'anl 'anr 'anr 'anl)) (Lsyl blp_codeFineAll anl)))))))
	))
