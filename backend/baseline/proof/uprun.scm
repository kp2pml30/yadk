# The Lisp's runtime is a program of rank 1 whose bodies and types are those of terms: a rule for each form of a body, then its blocks 1 by 1
(define-library (backend baseline proof uprun)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(only (bootstrap sx lib context) tr)
		(only (backend baseline proof walk) add-theorem)
		(only (frontend sx baseline proof exec) type-set set-of-body)
		(only (frontend lisp lower proof blocks) number-text platform-blocks)
		(only (frontend lisp lower proof code) runtime-code)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym use-at with)
		(prefix (only (frontend sx baseline proof exec) F) frontend/sx/baseline/proof/exec:)
		(prefix (only (frontend lisp lower proof blocks) F) frontend/lisp/lower/proof/blocks:)
		(prefix (only (backend baseline proof upblocks) F) backend/baseline/proof/upblocks:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/uprun"))
		(import-unit F frontend/sx/baseline/proof/exec:F)
		(import-unit F backend/baseline/proof/upblocks:F)
		(import-unit F frontend/lisp/lower/proof/blocks:F)
		(define str string-append)
		(define (symbol . parts) (string->symbol (apply str parts)))
		(define V 'xSetS)
		(define (behind-all names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))

		# --What the heads `D` have in them is in `C`
		(define let-row (λ (d c) (str "A. x A. f A. e (yb_let x f e e. " d #" -> (~ x = mz /\ blp_spelt f) /\ e e. " c ")")))
		(define do-row (λ (d c) (str "A. f A. e (yb_do f e e. " d " -> e e. " c ")")))
		(define branch-row (λ (d c) (str "A. x A. e A. j (yb_branch x e j e. " d " -> e e. " c #" /\ j e. " c ")")))
		(def F local blp_tops ((D C class) (dummy k x f e j set)) wff
			(str "(A. k (k e. D -> blp_lists k) /\\ " (let-row "D" "C") #") /\ (" (do-row "D" "C") #" /\ " (branch-row "D" "C") ")"))
		(theorem F blp_topsClosed ((C class)) "blp_tops C C -> blp_closed C" 'Lid)
		(theorem F blp_closedHeads ((C class)) "blp_closed C -> blp_tops C C" 'Lid)
		(define (parts lists let-in do-in branch-in)
			`(iand (iand (!! iald k (exp ,lists)) (!! iald x (!! iald f (!! iald e (exp ,let-in))))) (iand (!! iald f (!! iald e (exp ,do-in))) (!! iald x (!! iald e (!! iald j (exp ,branch-in)))))))
		(theorem F blp_topsLists ((D C class) (bound k set)) #"blp_tops D C /\ k e. D -> blp_lists k" (named '(Lmpd anr (Lsyl (!! eal k) (Lsyl anl (Lsyl anl anl))))))
		(theorem F blp_topsLet ((D C class) (bound x f e set)) #"blp_tops D C /\ yb_let x f e e. D -> (~ x = mz /\ blp_spelt f) /\ e e. C" (named `(Lmpd anr ,(behind-all '(x f e) (pth 'anl 'anl 'anr)))))
		(theorem F blp_topsDo ((D C class) (bound f e set)) #"blp_tops D C /\ yb_do f e e. D -> e e. C" (named `(Lmpd anr ,(behind-all '(f e) (pth 'anl 'anr 'anl)))))
		(theorem F blp_topsBranch ((D C class) (bound x e j set)) #"blp_tops D C /\ yb_branch x e j e. D -> e e. C /\ j e. C" (named `(Lmpd anr ,(behind-all '(x e j) (pth 'anl 'anr 'anr)))))
		# from G, a proof of what is known, and M, that it has the head
		(define (lists-of g m) `(Lsyl (!! blp_topsLists k) (iand ,g ,m)))
		(define (let-of g m) `(Lsyl (!! blp_topsLet x f e) (iand ,g ,m)))
		(define (do-of g m) `(Lsyl (!! blp_topsDo f e) (iand ,g ,m)))
		(define (branch-of g m) `(Lsyl (!! blp_topsBranch x e j) (iand ,g ,m)))
		(define (more-by side)
			(named (parts (lists-of 'anl 'anr) `(iand ,(fst (let-of 'anl 'anr)) (Lsyl ,side ,(snd (let-of 'anl 'anr)))) `(Lsyl ,side ,(do-of 'anl 'anr))
				`(iand (Lsyl ,side ,(fst (branch-of 'anl 'anr))) (Lsyl ,side ,(snd (branch-of 'anl 'anr)))))))
		(theorem F blp_topsLeft ((D C E class)) "blp_tops D C -> blp_tops D (blm_and C E)" (more-by 'blz_inLeft))
		(theorem F blp_topsRight ((D C E class)) "blp_tops D E -> blp_tops D (blm_and C E)" (more-by 'blz_inRight))
		(theorem F blp_topsBoth ((A B C class)) #"blp_tops A C /\ blp_tops B C -> blp_tops (blm_and A B) C"
			(let ((case (λ (of) `(Lmpd (Lsyl blh_inBoth anr) (eord (exp ,(of (from 1 'anl 'anl) 'anr)) (exp ,(of (from 1 'anl 'anr) 'anr)))))))
				(named (parts (case lists-of) (case let-of) (case do-of) (case branch-of)))))

		# --A class with 1 body, pr A (pr B D)
		(define one "(blz_block A B D)")
		(define body "(pr A (pr B D))")
		(theorem F blp_oneIs ((A B D X class)) (str "X e. " one " -> X = " body) (named `(Lsyl (!! eex x ,(tr (sym 'anl) '(Lsyl (bi1i blz_blockAt) anr))) (bi1i (!! df_clel x)))))
		(theorem F blp_listsC ((K L class)) "K = L -> (blp_lists K <-> blp_lists L)" (proof (by congr)))
		(define one-row (λ (l p) (str "(" l " = " body " -> " p ")")))
		(define one-let (one-row "yb_let x f e" #"(~ x = mz /\ blp_spelt f) /\ e e. C"))
		(define one-do (one-row "yb_do f e" "e e. C"))
		(define one-branch (one-row "yb_branch x e j" #"e e. C /\ j e. C"))
		(def F local blp_oneLet ((A B D C class) (dummy x f e set)) wff (str "A. x A. f A. e " one-let))
		(def F local blp_oneDo ((A B D C class) (dummy f e set)) wff (str "A. f A. e " one-do))
		(def F local blp_oneBranch ((A B D C class) (dummy x e j set)) wff (str "A. x A. e A. j " one-branch))
		(theorem F blp_oneLetAt ((A B D C class) (bound x f e set)) (str "blp_oneLet A B D C -> " one-let) (behind-all '(x f e) 'Lid))
		(theorem F blp_oneDoAt ((A B D C class) (bound f e set)) (str "blp_oneDo A B D C -> " one-do) (behind-all '(f e) 'Lid))
		(theorem F blp_oneBranchAt ((A B D C class) (bound x e j set)) (str "blp_oneBranch A B D C -> " one-branch) (behind-all '(x e j) 'Lid))
		(theorem F blp_topsOne ((A B D C class))
			(str "(blp_lists " body #" /\ blp_oneLet A B D C) /\ (blp_oneDo A B D C /\ blp_oneBranch A B D C) -> blp_tops " one " C")
			(let* ((is '(Lsyl blp_oneIs anr)) (by (λ (at . path) `(Lmpd ,is (Lsyl ,at ,(apply from (cons 1 path)))))))
				(named (parts `(mpbird (Lsyl blp_listsC ,is) ,(from 1 'anl 'anl))
					(by '(!! blp_oneLetAt x f e) 'anl 'anr) (by '(!! blp_oneDoAt f e) 'anr 'anl) (by '(!! blp_oneBranchAt x e j) 'anr 'anr)))))

		# --A body is fine if a closed set has it
		(def F blp_fine ((K class) (dummy c set)) wff #"E. c (blp_closed c /\ K e. c)")
		(theorem F blp_fineOpen ((K class) (bound c set)) #"blp_fine K -> E. c (blp_closed c /\ K e. c)" 'Lid)
		(theorem F blp_fineC ((K L class)) "K = L -> (blp_fine K <-> blp_fine L)" (proof (by congr)))
		(theorem F blp_closedC ((K C class) (c set)) #"c = C -> (blp_closed c /\ K e. c <-> blp_closed C /\ K e. C)" (proof (by congr)))
		(theorem F blp_finePut ((K C class) (hC "xSet C")) #"blp_closed C /\ K e. C -> blp_fine K" (named '(!! xPut c hC (mpbird (Lsyl blp_closedC anr) anl))))
		(theorem F blp_andSet ((C D class) (hC "xSet C") (hD "xSet D")) "xSet (blm_and C D)" '(ax_mp (iani hC hD) bly_andSets))
		(define inside '(La1i (ax_mp tru (blz_inOne hA hB hD))))
		(theorem F blp_fineEnd ((A B D class) (hA "xSet A") (hB "xSet B") (hD "xSet D")) (str "blp_tops " one " " one " -> blp_fine " body)
			`(Lsyl (blp_finePut (blz_oneSet hA hB hD)) (iand blp_topsClosed ,inside)))
		(theorem F blp_fineMore ((A B D class) (c set) (hA "xSet A") (hB "xSet B") (hD "xSet D")) (str #"blp_closed c /\ blp_tops " one " c -> blp_fine " body)
			`(Lsyl (blp_finePut (blp_andSet ,V (blz_oneSet hA hB hD))) (iand
				(Lsyl blp_topsClosed (Lsyl blp_topsBoth (iand (Lsyl blp_topsLeft (Lsyl blp_closedHeads anl)) (Lsyl blp_topsLeft anr)))) (Lsyl blz_inRight ,inside))))
		(theorem F blp_bothClosed ((K L class) (c d set)) #"(blp_closed c /\ K e. c) /\ (blp_closed d /\ L e. d) -> blp_closed (blm_and c d) /\ (K e. blm_and c d /\ L e. blm_and c d)"
			`(iand (Lsyl blp_topsClosed (Lsyl blp_topsBoth (iand (Lsyl blp_topsLeft (Lsyl blp_closedHeads ,(pth 'anl 'anl))) (Lsyl blp_topsRight (Lsyl blp_closedHeads ,(pth 'anr 'anl))))))
				(iand (Lsyl blz_inLeft ,(pth 'anl 'anr)) (Lsyl blz_inRight ,(pth 'anr 'anr)))))
		(theorem F blp_pairClosedC ((K L E class) (e set)) #"e = E -> (blp_closed e /\ (K e. e /\ L e. e) <-> blp_closed E /\ (K e. E /\ L e. E))" (proof (by congr)))
		(theorem F blp_bothFine ((K L class) (bound c d e set)) #"blp_fine K /\ blp_fine L -> E. e (blp_closed e /\ (K e. e /\ L e. e))"
			(named (with 'c '(Lsyl (!! blp_fineOpen c) anl) (with 'd `(Lsyl (!! blp_fineOpen d) ,(from 1 'anr))
				`(!! xPut e (blp_andSet ,V ,V) (mpbird (Lsyl blp_pairClosedC anr) (Lsyl blp_bothClosed (iand ,(from 2 'anr) ,(from 1 'anr)))))))))

		# --A rule for each form, whose tag is A and whose other words are the set REST; HAS is the equation of a head with it
		(define two (pS V V)) (define three (pS V V V)) (define new-rest (pS V V (pS V V) V V))
		(define (parted i i-rest a rest) `(xInjD ,(num i) ,i-rest ,(num a) ,rest anr))
		(define (not-form i i-rest a rest) `(sylc absurd (La1i ,(ne i a)) ,(fst (parted i i-rest a rest))))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))
		(define (lists-by a rest jump jump-ind new)
			(define (at i p) (if (= i a) p `(sylc absurd (La1i ,(ne a i)) ,(fst `(xInjD ,(num a) ,rest ,(num i) ,(if (= i 12) new-rest two) anr)))))
			`(iand ,(all '(b a) (at 8 jump)) (iand ,(all '(b a) (at 9 jump-ind)) ,(all '(x y j a c d) (at 12 new)))))
		# LET-IN, DO-IN and BRANCH-IN are for the head of that form alone
		(define (heads-by a rest lists let-in do-in branch-in)
			`(Lsyl blp_topsOne (iand (iand ,lists ,(all '(x f e) (if (= a 5) let-in (not-form 5 three a rest))))
				(iand ,(all '(f e) (if (= a 6) do-in (not-form 6 two a rest))) ,(all '(x e j) (if (= a 7) branch-in (not-form 7 three a rest)))))))
		(define (no-lists a rest) (lists-by a rest #false #false #false))
		(theorem F blp_letPartC ((X F K Y G J C class)) #"(X = Y /\ F = G) /\ K = J -> ((~ X = mz /\ blp_spelt F) /\ K e. C <-> (~ Y = mz /\ blp_spelt G) /\ J e. C)" (proof (by congr)))
		(theorem F blp_bodyInC ((K J C class)) "K = J -> (K e. C <-> J e. C)" (proof (by congr)))
		(theorem F blp_fineLet ((X F K class) (hX "xSet X") (hF "xSet F") (hK "xSet K")) #"(~ X = mz /\ blp_spelt F) /\ blp_fine K -> blp_fine (yb_let X F K)"
			(let* ((rest '(xSetP hX (xSetP hF hK))) (words (snd (parted 5 three 5 rest))) (behind (snd `(xInjD ,V ,two hX (xSetP hF hK) ,words))))
				(named (with 'k1 '(Lsyl (!! blp_fineOpen k1) anr)
					`(Lsyl (blp_fineMore ,(num 5) hX (xSetP hF hK)) (iand (Lsyl anl anr) ,(heads-by 5 rest (no-lists 5 rest)
						`(mpbird (Lsyl blp_letPartC (iand (iand ,(fst `(xInjD ,V ,two hX (xSetP hF hK) ,words)) ,(fst `(xInjD ,V ,V hF hK ,behind))) ,(snd `(xInjD ,V ,V hF hK ,behind)))) (iand ,(from 2 'anl) ,(from 1 'anr 'anr)))
						#false #false)))))))
		(theorem F blp_fineDo ((F K class) (hF "xSet F") (hK "xSet K")) "blp_fine K -> blp_fine (yb_do F K)"
			(let ((rest '(xSetP hF hK)))
				(named (with 'k1 '(Lsyl (!! blp_fineOpen k1) Lid)
					`(Lsyl (blp_fineMore ,(num 6) hF hK) (iand (Lsyl anl anr) ,(heads-by 6 rest (no-lists 6 rest) #false
						`(mpbird (Lsyl blp_bodyInC ,(snd `(xInjD ,V ,V hF hK ,(snd (parted 6 two 6 rest))))) ,(from 1 'anr 'anr)) #false)))))))
		(theorem F blp_fineBranch ((X K J class) (hX "xSet X") (hK "xSet K") (hJ "xSet J")) #"blp_fine K /\ blp_fine J -> blp_fine (yb_branch X K J)"
			(let* ((rest '(xSetP hX (xSetP hK hJ))) (arms `(xInjD ,V ,V hK hJ ,(snd `(xInjD ,V ,two hX (xSetP hK hJ) ,(snd (parted 7 three 7 rest)))))))
				(named (with 'k1 '(!! blp_bothFine c1 d1 k1)
					`(Lsyl (blp_fineMore ,(num 7) hX (xSetP hK hJ)) (iand (Lsyl anl anr) ,(heads-by 7 rest (no-lists 7 rest) #false #false
						`(iand (mpbird (Lsyl blp_bodyInC ,(fst arms)) ,(from 1 'anr 'anr 'anl)) (mpbird (Lsyl blp_bodyInC ,(snd arms)) ,(from 1 'anr 'anr 'anr))))))))))
		(theorem F blp_fineExit ((C class) (hC "xSet C")) "T. -> blp_fine (linux_amd64_exit C)"
			(let ((rest `(xSetP ,(num 3) hC))) (named `(Lsyl (blp_fineEnd ,(num 4) ,(num 3) hC) ,(heads-by 4 rest (no-lists 4 rest) #false #false #false)))))

		# --The arguments of an end are lists of names, and the types those of terms
		(define nats-row (λ (s) (str #"(sx_isList sxt_Nat " s #" /\ M = sxd_nats " s ")")))
		(def F local blp_argsOf ((M class) (dummy s set)) wff (str "E. s " (nats-row "s")))
		(theorem F blp_argsOpen ((M class) (bound s set)) (str "blp_argsOf M -> E. s " (nats-row "s")) 'Lid)
		(theorem F blp_argsC ((M S class) (s set)) (str "s = S -> (" (nats-row "s") " <-> " (nats-row "S") ")") (proof (by congr)))
		(theorem F blp_argsPut ((M S class) (hS "xSet S")) (str (nats-row "S") " -> blp_argsOf M") (named '(!! xPut s hS (mpbird (Lsyl blp_argsC anr) anl))))
		(theorem F blp_argsNone () "T. -> blp_argsOf mz" '(Lsyl (blp_argsPut sx_Nil_set) (iand (La1i sx_isList_Nil) (La1i (ax_mp sxd_natsNil Teqcom)))))
		(define cons-set `(ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
		(theorem F blp_argsMore ((N M class)) #"pNat N /\ blp_argsOf M -> blp_argsOf (sxd_cons N M)"
			(named (with 'm '(Lsyl (!! ble_natvOf m) anl) (with 's `(Lsyl (!! blp_argsOpen s) ,(from 1 'anr))
				(let ((n (from 1 'anr)) (l (from 0 'anr)))
					`(Lsyl (blp_argsPut ,cons-set) (iand (sylc sx_isList_Cons (Lsyl sx_isNat_el ,(fst n)) ,(fst l)) ,(tr `(sylc sxd_consEq ,(sym (snd n)) ,(snd l)) (sym `(sylc sxd_natsCons ,(fst n) ,(fst l)))))))))))
		(define args-is (λ (p) `(Lsyl sxd_from1Eq ,p)))
		(define (jump-rule tag)
			(let ((rest '(xSetP hB hA)))
				(named (with 's '(Lsyl (!! blp_argsOpen s) Lid)
					(let ((same-args `(Lsyl (!! iex s) (iand ,(from 1 'anr 'anl) ,(tr (sym (snd `(xInjD hB hA ,V ,V ,(snd `(xInjD ,(num tag) ,rest ,(num tag) ,two anr))))) (args-is (from 1 'anr 'anr)))))))
						`(Lsyl (blp_fineEnd ,(num tag) hB hA) ,(heads-by tag rest (lists-by tag rest same-args same-args #false) #false #false #false)))))))
		(define F
			(fold (λ (F r) (add-theorem F (car r) '((B M class) (hB "xSet B") (hA "xSet (sxd_from1 M)")) (str "blp_argsOf M -> blp_fine (" (cadr r) " B (sxd_from1 M))") (jump-rule (caddr r))))
				F '((blp_fineJump "yb_jump" 8) (blp_fineJumpInd "yb_jumpInd" 9))))
		(theorem F blp_fineNew ((X Y J M C N class) (hX "xSet X") (hY "xSet Y") (hJ "xSet J") (hA "xSet (sxd_from1 (sxd_from1 M))") (hC "xSet C") (hD "xSet (sxd_from1 N)"))
			#"blp_argsOf M /\ blp_argsOf N -> blp_fine (yo_new X Y J (sxd_from1 (sxd_from1 M)) C (sxd_from1 N))"
			(let* ((lists '(xSetP (xSetP hJ hA) (xSetP hC hD))) (rest `(xSetP hX (xSetP hY ,lists))) (free (pS (pS V V) V V))
					(after `(xInjD hY ,lists ,V ,free ,(snd `(xInjD hX (xSetP hY ,lists) ,V ,(pS V (pS V V) V V) ,(snd `(xInjD ,(num 12) ,rest ,(num 12) ,new-rest anr))))))
					(halves `(xInjD (xSetP hJ hA) (xSetP hC hD) ,two ,two ,(snd after))))
				(named (with 's '(Lsyl (!! blp_argsOpen s) anl) (with 'r `(Lsyl (!! blp_argsOpen r) ,(from 1 'anr))
					`(Lsyl (blp_fineEnd ,(num 12) hX (xSetP hY ,lists)) ,(heads-by 12 rest (lists-by 12 rest #false #false
						`(Lsyl (!! iex s) (Lsyl (!! iex r) (iand (iand ,(from 2 'anr 'anl) ,(from 1 'anr 'anl))
							(iand ,(tr (sym (snd `(xInjD hJ hA ,V ,V ,(fst halves)))) (args-is (args-is (from 2 'anr 'anr)))) ,(tr (sym (snd `(xInjD hC hD ,V ,V ,(snd halves)))) (args-is (from 1 'anr 'anr)))))))) #false #false #false)))))))

		(define types-row (λ (t) (str #"(sx_isList sxt_OTy " t #" /\ M = yod_ty " t ")")))
		(def F local blp_typed ((M class) (dummy t set)) wff (str "E. t " (types-row "t")))
		(theorem F blp_typedOpen ((M class) (bound t set)) (str "blp_typed M -> E. t " (types-row "t")) 'Lid)
		(theorem F blp_typedC ((M T class) (t set)) (str "t = T -> (" (types-row "t") " <-> " (types-row "T") ")") (proof (by congr)))
		(theorem F blp_typedPut ((M T class) (hT "xSet T")) (str (types-row "T") " -> blp_typed M") (named '(!! xPut t hT (mpbird (Lsyl blp_typedC anr) anl))))
		(define type-row (λ (t) (str "(sx_isOTy " t #" /\ W = yod_ty " t ")")))
		(def F local blp_oneType ((W class) (dummy t set)) wff (str "E. t " (type-row "t")))
		(theorem F blp_oneTypeOpen ((W class) (bound t set)) (str "blp_oneType W -> E. t " (type-row "t")) 'Lid)
		(theorem F blp_oneTypeC ((W T class) (t set)) (str "t = T -> (" (type-row "t") " <-> " (type-row "T") ")") (proof (by congr)))
		(theorem F blp_oneTypePut ((W T class) (hT "xSet T")) (str (type-row "T") " -> blp_oneType W") (named '(!! xPut t hT (mpbird (Lsyl blp_oneTypeC anr) anl))))
		(theorem F blp_typedNone () "T. -> blp_typed mz" '(Lsyl (blp_typedPut sx_Nil_set) (iand (La1i sx_isList_Nil) (La1i (ax_mp yod_tyNil Teqcom)))))
		(theorem F blp_typedMore ((W M class)) #"blp_oneType W /\ blp_typed M -> blp_typed (sxd_cons W M)"
			(named (with 'a '(Lsyl (!! blp_oneTypeOpen a) anl) (with 't `(Lsyl (!! blp_typedOpen t) ,(from 1 'anr))
				(let ((n (from 1 'anr)) (l (from 0 'anr)))
					`(Lsyl (blp_typedPut ,cons-set) (iand (sylc sx_isList_Cons (Lsyl sx_isOTy_el ,(fst n)) ,(fst l))
						,(tr `(sylc sxd_consEq ,(snd n) ,(snd l)) (sym `(sylc yod_tyCons ,(fst n) (Lsyl sx_isList__OTyMem ,(fst l))))))))))))
		(theorem F blp_typeAny () "T. -> blp_oneType yo_any" '(Lsyl (blp_oneTypePut sx_oAny_set) (iand (La1i sx_isOTy_oAny) (La1i (ax_mp yod_tyAny Teqcom)))))
		(theorem F blp_bvC ((A B class)) "A = B -> yb_bv A = yb_bv B" (proof (by congr)))
		(theorem F blp_typeBv ((N class)) "pNat N -> blp_oneType (yb_bv N)"
			(named (with 'm '(!! ble_natvOf m) `(Lsyl (blp_oneTypePut (ax_mp ws_setSet sx_oBv_set)) (iand (Lsyl sx_isOTy_oBv (Lsyl anl anr)) ,(tr `(Lsyl blp_bvC ,(sym '(Lsyl anr anr))) (sym '(Lsyl yod_tyBv (Lsyl anl anr)))))))))
		(theorem F blp_codeC ((A B class)) "A = B -> yb_code (sxd_from1 A) = yb_code (sxd_from1 B)" (proof (by congr)))
		(theorem F blp_typeCode ((M class)) "blp_typed M -> blp_oneType (yb_code (sxd_from1 M))"
			(named (with 't '(!! blp_typedOpen t) (let ((mem '(Lsyl sx_isList__OTyMem (Lsyl anl anr))))
				`(Lsyl (blp_oneTypePut (ax_mp ws_setSet sx_oCodeOf_set)) (iand (Lsyl sx_isOTy_oCodeOf ,mem) ,(tr '(Lsyl blp_codeC (Lsyl anr anr)) (sym `(Lsyl yod_tyCodeOf ,mem)))))))))

		# --The ops: of the tag 10 of objects, 1 is a cast and 3 compares 2 of them
		(define cast-goal "E. t (sx_isList sxt_OTy t /\\ s = sxd_from1 (yod_ty t))")
		(define (spelt-by not-eq cast) (named `(iand (!! iald a (!! iald b ,not-eq)) (!! iald s (!! iald a (exp ,cast))))))
		(define ten (num 10))
		(theorem F blp_speltOther ((A X class) (hA "xSet A") (hX "xSet X") (hn "~ A = Tb0 (Tb1 u2)")) "T. -> blp_spelt (pr A X)"
			(spelt-by `(La1i (mt ,(fst `(xInjD hA hX ,ten ,(pS (num 3) V V) Lid)) hn)) `(sylc absurd (La1i hn) ,(fst `(xInjD hA hX ,ten ,(pS (num 1) V V) anr)))))
		(theorem F blp_speltOwn ((B X class) (hB "xSet B") (hX "xSet X") (h1 "~ B = u1") (h3 "~ B = Tb1 u1")) "T. -> blp_spelt (pr (Tb0 (Tb1 u2)) (pr B X))"
			(let ((is (λ (k p) (fst `(xInjD hB hX ,(num k) ,two ,(snd `(xInjD ,ten (xSetP hB hX) ,ten ,(pS (num k) V V) ,p)))))))
				(spelt-by `(La1i (mt ,(is 3 'Lid) h3)) `(sylc absurd (La1i h1) ,(is 1 'anr)))))
		(theorem F blp_speltCastOf ((M A class) (hS "xSet (sxd_from1 M)") (hA "xSet A")) "blp_typed M -> blp_spelt (yo_cast (sxd_from1 M) A)"
			(let ((is (λ (k free p) `(xInjD ,(num 1) (xSetP hS hA) ,(num k) ,free ,(snd `(xInjD ,ten (xSetP ,(num 1) (xSetP hS hA)) ,ten (xSetP ,(num k) ,free) ,p))))))
				(spelt-by `(La1i (mt ,(fst (is 3 two 'Lid)) ,(ne 1 3)))
					`(Lmpd (Lsyl (!! blp_typedOpen t) anl) (!! eximd t (exp
						(iand (Lsyl anl anr) ,(tr (sym (fst `(xInjD hS hA ,V ,V ,(snd (is 1 two (from 1 'anr)))))) '(Lsyl sxd_from1Eq (Lsyl anr anr))))))))))

		# --The bodies of the runtime
		(define tags
			'((bConst 0) (oAddr 0) (bAdd 1) (bSub 1) (bEq 1) (bLtu 1) (bZext 1) (bTrunc 1) (bShl 1) (bLshr 1) (bMul 1) (bDivu 1) (bRemu 1) (bLoad 2) (bStore 2) (bRead 4) (bWrite 4) (bMmap 4)
				(oToAny 10 0) (oGet 10 6) (oSet 10 7) (oLoad 10 8) (oStore 10 9)))
		# the words behind the tag of a pair that (xSetP TAG WORDS) proves to be a set
		(define (words p) (caddr p))
		(define (op-set f) (cadr (words (set-of-body `(oDo ,f (oExit 1))))))
		(define (args-of xs) (foldr (λ (x r) `(Lsyl blp_argsMore (iand (La1i ,(bkM-nat x)) ,r))) 'blp_argsNone xs))
		(define (args-set xs) (words (words (set-of-body `(oJump 1 ,xs)))))
		(define (types-of ts)
			(foldr
				(λ (t r)
					`(Lsyl blp_typedMore (iand
						,(cond ((eq? t 'oAny) 'blp_typeAny) ((eq? (car t) 'oBv) `(La1i (ax_mp ,(bkM-nat (cadr t)) blp_typeBv))) (else `(Lsyl blp_typeCode ,(types-of (cadr t)))))
						,r)))
				'blp_typedNone ts))
		(define (types-set ts)
			`(skxFromSet ,(foldr (λ (t r) `(skxConsSet ,(if (and (pair? t) (eq? (car t) 'oCodeOf)) (pS (num 1) (types-set (cadr t))) (type-set t)) ,r)) (num 0) ts)))
		(define (spelt f)
			(let ((set (op-set f)))
				(cond
					((eq? (car f) 'oCast) `(Lsyl (blp_speltCastOf ,(types-set (cadr f)) ,(num (caddr f))) ,(types-of (cadr f))))
					(else (let ((t (cdr (assq (car (if (eq? (car f) 'oB) (cadr f) f)) tags))))
						(if (null? (cdr t)) `(blp_speltOther ,(num (car t)) ,(words set) ,(ne (car t) 10))
							`(blp_speltOwn ,(num (cadr t)) ,(words (words set)) ,(ne (cadr t) 1) ,(ne (cadr t) 3))))))))
		(define (fine k)
			(case (car k)
				((oLet) `(Lsyl (blp_fineLet ,(num (cadr k)) ,(op-set (caddr k)) ,(set-of-body (cadddr k))) (iand (iand (La1i ,(ne (cadr k) 0)) ,(spelt (caddr k))) ,(fine (cadddr k)))))
				((oDo) `(Lsyl (blp_fineDo ,(op-set (cadr k)) ,(set-of-body (caddr k))) ,(fine (caddr k))))
				((oBranch) `(Lsyl (blp_fineBranch ,(num (cadr k)) ,(set-of-body (caddr k)) ,(set-of-body (cadddr k))) (iand ,(fine (caddr k)) ,(fine (cadddr k)))))
				((oJump) `(Lsyl (blp_fineJump ,(num (cadr k)) ,(args-set (caddr k))) ,(args-of (caddr k))))
				((oJumpInd) `(Lsyl (blp_fineJumpInd ,(num (cadr k)) ,(args-set (caddr k))) ,(args-of (caddr k))))
				((oExit) `(blp_fineExit ,(num (cadr k))))
				((oNew) (apply (λ (r b l xs m ys)
					`(Lsyl (blp_fineNew ,(num r) ,(num b) ,(num l) (skxFromSet ,(args-set xs)) ,(num m) ,(args-set ys)) (iand ,(args-of xs) ,(args-of ys)))) (cdr k)))
				(else (error "uprun: this body is not known:" k))))
		(define count (length runtime-code))
		(define (body n) (str "lzb_" (number->string n)))
		(define F (fold (λ (F n) (add-theorem F (symbol "blp_fine_" (number->string n)) '() (str "T. -> blp_fine " (body n)) (fine (cadr (list-ref runtime-code n))))) F (iota 0 1 count)))

		# --Its blocks
		(define sound-row (λ (b) (str "(pr " b #" (pr s k) e. P -> (E. t (sx_isList sxt_OTy t /\ s = sxd_from1 (yod_ty t))) /\ blp_fine k)")))
		(def F local blp_sound ((P B class) (dummy s k t set)) wff (str "A. s A. k " (sound-row "B")))
		(theorem F blp_soundAt ((P B class) (bound s k t set)) (str "blp_sound P B -> " (sound-row "B")) '(Lsyl (!! eal k) (!! eal s)))
		(theorem F blp_soundC ((P A B class)) "A = B -> (blp_sound P A <-> blp_sound P B)" (proof (by congr)))
		(theorem F blp_onlyOneC ((G N V W class) (w set)) "w = W -> ((pr N w e. G <-> w = V) <-> (pr N W e. G <-> W = V))" (proof (by congr)))
		(theorem F blp_onlyOne ((G N V W class) (hW "xSet W")) #"skv_is G N V /\ pr N W e. G -> W = V"
			(named `(Lmpd anr (Lsyl bi1 ,(use-at 'w 'hW '(Lsyl anr anl) '(mpbid (Lsyl blp_onlyOneC anr) anl))))))
		(theorem F blp_soundOf ((P N M K class) (hS "xSet (sxd_from1 M)") (hK "xSet K")) #"skv_is P N (pr (sxd_from1 M) K) /\ (blp_typed M /\ blp_fine K) -> blp_sound P N"
			(let ((is (λ (d) `(xInjD ,V ,V hS hK (Lsyl (blp_onlyOne ,two) (iand ,(from (+ d 1) 'anl) ,(from d 'anr)))))))
				(named `(!! iald s (!! ialda k (iand (Lmpd (Lsyl (!! blp_typedOpen t) ,(from 1 'anr 'anl))
					(!! eximd t (exp (iand (Lsyl anl anr) ,(tr (fst (is 1)) '(Lsyl sxd_from1Eq (Lsyl anr anr))))))) (mpbird (Lsyl blp_fineC ,(snd (is 0))) ,(from 1 'anr 'anr))))))))
		(def F local blp_soundTo ((P N class) (dummy b set)) wff "A. b (paLT b N -> blp_sound P b)")
		(theorem F blp_soundToC ((P M N class)) "M = N -> (blp_soundTo P M <-> blp_soundTo P N)" (proof (by congr)))
		(theorem F blp_sucSame ((A B class)) #"(pNat A /\ pNat B) /\ ms A = ms B -> A = B" (proof (by lia :cert ((0 1)))))
		(theorem F blp_ltLast ((B N class)) #"((pNat B /\ pNat N) /\ paLT B (ms N)) /\ ~ paLT B N -> B = N"
			(let ((nats `(iand ,(from 1 'anl 'anl 'anl) ,(from 1 'anl 'anl 'anr))))
				`(Lmpd (sylc ordSuccBound ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr)) (eord (exp (Lsyl blp_sucSame (iand ,nats anr)))
					(exp (sylc absurd ,(from 1 'anr) (mpbid (sylc ordSucc ,(fst nats) ,(snd nats)) anr)))))))
		(theorem F blp_soundToNone ((P class)) "T. -> blp_soundTo P mz" (named '(!! ialda b (sylc absurd (Lsyl ble_ltNone (Lsyl blp_ltNat (iand (La1i pZeroNat) anr))) anr))))
		(theorem F blp_soundToMore ((P N class)) #"(blp_soundTo P N /\ blp_sound P N) /\ pNat N -> blp_soundTo P (ms N)"
			(named `(!! ialda b (casesd (exp (Lmpd anr (Lsyl (!! eal b) ,(from 1 'anl 'anl 'anl)))) (exp (mpbird (Lsyl blp_soundC (Lsyl blp_ltLast (iand (iand (iand
				(Lsyl blp_ltNat (iand (Lsyl pSuccNat ,(from 1 'anl 'anr)) ,(from 1 'anr))) ,(from 1 'anl 'anr)) ,(from 1 'anr)) anr))) ,(from 1 'anl 'anl 'anr)))))))
		(define (below n) (symbol "blp_soundTo_" (number->string n)))
		(define (has n) `(Lsyl ,(symbol "lzHas_" (number->string n)) (Lsyl ,(if (memq n platform-blocks) 'anr 'anl) anl)))
		(theorem F blp_soundTo_0 ((P class)) "blv_runtime P -> blp_soundTo P mz" '(La1i (ax_mp tru blp_soundToNone)))
		(define F
			(fold
				(λ (F n)
					(let ((block (list-ref runtime-code n)))
						(add-theorem F (below (+ n 1)) '((P class)) (str "blv_runtime P -> blp_soundTo P " (number-text (+ n 1)))
							`(mpbid (La1i (ax_mp ,(bkM-suc n) blp_soundToC)) (Lsyl blp_soundToMore (iand (iand ,(below n)
								(Lsyl (blp_soundOf ,(types-set (car block)) ,(set-of-body (cadr block))) (iand ,(has n) (iand (La1i (ax_mp tru ,(types-of (car block)))) (La1i (ax_mp tru ,(symbol "blp_fine_" (number->string n))))))))
								(La1i ,(bkM-nat n))))))))
				F (iota 0 1 count)))

		# --So it is a program with the class of all fine bodies
		(def F blp_fines ((dummy k set)) class "{k | blp_fine k}")
		(theorem F blp_finesIn ((K class) (hK "xSet K")) "blp_fine K -> K e. blp_fines" (named '(sylc (!! sx_abI k v blp_fineC) (La1i hK) Lid)))
		(theorem F blp_finesOf ((K class)) "K e. blp_fines -> blp_fine K" (named '(!! sx_abE k v blp_fineC)))
		(theorem F blp_finesClosed () "T. -> blp_closed blp_fines"
			(let* ((opened (λ (p) (with 'c '(Lsyl (!! blp_fineOpen c) (Lsyl blp_finesOf anr)) p))) (behind (λ (p) `(Lsyl (blp_finesIn ,V) (Lsyl (blp_finePut ,V) (iand (Lsyl anl anr) ,p)))))
					(in-let '(Lsyl (!! blp_closedLet x f e) anr)) (in-branch '(Lsyl (!! blp_closedBranch x e j) anr)))
				(named `(Lsyl blp_topsClosed ,(parts (opened `(Lsyl (!! blp_closedLists k1 ,V) anr)) (opened `(iand ,(fst in-let) ,(behind (snd in-let)))) (opened (behind '(Lsyl (!! blp_closedDo f e) anr)))
					(opened `(iand ,(behind (fst in-branch)) ,(behind (snd in-branch)))))))))
		(theorem F blp_zeroOn ((A class)) "pNat A -> pAdd mz A = A" (proof (by lia)))
		(theorem F blp_ltC2 ((A B E class)) "A = B -> (paLT A E <-> paLT B E)" (proof (by congr)))
		(theorem F blp_rowLess ((P E class) (bound b x j set)) #"(blv_row P mz E /\ pNat E) /\ pr b x e. P -> paLT b E"
			(named (with 'j `(Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal b) ,(pth 'anl 'anl 'anl))))
				`(mpbird (Lsyl blp_ltC2 ,(tr '(Lsyl anr anr) `(Lsyl blp_zeroOn (Lsyl blp_ltNat (iand ,(from 1 'anl 'anr) (Lsyl anl anr)))))) (Lsyl anl anr)))))
		(theorem F blp_rowBelow ((P E class) (s k set) (bound b x j set)) #"(blv_row P mz E /\ pNat E) /\ pr b (pr s k) e. P -> paLT b E"
			(named `(!! opsUse x (La1i ,two) (Lsyl (!! blp_rowLess b x j) (iand ,(from 1 'anl) (mpbird (Lsyl ble_hasInC anr) ,(from 1 'anr)))))))
		(theorem F pub blp_runtimeProgram ((P class)) "blv_runtime P -> blp_program P blp_fines"
			(named `(iand (La1i (ax_mp tru blp_finesClosed)) (!! iald b (!! iald s (!! ialda k
				(Lsyl (anim2 (blp_finesIn ,V)) (Lmpd anr (Lsyl (!! blp_soundAt s k t) (Lmpd (Lsyl (!! blp_rowBelow b x1 j1) (iand (iand (Lsyl anr anl) (La1i ,(bkM-nat count))) anr)) (Lsyl (!! eal b) (Lsyl ,(below count) anl))))))))))))

		# --With the start too, which has 1 word as its type
		(define start-types '((oBv 64)))
		(define start-is `(xInjD ,V ,V ,(types-set start-types) ,(set-of-body (cadr (list-ref runtime-code 1))) (Lsyl anr anr)))
		(theorem F blp_startedOne ((s k set) (bound t set)) (str #"s = sxd_from1 (sxd_cons (yb_bv u40) mz) /\ k = lzb_1 -> (E. t (sx_isList sxt_OTy t /\ s = sxd_from1 (yod_ty t))) /\ k e. blp_fines")
			(named `(iand
				(Lmpd (La1i (ax_mp (ax_mp tru ,(types-of start-types)) (!! blp_typedOpen t))) (!! eximd t (exp (iand (Lsyl anl anr) ,(tr '(Lsyl anl anl) '(Lsyl sxd_from1Eq (Lsyl anr anr)))))))
				(Lsyl (blp_finesIn ,V) (mpbird (Lsyl blp_fineC anr) (La1i (ax_mp tru blp_fine_1)))))))
		(theorem F pub blp_startedProgram ((P class)) "blv_runtime P -> blp_program (blv_started P) blp_fines"
			(named `(iand (La1i (ax_mp tru blp_finesClosed)) (!! iald b (!! iald s (!! ialda k (Lmpd (Lsyl (bi1i (smSetAt ,V ,two)) anr) (eord
				(exp (Lsyl (!! blp_startedOne t) ,start-is))
				(exp (Lsyl (!! blp_programAt b s k t) (iand (Lsyl blp_runtimeProgram (Lsyl anl anl)) (Lsyl anr anr))))))))))))
	))
