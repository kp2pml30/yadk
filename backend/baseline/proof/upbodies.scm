# A body of rank 1 in the records is one that `blz_shows` has, with a term that is the same body: the induction over the records
(define-library (backend baseline proof upbodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr mp*)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) el-ex)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym text use-at with)
		(only (backend baseline proof upitems) numbered)
		(prefix (only (backend baseline proof bodies) F) backend/baseline/proof/bodies:)
		(prefix (only (backend baseline proof bodied) F) backend/baseline/proof/bodied:)
		(prefix (only (backend baseline proof upends) F) backend/baseline/proof/upends:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/upbodies"))
		(import-unit F backend/baseline/proof/bodies:F)
		(import-unit F backend/baseline/proof/bodied:F)
		(import-unit F backend/baseline/proof/upends:F)
		(define str string-append)
		(define V 'xSetS)
		(define z (num 0))
		(define (sets n) (map (λ (_) V) (iota 0 1 n)))
		(define (opened names first body) (with (car names) first (foldr (λ (x b) (with x 'anr b)) body (cdr names))))
		(define (form-set form arity) (fold (λ (p _) `(ax_mp ws_setSet ,p)) (string->symbol (str "sx_" form "_set")) (iota 0 1 arity)))

		# --The type of what an op gives has a width, or none
		(theorem F blp_wideAny ((T W class)) "T = yo_any -> ble_wide T W"
			(named `(!! ialda m (sylc absurd (La1i ,(ne 2 0)) (Lsyl anl (xInjD ,(num 2) ,z ,z ,V ,(tr (sym 'anl) 'anr)))))))
		(theorem F blp_wideC ((T W class) (w set)) "w = W -> (ble_wide T w <-> ble_wide T W)" (proof (by congr)))
		(theorem F blp_widePut ((T W class) (bound w set) (hW "xSet W")) "ble_wide T W -> E. w ble_wide T w" '(!! xPut w hW (mpbird (Lsyl blp_wideC anr) anl)))
		(theorem F blp_oneOf64 () #"pNat u1 /\ (paLT mz u1 /\ ~ paLT u40 u1)" (proof (by lia)))
		(theorem F blp_widthOne () "blv_width u1" 'blp_oneOf64)
		(define wide "E. w ble_wide T w")
		(theorem F blp_ownWide ((P G F R T class) (x set) (bound w set)) (str "blp_own P G x F R T -> " wide)
			(let ((code (λ (p) `(Lsyl (!! blp_widePut w ,z) (Lsyl ble_wideCode ,p)))) (any (λ (p) `(Lsyl (!! blp_widePut w ,z) (Lsyl blp_wideAny ,p))))
					(size '(Lsyl anr (Lsyl ble_sizeWidth (Lsyl anr anl)))))
				(named `(eori ,(el-ex '(b s k) (code (pth 'anr 'anr 'anr))) (eori (eori ,(el-ex '(a) (any (pth 'anr 'anr 'anr))) ,(any (pth 'anr 'anr)))
					,(el-ex '(a) `(Lsyl (eori (eori
							,(el-ex '(s) (code (pth 'anr 'anr)))
							,(el-ex '(b) `(Lsyl (!! blp_widePut w ,(num 1)) (Lsyl ble_wideAs (iand (iand ,(pth 'anr 'anr 'anr) (La1i blp_widthOne)) ,same)))))
							,(el-ex '(b) `(Lsyl (eori ,(any (pth 'anr 'anr)) ,(el-ex '(k) (with 'n1 `(Lsyl ble_natEx (Lsyl ble_widthNat ,size))
								`(Lsyl (!! blp_widePut w ,V) (Lsyl ble_wideAs (iand (iand ,(from 1 'anr 'anr) ,(snd `(Lsyl ble_sizeWidth ,(from 1 'anl 'anr)))) anr)))))) anr))) anr)))))))
		(define op-row #"((ble_agrees G D /\ blv_isName x) /\ ble_fields R) /\ blv_op P blv_up G x F R T")
		(theorem F blp_opWide ((P G D F R T class) (x set) (bound w set)) (str op-row " -> " wide)
			(named `(Lmpd (Lsyl (!! blp_opRaised s) anr) (eord
				(exp ,(with 's 'anr (opened '(n1 o1 w1) `(Lsyl ble_opMeant (iand (iand ,(from 2 'anl 'anl) (Lsyl blp_fieldsDown (iand ,(from 0 'anr 'anl) ,(from 2 'anl 'anr)))) ,(from 0 'anr 'anr)))
					`(Lsyl (!! blp_widePut w ,V) ,(from 0 'anr 'anr 'anr 'anl 'anr)))))
				(exp (Lsyl (!! blp_ownWide w) anr))))))

		# --What is known of the names behind a value
		(def F blp_typing ((G class) (dummy d set)) wff #"(E. d ble_agrees G d) /\ blp_names G")
		(theorem F blp_typingIs ((G class) (bound d set)) #"blp_typing G -> E. d (ble_agrees G d /\ blp_names G)" (named `(Lmpd anl (!! eximd d (exp (iand anr ,(from 1 'anr)))))))
		(theorem F blp_agreesC ((G D class) (d set)) "d = D -> (ble_agrees G d <-> ble_agrees G D)" (proof (by congr)))
		(theorem F blp_typingPut ((G D class) (bound d set) (hD "xSet D")) #"ble_agrees G D /\ blp_names G -> blp_typing G"
			(named '(iand (Lsyl (!! xPut d hD (mpbird (Lsyl blp_agreesC anr) anl)) anl) anr)))
		(theorem F blp_notZeroC ((a x set)) "a = x -> (~ a = mz <-> ~ x = mz)" (proof (by congr)))
		(theorem F blp_namesSet ((G class) (x t set) (bound a u set)) #"blp_names G /\ ~ x = mz -> blp_names (yb_set G x t)"
			`(!! iald a (!! ialda u (Lmpd (Lsyl (bi1i (smSetAt ,V ,V)) anr) (eord
				(exp (mpbird (Lsyl blp_notZeroC (Lsyl anl anr)) ,(from 1 'anl 'anr)))
				(exp (Lmpd (Lsyl anr anr) (Lsyl (!! eal u) (Lsyl (!! eal a) ,(from 1 'anl 'anl))))))))))
		(theorem F blp_typingSet ((P G F R class) (d x t set))
			#"(((ble_agrees G d /\ blp_names G) /\ (blv_isName x /\ ~ x = mz)) /\ ble_fields R) /\ blv_op P blv_up G x F R t -> blp_typing (yb_set G x t)"
			(let ((names (λ (d) `(iand ,(from d 'anl 'anl 'anl 'anl) ,(from d 'anl 'anl 'anr 'anl)))))
				(named `(Lsyl (!! eex w (blp_typingPut (abp_setSet ,V (xSetP ,V ,V)))) (Lmpd (Lsyl (!! blp_opWide w) (iand (iand ,(names 0) ,(pth 'anl 'anr)) anr))
					(!! eximd w (exp (iand (Lsyl ble_agreesSet (iand (iand ,(names 1) ,same) anr)) (Lsyl blp_namesSet (iand ,(from 1 'anl 'anl 'anl 'anr) ,(from 1 'anl 'anl 'anr 'anr)))))))))))

		# --The bodies `C` of a program: what is in them of names, casts and ends, and the bodies in these
		(def F blp_closed ((C class) (dummy k x f e j set)) wff
			(flat #"(A. k (k e. C -> blp_lists k) /\ A. x A. f A. e (yb_let x f e e. C -> (~ x = mz /\ blp_spelt f) /\ e e. C)) /\
				(A. f A. e (yb_do f e e. C -> e e. C) /\ A. x A. e A. j (yb_branch x e j e. C -> e e. C /\ j e. C))"))
		(theorem F blp_closedListsC ((C K class) (k set)) "k = K -> ((k e. C -> blp_lists k) <-> (K e. C -> blp_lists K))" (proof (by congr)))
		(theorem F blp_closedLists ((C K class) (bound k set) (hK "xSet K")) #"blp_closed C /\ K e. C -> blp_lists K"
			(named `(!! opsUse k (La1i hK) (Lmpd ,(from 1 'anr) (mpbid (Lsyl blp_closedListsC anr) (Lsyl (!! eal k) ,(from 1 'anl 'anl 'anl)))))))
		(define (behind-all names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))
		(theorem F blp_closedLet ((C class) (bound x f e set)) #"blp_closed C /\ yb_let x f e e. C -> (~ x = mz /\ blp_spelt f) /\ e e. C" (named `(Lmpd anr ,(behind-all '(x f e) (pth 'anl 'anl 'anr)))))
		(theorem F blp_closedDo ((C class) (bound f e set)) #"blp_closed C /\ yb_do f e e. C -> e e. C" (named `(Lmpd anr ,(behind-all '(f e) (pth 'anl 'anr 'anl)))))
		(theorem F blp_closedBranch ((C class) (bound x e j set)) #"blp_closed C /\ yb_branch x e j e. C -> e e. C /\ j e. C" (named `(Lmpd anr ,(behind-all '(x e j) (pth 'anl 'anr 'anr)))))

		# --What is told of a body: as `ble_gathers`, for the items of rank 1
		(define gather-row (λ (e x) (str "((((blv_record O (blv_at p t) f " e #" (blv_at q m) /\ pNat p) /\ (ble_full O p " e #" /\ (blp_item f /\ ble_says P f))) /\ (" x " = ble_list O p " e
			#" /\ pr q r e. Fs)) -> pr p (pr (blt_with f " e " " x ") r) e. Fs)")))
		(def F blp_gathers ((O P Fs class) (dummy p t f e q m x r set)) wff (str "A. p A. t A. f A. e A. q A. m A. x A. r " (gather-row "e" "x")))
		(theorem F blp_gather ((O P Fs class) (bound p t f e q m x r set)) (str "blp_gathers O P Fs -> " (gather-row "e" "x"))
			(behind-all '(p t f e q m x r) 'Lid))
		(theorem F blp_bareGatherC ((O P Fs class) (p t f e q m x r set)) (str #"e = mz /\ x = mz -> (" (gather-row "e" "x") " <-> " (gather-row "mz" "mz") ")") (proof (by congr)))
		(theorem F blp_gatherBare ((O P Fs class) (bound p t f q m r set))
			#"(blp_gathers O P Fs /\ ((blv_record O (blv_at p t) f mz (blv_at q m) /\ pNat p) /\ (blp_item f /\ ble_says P f))) /\ pr q r e. Fs -> pr p (pr (blt_with f mz mz) r) e. Fs"
			(named `(Lmpd (iand (iand ,(from 0 'anl 'anr 'anl) (iand (La1i ble_fullNone) ,(from 0 'anl 'anr 'anr))) (iand (La1i (ax_mp (ax_mp tru ble_listNone) Teqcom)) anr))
				(!! opsUse e (La1i ,z) (!! opsUse x (La1i ,z) (mpbid (Lsyl blp_bareGatherC (iand ,(at 2 1) anr)) (Lsyl (!! blp_gather p t f e q m x r) ,(from 2 'anl 'anl))))))))

		# from the octet P on there are items, before those of X, that are a body with the term K
		(define (made r c x) (str "((pr P " r #" e. Fs /\ (sx_isOTerm " c #" /\ yod_term " c #" = K)) /\ A. h blz_shows Rr En (blz_is mz h " r " (pr " c " mz) " x "))"))
		(def F blp_made ((Rr En Fs K P X class) (dummy r c h set)) wff (str "E. r E. c " (made "r" "c" "X")))
		(theorem F blp_madeOpen ((Rr En Fs K P X class) (bound r c h set)) (str "blp_made Rr En Fs K P X -> E. r E. c " (made "r" "c" "X")) 'Lid)
		(theorem F blp_madeC ((Rr En Fs K P X R C class) (r c set) (bound h set)) (str #"r = R /\ c = C -> (" (made "r" "c" "X") " <-> " (made "R" "C" "X") ")") (proof (by congr)))
		(theorem F blp_madeIs ((Rr En Fs K P X R C class) (bound r c h set) (hR "xSet R") (hC "xSet C")) (str (made "R" "C" "X") " -> blp_made Rr En Fs K P X")
			(named `(!! xPut r hR (!! xPut c hC (mpbird (Lsyl (!! blp_madeC h) (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(define (behind q m) (str "((V = blv_at " q " " m #" /\ (pNat " q #" /\ pNat " m #")) /\ A. x (pr " q " x e. Fs -> blp_made Rr En Fs K P x))"))
		(def F blp_behind ((Rr En Fs K V P class) (dummy q m x set)) wff (str "E. q E. m " (behind "q" "m")))
		(theorem F blp_behindOpen ((Rr En Fs K V P class) (bound q m x set)) (str "blp_behind Rr En Fs K V P -> E. q E. m " (behind "q" "m")) 'Lid)
		(theorem F blp_behindC ((Rr En Fs K V P class) (q m a b set) (bound x set)) (str #"a = q /\ b = m -> (" (behind "a" "b") " <-> " (behind "q" "m") ")") (proof (by congr)))
		(theorem F blp_behindIs ((Rr En Fs K V P class) (q m set) (bound a b x set)) (str (behind "q" "m") " -> blp_behind Rr En Fs K V P")
			(named `(!! xPut a ,V (!! xPut b ,V (mpbird (Lsyl (!! blp_behindC x) (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(define starts #"(U = blv_at p t /\ (pNat p /\ pNat t))")
		(def F blp_bodied ((Rr En Fs U K V class) (dummy p t set)) wff (str "A. p A. t (" starts " -> blp_behind Rr En Fs K V p)"))
		(theorem F blp_bodiedAt ((Rr En Fs U K V class) (bound p t set)) (str #"blp_bodied Rr En Fs U K V /\ " starts " -> blp_behind Rr En Fs K V p")
			`(Lmpd anr ,(behind-all '(p t) 'anl)))
		# what is told of all items, or of all `h`, for 1 of them
		(theorem F blp_restC ((Rr En Fs K P Q class) (w x set)) "w = x -> ((pr Q w e. Fs -> blp_made Rr En Fs K P w) <-> (pr Q x e. Fs -> blp_made Rr En Fs K P x))" (proof (by congr)))
		(theorem F blp_restAt ((Rr En Fs K P Q class) (x set) (bound w set)) #"A. w (pr Q w e. Fs -> blp_made Rr En Fs K P w) /\ pr Q x e. Fs -> blp_made Rr En Fs K P x"
			(named `(Lmpd anr ,(use-at 'w V 'anl '(mpbid (Lsyl blp_restC anr) anl)))))
		(define (shown-row h) (str "blz_shows Rr En (blz_is mz " h " R (pr C mz) X)"))
		(theorem F blp_shownC ((Rr En R C X class) (h g set)) (str "g = h -> (" (shown-row "g") " <-> " (shown-row "h") ")") (proof (by congr)))
		(theorem F blp_shownAt ((Rr En R C X class) (h set) (bound g set)) (str "A. g " (shown-row "g") " -> " (shown-row "h")) (named (use-at 'g V 'Lid '(mpbid (Lsyl blp_shownC anr) anl))))
		(define bodied"blp_bodied Rr En Fs ")
		(define given "blp_gathers O P Fs")

		# --The end: 1 the cursor p t1
		(theorem F blp_endAtC ((O P U W G K V class)) "U = W -> (blv_end O P U blv_up G K V <-> blv_end O P W blv_up G K V)" (proof (by congr)))
		(theorem F blp_endListC ((L class) (f e c l k set)) "l = k -> ((l = L -> blz_end f e l c) <-> (k = L -> blz_end f e k c))" (proof (by congr)))
		(theorem F blp_endList ((L class) (f e c k set) (bound l set)) #"A. l (l = L -> blz_end f e l c) /\ k = L -> blz_end f e k c"
			`(Lmpd anr ,(use-at 'l V 'anl '(mpbid (Lsyl blp_endListC anr) anl))))
		(theorem F blp_closesOpen ((O K V class) (p t set) (bound f e c l set))
			(str #"blp_closes O p t V K -> E. f E. e E. c ((blv_record O (blv_at p t) f e V /\ (ble_full O p e /\ blp_item f)) /\ ((sx_isOTerm c /\ yod_term c = K) /\ A. l (l = ble_list O p e -> blz_end f e l c)))") 'Lid)
		(theorem F blp_endBody ((O P Rr En Fs class) (bound u g k v set)) (str "blv_end O P u blv_up g k v /\\ (" given #" /\ (blp_typing g /\ blp_lists k)) -> " bodied "u k v")
			(let ((end (λ (d) `(mpbid (Lsyl blp_endAtC ,(from d 'anr 'anl)) ,(from (+ d 1) 'anl)))) (rec (λ (d) (from d 'anr 'anl 'anl))))
				(named `(!! iald p (!! ialda t1 ,(with 'd `(Lsyl (!! blp_typingIs d) ,(from 1 'anr 'anr 'anl))
					(opened '(f e c) `(Lsyl (!! blp_closesOpen f e c l) (Lsyl blp_endMeant (iand (iand anr ,(from 2 'anr 'anr 'anr)) ,(end 1))))
						(opened '(q m) `(Lsyl ble_cursorOf (iand (mpbird (Lsyl ble_atC ,(from 4 'anr 'anl)) ,(rec 0)) ,(from 4 'anr)))
							`(Lsyl (!! blp_behindIs a1 b1 x) (iand anr (!! ialda x ,(let ((rec (rec 3)))
								(with 'l1 `(Lsyl ble_listSet (iand (Lsyl anr (Lsyl ble_recordFields ,rec)) ,(from 3 'anr 'anl 'anr 'anl)))
									(let ((rec (from 4 'anr 'anl 'anl)) (of (from 4 'anr 'anr)))
										`(Lsyl (!! blp_madeIs r1 c1 h (xSetP (xSetP ,V (xSetP ,V ,V)) ,V) ,V) (iand (iand
											(Lmpd (iand (iand (iand (mpbid (Lsyl ble_toC ,(from 2 'anr 'anl)) ,rec) ,(from 8 'anr 'anr 'anl)) (iand ,(from 4 'anr 'anl 'anr 'anl) (iand ,(from 4 'anr 'anl 'anr 'anr)
													(Lsyl ble_endSaysUp (iand ,rec ,(end 8)))))) (iand anr ,(from 1 'anr)))
												(Lsyl (!! blp_gather p t1 f e q m l1 x) ,(from 9 'anr 'anl)))
											,(fst of)) (!! iald h (Lsyl (blz_showsEnd ,@(sets 6)) (Lsyl blp_endList (iand ,(snd of) anr))))))))))))))))))))

		# --A record without a list, before a body. The context is (its facts /\ its record) /\ what is behind it; then 1 the cursor p t1, 3 the next one z1 s1, 5 the last one q m,
		# 6 the items y, 8 the items r1 of the body c1
		(define (cursors k)
			`(!! iald p (!! ialda t1 ,(opened '(z1 s1) `(Lsyl ble_oneRecord (iand ,(from 1 'anl 'anr) anr))
				(opened '(q m) `(Lsyl (!! blp_behindOpen q m x1) (Lsyl (!! blp_bodiedAt z1 s1) (iand ,(from 3 'anr 'anl) ,(from 0 'anr 'anl 'anl))))
					`(Lsyl (!! blp_behindIs a1 b1 y) (iand ,(from 0 'anr 'anl) (!! ialda y ,k))))))))
		(define (rest-of d) `(Lsyl (!! blp_restAt x1) (iand ,(from (+ d 1) 'anr 'anr) ,(from d 'anr))))
		(define (gathered d ctx says) `(Lsyl blp_gatherBare (iand (iand ,(fst ctx) (iand (iand ,(from (+ d 3) 'anr 'anr) ,(from (+ d 5) 'anr 'anr 'anl)) ,says)) ,(from 0 'anr 'anl 'anl))))
		(define bare-set `(xSetP (xSetP ,V (xSetP ,z ,z)) ,V))
		(define bare-sets (list V V z z V V))
		(define shown '(Lsyl (!! blp_shownAt h1) (Lsyl anr anr)))
		(define record "blv_record O u r mz w")
		(define body-ok (from 0 'anr 'anl 'anr 'anl)) (define body-is (from 0 'anr 'anl 'anr 'anr))
		(theorem F blp_letC3 ((X F K Y G J class)) #"(X = Y /\ F = G) /\ K = J -> yb_let X F K = yb_let Y G J" (proof (by congr)))
		(theorem F blp_doC2 ((F K G J class)) #"F = G /\ K = J -> yb_do F K = yb_do G J" (proof (by congr)))
		(theorem F blp_branchC3 ((X F K Y G J class)) #"(X = Y /\ F = G) /\ K = J -> yb_branch X F K = yb_branch Y G J" (proof (by congr)))
		(theorem F blp_letBody ((O P Rr En Fs class) (bound u g x f k v w r t set))
			(str #"((blv_isName x /\ blv_op P blv_up g x f r t) /\ " record #") /\ ((blp_typing (yb_set g x t) -> " bodied #"w k v) /\ (" given #" /\ (blp_typing g /\ (~ x = mz /\ blp_spelt f)))) -> " bodied "u (yb_let x f k) v")
			(let* ((ctx (λ (d . path) (apply from (cons (+ d 1) (cons 'anl path))))) (more (λ (d . path) (apply from (cons (+ d 1) (cons 'anr path)))))
					(fields (λ (rec) `(Lsyl anl (Lsyl ble_recordFields ,rec)))))
				(named `(!! iald p (!! ialda t1 ,(with 'd `(Lsyl (!! blp_typingIs d) ,(more 0 'anr 'anr 'anl)) (opened '(z1 s1) `(Lsyl ble_oneRecord (iand ,(ctx 1 'anr) ,(from 1 'anr)))
					(opened '(q m) `(Lsyl (!! blp_behindOpen q m x1) (Lsyl (!! blp_bodiedAt z1 s1) (iand (Lmpd
							(Lsyl blp_typingSet (iand (iand (iand ,(from 2 'anr) (iand ,(ctx 3 'anl 'anl) ,(more 3 'anr 'anr 'anr 'anl))) ,(fields (from 0 'anr 'anr))) ,(ctx 3 'anl 'anr))) ,(more 3 'anl))
							,(from 0 'anr 'anl 'anl))))
						`(Lsyl (!! blp_behindIs a1 b1 y) (iand ,(from 0 'anr 'anl) (!! ialda y
							,(opened '(n1 o1) `(Lsyl (!! blp_letMeant n1 o1 ,V ,V) (iand (iand (iand (iand ,(from 5 'anr) (iand ,(ctx 6 'anl 'anl) ,(more 6 'anr 'anr 'anr 'anl))) ,(fields (from 3 'anr 'anr))) ,(more 6 'anr 'anr 'anr 'anr)) ,(ctx 6 'anl 'anr)))
								(opened '(r1 c1) `(Lsyl (!! blp_madeOpen r1 c1 h1) ,(rest-of 2))
									(let ((value (from 2 'anr 'anl)) (op (from 2 'anr 'anr)))
										`(Lsyl (!! blp_madeIs r9 c9 h ,bare-set ,(form-set "oLet" 3)) (iand (iand
											(Lsyl blp_gatherBare (iand (iand ,(more 10 'anr 'anl) (iand (iand ,(from 7 'anr 'anr) ,(from 10 'anr 'anr 'anl))
												(iand (Lsyl blp_opItem (iand (iand (iand ,(from 9 'anr 'anl) ,(ctx 10 'anl 'anl)) ,(fields (from 7 'anr 'anr))) ,(ctx 10 'anl 'anr))) (Lsyl ble_opSaysUp ,(ctx 10 'anl 'anr))))) ,(from 0 'anr 'anl 'anl)))
											(iand ,(mp* 'sx_isOTerm_oLet (pth value 'anr 'anl) (fst op) body-ok)
												,(tr (mp* 'yod_termLet (pth value 'anr 'anl) (fst op) body-ok) `(Lsyl blp_letC3 (iand (iand ,(pth value 'anr 'anr) ,(snd op)) ,body-is)))))
											(!! iald h (Lsyl (blz_showsLet ,@bare-sets ,z ,V ,V ,V) (iand ,shown ,(fst value))))))))))))))))))))
		(theorem F blp_doBody ((O P Rr En Fs class) (bound u g f k v w r set))
			(str #"(blv_do blv_up g f r /\ " record #") /\ (" bodied #"w k v /\ (" given #" /\ blp_typing g)) -> " bodied "u (yb_do f k) v")
			(let ((ctx (λ (d . path) (apply from (cons (+ d 6) path)))) (fields (λ (d) `(Lsyl anl (Lsyl ble_recordFields ,(from (+ d 3) 'anr 'anr))))))
				(named (cursors (with 'd `(Lsyl (!! blp_typingIs d) ,(ctx 0 'anr 'anr 'anr))
					(with 'o1 `(Lsyl (!! blp_doMeant o1 ,V) (iand (iand anr ,(fields 1)) ,(ctx 1 'anl 'anl)))
						(opened '(r1 c1) `(Lsyl (!! blp_madeOpen r1 c1 h1) ,(rest-of 2))
							(let ((op (from 2 'anr)))
								`(Lsyl (!! blp_madeIs r9 c9 h ,bare-set ,(form-set "oDo" 2)) (iand (iand
									,(gathered 4 (ctx 4 'anr 'anr) `(iand (Lsyl blp_doItem (iand (iand ,(from 3 'anr 'anl) ,(fields 4)) ,(ctx 4 'anl 'anl))) (Lsyl ble_doSaysUp ,(ctx 4 'anl 'anl))))
									(iand ,(mp* 'sx_isOTerm_oDo (pth op 'anl 'anr) body-ok)
										,(tr (mp* 'yod_termDo (pth op 'anl 'anr) body-ok) `(Lsyl blp_doC2 (iand ,(snd op) ,body-is)))))
									(!! iald h (Lsyl (blz_showsDo ,@bare-sets ,z ,V ,V) (iand ,shown ,(pth op 'anl 'anl))))))))))))))

		# --A branch: its record, then the 2 arms. No arm has blocks at its end
		(define branch-put "(blv_put (pAdd blv_up (Tb1 (Tb1 u4))) mz mz x mz mz mz)")
		(theorem F blp_numBranch () (str "pAdd blv_up (Tb1 (Tb1 u4)) = " (text 56)) (proof (by lia)))
		(define (branch-is p) (tr p '(La1i (ax_mp blp_numBranch blp_putC))))
		(define no-block
			(let loop ((t '((0 . (2 . 20)) . ((37 . (39 . 57)) . ((83 . (84 . 85)) . (89 . (93 . (95 . 96))))))))
				(if (pair? t) `(eori ,(loop (car t)) ,(loop (cdr t))) `(sylc absurd (La1i ,(ne 56 t)) Lid))))
		(theorem F blp_branchSays ((P F class) (x set)) (str "F = " branch-put " -> ble_says P F")
			(named `(Lsyl (ble_saysPut ,(num 56) ,z ,z ,V ,z ,z ,z) (iand ,(branch-is 'Lid) (La1i (iani ,no-block (sylc absurd (La1i ,(ne 56 79)) Lid)))))))
		(theorem F blp_armC ((Rr En H R U S M class)) "S = mz -> (blz_shows Rr En (blz_is u2 H R (pr U S) M) <-> blz_shows Rr En (blz_is u2 H R (pr U mz) M))" (proof (by congr)))
		(theorem F blp_showsArm ((Rr En class) (h j u m set)) "blz_shows Rr En (blz_is mz h j (pr u mz) m) -> blz_shows Rr En (blz_is u2 h j (pr u mz) m)"
			`(mpbid (La1i (ax_mp (ax_mp tru ble_andNone) blp_armC)) (Lsyl (blz_showsArm ,@(sets 4) ,z ,V ,z) (iand (La1i (ax_mp tru (blz_showsNone ,V ,V))) (iand Lid (La1i tru))))))
		(theorem F blp_bothC ((Rr En H R T S M class)) "S = mz -> (blz_shows Rr En (blz_is mz H R (pr T S) M) <-> blz_shows Rr En (blz_is mz H R (pr T mz) M))" (proof (by congr)))
		(theorem F blp_branchBody ((O P Rr En Fs class) (bound u g x f k j v w t set))
			(str #"((pr x (yb_bv u1) e. g /\ f = " branch-put #") /\ blv_record O u f mz w) /\ (" bodied #"w k t /\ (" bodied #"t j v /\ (" given #" /\ blp_typing g))) -> " bodied "u (yb_branch x k j) v")
			(let ((ctx (λ (d . path) (apply from (cons (+ d 1) path)))))
				(named `(!! iald p (!! ialda t1 ,(opened '(z1 s1) `(Lsyl ble_oneRecord (iand ,(ctx 0 'anl 'anr) anr))
					(opened '(z2 s2) `(Lsyl (!! blp_behindOpen z2 s2 x1) (Lsyl (!! blp_bodiedAt z1 s1) (iand ,(ctx 2 'anr 'anl) ,(from 0 'anr 'anl 'anl))))
						(opened '(q m) `(Lsyl (!! blp_behindOpen q m x1) (Lsyl (!! blp_bodiedAt z2 s2) (iand ,(ctx 4 'anr 'anr 'anl) ,(from 0 'anr 'anl))))
							`(Lsyl (!! blp_behindIs a1 b1 y) (iand ,(from 0 'anr 'anl) (!! ialda y
								,(opened '(r2 c2) `(Lsyl (!! blp_madeOpen r2 c2 h1) ,(rest-of 0))
									(opened '(r1 c1) `(Lsyl (!! blp_madeOpen r1 c1 h1) (Lsyl (!! blp_restAt x1) (iand ,(from 5 'anr 'anr) ,(from 0 'anr 'anl 'anl))))
										(with 'd `(Lsyl (!! blp_typingIs d) ,(ctx 11 'anr 'anr 'anr 'anr)) (with 'n1 `(Lsyl (!! blp_nameAt n1 (xSetP ,z ,(num 1))) (iand anr ,(ctx 12 'anl 'anl 'anl)))
											(let* ((first (from 2 'anr)) (second (from 4 'anr)) (name (from 0 'anr)) (put (ctx 13 'anl 'anl 'anr)) (ok (λ (arm) (pth arm 'anl 'anr 'anl))) (is (λ (arm) (pth arm 'anl 'anr 'anr))))
												`(Lsyl (!! blp_madeIs r9 c9 h ,bare-set ,(form-set "oBranch" 3)) (iand (iand
													(Lsyl blp_gatherBare (iand (iand ,(ctx 13 'anr 'anr 'anr 'anl) (iand (iand ,(from 11 'anr 'anr) ,(from 13 'anr 'anr 'anl))
														(iand (Lsyl (blp_itemPut blm_addSet ,z ,z ,V ,z ,z ,z) (iand ,put ,(numbered 19))) (Lsyl blp_branchSays ,put)))) ,(pth first 'anl 'anl)))
													(iand ,(mp* 'sx_isOTerm_oBranch (pth name 'anl 'anl) (ok first) (ok second))
														,(tr (mp* 'yod_termBranch (pth name 'anl 'anl) (ok first) (ok second)) `(Lsyl blp_branchC3 (iand (iand ,(snd name) ,(is first)) ,(is second))))))
													(!! iald h (mpbid (La1i (ax_mp (ax_mp tru ble_andNone) blp_bothC)) (Lsyl (blz_showsBranch ,@bare-sets ,z ,V ,V ,V ,z ,V) (iand (Lsyl (!! blp_shownAt h1) ,(snd first))
														(iand (Lsyl blp_showsArm (Lsyl (!! blp_shownAt h1) ,(snd second))) (Lsyl (blz_isBranch ,V ,V ,V) (iand ,name ,(branch-is put))))))))))))))))))))))))))

		# --All bodies: a member of the relation is fine if what it needs is
		(define fine-given (str "(" given #" /\ blp_closed C)"))
		(define (ready g k) (str "(blp_typing " g #" /\ " k " e. C)"))
		(define (fine-row y) (str fine-given " -> A. u A. g A. k A. v (" y " = blv_isBody u g k v -> " (ready "g" "k") " -> " bodied "u k v)"))
		(def F local blp_follows ((O P Rr En Fs C class) (dummy y u g k v set)) class (str "{y | " (fine-row "y") "}"))
		(theorem F blp_followsC ((O P Rr En Fs C X class) (y set) (bound u g k v set)) (str "y = X -> ((" (fine-row "y") ") <-> (" (fine-row "X") "))") (proof (by congr)))
		(theorem F blp_followsTellC ((Rr En Fs C U G K V u g k v class))
			(str #"(u = U /\ g = G) /\ (k = K /\ v = V) -> ((" (ready "g" "k") " -> " bodied "u k v) <-> (" (ready "G" "K") " -> " bodied "U K V))") (proof (by congr)))
		(define body-set '(xSetP (xSetP hU hG) (xSetP hK hV)))
		(theorem F blp_followsIn ((O P Rr En Fs C X class) (bound u g k v set)) (str "X e. blp_follows O P Rr En Fs C -> " (fine-row "X")) (named '(!! sx_abE y z (!! blp_followsC u g k v))))
		(theorem F blp_followsE ((O P Rr En Fs C U G K V class) (hU "xSet U") (hG "xSet G") (hK "xSet K") (hV "xSet V"))
			(str "blv_isBody U G K V e. blp_follows O P Rr En Fs C -> " fine-given " -> " (ready "G" "K") " -> " bodied "U K V")
			(named `(exp (!! opsUse u (La1i hU) (!! opsUse g (La1i hG) (!! opsUse k (La1i hK) (!! opsUse v (La1i hV)
				(mpbid (Lsyl blp_followsTellC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) (Lmpd (Lsyl ble_isBodyC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4))))
					,(behind-all '(u g k v) `(Lmpd ,(from 4 'anr) (Lsyl blp_followsIn ,(from 4 'anl)))))))))))))
		(theorem F blp_followsMade ((O P Rr En Fs C U G K V class) (y set) (hU "xSet U") (hG "xSet G") (hK "xSet K") (hV "xSet V"))
			(str "(" fine-given " -> " (ready "G" "K") " -> " bodied #"U K V) /\ y = blv_isBody U G K V -> y ec. blp_follows O P Rr En Fs C")
			(let ((halves `(xInjD (xSetP hU hG) (xSetP hK hV) (xSetP ,V ,V) (xSetP ,V ,V) anr)))
				(named `(sylc sx_elEq anr (sylc (!! sx_abI y1 z1 (!! blp_followsC u g k v)) (La1i ,body-set)
					(exp (!! iald u (!! iald g (!! iald k (!! iald v (exp (mpbid (Lsyl blp_followsTellC
						(iand (Lsyl (xInjD hU hG ,V ,V Lid) (Lsyl anl ,halves)) (Lsyl (xInjD hK hV ,V ,V Lid) (Lsyl anr ,halves))))
						(Lmpd ,(from 1 'anr) ,(from 2 'anl))))))))))))))
		(define (row names k-set y p) (el-ex names `(exp (Lsyl (blp_followsMade ,V ,V ,k-set ,V) (iand (exp (exp ,p)) ,y)))))
		(define eq (from 0 'anl 'anr))
		# within a row the context is ((the row /\ what is known of its bodies) /\ `given`) /\ what is known of g and the term
		(define (know . path) (apply from (append '(2 anl anl) path)))
		(define closed (from 1 'anr 'anr)) (define gathers (from 1 'anr 'anl)) (define known (from 0 'anr 'anl))
		(define (rows i y) (flat (str #"E. u E. g E. k E. v (blv_end O P u blv_up g k v /\ " y #" = blv_isBody u g k v) \/
				E. u E. g E. x E. f E. k E. v E. w E. r E. t ((((blv_isName x /\ blv_op P blv_up g x f r t) /\ blv_record O u r mz w) /\ blv_isBody w (yb_set g x t) k v e. " i #") /\
				" y #" = blv_isBody u g (yb_let x f k) v) \/
				E. u E. g E. f E. k E. v E. w E. r (((blv_do blv_up g f r /\ blv_record O u r mz w) /\ blv_isBody w g k v e. " i #") /\ " y #" = blv_isBody u g (yb_do f k) v) \/
				E. u E. g E. x E. k E. j E. v E. w E. t (((pr x (yb_bv u1) e. g /\
				blv_record O u " branch-put #" mz w) /\ (blv_isBody w g k t e. " i #" /\ blv_isBody t g j v e. " i #")) /\
				" y " = blv_isBody u g (yb_branch x k j) v)")))
		(def F local blp_bodyRow ((O P class) (i y set) (dummy u v w g k j x f r t set)) wff (rows "i" "y"))
		(theorem F blp_bodyRowC ((O P class) (i y j x set)) #"i = j /\ y = x -> (blp_bodyRow O P i y <-> blp_bodyRow O P j x)" (proof (by congr)))
		(theorem F blp_bodyRowAt ((O P class) (i y set)) "iterEdge i y (blv_bodyRule O P blv_up) <-> blp_bodyRow O P i y"
			(named `(!! relationAt i1 y1 (exp (Lsyl blp_bodyRowC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F blp_followsRow ((O P Rr En Fs C class) (i y set) (bound o1 set))
			"blp_bodyRow O P i y -> A. o1 (o1 es. i -> o1 ec. blp_follows O P Rr En Fs C) -> y ec. blp_follows O P Rr En Fs C"
			(let ((fine (λ (g-set p) `(Lmpd ,(from 1 'anr) (Lsyl (blp_followsE ,V ,g-set ,V ,V) (Lsyl (!! ble_inFine o1) (iand ,(from 2 'anr) ,p)))))))
				(named `(eori (eori (eori
					,(row '(u g k v) V eq `(Lsyl blp_endBody (iand ,(know) (iand ,gathers (iand ,known (Lsyl (blp_closedLists ,V) (iand ,closed ,(from 0 'anr 'anr))))))))
					,(row '(u g x f k v w r t) (pS (num 5) V V V) eq (let ((has `(Lsyl blp_closedLet (iand ,closed ,(from 0 'anr 'anr)))))
						`(Lsyl blp_letBody (iand ,(know 'anl) (iand (exp (Lmpd (iand anr (Lsyl ,(snd has) anl)) (Lsyl ,(fine `(abp_setSet ,V (xSetP ,V ,V)) (know 'anr)) anl))) (iand ,gathers (iand ,known ,(fst has)))))))))
					,(row '(u g f k v w r) (pS (num 6) V V) eq
						`(Lsyl blp_doBody (iand ,(know 'anl) (iand (Lmpd (iand ,known (Lsyl blp_closedDo (iand ,closed ,(from 0 'anr 'anr)))) ,(fine V (know 'anr))) (iand ,gathers ,known))))))
					,(row '(u g x k j v w t) (pS (num 7) V V V) eq (let ((has `(Lsyl blp_closedBranch (iand ,closed ,(from 0 'anr 'anr)))))
						`(!! opsUse f (La1i (xSetP blm_addSet (xSetP ,z (xSetP ,z (xSetP ,V (xSetP ,z (xSetP ,z ,z))))))) (Lsyl blp_branchBody (iand
							(iand (iand (Lsyl ,(know 'anl 'anl) anl) anr) (mpbird (Lsyl ble_recPutC anr) (Lsyl ,(know 'anl 'anr) anl)))
							(iand (Lsyl (Lmpd (iand ,known ,(fst has)) ,(fine V (know 'anr 'anl))) anl) (iand (Lsyl (Lmpd (iand ,known ,(snd has)) ,(fine V (know 'anr 'anr))) anl) (Lsyl (iand ,gathers ,known) anl))))))))))))
		(theorem F blp_followsAll ((O P Rr En Fs C X class)) "sx_ind (blv_bodyRule O P blv_up) X -> X e. blp_follows O P Rr En Fs C"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! blp_followsRow o1) (bi1i blp_bodyRowAt))))))
		(theorem F pub blp_bodyMeant ((O P Rr En Fs C U G K V class) (hU "xSet U") (hG "xSet G") (hK "xSet K") (hV "xSet V"))
			(str "(" fine-given #" /\ sx_ind (blv_bodyRule O P blv_up) (blv_isBody U G K V)) /\ " (ready "G" "K") " -> " bodied "U K V")
			`(Lmpd anr (Lmpd ,(pth 'anl 'anl) (Lsyl (blp_followsE hU hG hK hV) (Lsyl blp_followsAll ,(pth 'anl 'anr))))))
	))
