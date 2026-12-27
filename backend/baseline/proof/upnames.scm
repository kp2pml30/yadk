# The words of a list in the records of rank 1 are the names of the arguments, as the lists of the program's terms have them
(define-library (backend baseline proof upnames)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym with use-at)
		(prefix (only (bootstrap sx-compiler bridge srcv) F) bootstrap/sx-compiler/bridge/srcv:)
		(prefix (only (backend amd64-bootstrap proof sx len) F) backend/amd64-bootstrap/proof/sx/len:)
		(prefix (only (backend collector proof chained) F) backend/collector/proof/chained:)
		(prefix (only (backend baseline proof closed) F) backend/baseline/proof/closed:)
		(prefix (only (backend baseline proof uplists) F) backend/baseline/proof/uplists:)
		(prefix (only (backend baseline proof upops) F) backend/baseline/proof/upops:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/upnames"))
		(import-unit F backend/amd64-bootstrap/proof/sx/len:F)
		(import-unit F backend/collector/proof/chained:F)
		(import-unit F backend/baseline/proof/closed:F)
		(import-unit F backend/baseline/proof/uplists:F)
		(import-unit F backend/baseline/proof/upops:F)
		(define str string-append)
		(define V 'xSetS)
		(define env #"(ble_agrees G D /\ blp_names G)")

		# --The names S are the E words X, each by its position
		(define (listed-row k w) (str "(pr " k " " w " e. X /\\ blz_isName " w ")"))
		(def F blp_listing ((E X S class) (dummy k w set)) wff
			(str #"(sx_isList sxt_Nat S /\ natv (list_len S) = E) /\ A. k A. w (pr k w e. sxd_nats S -> " (listed-row "k" "w") ")"))
		(theorem F blp_listedC ((X K W class) (k w set)) (str #"k = K /\ w = W -> (" (listed-row "k" "w") " <-> " (listed-row "K" "W") ")") (proof (by congr)))
		(theorem F blp_listingAt ((E X S K W class) (bound k w set) (hK "xSet K") (hW "xSet W")) (str #"blp_listing E X S /\ pr K W e. sxd_nats S -> " (listed-row "K" "W"))
			(named `(!! opsUse k (La1i hK) (!! opsUse w (La1i hW) (mpbid (Lsyl blp_listedC (iand ,(at 2 1) ,(at 2 2)))
				(Lmpd (mpbird (Lsyl blp_inC (iand ,(at 2 1) (iand ,(at 2 2) ,same))) ,(from 2 'anr)) (Lsyl (!! eal w) (Lsyl (!! eal k) ,(from 2 'anl 'anr)))))))))
		(theorem F blp_isNameC ((A B class)) "A = B -> (blz_isName A <-> blz_isName B)" (proof (by congr)))
		(theorem F blp_areNamesC ((X Y class)) "X = Y -> (blz_areNames X <-> blz_areNames Y)" (proof (by congr)))
		(theorem F blp_wordOne2 ((O P J X Y class)) #"blv_word O P J X /\ blv_word O P J Y -> X = Y" '(sylc abp_loadUniq anl anr))
		(theorem F blp_listedAre ((O P E S class) (bound j w v set)) "blp_listing E (ble_list O P E) S -> blz_areNames (ble_list O P E)"
			(let* ((row (λ (p) `(mpbid (La1i ble_listIn) ,p))) (here (row 'anr)) (j-nat (fst (fst here))) (at `(Lsyl (!! blp_listingAt k1 w1 ,V ,V) (iand ,(from 2) anr))))
				(named `(!! iald j (!! ialda w (iand ,j-nat ,(with 'v
					`(Lmpd (iand ,j-nat (mpbird (Lsyl blp_ltC (iand ,same ,(from 1 'anl 'anr))) ,(snd (fst here)))) (Lsyl (!! blp_natsThere j v) (Lsyl blp_natsOf ,(from 1 'anl 'anl))))
					`(mpbird (Lsyl blp_isNameC (Lsyl blp_wordOne2 (iand ,(snd (row (from 1 'anr))) ,(snd (row (fst at)))))) ,(snd at)))))))))
		(theorem F pub blp_namesOf ((O P E S L class)) #"L = ble_list O P E /\ blp_listing E (ble_list O P E) S -> blz_names E L S"
			(let* ((at `(Lsyl (!! blp_natsEachAt x c ,V) (iand (Lsyl blp_natsOf ,(from 1 'anr 'anl 'anl)) anr)))
					(in `(Lsyl (!! blp_listingAt k w sxd_natvSet sxd_natvSet) (iand ,(from 1 'anr) ,(pth at 'anr 'anr)))))
				(named `(iand (iand (Lsyl anl anr) (!! iald b (!! iald x (!! ialda c
					(iand (mpbird (Lsyl ble_inSame ,(from 1 'anl)) ,(fst in)) (iand (Lsyl sx_isNat_elE ,(pth at 'anr 'anl)) ,(snd in))))))) (mpbird (Lsyl blp_areNamesC anl) (Lsyl (!! blp_listedAre j w v) anr))))))
		(theorem F pub blp_listFull ((O P E S class)) "blp_listing E (ble_list O P E) S -> ble_full O P E"
			(named `(!! ialda k (Lmpd (Lmpd (iand ,(from 0 'anr 'anl) (mpbird (Lsyl blp_ltC (iand ,same ,(from 0 'anl 'anl 'anr))) ,(from 0 'anr 'anr)))
					(Lsyl (!! blp_natsThere k w) (Lsyl blp_natsOf ,(from 0 'anl 'anl 'anl))))
				(!! eximd w (exp (Lsyl anr (Lsyl (bi1i ble_listIn) (Lsyl anl (Lsyl (!! blp_listingAt k1 w1 ,V ,V) (iand ,(from 1 'anl) anr)))))))))))

		# --Positions 1 higher
		(theorem F blp_msSet ((K class) (hK "xSet K")) "xSet (ms K)" (of-names '((i hK)) '(ex x (= x (ms i))) '(!! eximi x Lid obl_msSet)))
		(theorem F blp_msInj ((J K class)) #"(pNat J /\ pNat K) /\ ms J = ms K -> K = J" (proof (by lia :cert ((0 -1)))))
		(def F local blp_places ((M class) (dummy j w set)) wff "A. j A. w (pr j w e. M -> pNat j)")
		(theorem F blp_upTo ((M K W class) (bound i j w set) (hK "xSet K") (hW "xSet W")) #"(blp_places M /\ pNat K) /\ pr (ms K) W e. sxd_from1 M -> pr K W e. M"
			(named `(!! opsUse i (La1i (blp_msSet hK)) (!! opsUse w (La1i hW)
				,(with 'j `(Lsyl (bi1i (!! sxd_from1At j)) (mpbird (Lsyl blp_inC (iand ,(at 2 1) (iand ,(at 2 2) ,same))) ,(from 2 'anr)))
					`(mpbird (Lsyl blp_inC (iand (Lsyl blp_msInj (iand (iand (Lmpd (Lsyl anr anr) (Lsyl (!! eal w) (Lsyl (!! eal j) ,(from 3 'anl 'anl)))) ,(from 3 'anl 'anr))
							,(tr (sym (fst 'anr)) (at 3 1)))) (iand ,(sym (at 3 2)) ,same)))
						(Lsyl anr anr)))))))
		(theorem F blp_upOf ((M K W class) (bound i j w set) (hK "xSet K") (hW "xSet W")) "pr K W e. M -> pr (ms K) W e. sxd_from1 M"
			(named `(!! opsUse j (La1i hK) (!! opsUse w (La1i hW) (!! opsUse i (La1i (! obl_msSet j)) (mpbid (Lsyl blp_inC (iand ,(tr 'anr `(Lsyl Tsuceq ,(at 3 1))) (iand ,(at 3 2) ,same)))
				(Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand anr (mpbird (Lsyl blp_inC (iand ,(at 3 1) (iand ,(at 3 2) ,same))) ,(up 3)))))))))))
		(theorem F blp_upAt ((M K W class) (hK "xSet K") (hW "xSet W")) #"blp_places M /\ pNat K -> (pr (ms K) W e. sxd_from1 M <-> pr K W e. M)"
			(named '(ibid (exp (!! blp_upTo i j w hK hW)) (a1i (!! blp_upOf i j w hK hW)))))
		(theorem F blp_placesNats ((S class)) "sx_isList sxt_Nat S -> blp_places (sxd_nats S)"
			(named '(!! iald j (!! ialda w (Lsyl anl (Lmpd anr (Lsyl (!! blp_natsAbove j w) (Lsyl blp_natsOf anl))))))))
		(theorem F blp_placesUp ((M class)) "blp_places M -> blp_places (sxd_from1 M)"
			(named `(!! iald j (!! ialda w ,(with 'i '(Lsyl (bi1i (!! sxd_from1At i)) anr)
				`(mpbird (Lsyl blp_natC (Lsyl anl anr)) (Lsyl pSuccNat (Lmpd (Lsyl anr anr) (Lsyl (!! eal w) (Lsyl (!! eal i) ,(from 1 'anl)))))))))))

		# --The arguments A of a term with the names S, whose positions are J higher
		(define (moved-row k w) (str "(pNat " k " -> (pr (pAdd J " k ") " w " e. A <-> pr " k " " w " e. sxd_nats S))"))
		(def F blp_moved ((A J S class) (dummy k w set)) wff (str #"sx_isList sxt_Nat S /\ A. k A. w " (moved-row "k" "w")))
		(theorem F blp_movedRowC ((A J S K W class) (k w set)) (str #"k = K /\ w = W -> (" (moved-row "k" "w") " <-> " (moved-row "K" "W") ")") (proof (by congr)))
		(theorem F blp_movedAt ((A J S K W class) (bound k w set) (hK "xSet K") (hW "xSet W")) #"blp_moved A J S /\ pNat K -> (pr (pAdd J K) W e. A <-> pr K W e. sxd_nats S)"
			(named `(!! opsUse k (La1i hK) (!! opsUse w (La1i hW)
				(Lmpd ,(from 2 'anr) (mpbid (Lsyl blp_movedRowC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! eal w) (Lsyl (!! eal k) ,(from 2 'anl 'anr)))))))))
		(theorem F blp_oneOn ((K class)) "pNat K -> pAdd u1 K = ms K" (proof (by lia)))
		(theorem F blp_twoOn ((K class)) "pNat K -> pAdd u2 K = ms (ms K)" (proof (by lia)))
		(theorem F blp_argsIs ((S class)) "yod_args S = sxd_from1 (sxd_nats S)" 'mEqId)
		(theorem F blp_argsUp ((S class)) "sxd_from1 (yod_args S) = sxd_from1 (sxd_from1 (sxd_nats S))" 'mEqId)
		(define places '(Lsyl blp_placesNats (Lsyl anl anl)))
		(theorem F pub blp_movedOne ((A S class)) #"sx_isList sxt_Nat S /\ A = yod_args S -> blp_moved A u1 S"
			(named `(iand anl (!! iald k (!! iald w (exp (bitrd (Lsyl blp_inC (iand (Lsyl blp_oneOn anr) (iand ,same ,(tr (from 1 'anr) '(La1i blp_argsIs)))))
				(Lsyl (blp_upAt ,V ,V) (iand ,places anr)))))))))
		(theorem F pub blp_movedTwo ((A S class)) #"sx_isList sxt_Nat S /\ A = sxd_from1 (yod_args S) -> blp_moved A u2 S"
			(named `(iand anl (!! iald k (!! iald w (exp (bitrd (Lsyl blp_inC (iand (Lsyl blp_twoOn anr) (iand ,same ,(tr (from 1 'anr) '(La1i blp_argsUp)))))
				(bitrd (Lsyl (blp_upAt (blp_msSet ,V) ,V) (iand (Lsyl blp_placesUp ,places) (Lsyl pSuccNat anr))) (Lsyl (blp_upAt ,V ,V) (iand ,places anr))))))))))

		# --They are as many as the words
		(theorem F blp_natCancel ((J K L class)) #"((pNat J /\ pNat K) /\ pNat L) /\ pAdd J K = pAdd J L -> K = L" (proof (by lia :cert ((0 1)))))
		(theorem F blp_notSelf ((K class)) "pNat K -> ~ paLT K K" (proof (by lia)))
		(theorem F blp_ltNat ((E class) (k set)) #"pNat E /\ paLT k E -> pNat k" '(Lsyl lzUnderNat (iand anl (Lsyl lzUnderNext anr))))
		(theorem F blp_rowInside ((A J E K W class) (bound i k w set) (hK "xSet K") (hW "xSet W")) #"((blv_row A J E /\ (pNat J /\ pNat E)) /\ pNat K) /\ pr (pAdd J K) W e. A -> paLT K E"
			(named `(!! opsUse i (La1i blm_addSet) (!! opsUse w (La1i hW)
				,(with 'k `(Lmpd (mpbird (Lsyl blp_inC (iand ,(at 2 1) (iand ,(at 2 2) ,same))) ,(from 2 'anr)) (Lsyl (!! eal w) (Lsyl (!! eal i) ,(from 2 'anl 'anl 'anl 'anl))))
					`(mpbird (Lsyl blp_ltC (iand (Lsyl blp_natCancel (iand (iand (iand ,(from 3 'anl 'anl 'anr 'anl) ,(from 3 'anl 'anr)) (Lsyl blp_ltNat (iand ,(from 3 'anl 'anl 'anr 'anr) (Lsyl anl anr))))
							,(tr (sym (at 3 1)) '(Lsyl anr anr)))) ,same))
						(Lsyl anl anr)))))))
		(theorem F blp_oneC ((A I class) (w x t set)) #"w = x -> ((pr I w e. A <-> w = t) <-> (pr I x e. A <-> x = t))" (proof (by congr)))
		(theorem F blp_oneAt ((A I class) (x t set) (bound w set)) "A. w (pr I w e. A <-> w = t) -> (pr I x e. A <-> x = t)"
			(named (use-at 'w V 'Lid '(mpbid (Lsyl blp_oneC anr) anl))))
		(theorem F blp_rowOne ((A J E class) (x w set) (bound k t v set)) #"(blv_row A J E /\ paLT k E) /\ (pr (pAdd J k) x e. A /\ pr (pAdd J k) w e. A) -> x = w"
			(let ((is (λ (side) `(mpbid (Lsyl (!! blp_oneAt v) anr) ,(from 1 'anr side)))))
				(named (with 't `(Lmpd ,(from 0 'anl 'anr) (Lsyl (!! eal k) ,(from 0 'anl 'anl 'anr))) (tr (is 'anl) (sym (is 'anr)))))))
		(theorem F blp_rowSizeC ((A J E e class)) "e = E -> (blv_row A J e <-> blv_row A J E)" (proof (by congr)))
		(theorem F blp_sizeSame ((A J S class) (bound l e t w set)) #"((blp_moved A J S /\ blv_row A J e) /\ (pNat J /\ pNat e)) /\ l = natv (list_len S) -> l = e"
			(let* ((moved (λ (d) (from d 'anl 'anl 'anl))) (row (λ (d) (from d 'anl 'anl 'anr))) (nats (λ (d) (from d 'anl 'anr))) (nat-e (λ (d) (from d 'anl 'anr 'anr)))
					(lists (λ (d) `(Lsyl blp_natsOf (Lsyl anl ,(moved d))))) (size (λ (d) (from d 'anr)))
					(nat-l (λ (d) `(mpbird (Lsyl blp_natC ,(size d)) (Lsyl natvNat (sylc list_lenTy (Lsyl anl ,(moved d)) (La1i sxt_NatSized))))))
					(never (λ (nat self) `(casesd (exp (sylc absurd (Lsyl blp_notSelf ,nat) ,self)) (exp anr)))))
				(named `(Lsyl lzEqual (iand (iand ,(nat-l 0) ,(nat-e 0)) (iand
					,(never (nat-l 1) (with 't `(Lsyl (!! ble_rowHas l t w) (iand ,(row 1) anr))
						`(mpbird (Lsyl blp_ltC (iand ,same ,(size 2))) (Lsyl anr (Lmpd (mpbid (Lsyl (!! blp_movedAt k1 w1 ,V ,V) (iand ,(moved 2) ,(nat-l 2))) anr) (Lsyl (!! blp_natsAbove l t) ,(lists 2)))))))
					,(never (nat-e 1) (with 'w `(Lmpd (iand ,(nat-e 1) (mpbid (Lsyl blp_ltC (iand ,same ,(size 1))) anr)) (Lsyl (!! blp_natsThere e w) ,(lists 1)))
						`(Lsyl (!! blp_rowInside i1 k1 w1 ,V ,V) (iand (iand (iand ,(row 2) ,(nats 2)) ,(nat-e 2)) (mpbird (Lsyl (!! blp_movedAt k1 w1 ,V ,V) (iand ,(moved 2) ,(nat-e 2))) anr)))))))))))
		(theorem F blp_movedLen ((A J E S class) (bound e l set)) #"(blp_moved A J S /\ blv_row A J E) /\ (pNat J /\ pNat E) -> natv (list_len S) = E"
			(named `(!! opsUse e (Lsyl ble_natSet ,(from 0 'anr 'anr)) (!! opsUse l (La1i sxd_natvSet)
				,(tr (sym 'anr) `(Lsyl (!! blp_sizeSame l e t w) (iand (iand (iand ,(from 2 'anl 'anl) (mpbird (Lsyl blp_rowSizeC ,(at 2 1)) ,(from 2 'anl 'anr)))
					(iand ,(from 2 'anr 'anl) (mpbird (Lsyl blp_natC ,(at 2 1)) ,(from 2 'anr 'anr)))) anr)) (at 2 1))))))

		# --The word of 1 of them, and its name
		(theorem F blp_wordC ((O P J class) (x w set)) "x = w -> (blv_word O P J x <-> blv_word O P J w)" (proof (by congr)))
		(theorem F blp_namesRow ((O U F A J E class)) "blv_names O U F A J E -> blv_row A J E" (named 'anl))
		(theorem F blp_movedList ((A J S class)) "blp_moved A J S -> sx_isList sxt_Nat S" (named 'anl))
		(theorem F blp_goesNat ((G A Z M class)) "blv_goes G A Z M -> pNat M" (named '(Lsyl anl (Lsyl anl anl))))
		(theorem F blp_namesAt ((O U F A J E class) (bound k x set)) #"blv_names O U F A J E /\ paLT k E -> E. x (blv_item O U (pAdd F k) x /\ pr (pAdd J k) x e. A)"
			'(Lmpd anr (Lsyl (!! eal k) (Lsyl anr anl))))
		(theorem F blp_movedWord ((O A J E F S class) (p t set) (bound k w set))
			#"((blp_moved A J S /\ (pNat J /\ pNat E)) /\ blv_names O (blv_at p t) F A J E) /\ pr k w e. sxd_nats S -> (pNat k /\ paLT k E) /\ (blv_word O p (pAdd u8 (pAdd F k)) w /\ pr (pAdd J k) w e. A)"
			(let* ((nat-k `(Lsyl anl (Lmpd anr (Lsyl (!! blp_natsAbove k w) (Lsyl blp_natsOf ,(from 0 'anl 'anl 'anl 'anl))))))
					(in `(mpbird (Lsyl (!! blp_movedAt k1 w1 ,V ,V) (iand ,(from 0 'anl 'anl 'anl) ,nat-k)) anr))
					(below `(Lsyl (!! blp_rowInside i1 k1 w1 ,V ,V) (iand (iand (iand ,(from 0 'anl 'anr 'anl) ,(from 0 'anl 'anl 'anr)) ,nat-k) ,in)))
					# the context with these, and then the word x
					(known (λ (d) (from d 'anr))))
				(named `(Lsyl ,(with 'x `(Lsyl (!! blp_namesAt k x) (iand ,(from 0 'anl 'anl 'anr) (Lsyl anr ,(known 0))))
						`(iand (iand (Lsyl anl (Lsyl anl ,(known 1))) (Lsyl anr ,(known 1))) (iand
							(mpbid (Lsyl blp_wordC (Lsyl (!! blp_rowOne k t1 v1) (iand (iand (Lsyl blp_namesRow ,(from 1 'anl 'anl 'anr)) (Lsyl anr ,(known 1))) (iand (Lsyl anr anr) (Lsyl anr (Lsyl anl ,(known 1)))))))
								(Lsyl ble_itemAt (Lsyl anl anr)))
							(Lsyl anr (Lsyl anl ,(known 1))))))
					(iand Lid (iand (iand ,nat-k ,in) ,below))))))
		(theorem F blp_nameIn ((A class)) #"blv_isName A /\ ~ A = mz -> blz_isName A" `(iand ,(pth 'anl 'anl) (iand anr (Lsyl blp_nameLia anl))))
		(theorem F blp_goesSet ((G D A Z M class) (bound k x t w set))
			(str "(" env #" /\ blv_goes G A Z M) /\ ((pNat k /\ paLT k M) /\ pr (pAdd u1 k) x e. A) -> blz_isName x")
			(let ((plain (λ (d) `(iand (iand ,(from d 'anl 'anl 'anl) ,(from d 'anl 'anr)) ,(from d 'anr)))))
				(named `(Lsyl blp_nameIn (iand (Lsyl (!! ble_argName k t1 w1 x) ,(plain 0))
					,(with 't `(Lsyl (!! ble_rowHas k t w) (iand ,(from 0 'anl 'anr 'anl 'anr) ,(from 0 'anr 'anl 'anr)))
						`(Lmpd (Lsyl ble_goesAt (iand (iand ,(from 1 'anl 'anr) (sylc pAddNat (La1i ,(bkM-nat 1)) ,(from 1 'anr 'anl 'anl))) (iand ,(from 1 'anr 'anr) anr)))
							(Lsyl (!! eal t) (Lsyl (!! eal x) ,(from 1 'anl 'anl 'anr))))))))))
		(theorem F blp_goesC ((Q M A class) (k x set)) #"k = Q -> ((pNat k /\ paLT k M) /\ pr (pAdd u1 k) x e. A <-> (pNat Q /\ paLT Q M) /\ pr (pAdd u1 Q) x e. A)" (proof (by congr)))
		(theorem F blp_goesName ((G D A Z M Q class) (bound k x set) (hQ "xSet Q"))
			(str "(" env #" /\ blv_goes G A Z M) /\ ((pNat Q /\ paLT Q M) /\ pr (pAdd u1 Q) x e. A) -> blz_isName x")
			(named `(!! opsUse k (La1i hQ) (Lsyl (!! blp_goesSet k x t w) (iand ,(from 1 'anl) (mpbird (Lsyl blp_goesC anr) ,(from 1 'anr)))))))

		# --The list of a jump
		(define names "blv_names O (blv_at p t) ")
		(theorem F pub blp_jumpListing ((O G D A Z E S class) (p t set)) (flat (str "((" env #" /\ blv_goes G A Z E) /\ blp_moved A u1 S) /\ " names "mz A u1 E -> blp_listing E (ble_list O p E) S"))
			(let* ((goes (λ (d) (from d 'anl 'anl 'anr))) (moved (λ (d) (from d 'anl 'anr))) (sizes (λ (d) `(iand (La1i ,(bkM-nat 1)) (Lsyl blp_goesNat ,(goes d)))))
					(w `(Lsyl (!! blp_movedWord k w1) (iand (iand (iand ,(moved 1) ,(sizes 1)) ,(from 1 'anr)) anr))))
				(named `(iand (iand (Lsyl blp_movedList ,(moved 0)) (Lsyl (!! blp_movedLen e1 l1) (iand (iand ,(moved 0) (Lsyl blp_namesRow ,(from 0 'anr))) ,(sizes 0)))) (!! iald k (!! ialda w1
					(iand (mpbird (La1i ble_listIn) (iand ,(fst w) (mpbid (Lsyl ble_placeC (Dadd01 ,(pth w 'anl 'anl))) ,(pth w 'anr 'anl))))
						(Lsyl (!! blp_goesName k2 w1 ,V) (iand (iand ,(from 1 'anl 'anl 'anl) ,(goes 1)) (iand ,(fst w) ,(pth w 'anr 'anr)))))))))))

		# --That of a new object: the names S of 1 block, from its 2nd parameter on, then T of the other
		(theorem F blp_ltLeft ((K E M class)) #"((pNat K /\ pNat E) /\ pNat M) /\ paLT K E -> paLT K (pAdd E M)" (proof (by lia :cert ((0 1)))))
		(theorem F blp_ltRight ((J E M class)) #"((pNat J /\ pNat E) /\ pNat M) /\ paLT J M -> paLT (pAdd E J) (pAdd E M)" (proof (by lia :cert ((0 1)))))
		(theorem F blp_ltUp ((K E class)) #"(pNat K /\ pNat E) /\ paLT K E -> paLT (ms K) (ms E)" (proof (by lia :cert ((0 1)))))
		(theorem F blp_secondIs ((K class)) "pNat K -> pAdd u2 K = pAdd u1 (ms K)" (proof (by lia)))
		(theorem F pub blp_newListing ((O G D A C Y Z E M S T class) (p t set))
			(flat (str "(((" env #" /\ pNat E) /\ (blv_goes G A Z (ms E) /\ blp_moved A u2 S)) /\ (blv_goes G C Y M /\ blp_moved C u1 T)) /\ (" names #"mz A u2 E /\ " names #"E C u1 M) ->
				blp_listing (pAdd E M) (ble_list O p (pAdd E M)) (list_append S T)"))
			(let* ((env-at (λ (d) (from d 'anl 'anl 'anl 'anl))) (nat-e (λ (d) (from d 'anl 'anl 'anl 'anr))) (goes-a (λ (d) (from d 'anl 'anl 'anr 'anl))) (moved-a (λ (d) (from d 'anl 'anl 'anr 'anr)))
					(goes-c (λ (d) (from d 'anl 'anr 'anl))) (moved-c (λ (d) (from d 'anl 'anr 'anr))) (names-a (λ (d) (from d 'anr 'anl))) (names-c (λ (d) (from d 'anr 'anr)))
					(nat-m (λ (d) `(Lsyl blp_goesNat ,(goes-c d))))(sizes-a (λ (d) `(iand (La1i ,(bkM-nat 2)) ,(nat-e d)))) (sizes-c (λ (d) `(iand (La1i ,(bkM-nat 1)) ,(nat-m d))))
					(lists (λ (d) (list `(Lsyl blp_movedList ,(moved-a d)) `(Lsyl blp_movedList ,(moved-c d)))))
					(len-a (λ (d) `(Lsyl (!! blp_movedLen e1 l1) (iand (iand ,(moved-a d) (Lsyl blp_namesRow ,(names-a d))) ,(sizes-a d))))) (len-c (λ (d) `(Lsyl (!! blp_movedLen e1 l1) (iand (iand ,(moved-c d) (Lsyl blp_namesRow ,(names-c d))) ,(sizes-c d)))))
					(first `(Lsyl (!! blp_movedWord k w) (iand (iand (iand ,(moved-a 2) ,(sizes-a 2)) ,(names-a 2)) anr))) (nat-k (pth first 'anl 'anl))
					(second `(Lsyl (!! blp_movedWord j w) (iand (iand (iand ,(moved-c 3) ,(sizes-c 3)) ,(names-c 3)) (Lsyl anr anr)))) (nat-j (pth second 'anl 'anl))
					(k-is (tr '(Lsyl anr (Lsyl anl anr)) `(sylc pAddEq ,(len-a 3) ,same))))
				(named `(iand (iand (sxn_syl3 list_appendTy ,@(lists 0) (La1i sxt_NatSized)) ,(tr `(sylc abs_lenAppV ,@(lists 0)) `(sylc pAddEq ,(len-a 0) ,(len-c 0))))
					(!! iald k (!! ialda w (Lmpd (Lsyl (bi1i (!! cgx_joinAt j ,V ,V)) (mpbid (Lsyl (obl_sameAt ,V ,V) (Lsyl cgx_natsJoin (iand ,@(lists 1)))) anr)) (eord
						(exp (iand
							(mpbird (La1i ble_listIn) (iand (iand ,nat-k (Lsyl blp_ltLeft (iand (iand (iand ,nat-k ,(nat-e 2)) ,(nat-m 2)) ,(pth first 'anl 'anr))))
								(mpbid (Lsyl ble_placeC (Dadd01 ,nat-k)) ,(pth first 'anr 'anl))))
							(Lsyl (!! blp_goesName k2 w obl_msSet) (iand (iand ,(env-at 2) ,(goes-a 2)) (iand (iand (Lsyl pSuccNat ,nat-k) (Lsyl blp_ltUp (iand (iand ,nat-k ,(nat-e 2)) ,(pth first 'anl 'anr))))
								(mpbid (Lsyl blp_inC (iand (Lsyl blp_secondIs ,nat-k) (iand ,same ,same))) ,(pth first 'anr 'anr)))))))
						(exp ,(with 'j 'anr `(iand
							(mpbird (La1i ble_listIn) (iand
								(iand (mpbird (Lsyl blp_natC ,k-is) (sylc pAddNat ,(nat-e 3) ,nat-j)) (mpbird (Lsyl blp_ltC (iand ,k-is ,same)) (Lsyl blp_ltRight (iand (iand (iand ,nat-j ,(nat-e 3)) ,(nat-m 3)) ,(pth second 'anl 'anr)))))
								(mpbird (Lsyl ble_placeC ,k-is) ,(pth second 'anr 'anl))))
							(Lsyl (!! blp_goesName k2 w ,V) (iand (iand ,(env-at 3) ,(goes-c 3)) (iand ,(fst second) ,(pth second 'anr 'anr)))))))))))))))
	))
