# The row of a lambda of a group, both halves: what the machine makes of the item writes the closure of this lambda, and then those that are left
(define-library (backend baseline proof lambda-join)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof terms) add-public)
		(only (backend baseline proof lambdas) slots)
		(only (backend baseline proof joins) join-items)
		(prefix (only (backend baseline proof joins) F) backend/baseline/proof/joins:)
		(prefix (only (backend baseline proof lambda-row) F) backend/baseline/proof/lambda-row:)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lambda-join"))
		(import-unit F backend/baseline/proof/joins:F)
		(import-unit F backend/baseline/proof/lambda-row:F)
		(import-unit F backend/baseline/proof/members:F)
		(define str string-append)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define (ands ps) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false ps))
		(define (sym p) `(opsSym ,p))
		(define (sets-of names) (map (λ (v) (list (string->symbol (str "h" (symbol->string v))) (str "xSet " (symbol->string v)))) names))
		(define (without xs ys) (filter (λ (y) (not (memq y xs))) ys))

		# --Such an item writes the closures that the items write which its row makes of it
		(define F (add-public F 'blz_groupsLift '((Rr En U I T A O W Y C L H D Dn N S Lm Ln J K F R Js Re class)
				(hD "xSet D") (hDn "xSet Dn") (hF "xSet F") (hR "xSet R") (hJs "xSet Js"))
			(str #"blz_groups Rr En U I T A O W Y C L H Dn N S Lm Ln J Js K Re /\ (pr (pr D (pr F R)) (pr Dn Js) e. Rr /\ ~ blt_opens F) -> "
				"blz_groups Rr En U I T A O W Y C L H D N S Lm Ln J (pr F R) K Re")
			(named `(Lmpd (Lsyl (!! blz_groupsOut v g p) anl) (!! opsElim v (!! opsElim g (exp
				(Lsyl (!! blz_groupsOf p xSetS xSetS) (iand
					(iand ,(from 0 'anr 'anl 'anl) (Lmpd (Lsyl (!! blz_codeOut a j u) ,(from 0 'anr 'anl 'anr)) (!! opsElim a (!! opsElim j (!! opsElim u (exp
						(Lsyl (blz_codeOf xSetS xSetS xSetS) (iand (iand
							(Lsyl (blz_showsLift hD hF (xSetP xSetS xSetS) hR xSetS ,(num 0) hDn hJs) (iand ,(from 0 'anr 'anl 'anl) (iand ,(from 2 'anr 'anl) (Lsyl blz_notOpens ,(from 2 'anr 'anr)))))
							,(from 0 'anr 'anl 'anr)) anrr))))))))
					anrr)))))))))

		# --`row-lambda`
		(define n "(natv Nn)")
		(define g "(natv Gn)")
		(define i "(natv In)")
		(define after (str "(ms (ms " n "))"))
		(define word (str "(pAdd " (number-text (+ (expt 2 31) 3)) " (pMul u10 Vv))"))
		(define few (number-text (- (offset "blc_names") 10)))
		(define from-set '(ax_mp (ax_mp tu2 (!! blr_fromPairs t a c i v)) (!! blr_pairsSet t i v o p q s)))
		(define joined
			(join-items F 'blz_lambdaTexts
				'(("any-const" 64 x 0 0 0 2) ("any-const" 64 y 0 0 0 8) ("op-new" 0 x y m 1 s s h) ("any-block" 0 0 m 0 0 0 r t)
					("any-const" 64 x 0 0 0 0) ("any-const" 64 y 0 0 0 w) ("op-put-octets" 8 0 1 x y 0) ("any-addr" 0 x q 0 0 0) ("any-to-any" 0 y x 0 0 0)
					("any-const" 64 x 0 0 0 0) ("op-set" 0 0 1 x y 0) ("any-const" 64 x 0 0 0 1) ("op-set" 0 0 1 x e 0) ("any-const" 64 x 0 0 0 i) ("op-set" 0 0 e x 1 0))
				(list
					(list 'x 'blm_addSet (str "(pAdd (Tb1 u1) " n ")") (str "(lz_free " n ")"))
					(list 'y 'blm_addSet (str "(pAdd u4 " n ")") (str "(ms (lz_free " n "))"))
					(list 's 'blm_addSet (str "(pAdd u1 " n ")") (str "(ms " n ")"))
					(list 'r 'blm_addSet (str "(pAdd u2 " n ")") after)
					(list 'w 'blm_addSet word "(natv Wn)")
					(list 'e 'blm_addSet (str "(pAdd (Tb1 u1) " g ")") (str "(lz_free " g ")"))
					(list 'h from-set (str "(blr_namesFrom (pAdd u1 " n ") u2)") (str "(blr_namesFrom (ms " n ") u2)"))
					'(m sxd_natvSet "(natv Mn)") '(q sxd_natvSet "(natv Qn)") '(i sxd_natvSet "(natv In)") '(t hXt "Xt"))))
		(define F (list-ref joined 3))
		(define items (str "(blr_lambdaItems " n " (natv Qn) " g " " i " Vv (natv Mn) Xt Is)"))
		(define item (str "(blt_put blc_op_lambda Fn An (natv Qn) " g " " i " Vv)"))
		(define whole (str "(blt_with " item " " n " X)"))
		(define op (offset "blc_op-lambda"))
		(define known (str "(pr " n " Xt)"))
		(define d (str "(pr u1 " known ")"))
		(define d-set (pS (num 1) 'sxd_natvSet 'hXt))

		(define lift-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Lo X Is Y Un Rn P L R N Fn An Nn Mn Wn Qn Gn In Sn Vv Xt Bc Sh Be Le))
		(define mean-classes '(Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk Ki Ss Lm Ln Jn Qc Bd Re))
		# each half has only the classes that it names
		(define only-means '(Ui Ii Ti Ai Oi Wi Yi Li Hk Ki Ln Re))
		(define only-lifts '(J V Vf B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Rn P L R N))
		(define shared '(X Is Y Fn An Nn Mn Wn Qn Gn In Sn Vv Xt))
		(define lift-sets (sets-of (append '(M A B C O G Z) (append shared '(Jn Qc Bd)))))
		(define mean-sets (sets-of (append '(M A) (append shared '(Hk Ki Jn Qc Bd Re)))))
		(define all-sets (sets-of (append '(M A B C O G Z) (append shared '(Hk Ki Jn Qc Bd Re)))))
		(define lift
			(str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs (blr_lispPlaces A) (blr_lispRanked A) (blr_lispGrows A) Lo " item " " n " X Is Y Un " items
				" (yb_set Y blr_lispKey " known ") Rn (pAdd " (number-text 51) " (pAdd (pMul " (number-text 46) " " n ") " (number-text 419) ")) mz bln_row_lambda P L R N b"))
		(define (groups j r) (str "blz_groups Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk " d " " g " Ss Lm Ln " j " " r " Ki Re"))
		(define nums
			(str #"((sx_isNat Mn /\ (sx_isNat Wn /\ (sx_isNat Qn /\ (sx_isNat Gn /\ sx_isNat In)))) /\ ((paLT " n " " few #" /\ paLT " i " " (number-text slots) #") /\ "
				#"((pNat Vv /\ paLT Vv " (number-text (expt 2 28)) #") /\ (natv Wn = " word #" /\ " n " = ms " g "))))"))
		(define given
			(str #"((blz_named Nn Sn Xt /\ " nums #") /\ (pr blr_lispKey " known #" e. Y /\ (blr_zeros X /\ (pr M (pr Un (pr " whole " Is)) e. Lo -> "
				#"((mem_raw_loadRel M (pAdd A blf_lambda) u8 " i #" /\ mem_raw_loadRel M (pAdd A blf_lambda_end) u8 Le) /\ "
				"blr_splitsGroup Lo M A Un " items " " n " Xt Bc Sh Be (natv Mn) (pAdd u1 " i #") Le))))) /\ "
				#"((pr Jn (pr Qc Bd) e. Lm /\ (lz_cloWord Qc (natv Wn) /\ pr (lz_ofBody Bd) (natv Qn) e. Ci)) /\ ((" i #" = ms Jn /\ yod_ty Sn = yb_set Ss " g #" yo_any) /\ "
				"(pr (pr " d " (pr " whole " Is)) (pr " d " " items #") e. Rr /\ pr (blt_with (blt_put blc_any_block mz mz (natv Mn) mz mz mz) " after " Xt) " d " e. En)))"))
		(define (named-at k . steps) (apply from (append (list k 'anl 'anl 'anl) steps)))
		(define (nums-at k . steps) (apply from (append (list k 'anl 'anl 'anr) steps)))
		(define (row-at k . steps) (apply from (append (list k 'anl 'anr) steps)))
		(define (mean-at k . steps) (apply from (append (list k 'anr) steps)))
		(define (n-is k) (named-at k 'anl 'anl))
		(define (g-is k) (nums-at k 'anl 'anr 'anr 'anr 'anl))
		(define (i-is k) (nums-at k 'anl 'anr 'anr 'anr 'anr))
		(define (nat p) `(Lsyl natvNat ,p))
		(define (n-small k) (nums-at k 'anr 'anl 'anl))
		(define (word-is k) (nums-at k 'anr 'anr 'anr 'anl))
		(define (last-is k) (nums-at k 'anr 'anr 'anr 'anr))

		(define F (add-theorem F 'blz_lambdaSame '((Nn Mn Wn Qn Gn In Vv Xt Is class))
			(str #"((sx_isNat Nn /\ sx_isNat Gn) /\ natv Wn = " word ") -> " (car joined) " = " (cadr joined))
			(let ((nat-n '(Lsyl natvNat anll)))
				`(Lsyl blz_lambdaTexts ,(ands (list `(Lsyl blz_threeMore ,nat-n) `(Lsyl blz_fourMore ,nat-n) `(Lsyl blz_oneMore ,nat-n) `(Lsyl blz_twoMore ,nat-n)
					(sym 'anr) '(Lsyl blz_threeMore (Lsyl natvNat anlr)) `(Lsyl blz_fromC (Lsyl blz_oneMore ,nat-n))))))))

		# the machine's half, for what is known of all ranks: the frame is the last name
		(theorem F blz_belowNext ((N class)) "pNat N -> paLT N (ms N)" (proof (by lia)))
		(theorem F blz_nextIs ((N class)) "pNat N -> pAdd N u1 = ms N" (proof (by lia)))
		(theorem F blz_belowC ((G N K class)) "N = K -> (paLT G N <-> paLT G K)" (proof (by congr)))
		(theorem F blz_roomLeft ((N class)) (str #"pNat N /\ paLT N " few " -> ~ paLT blc_names (ms (ms N))") (proof (by lia :cert ((0 1)))))
		(define (g-below k) `(mpbird (Lsyl blz_belowC ,(last-is k)) (Lsyl blz_belowNext ,(nat (g-is k)))))
		(define F (add-theorem F 'blz_lambdaLift `((,@lift-classes ,@(without only-means mean-classes) class) (b set) ,@lift-sets) (str given " -> " lift)
			`(Lmpd
				(Lsyl (blr_lambda hM hA hIs hXt sxd_natvSet hFn hAn sxd_natvSet sxd_natvSet sxd_natvSet hVv sxd_natvSet hB hC hO hG hZ)
					(iand (iand (iand (iand (iand (iand ,(nat (g-is 0)) ,(g-below 0)) (iand ,(nat (n-is 0)) ,(n-small 0))) ,(nums-at 0 'anr 'anr 'anl)) (iand ,(nat (i-is 0)) ,(nums-at 0 'anr 'anl 'anr)))
							,(tr `(Lsyl blz_nextIs ,(nat (g-is 0))) (sym (last-is 0))))
						,(row-at 0 'anr)))
				(Lsyl (blr_liftNames hM hY sxd_natvSet hXt sxd_natvSet hXt)
					(iand ,(row-at 0 'anl) (a1d (Lsyl blz_roomLeft (iand ,(nat (n-is 0)) ,(n-small 0)))))))))

		# the meaning's half, for the item of the row itself
		(theorem F blz_groupsItemsC ((Rr En U I T A O W Y C L H D N S Lm Ln J R X K Re class))
			"R = X -> (blz_groups Rr En U I T A O W Y C L H D N S Lm Ln J R K Re <-> blz_groups Rr En U I T A O W Y C L H D N S Lm Ln J X K Re)" (proof (by congr)))
		(define (free-name p) `(iand (sylc pAddNat ,(fst p) (La1i tu3)) (Lsyl blz_freeLow ,p)))
		(define n-low `(iand ,(nat (n-is 1)) ,(n-small 1)))
		(define g-low `(iand ,(nat (g-is 1)) (Lsyl blz_lessThan (iand (iand (iand ,(nat (g-is 1)) ,(nat (n-is 1))) (La1i ,(bkM-nat (- (offset "blc_names") 10)))) (iand ,(g-below 1) ,(n-small 1))))))
		(define facts
			`(iand (iand
					(iand (iand (iand ,(n-is 1) ,(nums-at 1 'anl 'anl)) (iand (iand ,(nums-at 1 'anl 'anr 'anl) ,(nums-at 1 'anl 'anr 'anr 'anl)) (iand ,(g-is 1) ,(i-is 1))))
						(iand ,(free-name n-low) (iand (iand (Lsyl blp_natUp ,(fst (free-name n-low))) (Lsyl blz_freeNext ,n-low)) ,(free-name g-low))))
					(iand (Lsyl blz_seqNames (iand (iand (Lsyl nat_incTy ,(n-is 1)) (Lsyl sxa_incV ,(n-is 1))) (iand (Lsyl blp_natUp ,(nat (n-is 1))) (Lsyl blz_seqFits ,n-low))))
						(iand ,(named-at 1 'anr) ,(mean-at 1 'anr 'anr 'anr))))
				(iand (iand ,(named-at 1 'anl 'anr 'anl) (iand ,(last-is 1) ,(mean-at 1 'anr 'anl))) ,(mean-at 1 'anl))))
		(define op-rest-set (pS 'hFn 'hAn 'sxd_natvSet 'sxd_natvSet 'sxd_natvSet 'hVv))
		(define top-set '(xSetP sxd_natvSet hX))
		(define means (str (groups "(ms Jn)" "Is") " -> " (groups "Jn" (str "(pr " whole " Is)"))))
		(define F (add-theorem F 'blz_lambdaMeans `((,@(without only-lifts lift-classes) ,@mean-classes class) ,@mean-sets) (str given " -> " means)
			`(exp (Lsyl (blz_groupsLift ,d-set ,d-set (xSetP (xSetP ,(num op) ,op-rest-set) ,top-set) hIs ,(caddr joined))
				(iand
					(mpbird (Lsyl blz_groupsItemsC (Lsyl blz_lambdaSame (iand (iand ,(n-is 1) ,(g-is 1)) ,(word-is 1))))
						(Lsyl (blz_lambdaDoes hKi hJn hQc hBd hHk ,d-set ,d-set hNn hMn hWn hQn hGn hIn hSn ,from-set hXt hIs hRe) (iand ,facts anr)))
					(iand ,(mean-at 1 'anr 'anr 'anl)
						(Lsyl (blz_opensNot ,(num op) ,op-rest-set ,top-set ,@(map (λ (o) (ne op (offset o))) '("blc_op-block" "blc_any-block" "blc_op-start")) ,(bkM-lt (offset "blc_op-rest") op)) (La1i tru))))))))

		(define F (add-public F 'blz_lambdaRow `((,@lift-classes ,@mean-classes class) (b set) ,@all-sets) (str given " -> " lift #" /\ (" means ")")
			`(iand (blz_lambdaLift ,@(map car lift-sets)) (blz_lambdaMeans ,@(map car mean-sets)))))
	))
