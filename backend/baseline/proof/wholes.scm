# The rows of `is-false`, a constant, a variable, a branch and a return, both halves: what the machine makes of the item is what the Lisp's step means
(define-library (backend baseline proof wholes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp push letters) is-nat value)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) below-word)
		(only (backend baseline proof terms) add-public)
		(only (backend baseline proof joins) join-items)
		(prefix (only (backend baseline proof joins) F) backend/baseline/proof/joins:)
		(prefix (only (backend baseline proof falses) F) backend/baseline/proof/falses:)
		(prefix (only (backend baseline proof constant-row) F) backend/baseline/proof/constant-row:)
		(prefix (only (backend baseline proof variable-row) F) backend/baseline/proof/variable-row:)
		(prefix (only (backend baseline proof ends-row) F) backend/baseline/proof/ends-row:)
		(prefix (only (backend baseline proof acts) F) backend/baseline/proof/acts:)
		(prefix (only (backend baseline proof endings) F) backend/baseline/proof/endings:))
	(export F named-in item-of record-of lifts made opens-not)
	(begin
		(define F (unit "backend/baseline/proof/wholes"))
		(import-unit F backend/baseline/proof/joins:F)
		(import-unit F backend/baseline/proof/falses:F)
		(import-unit F backend/baseline/proof/constant-row:F)
		(import-unit F backend/baseline/proof/variable-row:F)
		(import-unit F backend/baseline/proof/ends-row:F)
		(import-unit F backend/baseline/proof/acts:F)
		(import-unit F backend/baseline/proof/endings:F)
		(define str string-append)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define (sym p) `(opsSym ,p))
		(define (ands ps) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false ps))

		# --A half has only the classes that its text names
		(define (tokens s)
			(let loop ((cs (string->list s)) (word '()) (out '()))
				(let ((put (if (null? word) out (cons (string->symbol (list->string (reverse word))) out))))
					(cond ((null? cs) put) ((memq (car cs) '(32 40 41)) (loop (cdr cs) '() put)) (else (loop (cdr cs) (cons (car cs) word) out))))))
		(define (named-in text xs) (let ((ts (tokens text))) (filter (λ (x) (memq x ts)) xs)))
		(define all-classes
			'(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Lo Ew X Is Y Un Rn P L R N Fn An Nn Gn In Vn Cv Dv Vv Sn Xt Bc Sl Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk Ki Ei Xv Ra Uc Re))
		(define all-sets '(M A B C O G Z Ew X Is Y Fn An Nn Gn In Vn Cv Dv Vv Xt Bc Hk Ki Ei Xv Ra Uc))
		(define (hyp v) (string->symbol (str "h" (symbol->string v))))
		(define (classes-of text) (named-in text all-classes))
		(define (sets-of text) (map (λ (v) (list (hyp v) (str "xSet " (symbol->string v)))) (named-in text all-sets)))

		# --Small facts
		(define few (- (offset "blc_names") 10))
		(define slots (expt 2 27))
		(theorem F blz_fiveMore ((N class)) "pNat N -> pAdd (Tb1 u2) N = ms (ms (pAdd N (Tb1 u1)))" (proof (by lia)))
		(theorem F blz_freeThird ((N class)) (str #"pNat N /\ paLT N " (number-text few) " -> paLT (ms (ms (pAdd N (Tb1 u1)))) " (number-text 4093)) (proof (by lia :cert ((0 1)))))
		(theorem F blz_thirdSome ((N class)) "pNat N -> ~ ms (ms (pAdd N (Tb1 u1))) = mz" (proof (by lia)))
		(theorem F blz_thirdName ((N class)) (str #"pNat N /\ paLT N " (number-text few) " -> blz_isName (ms (ms (lz_free N)))")
			'(iand (Lsyl blp_natUp (Lsyl blp_natUp (sylc pAddNat anl (La1i tu3)))) (iand (Lsyl blz_thirdSome anl) blz_freeThird)))
		(theorem F blz_roomHere ((N class)) (str #"pNat N /\ paLT N " (number-text few) " -> ~ paLT blc_names (ms (ms N))") (proof (by lia :cert ((0 1)))))
		(theorem F blz_slotSmall ((N class)) (str #"pNat N /\ paLT N " (number-text slots) " -> paLT N " (number-text (expt 2 40))) (proof (by lia :cert ((0 1)))))
		(theorem F blz_slotNext ((N class)) (str #"pNat N /\ paLT N " (number-text slots) " -> paLT (ms N) " (number-text (expt 2 40))) (proof (by lia :cert ((0 1)))))
		(theorem F blz_goesC ((Lo M A Un Js N K X Y Bc class)) #"N = K /\ X = Y -> (blr_namesOn Lo M A Un Js N X Bc <-> blr_namesOn Lo M A Un Js K Y Bc)" (proof (by congr)))
		(theorem F blz_bitC ((A B class)) "A = B -> yb_bv A = yb_bv B" (proof (by congr)))
		(define bit "(sx_oBv (sx_B1 sx_Z))")
		(define (bit-at n) (str #"((blt_isWidth u1 /\ blz_num " n #" u1) /\ " bit " = sx_oBv " n ")"))
		(theorem F blz_bitAtC ((n set)) (str "n = (sx_B1 sx_Z) -> (" (bit-at "n") " <-> " (bit-at "(sx_B1 sx_Z)") ")") (proof (by congr)))
		(theorem F blz_kindBit ((bound n set)) (str "T. -> blz_kind " bit " u1")
			(named `(!! opsUse n (La1i (ax_mp ,(is-nat 1) sx_indSet)) (orrd (orld (Lsyl (!! iex n) (mpbird (Lsyl blz_bitAtC anr)
				(La1i (iani (iani (iani (iani ,(bkM-nat 1) ,(ne 1 0)) ,(le 1 64)) (iani ,(is-nat 1) ,(value 1))) mEqId)))))))))
		(theorem F blz_kindOfBit () (str "T. -> blz_kind " bit " u1") (with-dummies ,(names-of 1) 'blz_kindBit))

		# --The names
		(define n "(natv Nn)")
		(define g "(natv Gn)")
		(define next "(natv (nat_inc Nn))")
		(define after (str "(ms (ms " n "))"))
		(define free-x (list 'x 'blm_addSet (str "(pAdd (Tb1 u1) " n ")") (str "(lz_free " n ")")))
		(define free-y (list 'y 'blm_addSet (str "(pAdd u4 " n ")") (str "(ms (lz_free " n "))")))
		(define free-z (list 'z 'blm_addSet (str "(pAdd (Tb1 u2) " n ")") (str "(ms (ms (lz_free " n ")))")))
		(define free-g (list 'g 'blm_addSet (str "(pAdd (Tb1 u1) " g ")") (str "(lz_free " g ")")))
		(define slot '(v sxd_natvSet "(natv Vn)"))
		(define known (str "(pr " n " Xt)"))
		# what the loop knows is `Y`, then what the row makes known
		(define (made known) (str "(yb_set Y blr_lispKey " known ")"))
		(define d-same (made known))
		(define (made-set n-set x-set) `(blz_madeSet hY ,n-set ,x-set))

		# --What a name may be: (TYPE WORD WORD-SET KIND IS-TYPE IS-KIND TYPE-IS)
		(define any-kind (list "sx_oAny" "blc_any_type" (num (offset "blc_any-type")) "yo_any" '(La1i sx_isOTy_oAny) '(Lsyl blz_kindAny (La1i tru)) '(La1i yod_tyAny)))
		(define bit-kind
			(list bit "u1" (num 1) "(yb_bv u1)" `(La1i (ax_mp ,(is-nat 1) sx_isOTy_oBv)) '(Lsyl blz_kindOfBit (La1i tru))
				(tr `(La1i (ax_mp ,(is-nat 1) yod_tyBv)) `(Lsyl blz_bitC (La1i ,(value 1))))))

		# --What is known of a number that is a name: of rank 2 below 4086, so its names of rank 1 are some
		(define (low-names p)
			(map (λ (named) `(Lsyl ,named ,p)) '(blz_freeName blz_nextName blz_thirdName)))

		# --The parts of what a row wants, behind K more premises: the name and its types, the bound of the name, the numbers, the loop's own and what the Lisp does
		(define (named-at k . steps) (apply from (append (list k 'anl 'anl 'anl) steps)))
		(define (nums-at k . steps) (apply from (append (list k 'anl 'anl 'anr) steps)))
		(define (row-at k . steps) (apply from (append (list k 'anl 'anr) steps)))
		(define (mean-at k . steps) (apply from (append (list k 'anr) steps)))
		(define (rest-at k) (λ steps (apply nums-at (append (list k 'anr) steps))))
		(define (n-is k) (named-at k 'anl 'anl))
		(define (nat-n k) `(Lsyl natvNat ,(n-is k)))
		(define (inc k) `(Lsyl sxa_incV ,(n-is k)))
		(define (low k) `(iand ,(nat-n k) ,(nums-at k 'anl)))

		# --The texts: the item of the op OP with FIELDS, its record with COUNT words, what the machine does with them, and what items do
		(define (item-of op fields) (str "(blt_put blc_" (mm0-name op) (foldr (λ (f r) (str " " (car f) r)) "" fields) ")"))
		(define (record-of item count) (str "(blt_with " item " " count " X)"))
		(define (lifts op item count js steps)
			(λ (known-as grown y y-then)
				(str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs (blr_lispPlaces A) (" known-as " A) (" grown " A) Lo " item " " count " X Is " y " Un " js " " y-then
					" Rn " steps " mz bln_" (mm0-name (str "row-" (substring op 3 (string-length op)))) " P L R N b")))
		(define (does-of h d n s r k re) (str "blz_does Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li " h " " d " " n " " s " " r " " k " " re))
		(define (opens-not op fields-set top-set)
			(let ((op-is (offset (str "blc_" op))))
				`(Lsyl (blz_opensNot ,(num op-is) ,fields-set ,top-set ,@(map (λ (o) (ne op-is (offset o))) '("blc_op-block" "blc_any-block" "blc_op-start")) ,(bkM-lt (offset "blc_op-rest") op-is)) (La1i tru))))

		# The row of OP, whose statements are named NAME. FIELDS are those of its record behind the kind and COUNT the number of its words, each a text and its set; ITEMS and VALUES
		# are as in `join-items`, and EQUAL gives their equalities. NUMS is what the numbers are, SLOTS-OK what the machine wants besides, MEANING what the Lisp does.
		# MACHINE and DOES are the theorems of the halves, and FACTS what the 2nd wants
		(define (whole F name op fields count values items equal nums slots-ok meaning kind does-op steps machine does facts)
			(define (called s) (string->symbol (str "blz_" name s)))
			(define joined (join-items F (called "Texts") items values))
			(define js (car joined))
			(define item (item-of op fields))
			(define record (record-of item (car count)))
			(define types (str "(blr_lispTyped Xt " after " " (list-ref kind 1) ")"))
			(define types-set `(blz_typedSet hXt (ax_mp (ax_mp sxd_natvSet skvSucSet) skvSucSet) ,(list-ref kind 2)))
			(define d-then (made (str "(pr " next " " types ")")))
			(define then-set (made-set 'sxd_natvSet types-set))
			(define lift (lifts op item (car count) js steps))
			(define ranked (lift "blr_lispRanked" "blr_lispGrows" "Y" d-then))
			(define means
				(str (does-of "Hk" d-then next (str "(yod_ty (s_lz_types Sn " (car kind) "))") "Is" "Ki" "Re") " -> "
					(does-of "Hk" "Y" n "(yod_ty Sn)" (str "(pr " record " Is)") (str "(yb_let " n " " does-op " Ki)") "Re")))
			(define given
				(str "((blz_named Nn Sn Xt /\\ (paLT " n " " (number-text few) " /\\ " nums ")) /\\ (pr blr_lispKey " known " e. Y /\\ (pr M (pr Un (pr " record " Is)) e. Lo -> "
					(if slots-ok "(" "") "blr_namesOn Lo M A Un " js " " next " " types " Bc" (if slots-ok (str " /\\ " slots-ok ")") "") "))) /\\ "
					"(" meaning " /\\ pr (pr Y (pr " record " Is)) (pr " d-then " " js ") e. Rr)"))
			(define (next-is k) (tr `(Lsyl blz_oneMore ,(nat-n k)) (sym (inc k))))
			(define (typed-is k) `(Lsyl blz_typedC (Lsyl blz_twoMore ,(nat-n k))))
			(define (the-goes p) `(mpbird (Lsyl blz_goesC (iand ,(next-is 1) ,(typed-is 1))) ,p))
			(define lo
				(let ((p `(Lmpd anr ,(row-at 1 'anr))))
					`(exp ,(if slots-ok `(iand ,(the-goes (fst p)) ,(snd p)) (the-goes p)))))
			(define old (λ (y) (lift "blr_lispNames" "blr_lispLater" known y)))
			(define list-is (named-at 1 'anl 'anr 'anl))
			(define op-set (pS (num (offset (str "blc_" op))) (apply pS (map cdr fields))))
			(define fields-set (apply pS (map cdr fields)))
			(define top-set `(xSetP ,(cdr count) hX))
			(let* ((F (list-ref joined 3))
					(F (add-theorem F (called "LiftC") `((,@(classes-of (old "Y")) Yt class) (b set)) (str "Y = Yt -> (" (old "Y") " <-> " (old "Yt") ")") '(:steps (by congr))))
					(F (let ((text (str given " -> " ranked)))
						(add-theorem F (called "Lift") `((,@(classes-of text) class) (b set) ,@(sets-of text)) text
							`(Lmpd
								(mpbid (Lsyl ,(called "LiftC") (sylc xPairEq ,(next-is 0) ,(typed-is 0))) ,(machine (low 0) (rest-at 0) lo))
								(Lsyl (blr_liftNames hM hY sxd_natvSet hXt sxd_natvSet ,types-set)
									(iand ,(row-at 0 'anl) (a1d (mpbird (Lsyl blz_roomC ,(inc 0)) (Lsyl blz_room ,(low 0))))))))))
					(F (let ((text (str given " -> " means)))
						(add-theorem F (called "Means") `((,@(classes-of text) class) ,@(sets-of text)) text
							`(exp (Lsyl (blz_doesLift hY ,then-set(xSetP ,op-set ,top-set) hIs ,(caddr joined))
								(iand
									(mpbird (Lsyl blz_doesItemsC (Lsyl ,(called "Texts") ,(ands (equal (nat-n 1) (rest-at 1)))))
										(Lsyl ,(does then-set) (iand
											,(facts (n-is 1) (low 1) (rest-at 1) (mean-at 1 'anl))
											(mpbid (Lsyl blz_doesNamesC (iand ,(inc 1)
													,(tr `(Lsyl lz_typesOf (iand ,list-is ,(list-ref kind 4))) `(Lsyl blz_setC (iand ,(named-at 1 'anl 'anr 'anr) ,(list-ref kind 6))))))
												anr))))
									(iand ,(mean-at 1 'anr) ,(opens-not op fields-set top-set)))))))))
				(let ((text (str given " -> blz_named (nat_inc Nn) (s_lz_types Sn " (car kind) ") " types " /\\ (" ranked " /\\ (" means "))")) (halves (λ (t) (map car (sets-of (str given " " t))))))
					(add-public F (called "Row") `((,@(classes-of text) class) (b set) ,@(sets-of text)) text
						`(iand (Lsyl (blz_namedNext ,(list-ref kind 2)) (iand ,(named-at 0) (iand ,(list-ref kind 4) ,(list-ref kind 5))))
							(iand (,(called "Lift") ,@(halves ranked)) (,(called "Means") ,@(halves means))))))))

		# --The rows
		(define (rank-1 nat) `(Lsyl blz_threeMore ,nat))
		(define (rank-1-next nat) `(Lsyl blz_fourMore ,nat))
		(define (nat-of p) `(Lsyl natvNat ,p))
		# a name OLD below the new one, whose bound is NEW
		(define (old-name old below new)
			(car (low-names `(iand ,(nat-of old) (Lsyl blz_lessThan (iand (iand (iand ,(nat-of old) ,(fst new)) (La1i ,(bkM-nat few))) (iand ,below ,(snd new))))))))
		(define old-text (str "(sx_isNat Gn /\\ paLT " g " " n ")"))
		(define no-words '("Ew" . hEw))
		(define record-front (list '("Fn" . hFn) (cons n 'sxd_natvSet)))
		(define record-back '(("Dv" . hDv) ("Vv" . hVv)))
		(define ends '(hFn hDv hB hC hO hG hZ))

		(define F
			(whole F "isFalse" "op-is-false" (append record-front (list (cons g 'sxd_natvSet) '("Cv" . hCv)) record-back) no-words
				(list free-x free-y free-z free-g)
				'(("any-const" 64 y 0 0 0 0) ("op-get-octets" 8 z g y 0 0) ("any-const" 64 y 0 0 0 13) ("any-eq" 0 x z y 0 0))
				(λ (nat rest) (list (rank-1 nat) (rank-1-next nat) `(Lsyl blz_fiveMore ,nat) (rank-1 (nat-of (rest 'anl)))))
				old-text #false "lz_oneName Yi" bit-kind (str "(ll_isFalse " g ")") (number-text 142)
				(λ (new rest lo) `(Lsyl (blr_isFalse hM hA hIs hXt sxd_natvSet sxd_natvSet hCv hVv hBc ,@ends) (iand (iand ,new (iand ,(nat-of (rest 'anl)) ,(rest 'anr))) ,lo)))
				(λ (then) `(blz_isFalseDoes hKi ,then hNn hGn hIs))
				(λ (n-is new rest mean)
					(let ((names (low-names new)))
						`(iand (iand (iand ,n-is ,(rest 'anl)) (iand ,(car names) (iand ,(cadr names) (iand ,(caddr names) ,(old-name (rest 'anl) (rest 'anr) new))))) ,mean)))))

		(define F
			(whole F "constant" "op-constant" (append record-front (list '("(natv Vn)" . sxd_natvSet) '("Cv" . hCv)) record-back) no-words
				(list free-x free-y slot)
				'(("any-const" 64 y 0 0 0 v) ("op-get" 0 x 2 y 0 0))
				(λ (nat rest) (list (rank-1 nat) (rank-1-next nat)))
				"sx_isNat Vn" #"(mem_raw_loadRel M (pAdd A blf_slots) u8 Sl /\ paLT (natv Vn) Sl)" #"(yb_bits u40 (natv Vn) /\ pr (natv Vn) Xv e. Li)" any-kind "(ll_const Xv)" (number-text 96)
				(λ (new rest lo) `(Lsyl (blr_constant hM hA hIs hXt sxd_natvSet sxd_natvSet hCv hVv hBc ,@ends) (iand (iand ,new ,(nat-of (rest))) ,lo)))
				(λ (then) `(blz_constantDoes hKi ,then hNn hVn hIs hXv))
				(λ (n-is new rest mean)
					(let ((names (low-names new))) `(iand (iand (iand ,n-is ,(rest)) (iand ,(car names) ,(cadr names))) ,mean)))))

		# the words of the record are 0, and as many as the frames that `outwards` goes
		(define F
			(whole F "variable" "op-variable" (append record-front (list (cons g 'sxd_natvSet) '("(natv Vn)" . sxd_natvSet)) record-back) '("(natv In)" . sxd_natvSet)
				(list free-x free-y free-g slot '(e sxd_natvSet "(natv In)") '(w hX "X"))
				'(("op-outwards" 0 x g v y 0 e w))
				(λ (nat rest) (list (rank-1 nat) (rank-1-next nat) (rank-1 (nat-of (rest 'anl 'anl)))))
				(str "(" old-text #" /\ ((sx_isNat Vn /\ paLT (natv Vn) " (number-text slots) #") /\ (sx_isNat In /\ blr_zeros X)))")
				#false "blz_outTurns Rr" any-kind (str "(ll_var " g " (natv In) (natv Vn))")
				(str "(pAdd " (number-text 23) " (pAdd (pMul " (number-text 44) " (natv In)) " (number-text 90) "))")
				(λ (new rest lo)
					`(Lsyl (blr_variable hM hA hIs hXt sxd_natvSet sxd_natvSet sxd_natvSet hVv hBc sxd_natvSet hX ,@ends)
						(iand (iand (iand ,new (iand (iand ,(nat-of (rest 'anl 'anl)) ,(rest 'anl 'anr)) (iand ,(nat-of (rest 'anr 'anl 'anl)) ,(rest 'anr 'anl 'anr))))
							,(rest 'anr 'anr 'anr)) ,lo)))
				(λ (then) `(blz_variableDoes hKi ,then hNn hGn hIn hVn hIs hX))
				(λ (n-is new rest mean)
					(let* ((names (low-names new)) (v-is (rest 'anr 'anl 'anl)) (v-low `(iand ,(nat-of v-is) ,(rest 'anr 'anl 'anr))))
						`(iand (iand (iand ,n-is (iand ,(rest 'anl 'anl) (iand ,(rest 'anr 'anr 'anl) ,v-is)))
								(iand ,(car names) (iand ,(cadr names) (iand ,(old-name (rest 'anl 'anl) (rest 'anl 'anr) new) (iand ,mean (Lsyl blz_slotSmall ,v-low))))))
							,(below-word (expt 2 40) `(iand (Lsyl blp_natUp ,(fst v-low)) (Lsyl blz_slotNext ,v-low))))))))

		# --The rows of the ends, which make no name: BEHIND is what the items behind the row do, and FACTS what the meaning's half wants besides
		(define (ending F name op fields items values equal nums behind does-op steps machine does facts)
			(define (called s) (string->symbol (str "blz_" name s)))
			(define joined (join-items F (called "Texts") items values))
			(define js (car joined))
			(define item (item-of op fields))
			(define record (record-of item "Ew"))
			(define lift (lifts op item "Ew" js steps))
			(define ranked (lift "blr_lispRanked" "blr_lispGrows" "Y" d-same))
			(define means (str behind " -> " (does-of "Hk" "Y" n"(yod_ty Sn)" (str "(pr " record " Is)") does-op "Re")))
			(define given
				(str "((blz_named Nn Sn Xt /\\ (paLT " n " " (number-text few) " /\\ " nums ")) /\\ (pr blr_lispKey " known " e. Y /\\ (pr M (pr Un (pr " record " Is)) e. Lo -> "
					"blr_namesOn Lo M A Un " js " " n " Xt Bc))) /\\ pr (pr Y (pr " record " Is)) (pr " d-same " " js ") e. Rr"))
			(define fields-set (apply pS (map cdr fields)))
			(define top-set '(xSetP hEw hX))
			(define same-set (made-set 'sxd_natvSet 'hXt))
			(let* ((F (list-ref joined 3))
					(F (let ((text (str given " -> " ranked)))
						(add-theorem F (called "Lift") `((,@(classes-of text) class) (b set) ,@(sets-of text)) text
							`(Lmpd (Lsyl (,machine hM hA hIs hXt sxd_natvSet ,@(map cdr (cddr (take fields 4))) hBc hFn hAn hDv hVv hB hC hO hG hZ) (iand (iand ,(low 0) ,(equal #false (rest-at 0))) ,(row-at 0 'anr)))
								(Lsyl (blr_liftNames hM hY sxd_natvSet hXt sxd_natvSet hXt) (iand ,(row-at 0 'anl) (a1d (Lsyl blz_roomHere ,(low 0)))))))))
					(F (let ((text (str given " -> " means)))
						(add-theorem F (called "Means") `((,@(classes-of text) class) ,@(sets-of text)) text
							`(exp (Lsyl (blz_doesLift hY ,same-set(xSetP (xSetP ,(num (offset (str "blc_" op))) ,fields-set) ,top-set) hIs ,(caddr joined))
								(iand
									(mpbird (Lsyl blz_doesItemsC (Lsyl ,(called "Texts") ,(equal #true (rest-at 1)))) (Lsyl ,(does same-set) (iand ,(facts (n-is 1) (low 1) (rest-at 1)) anr)))
									(iand ,(mean-at 1) ,(opens-not op fields-set top-set)))))))))
				(let ((text (str given " -> " ranked " /\\ (" means ")")) (halves (λ (t) (map car (sets-of (str given " " t))))))
					(add-public F (called "Row") `((,@(classes-of text) class) (b set) ,@(sets-of text)) text
						`(iand (,(called "Lift") ,@(halves ranked)) (,(called "Means") ,@(halves means)))))))
		(define end-front '(("Fn" . hFn) ("An" . hAn)))
		(define (below-is p) `(iand ,(nat-of (fst p)) ,(snd p)))
		(define (old-is p new) (old-name (fst p) (snd p) new))

		(define F
			(ending F "branch" "op-lisp-branch" (append end-front (list (cons g 'sxd_natvSet) '("Cv" . hCv)) record-back)
				(list '("any-branch" 0 0 g 0 0 0)) (list free-g)
				(λ (texts? rest) (if texts? (rank-1 (nat-of (rest 'anl))) (below-is (rest))))
				old-text (str "(" (does-of d-same d-same n "(yod_ty Sn)" "Is" "Ki" "Ra") #" /\ " (does-of "Hk" d-same n"(yod_ty Sn)" "Ra" "Ei" "Re") ")")
				(str "(yb_branch " g " Ki Ei)") (number-text 46) 'blr_branch
				(λ (same) `(blz_branchDoes sxd_natvSet hKi hEi ,same hRa hGn hIs))
				(λ (n-is new rest) `(iand ,(rest 'anl) ,(old-is (rest) new)))))

		# the words of the jump: the value, the continuation and `rt`
		(define (jump-words value then)
			(str "(blr_lispTyped (blr_lispTyped (blr_lispTyped mz mz " value ") u1 " then ") u2 u2)"))
		(define v "(natv Vn)")
		(theorem F blz_jumpWordsC ((A B Cv Dv class)) (str #"A = B /\ Cv = Dv -> " (jump-words "A" "Cv") " = " (jump-words "B" "Dv")) (proof (by congr)))
		(define jump-set `(blz_typedSet (blz_typedSet (blz_typedSet ,(num 0) ,(num 0) blm_addSet) ,(num 1) blm_addSet) ,(num 2) ,(num 2)))
		(define F
			(ending F "return" "op-return" (append end-front (list (cons g 'sxd_natvSet) (cons v 'sxd_natvSet)) record-back)
				(list '("any-jump" 0 0 26 0 0 0 3 w))
				(list (list 'w jump-set (jump-words (str "(pAdd (Tb1 u1) " v ")") (str "(pAdd (Tb1 u1) " g ")")) (jump-words (str "(lz_free " v ")") (str "(lz_free " g ")"))))
				(λ (texts? rest)
					(if texts? `(Lsyl blz_jumpWordsC (iand ,(rank-1 (nat-of (rest 'anr 'anl))) ,(rank-1 (nat-of (rest 'anl 'anl))))) `(iand ,(below-is (rest 'anl)) ,(below-is (rest 'anr)))))
				(str "(" old-text #" /\ (sx_isNat Vn /\ paLT " v " " n "))") "blz_shows Rr En (blz_is u1 Hk Is Uc Re)" (str "(ll_return " g " " v ")") (number-text 82) 'blr_return
				(λ (same) `(blz_returnDoes hHk ,same hGn hVn hIs hUc))
				(λ (n-is new rest) `(iand (iand ,n-is (iand ,(rest 'anl 'anl) ,(rest 'anr 'anl))) (iand ,(old-is (rest 'anl) new) ,(old-is (rest 'anr) new))))))
	))
