# The rows of the values that are known without code, `const` and `addr`: 1 call of `assign`
(define-library (backend baseline proof knownsinks)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) ok-goal)
		(only (backend baseline proof ways) way way-steps way-go sum-text below-word)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof assigns) assign-steps)
		(only (backend baseline proof links) name-at)
		(only (backend baseline proof chains) via-way via-assign returned replace requeue has pool)
		(only (backend baseline proof rowchains) add-run add-row set-hyps item-at item-word item-items item-proofs finish-row)
		(prefix (only (backend baseline proof rowchains) F) backend/baseline/proof/rowchains:)
		(prefix (only (backend baseline proof labelsput) F) backend/baseline/proof/labelsput:))
	(export F const-most addr-most)
	(begin
		(define F (unit "backend/baseline/proof/knownsinks"))
		(import-unit F backend/baseline/proof/rowchains:F)
		(import-unit F backend/baseline/proof/labelsput:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define all-names (number-text 4096))

		# --Widths
		(theorem F blr_widthPred ((N class) (bound j set)) #"blt_isWidth N -> E. j (pNat j /\ pAdd (ms mz) j = N)" '(Lmpd (sylc ordNonzero (Lsyl anl anl) (Lsyl anr anl)) (!! eximd j (exp (iand (Lsyl indNatCv anrl) anrr)))))
		(define upto #"pNat N /\ ~ paLT u40 N -> pNat N /\ paLT N ")
		(theorem F blr_width65 ((N class)) (str upto (number-text 65)) (proof (by lia :cert (#false ((0 1))))))
		(theorem F blr_width256 ((N class)) (str upto "u100") (proof (by lia :cert (#false ((0 1))))))
		(define less #"((pNat J /\ pNat N) /\ pAdd (ms mz) J = N) /\ ~ paLT u40 N")
		(theorem F blr_widthLess ((J N class)) (str less #" -> pNat J /\ paLT J u40") (proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F blr_widthSum ((J N class)) (str less " -> pAdd J u1 = N") (proof (by lia :cert ((0 1)))))

		# --The word of a place that has its value, of the kind T with the width J
		(define (word-text t) (str "(pAdd " (number-text t) " (pAdd (pMul u100 J) (pMul u10000 G)))"))
		(define F (fold (λ (F t)
			(add-theorem F (string->symbol (str "blr_kindBits" (number->string t))) '((J G class))
				(str #"(pNat G /\ paLT G " (number-text (expt 2 40)) #") /\ (pNat J /\ paLT J u100) -> pNat " (word-text t) #" /\ paLT " (word-text t) " " (number-text (expt 2 64)))
				'(:steps (by lia :cert (#false ((0 65536) (1 256))))))) F '(2 3)))
		(define label-word (sum-text 3 '(65536 G)))
		(theorem F blr_labelWord ((G class)) (str "pNat G -> pAdd " (number-text 3) " (pAdd (pMul u100 mz) (pMul u10000 G)) = " label-word) (proof (by lia)))
		(theorem F blr_setIs ((S X P class)) #"sx_arg1 (bl_set S X P) = bl_put (sx_arg1 S) X P /\ sx_arg2 (bl_set S X P) = sx_arg2 S" 'abl_regsArgs)
		(theorem F blr_labelsEq ((U T Ls Nb class)) "U = T -> (blr_labels U Ls Nb <-> blr_labels T Ls Nb)" (proof (by congr)))
		(theorem F blr_constLabels ((C Nb class) (bound m set)) #"T. -> A. m (sx_pConst C = sx_pLab m -> (pNat (natv m) /\ paLT (natv m) Nb))"
			`(!! iald m (exp (sylc absurd (La1i ,(sx-sym-ne 'pConst 'pLab)) ,(tr '(opsSym (La1i sx_headNode)) '(Lsyl sx_headEq anr) '(La1i sx_headNode))))))
		(theorem F blr_labelKept ((C Nb class) (bound m set)) #"pNat (natv C) /\ paLT (natv C) Nb -> A. m (sx_pLab C = sx_pLab m -> (pNat (natv m) /\ paLT (natv m) Nb))"
			(let ((eq '(Lsyl natvEq (Lsyl sx_pLab_inj1 anr))))
				`(!! iald m (exp (iand (mpbid (Lsyl bNatCong ,eq) anll) (mpbid (Lsyl word_ltCongL ,eq) anlr))))))

		# --The block that `addr` names
		(define (labelled fi i n a b r)
			(str "(" fi " = pr " i " (pr " n " (pr " a " (pr " b " " r #"))) /\ (" i #" = blc_op_block \/ (" i #" = blc_op_addr \/ " i " = blc_op_jump))) -> ((pNat " b #" /\ paLT " b
				#" Nb) /\ E. t (mem_raw_loadRel M (pAdd A blf_block_count) u8 t /\ paLT " b " t))"))
		(theorem F blr_labelledAll ((M A Nb Fi class) (bound i n a b r t set)) (str "blr_labelled M A Nb Fi -> " (labelled "Fi" "i" "n" "a" "b" "r"))
			(named '(Lsyl (!! eal r) (Lsyl (!! eal b) (Lsyl (!! eal a) (Lsyl (!! eal n) (!! eal i)))))))
		(theorem F blr_labelledC ((M A Nb Fi I N Ax Bx R class) (i n a b r set) (bound t set))
			(str #"i = I /\ (n = N /\ (a = Ax /\ (b = Bx /\ r = R))) -> ((" (labelled "Fi" "i" "n" "a" "b" "r") ") <-> (" (labelled "Fi" "I" "N" "Ax" "Bx" "R") "))") (proof (by congr)))
		(theorem F blr_labelledAddr ((M A Nb N Ax Bx Cx Dx V class) (bound i n a b r t set) (hN "xSet N") (hX "xSet Ax") (hY "xSet Bx") (hZ "xSet Cx") (hW "xSet Dx") (hV "xSet V"))
			#"blr_labelled M A Nb (blt_put blc_op_addr N Ax Bx Cx Dx V) -> (pNat Bx /\ paLT Bx Nb) /\ E. t (mem_raw_loadRel M (pAdd A blf_block_count) u8 t /\ paLT Bx t)"
			`(Lmpd (iand ,same (orrd (orld ,same)))
				,(wits `((i ,(num 2)) (n hN) (a hX) (b hY) (r ,(pS 'hZ 'hW 'hV)))
					`(mpbid (Lsyl (!! blr_labelledC t) ,(foldr (λ (i r) (if r `(iand ,(at 5 i) ,r) (at 5 i))) #false (iota 1 1 6))) (Lsyl (!! blr_labelledAll i n a b r t) ,(up 5))))))

		# --The ways
		(define (sink-way name block back items kind)
			(list name block
				(append '((load A "item" Pi)) (append (item-items 'Qa "a" 'X) (append items
					`((below X 4096) (fact (ltu X 4096) yes ,(str "paLT X " all-names)) (name X Q) (below G ,(expt 2 40)) (load A "gen" G)))))
				'((at A 0)) '() '(span A "head-frame" "args") `((load A "assign-frame" (word ,back))) (ok-goal "assign" (list "A" "Q" kind "Vx"))))
		(define (back-way name block) (list name block '((load A "gen" G)) '((at A 0)) '() '(span A "head-frame" "args") '() (ok-goal "next" '("A"))))
		(define const-way
			(sink-way "blw_sinkConst" "sink-const" "sink-const+39"
				(append (item-items 'Qw "n" 'Nw) (append (item-items 'Qv "v" 'Vx)
					'((below Nw 65) (below Nm 64) (fact (sub Nw 1) Nm #"(pAdd Nm u1 = Nw /\ (yb_bits u40 Nw /\ yb_bits u40 Nm))") (fact (ltu Nm 64) yes "paLT Nm u40"))))
				(sum-text 2 '(256 Nw) '(65536 G))))
		(define const-back (back-way "blw_sinkConstBack" "sink-const+39"))
		(define addr-way
			(sink-way "blw_sinkAddr" "sink-addr" "sink-addr+32" (append (item-items 'Qv "b" 'Vx) '((load A "block-count" Nc) (fact (ltu Vx Nc) yes "paLT Vx Nc"))) label-word))
		(define addr-back (back-way "blw_sinkAddrBack" "sink-addr+32"))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list const-way const-back addr-way addr-back)))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list const-back addr-back)))

		# --The rows. PRE has that Cx is a name, that Kx is a number, and what the kind wants
		(define (pre-of st . steps) (apply pth (cons (has st 'pre) steps)))
		(define (rest-of st . steps) (apply pre-of (cons st (append '(anr anr) steps))))
		(define args '(La1i blr_setIs))
		# T is the kind of the PLACE with the lemmas PLACE-IS and PLACE-SET, and FIELD the word of the item with its value. Of the width J there are the set J-SET and
		# (J-BELOW STATE), that it is below 256; (WORD-IS G) proves that the word of bls_isOf is that of WAY, (KEYED STATE) its own items, and (FITS STATE R) that a label
		# is one of a block
		(define (known-chain way back t place field j-set j-below word-is keyed fits)
			(define (name s) (string->symbol (str s (number->string t))))
			(define place-is (string->symbol (str "sx_isPlace_" (symbol->string place))))
			(define place-set (string->symbol (str "sx_" (symbol->string place) "_set")))
			(define not-reg `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne place 'pReg))))
			(define (gen st) (core-of (has st 'core) 'gen-below))
			(define (words st)
				(let* ((name (snd (pre-of st 'anl))) (at `(iand ,(has st 'area) ,name)))
					(append (item-proofs st 'Qa "a") (append (item-proofs st 'Qv field) (append (keyed st)
						(list (cons '(load A "item") (item-at st)) (cons '(below X) name) (cons '(fact (ltu X 4096)) (snd name)) (cons '(name X) `(Lsyl blr_nameSum ,at))
							(cons '(base Q) `(Lsyl blr_nameArea ,at)) (cons '(below G) (gen st))))))))
			(define (fresh st)
				(let* ((x (λ (i) (name-at st i))) (g (gen st)) (j (j-below st)) (value (pre-of st 'anr 'anl)) (eq (word-is (fst g))))
					`(iand (iand (iand (iand ,(pre-of st 'anl) (Lsyl ,place-is ,value))
							(iand (mpbid ,(congr 'congr_bls_is same eq same same same) (Lsyl (!! ,(name "bls_isOf") ,(x 1) ,(x 2) ,(x 3) ,(x 4)) (iand (iand ,(fst g) ,j) ,value)))
								(iand (La1i (ax_mp tru (!! bls_widthSet ,(x 5) ,(x 6) ,j-set))) (La1i (ax_mp tru bls_widensSet))))) ,(fst j))
						(iand (mpbid ,(congr 'congr_yb_bits same eq) (Lsyl blm_bitsOf (Lsyl ,(name "blr_kindBits") (iand ,g ,j)))) (Lsyl blm_loadBits ,(fst (item-word st field)))))))
			(define (regs st)
				(let* ((old (pth (has st 'was) 'anl)) (regs (pth old 'anr)) (cx (pre-of st 'anl 'anl)) (is `(Lsyl ,place-is ,(pre-of st 'anr 'anl))) (r (name-at st 0)))
					`(iand (iand (Lsyl abl_setOk (iand (iand ,(pth regs 'anl 'anl) ,cx) (iand ,is ,not-reg))) (mEqTrd (Lsyl natvEq (Lsyl list_lenEq ,(snd args))) ,(pth regs 'anl 'anr)))
						(mpbird (Lsyl blr_labelsEq ,(fst args)) (Lsyl (!! blr_labelsPut ,r)
							(iand (iand ,(core-of (pth old 'anl 'anl) 'places-type) (iand ,cx ,is)) (iand ,(snd regs) ,(fits st r))))))))
			(define sets `((ax_mp (ax_mp hY ,place-set) (ax_mp hX (ax_mp hS bl_setSet))) (abp_setSet hD (xSetP sxd_natvSet ,j-set)) hI))
			(via-way way words
				(via-assign 'sxd_natvSet fresh
					(returned back (via-way back (λ (st) '())
						(replace 'places (λ (st) (sym (fst args))) (requeue (λ (st) (sym (snd args))) (finish-row sets regs))))))))
		(define used 20)
		(define (most-of way back) (+ (apply way-steps way) (+ assign-steps (apply way-steps back))))
		(define (grows core) (let ((i (core-of core 'nat-i))) `(iand ,i (Lsyl ordIrrefl ,i))))
		(define named-pre #"blt_isName Cx /\ (sx_isNat Kx /\ ")
		(define hyps '((hX "xSet Cx") (hY "xSet Kx") (hS "xSet Sr") (hD "xSet D")))
		(define run-args (append (take pool used) (map car set-hyps)))

		(define const-item '("blc_op_const" "Nw" "(natv Cx)" "Bi" "Ci" "Di" "(natv Kx)"))
		(define const-to '("(bl_set Sr Cx (sx_pConst Kx))" "(yb_set D (natv Cx) Nw)" "I"))
		(define const-hyps (append hyps '((hW "xSet Nw"))))
		(define const-most (most-of const-way const-back))
		(define (const-words st)
			(let* ((width (rest-of st 'anl)) (nats `(iand (iand (iand ,(rest-of st 'anr 'anl) ,(pth width 'anl 'anl)) ,(rest-of st 'anr 'anr)) ,(snd width)))
					(below `(Lsyl blr_width65 (iand ,(pth width 'anl 'anl) ,(snd width)))) (last `(Lsyl blr_widthLess ,nats)))
				(append (item-proofs st 'Qw "n") (list (cons '(below Nw) below) (cons '(below Nm) last) (cons '(fact (ltu Nm 64)) (snd last))
					(cons '(fact (sub Nw 1)) `(iand (Lsyl blr_widthSum ,nats) (iand ,(below-word 65 below) ,(below-word 64 last))))))))
		(define F (add-run F "blr_sinkConstRun" '(Cx Kx Nw Nm Bi Ci Di) const-hyps "sink-const" const-item const-to 1 (str named-pre #"(blt_isWidth Nw /\ (pNat Nm /\ pAdd (ms mz) Nm = Nw)))") const-most used grows
			(known-chain const-way const-back 2 'pConst "v" 'hW (λ (st) (let ((w (rest-of st 'anl))) `(Lsyl blr_width256 (iand ,(pth w 'anl 'anl) ,(snd w))))) (λ (g) same) const-words
				(λ (st r) `(La1i (ax_mp tru (!! blr_constLabels ,r)))))))
		(define item-hyps '((hE "xSet Ci") (hF "xSet Di")))
		(define F (add-row F "blr_sinkConst" '(Cx Kx Nw Bi Ci Di) (append const-hyps (cons '(hT "xSet Bi") item-hyps)) "sink-const" const-item const-to 1 (str named-pre "blt_isWidth Nw)") const-most
			(append (take pool used) '(j)) `(,(num 1) hW sxd_natvSet hT hE hF sxd_natvSet)
			(λ (context pre labelled)
				`(Lmpd (Lsyl (!! blr_widthPred j) ,(pth pre 'anr 'anr)) (!! opsElim j (exp (Lsyl (!! blr_sinkConstRun ,@run-args ,@(map car const-hyps))
					(iand (Lsyl ,context anl) (iand (Lsyl ,(pth pre 'anl) anl) (iand (Lsyl ,(pth pre 'anr 'anl) anl) (iand (Lsyl ,(pth pre 'anr 'anr) anl) anr)))))))))))

		(define addr-item '("blc_op_addr" "Nw" "(natv Cx)" "(natv Kx)" "Ci" "Di" "Vi"))
		(define addr-to '("(bl_set Sr Cx (sx_pLab Kx))" "(yb_set D (natv Cx) mz)" "I"))
		(define addr-most (most-of addr-way addr-back))
		(define F (add-run F "blr_sinkAddrRun" '(Cx Kx Nw Ci Di Vi Nc) hyps "sink-addr" addr-item addr-to 1
			(str named-pre #"((pNat (natv Kx) /\ paLT (natv Kx) Nb) /\ (mem_raw_loadRel M (pAdd A blf_block_count) u8 Nc /\ paLT (natv Kx) Nc)))") addr-most used grows
			(known-chain addr-way addr-back 3 'pLab "b" (num 0) (λ (st) `(La1i (iani ,(bkM-nat 0) ,(bkM-lt 0 256)))) (λ (g) `(Lsyl blr_labelWord ,g))
				(λ (st) (list (cons '(load A "block-count") (rest-of st 'anr 'anl)) (cons '(fact (ltu Vx Nc)) (rest-of st 'anr 'anr))))
				(λ (st r) `(Lsyl (!! blr_labelKept ,r) ,(rest-of st 'anl))))))
		(define F (add-row F "blr_sinkAddr" '(Cx Kx Nw Ci Di Vi) (append hyps (append '((hW "xSet Nw") (hT "xSet Vi")) item-hyps)) "sink-addr" addr-item addr-to 1 "blt_isName Cx /\\ sx_isNat Kx" addr-most
			(append (take pool used) '(i n a q r j)) `(,(num 2) hW sxd_natvSet sxd_natvSet hE hF hT)
			(λ (context pre labelled)
				(let ((block `(Lsyl (!! blr_labelledAddr i n a q r j hW sxd_natvSet sxd_natvSet hE hF hT) ,labelled)))
					`(Lmpd ,(snd block) (!! opsElim j (exp (Lsyl (!! blr_sinkAddrRun ,@run-args ,@(map car hyps))
						(iand (Lsyl ,context anl) (iand (Lsyl ,(fst pre) anl) (iand (Lsyl ,(snd pre) anl) (iand (Lsyl ,(fst block) anl) anr))))))))))))
))
