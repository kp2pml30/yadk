# What `row-new` pushes, as the items and as the ways need them: 8 for sizes that are known, small and not 0 together, 25 for the others
(define-library (backend baseline proof newitems)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof objects) current part)
		(only (backend baseline proof follows) add-def)
		(only (backend baseline proof several) several-way made-text words-items)
		(only (backend baseline proof checks) ops-text small-name)
		(prefix (only (backend baseline proof halves) F) backend/baseline/proof/halves:)
		(prefix (only (backend baseline proof lists) F) backend/baseline/proof/lists:)
		(prefix (only (backend baseline proof kinds) F) backend/baseline/proof/kinds:))
	(export F prefix-of suffix-of known-pushed unknown-pushed known-way unknown-way known-given unknown-given half-of slots-text)
	(begin
		(define F (unit "backend/baseline/proof/newitems"))
		(import-unit F backend/baseline/proof/halves:F)
		(import-unit F backend/baseline/proof/lists:F)
		(import-unit F backend/baseline/proof/kinds:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define F (congr-lemmas F '((blt_words 8 #t))))
		(define same '(La1i mEqId))
		(define names (offset "blc_names"))
		(define names-text (number-text names))
		(define half (expt 2 32))
		(define most-words (expt 2 48))
		(define most-text (number-text most-words))
		(define small (- (expt 2 64) 1))
		(define end-block "row-new+764")

		# --The pushes, from the block behind the checks on
		(define makes-classes '(M A S Zs Dp Is Js Oc Bl Ar Kt P L R N))
		(define (makes-raw bl ar kt)
			(str #"A. p (((mem_raw_loadRel M (pAdd A blf_top) u8 p /\ (blr_fitsIn A p Oc /\ ~ paLT (pAdd A blf_blocks) (pAdd p blr_deepest))) /\ "
				#"(blm_area M p Oc /\ blm_apart (pAdd A mz) (pAdd A blf_stack) (pAdd p mz) (pAdd p Oc))) -> "
				#"(A. m ((blm_same (blr_pushed A p Oc) M m /\ (mem_raw_loadRel m (pAdd A blf_top) u8 (pAdd p Oc) /\ blr_grows m A S Zs Dp p (pAdd p Oc) Is Js)) -> "
				"blp_ok P L R bln_next m (sxd_from1 (cgr_w A mz)) b N) -> blp_ok P L R " bl " M (sxd_from1 " ar ") b (pAdd " kt " N)))"))
		(define F (add-def F 'blr_makesAt `((,@makes-classes class) (b set) (dummy p m set)) (makes-raw "Bl" "Ar" "Kt")))
		(theorem F blr_makesAtAll ((M A S Zs Dp Is Js Oc Bl Ar Kt P L R N class) (b set) (bound p m set)) (str "blr_makesAt M A S Zs Dp Is Js Oc Bl Ar Kt P L R N b -> " (makes-raw "Bl" "Ar" "Kt")) 'Lid)
		(theorem F blr_makesFrom ((M A S Zs Dp Is Js Oc Bl Bk Ar Kt Km P L R N class) (b set) (bound p m set))
			(str "(blp_ok P L R Bl M (sxd_from1 Ar) b (pAdd Kt N) -> blp_ok P L R Bk M (sxd_from1 (cgr_w A mz)) b (pAdd Km N)) /\\ blr_makesAt M A S Zs Dp Is Js Oc Bl Ar Kt P L R N b -> "
				"blr_makes M A S Zs Dp Is Js Oc Bk Km P L R N b")
			`(!! iald p (exp (exp (Lmpd (Lmpd anr (Lmpd anlr (Lsyl (!! eal p) (Lsyl (!! blr_makesAtAll p m) ,(on 'anl 'anl 'anr))))) ,(on 'anl 'anl 'anl))))))

		# --The words of the item in 2 parts, from the proofs of what is said of them and of `split-text`
		(define split-text (str #"(((pNat Vx /\ paLT Vx " most-text #") /\ (pNat Es /\ paLT Es " most-text #")) /\ (pAdd Es Vx = E /\ (yb_bits u40 E /\ yb_bits u40 Es)))"))
		(define behind-text "cgr_sum Lk (pAdd mz (pMul u8 Vx)) Ls")
		(theorem F blr_partLess ((D V E class)) #"(pNat D /\ pNat V) /\ pAdd D V = E -> ~ paLT E V" (proof (by lia :cert ((0 1)))))
		(theorem F blr_partsFew ((D V E class)) (str #"((pNat D /\ pNat V) /\ pNat E) /\ (pAdd D V = E /\ paLT E " names-text #") -> (paLT V " most-text #" /\ paLT D " most-text #") /\ paLT D " names-text)
			(proof (by lia :cert ((((0 1) (1 1)) ((0 1) (1 1))) ((0 1) (1 1))))))
		(theorem F blr_plainSum ((L V X class)) #"(pNat L /\ pNat V) /\ pAdd L (pAdd mz (pMul u8 V)) = X -> pAdd L (pMul u8 V) = X" (proof (by lia :cert ((0 1)))))
		(define (prefix-of split) (λ (w e l s)
			(let ((v (pth split 'anl 'anl 'anl)) (d (pth split 'anl 'anr 'anl)))
				(list `(Lsyl blr_wordsPrefix (iand ,w (iand (iand ,e ,v) (Lsyl blr_partLess (iand (iand ,d ,v) ,(pth split 'anr 'anl)))))) v s))))
		(define (suffix-of split behind) (λ (w e l s)
			(let ((v (pth split 'anl 'anl 'anl)) (d (pth split 'anl 'anr 'anl)))
				(list `(mpbid ,(congr 'congr_blt_words same same same same `(Lsyl blr_plainSum (iand (iand ,l ,v) ,(fst behind))) same same same) (Lsyl blr_wordsSuffix (iand ,w (iand (iand (iand ,l ,v) ,d) ,(pth split 'anr 'anl))))) d s))))
		# in `makes` what is given comes behind `words-text`, the split 1st
		(define (given-at i count) (part i count (on 'anl 'anl 'anl)))
		(define (froms count)
			(let ((split (given-at 1 count)) (behind (given-at 2 count)))
				(cons (list 'Lk 'Vx "(blr_prefix X Vx)" 2 'Wk (prefix-of split)) (list 'Ls 'Es "(blr_suffix X Vx)" 2 'Wk (suffix-of split behind)))))

		# --What is pushed
		(define scratch 4095)
		(define (pushes-of froms)
			(define (made . fronts) (list 'list "jump" '(lin 1 (1 Cx)) fronts (car froms)))
			(define failed (list 'list "jump" '(lin 1 (1 Dx)) '(1 2) (cdr froms)))
			# where the heap has the room, and where not
			(define with-room (list failed (list "branch" 0 0 scratch 0 0 0) (list "ltu" 0 scratch 2 0 0 0) '("add" 64 0 1 0 0 0)))
			(define placed (list (made 0 2 scratch) (list "add" 64 scratch 1 scratch 0 0)))
			(define (none-of-it) (list "eq" 0 scratch scratch 0 0 0))
			(define known (append placed (append (list (list "const" 64 scratch 0 0 0 '(lin 8 (8 Va)))) (append with-room (list '("const" 64 0 0 0 0 (lin 0 (8 Va) (8 Qo))))))))
			(define unknown
				(append (list failed)
					(append placed
						(append (list (list "shl" 64 scratch scratch 0 0 3) (list "add" 64 scratch '(lin 2 (1 Ax)) scratch 0 0) (list "const" 64 scratch 0 0 0 1))
							(append with-room
								(append (list '("shl" 64 0 0 0 0 3) '("add" 64 0 (lin 2 (1 Ax)) 0 0 0) '("lshr" 0 0 0 0 0 3) '("add" 64 0 (lin 2 (1 Bx)) 0 0 0) '("const" 64 0 0 0 0 15) (made 1 2 0))
									(list (list "branch" 0 0 scratch 0 0 0) (none-of-it) (list "add" 64 scratch '(lin 2 (1 Ax)) '(lin 2 (1 Bx)) 0 0) (list "branch" 0 0 scratch 0 0 0) (none-of-it) '("const" 64 0 0 0 0 0)
										(list "add" 64 scratch scratch 0 0 0) '("lshr" 0 0 (lin 2 (1 Bx)) 0 0 32) (list "lshr" 0 scratch '(lin 2 (1 Ax)) 0 0 32))))))))
			(list known unknown))
		(define known-pushed (car (pushes-of (froms 7))))
		(define unknown-pushed (cadr (pushes-of (froms 6))))

		# --The 2 ways
		(define (block-text x) (str "(pNat " x #" /\ paLT " x " " (number-text small) ")"))
		(define (half-of x) (str "(pNat " x #" /\ paLT " x " " (number-text half) ")"))
		# Qo slots hold the Vb octets
		(define slots-text (str "cgr_shr u8 (pAdd " (number-text 15) " Vb) Qo"))
		(define shared-items
			(append words-items
				(list '(word Ls) (list 'load 'A (current "v") 'Vx) (list 'below 'Vx most-words) (list 'below 'Es most-words) '(fact (sub E Vx) Es "(pAdd Es Vx = E /\\ (yb_bits u40 E /\\ yb_bits u40 Es))")
					(list 'fact '(add Lk (lin 0 (8 Vx))) 'Ls behind-text) (list 'load 'A (current "c") 'Cx) (list 'below 'Cx small) (list 'load 'A (current "d") 'Dx) (list 'below 'Dx small)
					(list 'below 'Ax small-name) (list 'below 'Bx small-name))))
		(define known-items
			(append shared-items (list (list 'below 'Va half) (list 'below 'Vb half) (list 'below 'Qo half) (list 'fact '(shr 3 (lin 15 (1 Vb))) 'Qo slots-text))))
		(define unknown-items (append shared-items (list '(word Va) '(word Vb))))
		(define (args-of f) (list (list 1 f) '(at A 0) 'Ax 'Bx 'Va 'Vb))
		(define known-way (several-way "blr_new_known" end-block '() known-items known-pushed (args-of 1)))
		(define unknown-way (several-way "blr_new_unknown" end-block '() unknown-items unknown-pushed (args-of 0)))
		(define shared-given
			(list
				(cons split-text (λ (p area) (list (cons '(below Vx) (pth p 'anl 'anl)) (cons '(below Es) (pth p 'anl 'anr)) (cons '(fact (sub E Vx)) (snd p)))))
				(cons behind-text (λ (p area) (list (cons '(word Ls) (snd p)) (cons '(fact (add Lk (lin 0 (8 Vx)))) p))))
				(cons (str "(" (block-text "Cx") #" /\ " (block-text "Dx") ")") (λ (p area) (list (cons '(below Cx) (fst p)) (cons '(below Dx) (snd p)))))
				(cons ops-text (λ (p area) (list (cons '(below Ax) (fst p)) (cons '(below Bx) (snd p)))))))
		(define known-given
			(append shared-given
				(list (cons (str "(" (half-of "Va") #" /\ " (half-of "Vb") ")") (λ (p area) (list (cons '(below Va) (fst p)) (cons '(below Vb) (snd p)))))
					(cons (str "(" (half-of "Qo") #" /\ " slots-text ")")(λ (p area) (list (cons '(below Qo) (fst p)) (cons '(fact (shr 3 (lin 15 (1 Vb)))) (snd p))))))))
		(define unknown-given (append shared-given (list (cons #"(yb_bits u40 Va /\ yb_bits u40 Vb)" (λ (p area) (list (cons '(word Va) (fst p)) (cons '(word Vb) (snd p))))))))

		# --Both sizes are known as numbers below 2^32 that are not 0 together, and the items
		(define (fixed-text a b)
			(str "((Za = pr u2 " a #" /\ Zb = pr u2 " b #") /\ (paLT " a " " (number-text half) #" /\ (paLT " b " " (number-text half) #" /\ ~ pAdd " a " " b " = mz)))"))
		(def F blr_fixedSizes ((Za Zb class) (dummy a b set)) wff (str "E. a E. b " (fixed-text "a" "b")))
		(theorem F blr_fixedOf ((Za Zb class) (bound a b set)) (str (fixed-text "a" "b") " -> blr_fixedSizes Za Zb") (named (ex '(a b) 'Lid)))
		(def F blr_newKnownItems ((Va Qo Cx Dx Es Vx X Is class)) class (made-text known-pushed))
		(def F blr_newItems ((Ax Bx Cx Dx Es Vx X Is class)) class (made-text unknown-pushed))
	))
