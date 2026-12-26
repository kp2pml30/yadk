# `row-new` as `blr_lift`: 8 items for sizes that are known, small and not 0 together, 25 for the others
(define-library (backend baseline proof newrow)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt bkM-ne)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way way-steps below-word)
		(only (backend baseline proof objects) current part add-public field-hyp field-set set-binders)
		(only (backend baseline proof follows) add-def)
		(only (backend baseline proof several) several-way makes made-text names-of-items add-new with-listed listed-set words-items fields-of from-of)
		(only (backend baseline proof lists) row-by lists-op)
		(only (backend baseline proof checks) new-head new-vars new-front asked-text ops-text ok-at all-read small-name start-steps turn-steps)
		(only (backend baseline proof kinds) flag-args words-of here-text small-sum kinds-steps sizes-steps)
		(prefix (only (backend baseline proof halves) F) backend/baseline/proof/halves:)
		(prefix (only (backend baseline proof lists) F) backend/baseline/proof/lists:)
		(prefix (only (backend baseline proof kinds) F) backend/baseline/proof/kinds:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/newrow"))
		(import-unit F backend/baseline/proof/halves:F)
		(import-unit F backend/baseline/proof/lists:F)
		(import-unit F backend/baseline/proof/kinds:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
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
		(theorem F blr_partLess ((D V E class)) #"(pNat D /\ pNat V) /\ pAdd D V = E -> ~ paLT E V" (proof (by lia :cert ((0 -1)))))
		(theorem F blr_partsFew ((D V E class)) (str #"((pNat D /\ pNat V) /\ pNat E) /\ (pAdd D V = E /\ paLT E " names-text #") -> (paLT V " most-text #" /\ paLT D " most-text #") /\ paLT D " names-text)
			(proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1)) ((0 1) (1 1))))))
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

		# --The 2 ways, and what they make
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
		(define F (makes (apply way (cons F known-way)) 'blr_newKnownMakes known-way new-head known-pushed known-given '(Vb) 0 (flag-args 1)))
		(define F (makes (apply way (cons F unknown-way)) 'blr_newUnknownMakes unknown-way new-head unknown-pushed unknown-given '(Va Vb) 0 (flag-args 0)))

		# --All checks as 1 step, in front of the pushes
		(define base-steps (+ start-steps (+ kinds-steps sizes-steps)))
		(define (total kp) (str "(pAdd (pMul " (number-text turn-steps) " E) " kp ")"))
		(define chain-steps (total (str "(pAdd " (number-text base-steps) " Kp)")))
		(define (sizes-behind m) (str "(pAdd " (number-text kinds-steps) " (pAdd " (number-text sizes-steps) " " m "))"))
		(define (turns-behind m) (str "(pAdd (pMul " (number-text turn-steps) " E) " m ")"))
		(define push-behind "(pAdd Kp N)")
		(theorem F blr_newSteps ((E Kp N class))
			(str #"(pNat E /\ pNat Kp) /\ pNat N -> pAdd " (number-text start-steps) " " (turns-behind (sizes-behind push-behind)) " = pAdd " chain-steps " N") (proof (by lia)))
		(define checked-text
			(str "((" (new-front "N") #" /\ (" asked-text #" /\ " ops-text #")) /\ ((blr_areWords X /\ " all-read #") /\ (pNat E /\ paLT E " names-text ")))"))
		(define both-words (str "(" (words-of "Ax" "Ka" "Ga" "Va") #" /\ " (words-of "Bx" "Kb" "Gb" "Vb") ")"))
		(define known-sizes (str "((" (here-text "Ka" "Ga") #" /\ " (here-text "Kb" "Gb") #") /\ " small-sum ")"))
		(define chain-classes `(M A B C O S E X P L R N Tk ,@new-vars Ka Ga Va Kb Gb Vb Sk Kp))
		(define chain-sets `((hM "xSet M") (hA "xSet A") (hVa "xSet Va") (hVb "xSet Vb") ,@(set-binders new-vars)))
		(define names-bound '(a a1 i v l s w h z m j g q c y))
		(define (add-chain F name flagged more f)
			(let* ((given (λ steps (apply pth (cons 'anl steps)))) (front (λ steps (apply given (append '(anl anl anl) steps)))) (ready (front 'anl 'anl)) (nat-n (pth ready 'anl 'anr)) (nat-e (given 'anl 'anr 'anr 'anl))
					(ops (given 'anl 'anl 'anr 'anr)) (at-steps (λ (nat) `(iand (iand (Lsyl blr_readyWith (iand ,ready ,nat)) ,(front 'anl 'anr)) ,(front 'anr))))
					(nat-1 `(sylc pAddNat (La1i hK) ,nat-n)) (nat-2 `(sylc pAddNat ,(n kinds-steps) (sylc pAddNat ,(n sizes-steps) ,nat-1))) (nat-3 `(sylc pAddNat (sylc pMulNat ,(n turn-steps) ,nat-e) ,nat-2))
					(sizes `(Lmpd anr (Lsyl (!! ,flagged m g j z hM hA hAx hBx hVa hVb) (iand (iand (iand ,(at-steps nat-1) ,(given 'anl 'anr 'anr 'anr)) (iand ,ops ,(given 'anr 'anl))) ,(given 'anr 'anr)))))
					(turns `(Lsyl (!! blr_newNames ,@names-bound hM) (iand
						(iand (iand ,(at-steps nat-2) (iand ,(lists-op 3 new-head) ,(given 'anl 'anr 'anr 'anr))) (iand (iand ,(given 'anl 'anr 'anl 'anl) ,ops) (iand ,(given 'anl 'anr 'anl 'anr) ,nat-e))) ,sizes)))
					(text (str "(" checked-text #" /\ (" both-words #" /\ " more ")) -> " (ok-at end-block (flag-args f) push-behind) " -> " (ok-at "row-new" "(cgr_w A mz)" (str "(pAdd " chain-steps " N)"))))
					(own (string->symbol (str (symbol->string name) "_own"))) (hyps (append chain-sets '((hK "pNat Kp")))))
				(add-theorem
					(add-theorem F own `((,@chain-classes class) (b set) (bound ,@names-bound set) ,@hyps) text
						`(exp (mpbid ,(congr 'congr_blp_ok same same same same same same same `(Lsyl blr_newSteps (iand (iand ,nat-e (La1i hK)) ,nat-n)))
							(Lmpd ,turns (Lsyl (!! blr_newStart m hM ,@(map field-hyp new-vars)) (iand ,(at-steps nat-3) (iand ,(given 'anl 'anl 'anr 'anl) ,ops)))))))
					name `((,@chain-classes class) (b set) ,@hyps) text (named `(,own ,@(map car hyps))))))
		(define F (add-chain F 'blr_newKnownChain 'blr_sizesTold known-sizes 1))
		(define F (add-chain F 'blr_newUnknownChain 'blr_sizesUntold (str "~ " known-sizes) 0))
		(theorem F blr_startsBits ((M T Q L S E V X class))
			#"(blt_words M T Q mz L S E X /\ ((pNat E /\ pNat V) /\ ~ paLT E V)) /\ yb_bits u40 L -> yb_bits u40 (pAdd L (pAdd mz (pMul u8 V)))" (named 'blr_startBits))

		# --The rows
		(define shared-text
			(str #"(((pr blc_names Ct e. Y /\ ((pNat Cx /\ paLT Cx Ct) /\ (pNat Dx /\ paLT Dx Ct))) /\ " ops-text #") /\ ((blr_areWords X /\ " all-read #") /\ ((pNat E /\ paLT E " names-text #") /\ ((pNat Es /\ pNat Vx) /\ pAdd Es Vx = E))))"))
		# K deep behind the premise of the row, what the item at work is, and the state
		(define (base k . steps) (apply pth (cons (up k) steps)))
		(define (given k . steps) (apply base (cons k (append '(anl anl anr) steps))))
		(define (shared k . steps) (apply given (cons k (cons 'anl steps))))
		(define (ranked k) `(Lsyl (blr_aboveAt hM hY) (iand ,(base k 'anl 'anl 'anl 'anr 'anl) ,(base k 'anr 'anr 'anr 'anl))))
		(define (seen k x) `(iand ,(ranked k) (iand ,(shared k 'anl 'anl 'anr x 'anl) (iand ,(shared k 'anl 'anl 'anl) ,(shared k 'anl 'anl 'anr x 'anr)))))
		(define (op-at k x) (shared k 'anl 'anr x))
		(define (looked k x hX pair-set) `(Lsyl blr_look (Lsyl (blr_knownFind hM hY ,hX ,pair-set) (iand ,(ranked k) (iand (Lsyl blr_nameSmall ,(op-at k x)) ,(given k 'anr 'anl x))))))
		(define (count-of k) (shared k 'anr 'anr 'anl))
		(define (parts-of k) (shared k 'anr 'anr 'anr))
		(define (few-of k) `(Lsyl blr_partsFew (iand (iand ,(pth (parts-of k) 'anl) ,(fst (count-of k))) (iand ,(snd (parts-of k)) ,(snd (count-of k))))))
		(define (split-of k)
			(let ((few (few-of k)) (nat-d (pth (parts-of k) 'anl 'anl)) (nat-v (pth (parts-of k) 'anl 'anr)))
				`(iand (iand (iand ,nat-v ,(pth few 'anl 'anl)) (iand ,nat-d ,(pth few 'anl 'anr))) (iand ,(snd (parts-of k)) (iand ,(below-word names (count-of k)) ,(below-word names `(iand ,nat-d ,(snd few))))))))
		# WORDS proves `words-text` of the item at work
		(define (behind-of k words)
			`(iand ,same (Lsyl blr_startsBits (iand (iand ,(pth words 'anr 'anl) (iand (iand ,(fst (count-of k)) ,(pth (parts-of k) 'anl 'anr)) (Lsyl blr_partLess ,(parts-of k)))) (Lsyl blm_loadBits ,(pth words 'anl 'anr 'anl))))))
		(define (intros steps leaf)
			(let loop ((steps steps) (k 0))
				(if (null? steps) (leaf k)
					`(Lmpd ,((cdr (car steps)) k) ,(foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,(loop (cdr steps) (+ k 1))) (car (car steps)))))))
		(define (openings set-a set-b)
			(list
				(cons '(t) (λ (k) `(Lsyl (!! blr_blockSeen t hM hY hCt) ,(seen k 'anl))))
				(cons '(t1) (λ (k) `(Lsyl (!! blr_blockSeen t1 hM hY hCt) ,(seen k 'anr))))
				(cons '(l s2) (λ (k) `(Lsyl (!! blr_highWords l s2) (iand ,(lists-op 3 new-head) ,(base k 'anr 'anl 'anr)))))
				(cons '(s r g v) (λ (k) `(Lsyl (!! blr_lookedOut s r g v) ,(looked k 'anl 'hAx set-a))))
				(cons '(s1 r1 g1 v1) (λ (k) `(Lsyl (!! blr_lookedOut s1 r1 g1 v1) ,(looked k 'anr 'hBx set-b))))))
		# behind all of them
		(define last 5)
		(define words-now (at 5 3))
		(define (look-a . steps) (apply pth (cons (at 5 4) steps)))
		(define (look-b . steps) (apply pth (cons 'anr steps)))
		(define scope-same `(sylc abp_loadUniq ,(look-b 'anl 'anr 'anl) ,(look-a 'anl 'anr 'anl)))
		(define asked
			`(iand (Lsyl blr_partLess ,(parts-of last)) (iand ,(fst (at 5 1)) (iand ,(snd (at 5 1)) (mpbid ,(congr 'congr_paLT same `(sylc abp_loadUniq ,(fst (at 5 2)) ,(fst (at 5 1)))) ,(snd (at 5 2)))))))
		(define checked
			`(iand (iand (iand ,(base last 'anr 'anl) ,(base last 'anr 'anr 'anl)) (iand ,asked ,(shared last 'anl 'anr))) (iand ,(shared last 'anr 'anl) ,(count-of last))))
		(define both-blocks `(iand (Lsyl (blr_blockSmall hM hY hCt) ,(seen last 'anl)) (Lsyl (blr_blockSmall hM hY hCt) ,(seen last 'anr))))
		(define state-now `(iand ,(base last 'anr 'anl) ,(base last 'anr 'anr 'anl)))
		(define (makes-hyps pushed) (map (λ (x) (if (memq x '(Lk Wk)) 'xSetS (if (eq? x 'Ls) 'blm_addSet (field-hyp x)))) (add-new new-vars (names-of-items pushed))))
		(theorem F blr_makesC ((M A S Zs Dp Is Js Oc Bl Kt Ku P L R N class) (b set))
			"Kt = Ku -> (blr_makes M A S Zs Dp Is Js Oc Bl Kt P L R N b <-> blr_makes M A S Zs Dp Is Js Oc Bl Ku P L R N b)" (proof (by congr)))
		# the set of all items, where the premise of the row and then the words of the item at work are in the context
		(define words-first
			(let* ((load-nat (λ (p) (fst (snd `(Lsyl blm_loadBits ,p))))) (list-at (load-nat (on 'anr 'anl 'anr 'anl))) (shift-at (load-nat (on 'anr 'anl 'anr 'anr))))
				(λ (proof) (let ((ps (proof (on 'anr 'anr 'anl) (fst (count-of 0)) list-at shift-at))) `(iand ,(car ps) (iand ,(cadr ps) ,(caddr ps)))))))
		(define (new-set pushed)
			(let ((parts (list (cons 'Vx (prefix-of (split-of 0))) (cons 'Es (suffix-of (split-of 0) (behind-of 0 'anr))))))
				(fold (λ (made xs)
						(if (eq? (car xs) 'list) (with-listed xs (listed-set xs (words-first (cdr (assq (cadr (from-of xs)) parts)))) made)
							`(Lsyl blr_setPair (iand (La1i ,(pS (apply pS (map field-set (fields-of xs))) (pS (num 0) (num 0)))) ,made))))
					'(La1i hIs) pushed)))
		# WORDS-A and WORDS-B are of the names, MORE what is said of the sizes, OWN what only this way is given
		(define (new-makes name chain way pushed hVa hVb words-a words-b more own)
			(let ((steps (apply way-steps way)))
				`(mpbid (Lsyl blr_makesC ,(congr 'congr_pAdd same `(La1i ,(bkM-add base-steps steps))))
					(Lsyl blr_makesFrom (iand
						(Lsyl (,chain hM hA ,hVa ,hVb ,@(map field-hyp new-vars) ,(bkM-nat steps)) (iand ,checked (iand (iand ,words-a ,words-b) ,more)))
						(Lsyl (,(string->symbol (str (symbol->string name) "_own")) hM hIs hDp ,@(makes-hyps pushed))
							(iand (iand ,words-now (iand ,(split-of last) (iand ,(behind-of last words-now) (iand ,both-blocks (iand ,(shared last 'anl 'anr) ,own))))) ,state-now)))))))
		# the words of the 2nd name with the block at work that the 1st says
		(define (words-of-b p) `(iand ,(fst p) (iand ,(look-a 'anl 'anr 'anl) ,(pth p 'anr 'anr))))

		# a name that is known as a number
		(define (cases-text g s z r v) (str "((" g " = " s #" /\ " z " = pr " r " " v #") \/ (~ " g " = " s #" /\ " z " = pr mz mz))"))
		(theorem F blr_knownNumber ((M A X V R G W Sk class) (hV "xSet V") (hR "xSet R") (hW "xSet W"))
			(str (words-of "X" "R" "G" "W") #" /\ " (cases-text "G" "Sk" "pr u2 V" "R" "W") " -> " (words-of "X" "u2" "G" "V") #" /\ G = Sk")
			(let ((pair `(xInjD ,(num 2) hV hR hW (Lsyl anr anr))))
				`(Lmpd anr (eord
					(exp (iand
						(iand (iand (mpbird ,(congr 'congr_bla_words same same `(sylc pAddEq (Lsyl anl ,pair) ,same) `(Lsyl anr ,pair)) ,(on 'anl 'anl 'anl 'anl)) ,(on 'anl 'anl 'anl 'anr))
							(iand ,(on 'anl 'anl 'anr 'anl) (La1i (iani ,(bkM-nat 2) ,(bkM-lt 2 65536)))))
						(Lsyl anl anr)))
					(exp (sylc absurd (La1i ,(bkM-ne 2 0)) (Lsyl anl (xInjD ,(num 2) hV ,(num 0) ,(num 0) (Lsyl anr anr)))))))))
		# both names are numbers below 2^32 that aren't 0 together
		(define (fixed-text a b)
			(str "((Za = pr u2 " a #" /\ Zb = pr u2 " b #") /\ (paLT " a " " (number-text half) #" /\ (paLT " b " " (number-text half) #" /\ ~ pAdd " a " " b " = mz)))"))
		(def F blr_fixedSizes ((Za Zb class) (dummy a b set)) wff (str "E. a E. b " (fixed-text "a" "b")))
		(theorem F blr_fixedOf ((Za Zb class) (bound a b set)) (str (fixed-text "a" "b") " -> blr_fixedSizes Za Zb") (named (ex '(a b) 'Lid)))
		(theorem F blr_hereIs ((G S Z P Q class)) #"((G = S /\ Z = P) \/ (~ G = S /\ Z = Q)) /\ G = S -> Z = P"
			'(Lmpd anl (eord (exp (Lsyl anr anr)) (exp (sylc absurd (Lsyl anl anr) (Lsyl anr anl))))))
		(theorem F blr_sizesKnown ((Za Zb R G R1 G1 S1 Sk class) (bound v v1 set))
			(str "((" (cases-text "G" "Sk" "Za" "R" "v") #" /\ " (cases-text "G1" "S1" "Zb" "R1" "v1") #") /\ S1 = Sk) /\ (((R = u2 /\ G = Sk) /\ (R1 = u2 /\ G1 = Sk)) /\ (paLT v "
				(number-text half) #" /\ (paLT v1 " (number-text half) #" /\ ~ pAdd v v1 = mz))) -> blr_fixedSizes Za Zb")
			(let ((number (λ (cases here is-2) `(mEqTrd (Lsyl blr_hereIs (iand ,cases ,here)) (Lsyl congr_pr (iand ,is-2 ,same))))))
				`(Lsyl (!! blr_fixedOf v v1) (iand
					(iand ,(number (on 'anl 'anl 'anl) (on 'anr 'anl 'anl 'anr) (on 'anr 'anl 'anl 'anl))
						,(number (on 'anl 'anl 'anr) `(mEqTrd ,(on 'anr 'anl 'anr 'anr) (opsSym ,(on 'anl 'anr))) (on 'anr 'anl 'anr 'anl)))
					,(on 'anr 'anr)))))

		(define (names-text za zb) (str "(pr Ax " za " e. Y /\\ pr Bx " zb " e. Y)"))
		(define (more-at . steps) (apply given (cons last (cons 'anr (cons 'anr steps)))))
		(define (new-row F name more text pushed way set-a set-b makes)
			(row-by add-public F name "row-new" new-head 3 more (str "(" shared-text #" /\ " text ")") pushed (total (number-text (+ base-steps (apply way-steps way))))
				(intros (openings set-a set-b) (λ (k) makes)) (new-set pushed)))
		(define F
			(let ((number-a `(Lsyl (blr_knownNumber hVa xSetS xSetS) ,(look-a))) (number-b `(Lsyl (blr_knownNumber hVb xSetS xSetS) ,(look-b))))
				(new-row F 'blr_liftNewKnown '(Ct Es Va Vb Qo)
					(str "(" (names-text "(pr u2 Va)" "(pr u2 Vb)") #" /\ ((" (half-of "Va") #" /\ " (half-of "Vb") #") /\ (~ pAdd Va Vb = mz /\ (" (half-of "Qo") #" /\ " slots-text "))))")
					known-pushed known-way (pS (num 2) 'hVa) (pS (num 2) 'hVb)
					(new-makes 'blr_newKnownMakes 'blr_newKnownChain known-way known-pushed 'hVa 'hVb (fst number-a) (words-of-b (fst number-b))
						`(iand (iand (iand ,same ,(snd number-a)) (iand ,same (mEqTrd ,(snd number-b) ,scope-same)))
							(iand ,(more-at 'anl 'anl 'anr) (iand ,(more-at 'anl 'anr 'anr) ,(more-at 'anr 'anl))))
						`(iand ,(more-at 'anl) ,(more-at 'anr 'anr))))))
		(define F
			(let ((value (λ (words) `(Lsyl blm_loadBits ,(pth words 'anl 'anl 'anr)))))
				(new-row F 'blr_liftNew '(Ct Es Za Zb) (str "(" (names-text "Za" "Zb") #" /\ ~ blr_fixedSizes Za Zb)") unknown-pushed unknown-way 'hZa 'hZb
					(new-makes 'blr_newUnknownMakes 'blr_newUnknownChain unknown-way unknown-pushed 'xSetS 'xSetS (look-a 'anl) (words-of-b (look-b 'anl))
						`(mtd ,(more-at) (exp (Lsyl (!! blr_sizesKnown v v1) (iand (iand (iand (Lsyl ,(look-a 'anr) anl) (Lsyl ,(look-b 'anr) anl)) (Lsyl ,scope-same anl)) anr))))
						`(iand ,(value (look-a 'anl)) ,(value (look-b 'anl)))))))
		(def F blr_newKnownItems ((Va Qo Cx Dx Es Vx X Is class)) class (made-text known-pushed))
		(def F blr_newItems ((Ax Bx Cx Dx Es Vx X Is class)) class (made-text unknown-pushed))
	))
