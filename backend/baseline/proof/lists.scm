# The rows of `objects.myair` that push items with words and change nothing else, each as `blr_lift`
(define-library (backend baseline proof lists)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof objects) current conj part add-public a-name field-hyp field-set item-text set-binders operand)
		(only (backend baseline proof several) may-low several-way makes made-text size-of fields-of froms-of names-of-items add-new hyps-of listed-set with-listed words-items)
		(prefix (only (backend baseline proof words) F) backend/baseline/proof/words:)
		(prefix (only (backend baseline proof named) F) backend/baseline/proof/named:))
	(export F row-lists row-by lists-op of-words made-set)
	(begin
		(define F (unit "backend/baseline/proof/lists"))
		(import-unit F backend/baseline/proof/words:F)
		(import-unit F backend/baseline/proof/named:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define item (offset "blc_size_work"))
		(define lift-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo E X Is Y Un Rn P L R N))
		(define lift-sets '((hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z") (hIs "xSet Is") (hY "xSet Y") (hUn "xSet Un")))
		(define pure-sets (filter (λ (h) (not (eq? h 'hIs))) (map car lift-sets)))

		# that HEAD has always a list, as its op is the I-th of `blt_lists`
		(define (lists-op i head)
			(let* ((sets (map field-set head)) (is (if (= i 3) same `(orld ,same))))
				`(Lsyl (blr_listsOf ,(apply pS sets) ,(car sets) ,(apply pS (cdr sets))) (iand ,same ,(fold (λ (p _) `(orrd ,p)) is (iota 0 1 i))))))
		# the use of the words of the item at work: LEAF has `words-text` of 2 sets in the context
		(define (of-words i head high leaf) `(Lmpd (Lsyl (!! blr_highWords l s) (iand ,(lists-op i head) ,high)) (!! opsElim l (!! opsElim s (exp ,leaf)))))
		(define words-in `(iand ,(on 'anr 'anr 'anl) (iand Lid ,(fst (snd `(Lsyl blm_loadBits ,(on 'anr 'anl 'anr 'anr)))))))
		# that all items are a set, in a context with the words of the item at work, or any one if PUSHED has none of them
		(define (made-set pushed)
			(fold (λ (made xs)
					(if (eq? (car xs) 'list) (with-listed xs (listed-set xs (and (pair? (froms-of (list xs))) words-in)) made)
						`(Lsyl blr_setPair (iand (La1i ,(pS (apply pS (map field-set (fields-of xs))) (pS (num 0) (num 0)))) ,made))))
				'(La1i hIs) pushed))

		# GIVEN is a text, with the names MORE; MAKES proves `blr_makes` where in the context are the premise of the row and what the item at work is, and then all that a row knows.
		# OP is the place of the row's op in `blt_lists`, or #false where no words are pushed on
		# STEPS is a number or a text. OWN-SET proves that all items are a set where `made-set` doesn't
		(define (row-by add F name block head op more given pushed steps makes . own-set)
			(let* ((vars (add-new (filter symbol? head) more)) (set (if (null? own-set) (made-set pushed) (car own-set))))
				(add F name `((,@lift-classes ,@vars class) (b set) ,@lift-sets ,may-low ,@(set-binders vars))
					(str #"(blr_quiet A B C S Nb Ev Eh Lo /\ (blr_above Ev A /\ blr_recounts Lo Un (pr (blt_with " (item-text head) " E X) Is) " (made-text pushed) "))" (if given (str #" /\ " given) "")
						" -> blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo "
						(item-text head) " E X Is Y Un " (made-text pushed) " Y Rn " (if (string? steps) steps (number-text steps)) " mz bln_" (mm0-name block) " P L R N b")
					(let ((row (λ steps (apply on (append (if given '(anl anl) '(anl)) steps)))))
						(named `(Lsyl blr_liftHigh (exp (Lmpd
							(iand (iand ,(row 'anl) (iand (La1i (iani ,(bkM-nat (size-of pushed)) ,(le (size-of pushed) (* item (offset "blc_most-pushes"))))) ,(row 'anr 'anr))) (exp ,makes))
							(Lsyl (blr_manySome ,@pure-sets) ,(if op (of-words op head 'anr set) set))))))))))

		(define (row-lists . args) (apply row-by (cons add-public args)))

		# --Jumps
		(define (jump-head op) (list op 'Fn 'Fa 'Bx 'Fc 'Fd 'Fv))
		(define from-work '(Lk E "X" 2 Wk))
		(define at-work-now '(iand (Lsyl anl anr) (Lsyl anl (Lsyl anr anr))))
		(define count-key '(load A "block-count" Tk))
		(define jump-items (append words-items (list (list 'load 'A (current "b") 'Bx) (list 'below 'Bx (- (expt 2 64) 1)) count-key '(fact (ltu Bx Tk) yes "paLT Bx Tk"))))
		(define jump-pushed (list (list 'list "jump" '(lin 1 (1 Bx)) '(1 2) from-work)))
		(define jump-way (several-way "blr_jump_push" "row-jump" '() jump-items jump-pushed))
		(define any-jump (jump-head (cons "blc_any_jump" (num (offset "blc_any-jump")))))
		(define small (- (expt 2 64) 1))
		(define jump-given
			(list (cons (str #"(pNat Bx /\ paLT Bx " (number-text small) ")") (λ (p area) (list (cons (list 'below 'Bx small) p))))
				(cons #"(mem_raw_loadRel M (pAdd A blf_block_count) u8 Tk /\ paLT Bx Tk)" (λ (p area) (list (cons count-key (fst p)) (cons '(fact (ltu Bx Tk)) (snd p)))))))
		(define F (makes (apply way (cons F jump-way)) 'blr_jump_makes jump-way any-jump jump-pushed jump-given '(Tk) (apply way-steps jump-way)))
		(define (makes-hyps head pushed) (map (λ (v) (if (memq v '(Lk Wk)) 'xSetS (field-hyp v))) (add-new (filter symbol? head) (names-of-items pushed))))
		(define (deep k . steps) (apply on (append (map (λ (_) 'anl) (iota 0 1 k)) steps)))
		(define (state k) `(iand ,(deep k 'anr 'anl) ,(deep k 'anr 'anr 'anl)))
		(define F
			# the block that is named is one that was read
			(let* ((ranked `(Lsyl (blr_aboveAt hM hY) (iand ,(on 'anl 'anl 'anl 'anr 'anl) ,(on 'anr 'anr 'anr 'anl)))) (seen `(iand ,ranked ,(on 'anl 'anl 'anr))))
				(row-lists F 'blr_liftJump "row-jump" any-jump 1 '(Ct) #"(pNat Bx /\ (pr blc_names Ct e. Y /\ paLT Bx Ct))" jump-pushed (apply way-steps jump-way)
					`(Lmpd (Lsyl (!! blr_blockSeen t hM hY hCt) ,seen) (!! opsElim t (exp ,(of-words 1 any-jump (on 'anl 'anr 'anl 'anr)
						`(Lsyl (blr_jump_makes hM hIs hDp ,@(makes-hyps any-jump jump-pushed))
							(iand (iand anr (iand (Lsyl (Lsyl (blr_blockSmall hM hY hCt) ,seen) ,(on 'anl 'anl)) ,(on 'anl 'anr))) ,(state 2))))))))))

		(define any-indirect (jump-head (cons "(pAdd blc_up blc_op_jump_indirect)" 'blm_addSet)))
		(define indirect-pushed (list (list 'list "jump-indirect" '(lin 2 (1 Bx)) '(1 2) from-work)))
		(define indirect-way (several-way "blr_indirect_push" "row-jump-indirect" '() (append words-items (a-name 'Bx "b")) indirect-pushed))
		(define F (makes (apply way (cons F indirect-way)) 'blr_indirect_makes indirect-way any-indirect indirect-pushed (list (operand 'Bx)) '() (apply way-steps indirect-way)))
		(define F
			(row-lists F 'blr_liftJumpIndirect "row-jump-indirect" any-indirect 2 '() (car (operand 'Bx)) indirect-pushed (apply way-steps indirect-way)
				(of-words 2 any-indirect (on 'anr 'anl 'anr)
					`(Lsyl (blr_indirect_makes hM hIs hDp ,@(makes-hyps any-indirect indirect-pushed)) (iand (iand anr ,(on 'anl 'anl 'anl 'anr)) ,(state 1))))))

		# --The start of the program
		(define start-head '(Fo Fn Fa Fb Fc Fd Fv))
		(define start-pushed
			(list (list 'list "jump" 1 '(1 2) #false) (list 'list "jump" 1 '(1 1) #false) '("const" 64 1 0 0 0 0) '("branch" 0 0 0 0 0 0) '("ltu" 0 0 2 1 0 0) '("add" 64 2 1 0 0 0) '("mmap" 0 1 0 0 0 0)
				(list "const" 64 0 0 0 0 (offset "blc_heap")) (list 'list "block" 0 '() #false)))
		(define start-way (several-way "blr_start_push" "row-start" '() '() start-pushed))
		(define F (makes (apply way (cons F start-way)) 'blr_start_makes start-way start-head start-pushed (list (cons "T." (λ (p area) '()))) '() (apply way-steps start-way)))
		(define F
			(row-lists F 'blr_liftStart "row-start" start-head #false '() #false start-pushed (apply way-steps start-way)
				`(Lsyl (blr_start_makes hM hIs hDp ,@(map field-hyp start-head)) (iand (La1i tru) ,(state 0)))))
		(def F blr_startItems ((Is class)) class (made-text start-pushed))
	))
