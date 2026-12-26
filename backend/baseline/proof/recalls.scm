# What the rows share that look at what is known of an operand and push items by it, also those that then give a new name; and the row of `to-any`
(define-library (backend baseline proof recalls)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt bkM-ne)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem block-set bits-of le)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof assigns) assign-steps)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof objects) current conj part add-public a-name field-hyp field-set item-text set-binders operand)
		(only (backend baseline proof names) asks asks-way asks-text asks-classes new-name plain-name octets stash-name)
		(only (backend baseline proof several) may-low several-way makes made-text with-item size-of names-of-items add-new hyps-of known-as known-at here elsewhere)
		(prefix (only (backend baseline proof several) F) backend/baseline/proof/several:)
		(prefix (only (backend baseline proof named) F) backend/baseline/proof/named:))
	(export F on head-hyps b c d a up octets-item asked pushing most-steps add-pushing add-ways stash-item stashed fact-given given-at behind pushes-many known-many looking row known-of words-at of-kind not-of-kind fact-other is has new-text new-known here-is stash-in
		slots-end less small-text small-given slot-items far-items)
	(begin
		(define F (unit "backend/baseline/proof/recalls"))
		(import-unit F backend/baseline/proof/several:F)
		(import-unit F backend/baseline/proof/named:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define item (offset "blc_size_work"))
		(define head '(Fo Fn Ax Bx Cx Dx Fv))
		(define head-hyps (map field-hyp head))
		(define (sym . xs) (string->symbol (apply str xs)))
		(define (all-of ps) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false ps))
		(define (times k x) (map (λ (_) x) (iota 0 1 k)))
		(define (most-of xs) (fold max 0 xs))

		# --The ways of a row, each (NAME WAY GIVEN ..), GIVEN as `asks` and `makes` have it
		(define a (a-name 'Ax "a"))
		(define b (a-name 'Bx "b"))
		(define c (a-name 'Cx "c"))
		(define d (a-name 'Dx "d"))
		(define octets-item (list 'load 'A (current "n") 'Fn))
		(define (up v) (list 'lin 2 (list 1 v)))
		# from the 1st block to `assign`, with what is KNOWN of a name behind the other things given, and the words STASH
		(define (asked name block through given items known kind back stash)
			(list (sym name "_asks") (asks-way (str name "_ask") block through (append items (car known)) kind 0 back stash)
				(append given (list (list (car (caddr known)) (cdr (caddr known)) #false))) kind back stash (filter (λ (v) (not (memq v head))) (cadr known))))
		# the block with the pushes; its known names NAMES are classes that need no set
		(define (pushing name block through items pushed given names)
			(list (sym name "_makes") (several-way (str name "_push") block through items pushed) given pushed names))
		(define (steps-of w) (apply way-steps (cadr w)))
		(define (most-steps ws) (most-of (map steps-of ws)))
		# each with MOST steps
		(define (add-asked F w most)
			(apply (λ (name the-way given kind back stash names)
				(let* ((own (sym (symbol->string name) "_own")) (F (asks (apply way (cons F the-way)) own the-way head given kind 0 back stash names)) (vars (append head names)) (ready (on 'anr 'anl)))
					(add-theorem F name `((,@asks-classes ,@vars class) (b set) (hM "xSet M") ,@(set-binders vars)) (asks-text given head kind 0 back stash (cadr the-way) most)
						(named `(Lsyl (,(stash-name "blr_asksMore" stash) hM ,(bkM-nat (steps-of w)) ,(bkM-nat most) ,(le (steps-of w) most))
							(iand (iand ,(pth ready 'anr 'anl 'anl 'anl) ,(pth ready 'anl 'anr)) (,own hM ,@(hyps-of vars)))))))) w))
		(define (add-pushing F w most) (apply (λ (name the-way given pushed names) (makes (apply way (cons F the-way)) name the-way head pushed given names most)) w))
		(define (add-ways F asks pushes)
			(let ((F (fold (λ (F w) (add-asked F w (most-steps asks))) F asks))) (fold (λ (F w) (add-pushing F w (most-steps pushes))) F pushes)))
		# the word I of the stash
		(define (stash-at i) (+ (field "assign-frame") (* 8 (+ i 1))))
		(define (stash-item i v) (list 'load 'A (stash-at i) v))
		(define (stashed i v) (let ((key (list 'load 'A (stash-at i))))
			(cons (str "mem_raw_loadRel M (pAdd A " (number-text (stash-at i)) ") u8 " (if (symbol? v) (symbol->string v) (number-text v))) (λ (p area) (list (cons key p))))))
		(define (fact-given f) (cons (caddr f) (λ (p area) (list (cons (list 'fact (car f)) p)))))

		# --The proof of a row: from what is given and `Ev`, by the cases of what is known. K is how many facts are behind these, in the order of the context
		(define (deep k . steps) (apply on (append (times k 'anl) (cons 'anl steps))))
		(define (ever k) (apply on (append (times k 'anl) '(anr))))
		(define (given-at count k i) (part i count (deep k 'anr 'anr)))
		(define (behind j p) (if (= j 0) p (behind (- j 1) `(Lsyl ,p anl))))
		(define (made-set pushed) (fold (λ (r xs) (with-item xs r)) 'hIs pushed))
		(define (pushes-many mem names k pushed makes hyps givens)
			`(Lsyl (blr_liftMany ,mem hA hB hC hO hG hZ ,names hUn ,(made-set pushed))
				(iand (iand ,(deep k 'anl 'anl 'anl) (iand (La1i (iani ,(bkM-nat (size-of pushed)) ,(le (size-of pushed) (* item (offset "blc_most-pushes"))))) ,(deep k 'anr 'anl)))
					(exp (Lsyl (,makes ,mem hIs hDp ,@hyps) (iand ,(all-of givens) (iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anl))))))))
		# `known!` of Ax as KIND and 0, with words of the sets STASH behind it. COUNT things are given, the 1st is that Ax is new
		(define (known-many w asks-steps gives-steps count k stash ask-hyps ask-givens pushed makes hyps givens)
			(let* ((kind (list-ref w 3)) (back (list-ref w 4)) (names `(abp_setSet hY (xSetP hAx (xSetP ,(num kind) ,(num 0)))))
					(sum `(ax_mp tru (mEqTrd ,(congr 'congr_pAdd same `(La1i ,(bkM-add assign-steps gives-steps))) (La1i ,(bkM-add asks-steps (+ assign-steps gives-steps)))))))
				`(Lsyl (,(stash-name "blr_liftKnown" stash) hM hA hB hC hO hG hZ hY hAx ,(num kind) ,(num 0) hUn ,(apply pS head-hyps) hE hX hIs
						,@stash ,@(block-set back) ,(bkM-nat gives-steps) ,(bkM-nat 0) ,(sym "blb_at_" (mm0-name back)) ,(bkM-add 1 0) ,(bkM-nat asks-steps) ,sum)
					(iand
						(iand (iand ,(deep k 'anl 'anl 'anr) ,(deep k 'anl 'anr)) (iand (Lsyl blr_newKnown ,(given-at count k 0)) (La1i (iani (iani ,(bkM-nat kind) ,(bkM-lt kind 65536)) ,(bits-of 64 0)))))
						(iand
							(exp (Lsyl (,(car w) hM ,@ask-hyps) (iand ,(all-of ask-givens) ,(on 'anr 'anl))))
							(!! iald m (exp ,(pushes-many 'xSetS names (+ k 1) pushed makes hyps givens))))))))
		# LEAF is the proof with all that `looked` says of the name X, whose pair is the set Z-SET
		(define (looking x z-set count x-index in-y leaf)
			`(Lsyl blr_liftEver (exp (Lmpd
				(Lsyl (!! blr_lookedOut s r g v) (Lsyl blr_look (Lsyl (blr_knownFind hM hY ,(field-hyp x) ,z-set)
					(iand (Lsyl (blr_aboveAt hM hY) (iand ,(deep 0 'anl 'anr 'anl) ,(ever 0))) (iand ,(given-at count 0 x-index) ,in-y)))))
				(!! opsElim s (!! opsElim r (!! opsElim g (!! opsElim v (exp ,leaf)))))))))
		(define lift-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo E X Is Y Un Rn P L R N))
		(define lift-sets
			'((hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z") (hIs "xSet Is") (hY "xSet Y") (hUn "xSet Un") (hE "xSet E") (hX "xSet X")))
		# KIND is that of the new name, or #false
		(define (row F name more given pushed kind total block proof)
			(add-public F name `((,@lift-classes ,@head ,@more class) (b set) ,@lift-sets ,may-low ,@(set-binders (append head more)))
				(str #"((blr_quiet A B C S Nb Ev Eh Lo /\ blr_learns A B C S Nb Ev Eh Lo) /\ (blr_above Ev A /\ blr_between B C Z)) /\ (blr_recounts Lo Un (pr (blt_with " (item-text head) " E X) Is) "
					(made-text pushed) #" /\ " (conj given) ") -> blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo " (item-text head) " E X Is Y Un "
					(made-text pushed) " " (if kind (str "(yb_set Y Ax (pr " (number-text kind) " mz))") "Y") " Rn " (number-text total) " " (if kind "u1" "mz") " bln_" (mm0-name block) " P L R N b")
				(named proof)))

		# --What `looked` gives, in the order of the texts of `known-at`: IS-NAME, the words, their block, `scope`, the kind if it is a name, and FACTS
		(define (body k . steps) (apply on (append (times (- k 1) 'anl) (cons 'anr steps))))
		(define (known-of k is-name words kind? facts)
			(all-of (append (list is-name words (body k 'anl 'anl 'anr) (body k 'anl 'anr 'anl)) (append (if kind? (list (body k 'anl 'anr 'anr)) '()) facts))))
		(define (words-at k) (body k 'anl 'anl 'anl))
		(define (pair-is a b) `(xInjD ,a ,b xSetS xSetS (Lsyl anr anr)))
		(define here-is '(Lsyl anl anr))
		# the name has the KIND K and a value of the set B: LEAF from the words, as those of K and B
		(define (of-kind k b leaf)
			`(Lmpd ,(on 'anr 'anr) (eord
				(exp ,(let ((pair (pair-is (num k) b))) (leaf `(mpbird ,(congr 'congr_bla_words same same `(sylc pAddEq (Lsyl anl ,pair) ,same) `(Lsyl anr ,pair)) ,(words-at 2)))))
				(exp (sylc absurd (La1i ,(bkM-ne k 0)) (Lsyl anl (xInjD ,(num k) ,b ,(num 0) ,(num 0) (Lsyl anr anr))))))))
		# its pair is Ok and Ov, and the thing I of COUNT given is that Ok is another kind. HERE has that of the kind in the words
		(define (not-of-kind count i here else)
			`(Lmpd ,(on 'anr 'anr) (eord (exp ,(here `(mtd ,(given-at count 2 i) (exp (mEqTrd (Lsyl (Lsyl anl ,(pair-is 'hOk 'hOv)) anl) anr))))) (exp ,else))))
		(define (fact-other k) (list (list 'eq 'Rk k) 'no (str "~ Rk = " (number-text k))))
		(define (is v) (car (operand v)))
		(define (has v z) (str "pr " v " " z " e. Y"))
		(define new-text "blr_isNew Ax")
		(define (new-known count j) `(Lsyl blr_newKnown ,(given-at count j 0)))
		# the words of the stash, 2 facts above
		(define stash-in (on 'anl 'anr))

		# where the number Iv of a slot is known, or is not: the items that put its address into the name 0, and then LAST
		(define slots-end (- (expt 2 61) 2))
		(define (less v) (list (list 'ltu v slots-end) 'yes (str "paLT " (symbol->string v) " " (number-text slots-end))))
		(define small-text (str #"(pNat Iv /\ paLT Iv " (number-text slots-end) ")"))
		(define small-given (cons small-text (λ (p area) (list (cons (list 'below 'Iv slots-end) p)))))
		(define (slot-items last) (list last (list "sub" 64 0 (up 'Bx) 0 0 0) '("const" 64 0 0 0 0 (lin 16 (8 Iv)))))
		(define (far-items last) (list last (list "sub" 64 0 (up 'Bx) 0 0 0) '("shl" 64 0 0 0 0 3) (list "add" 64 0 (up 'Cx) 0 0 0) '("const" 64 0 0 0 0 2)))

		# --`to any`: an object stays, and a word becomes one
		(define any-block "row-to-any")
		(define any-back "row-to-any+112")
		(define (any-ask name kind value facts stash) (asked name any-block '("row-to-any+121") (list new-name) b (known-at 'Qb #true 'Bx kind value facts) 1 any-back stash))
		(define any-asks (list (any-ask "blr_anyObject" 1 'Vk (list here) '(1)) (any-ask "blr_anyHere" 'Rk 'Vk (list here (fact-other 1)) '(Rk)) (any-ask "blr_anyElse" 'Rk 'Vk (list elsewhere) '(0))))
		(define object-items (list (list "zext" 64 (up 'Ax) (up 'Bx) 0 0 0)))
		(define word-items (list (list "to-word" 0 (up 'Ax) (up 'Bx) 0 0 0)))
		(define any-pushes
			(list (pushing "blr_anyObject" any-back '() (append a (append b (list (stash-item 0 1)))) object-items (list (operand 'Ax) (operand 'Bx) (stashed 0 1)) '())
				(pushing "blr_anyWord" any-back '() (append a (append b (list (stash-item 0 'Rk) (cons 'fact (fact-other 1))))) word-items
					(list (operand 'Ax) (operand 'Bx) (stashed 0 'Rk) (fact-given (fact-other 1))) '(Rk))))
		(define F (add-ways F any-asks any-pushes))
		(define any-total (+ (most-steps any-asks) (+ assign-steps (most-steps any-pushes))))
		# at depth 2, from the proof KNOWN; the sets of the known names for the 1st block are BLOCK, S, .., and FACTS are what else the pushes need
		(define (any-leaf count w stash sets known push facts)
			(known-many w (most-steps any-asks) (most-steps any-pushes) count 2 stash (append head-hyps sets) (list (given-at count 3 0) (behind 1 known)) (list-ref push 3) (car push) head-hyps
				(append (list (new-known count 4) (given-at count 4 1) stash-in) facts)))
		(define F (row F 'blr_liftAnyObject '(Ov) (list new-text (is 'Bx) (has "Bx" "(pr u1 Ov)")) object-items 1 any-total any-block
			(looking 'Bx (pS (num 1) 'hOv) 3 1 (given-at 3 0 2)
				(of-kind 1 'hOv (λ (words) (any-leaf 3 (car any-asks) (list (num 1)) '(xSetS xSetS hOv) (known-of 2 (given-at 3 2 1) words #false (list here-is)) (car any-pushes) '()))))))
		(define F (row F 'blr_liftAnyWord '(Ok Ov) (list new-text (is 'Bx) (has "Bx" "(pr Ok Ov)") "~ Ok = u1") word-items 1 any-total any-block
			(let ((leaf (λ (w stash facts fact) (any-leaf 4 w (list stash) '(xSetS xSetS xSetS xSetS) (known-of 2 (given-at 4 2 1) (words-at 2) #true facts) (cadr any-pushes) (list fact)))))
				(looking 'Bx (pS 'hOk 'hOv) 4 1 (given-at 4 0 2)
					(not-of-kind 4 3 (λ (other) (leaf (cadr any-asks) 'xSetS (list here-is other) (behind 2 other)))
						(leaf (caddr any-asks) (num 0) (list here-is) `(La1i ,(bkM-ne 0 1))))))))
	))
