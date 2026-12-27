# The rows of a small constant and of one of 2 parts whole: each splits its block, as in `cuts`, but its item has no words, the names stay as they are, and it takes a slot
(define-library (backend baseline proof slot-rows)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof ways) needs below-word way-steps)
		(only (backend baseline proof zeros) current at-work)
		(only (backend baseline proof cutways) size-of)
		(only (backend baseline proof objects) add-public)
		(only (core form) def-text)
		(backend baseline proof regions)
		(only (backend baseline proof splits) pushed-chain made-text stored-text recording-spans)
		(only (backend baseline proof stagings) slotting-spans)
		(only (backend baseline proof slotways) word-way two-way word-items two-items small few-kinds most)
		(only (backend baseline proof keeps) fits-text)
		(prefix (only (backend baseline proof cuts) F) backend/baseline/proof/cuts:)
		(prefix (only (backend baseline proof anys) F) backend/baseline/proof/anys:)
		(prefix (only (backend baseline proof keeps) F) backend/baseline/proof/keeps:)
		(prefix (only (backend baseline proof slotways) F) backend/baseline/proof/slotways:)
		(prefix (only (backend baseline proof stagings) F) backend/baseline/proof/stagings:))
	(export F slot-row)
	(begin
		(define F (unit "backend/baseline/proof/slot-rows"))
		(import-unit F backend/baseline/proof/cuts:F)
		(import-unit F backend/baseline/proof/anys:F)
		(import-unit F backend/baseline/proof/keeps:F)
		(import-unit F backend/baseline/proof/slotways:F)
		(import-unit F backend/baseline/proof/stagings:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (under first) (λ steps (apply on (append first steps))))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))
		(define order "bls_order A B C O S")
		(define item (offset "blc_size_work"))
		(define names (offset "blc_names"))
		(define blocks (expt 2 40))
		(define (hyp-of v) (string->symbol (str "h" (symbol->string v))))
		(define (set-of v) (list (hyp-of v) (str "xSet " (symbol->string v))))
		(define (joined xs) (foldr (λ (x r) (if r (str x " " r) x)) #false xs))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x " /\\ " r ")") x)) #false xs))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		(define bottom "(pAdd A blf_stack)")
		(define run "(sxd_from1 (cgr_w A mz))")

		# --What the state has to know: as `blr_splitsOff`, and that the slot is the next one and there
		(define (word-at m f v) (str "mem_raw_loadRel " m " (pAdd A blf_" f ") u8 " v))
		(define splits-text
			(str #"((((" (word-at "M" "block_count" "Bc") #" /\ (pNat Bc /\ paLT Bc " (number-text blocks) #")) /\ (" (word-at "M" "shift" "Sh") #" /\ (pNat Lv /\ pAdd Lv Sh = Bc))) /\ "
				"(" (word-at "M" "blocks_end" "Be") #" /\ paLT Bc Be)) /\ (" (word-at "M" "slot" "Sn") #" /\ (" (word-at "M" "slots" "Sl") #" /\ paLT Sn Sl))) /\ "
				#"A. m ((blm_same (blr_slotting A) M m /\ (" (word-at "m" "block_count" "(pAdd u1 Bc)") #" /\ " (word-at "m" "slot" "(pAdd u1 Sn)")
				")) -> pr m (pr Un Js) e. Lo)"))
		(def F pub blr_splitsSlot ((Lo M A Un Js Bc Sh Be Lv Sn Sl class) (dummy m set)) wff splits-text)
		(theorem F blr_splitsSlotAll ((Lo M A Un Js Bc Sh Be Lv Sn Sl class) (bound m set)) (str "blr_splitsSlot Lo M A Un Js Bc Sh Be Lv Sn Sl -> " splits-text) (named 'Lid))

		# --Numbers and words
		(theorem F blr_slotLess ((M Q X class)) (str "mem_raw_loadRel M Q u8 X -> paLT X " (number-text (expt 2 64))) '(mpbid (La1i (ordLtCongR blm_pow64)) (Lsyl (Lsyl anr anr) blm_loadBits)))
		(theorem F blr_slotUnder ((C S class))
			(str #"(pNat C /\ pNat S) /\ (paLT C S /\ paLT S " (number-text (expt 2 64)) ") -> paLT C " (number-text most)) (proof (by lia :cert ((0 1) (1 1)))))
		(define (at-field p name) `(Lsyl blr_fieldNat (iand ,p ,(n (field name)))))
		(define item-load (str "mem_raw_loadRel M (pAdd A " (number-text (field "item")) ") u8 (pAdd A " (number-text (field "current")) ")"))
		(define (load f v) (str "mem_raw_loadRel M (pAdd A " (number-text (current f)) ") u8 " v))
		(define (placed f p) `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,(string->symbol (str "blr_place_" f)) anl) same same) ,p))
		(define next-names "(blr_namesFrom u1 u2)")
		(define from-set '(ax_mp (ax_mp tu2 (!! blr_fromPairs t a c i v)) (!! blr_pairsSet t i v o p q s)))
		# the new block has 2 names, whose types are the first ones in the memory
		(define any-types (string->symbol "(blr_anyTypes u2)"))

		# what such a row writes
		(define spans '(("top" "stack") ("stack" "blocks") ("block-count" "blocks-seen") ("slot" "slots")))
		(define wide-span '(("wide" "opens")))
		(define wrote (region-text spans))

		# The row ROW of the op OP with the items ITEMS, in which are the names VARS. LIMITS is the text of what it checks, and LIMIT-FACTS gives from its proof what the way needs.
		# BESIDES has what only a row with words has: the `lists` of the first items with words and their `places`, the `words` of the item at work, the other `classes` and
		# `sets`; `inner`, what the block needs in place of LIMITS, by `inner-proof` from these, `pNat A` and the item at work; the `chain` of the pushes and `word-proof` for it;
		# and the number of the `steps`, the `counts` that it depends on and the `whole` block, of which WAY is only the last way
		(define (slot-row F row op vars items way limits limit-facts besides)
			(define (sym s) (string->symbol (str "blr_" row s)))
			(define (called s) (symbol->string (sym s)))
			(define octets (size-of items))
			(define op-id (str "blc_" (mm0-name (str "op-" row))))
			(define way-in-name (string->symbol (str (car way) "_in")))
			(define (more key default) (let ((x (assq key besides))) (if x (cdr x) default)))
			(define steps (more 'steps (number-text (apply way-steps way))))
			(define block-id (str "bln_row_" row))
			(define item-vars '(Fn An Bv Cv Dv Vv))
			(define put-text (str "(blt_put " op-id " " (joined (map symbol->string item-vars)) ")"))
			(define post-items (str "(" (called "Items") " " (joined (map symbol->string vars)) " Is)"))
			(define names-now "(pr Nn Xo)")
			(define fits (fits-text "Nn" "Xo"))
			(define (with-words items lists)
				(cond ((null? items) '()) ((> (length (car items)) 7) (cons (append (car items) (list (car lists))) (with-words (cdr items) (cdr lists)))) (else (cons (car items) (with-words (cdr items) lists)))))
			(define own-lists (more 'lists '()))
			(define chain-vars (append vars (more 'places '())))
			(define pushed-items (with-words items (append own-lists '(Xt Xn))))

			(define fields '("b" "c" "d" "v"))
			(define loads (conj (cons item-load (zip (λ (f v) (load f (symbol->string v))) fields '(Bv Cv Dv Vv)))))
			(define (loaded f p) (part (cdr (assoc f '(("b" . 1) ("c" . 2) ("d" . 3) ("v" . 4)))) 5 p))
			(define high (str "blr_high M A S " put-text " E X"))
			(define off (str "blr_splitsSlot Lo M A Un " post-items " Bc Sh Be Lv Cv Sl"))
			(define top-then (str "(pAdd " bottom " " (number-text octets) ")"))
			(define post
				(str #"((blm_same (blr_recording A) M m /\ (mem_raw_loadRel m (pAdd A blf_top) u8 " top-then #" /\ blr_grows m A S Zs (blr_lispPlaces A) " bottom " " top-then " Is " post-items
					#")) /\ ((pr m " names-now #" e. (blr_lispNames A) /\ pr " names-now #" (pr M m) e. (blr_lispLater A)) /\ pr m (pr Un " post-items ") e. Lo))"))
			(define way-in
				(str "(mem_raw_loadRel M (pAdd A blf_top) u8 " bottom #" /\ (blr_fitsIn A " bottom " " (number-text octets) #" /\ (blm_area M " bottom " " (number-text octets) #" /\ blm_apart (pAdd A mz) (pAdd A blf_stack) (pAdd "
					bottom " mz) " top-then ")))"))
			(define ends (str "A. m (" post " -> blp_ok P L R bln_next m " run " b N)"))
			(define next-classes (append '(P L R N M A S Zs Lo Un Is Nn Xo) vars))
			(define goes-on (str (called "Ending") " " (joined (map symbol->string next-classes)) " b"))
			(define given (str #"(((blm_ready P L M A N /\ " order #") /\ " loads #") /\ ((" (more 'inner limits) #" /\ ((blr_lispBook M A Nn Xo /\ " fits #") /\ " off #")) /\ (" way-in #" /\ " goes-on ")))"))
			(define item-sets (map set-of item-vars))
			(define all-sets (append (map set-of '(M A Is Nn Xo)) (append item-sets (cons (set-of 'Lv) (map set-of (more 'sets '()))))))
			(define set-names (map car all-sets))
			(define own-classes (more 'classes '()))
			(define end-classes (append '(P L R N M A B C O S Zs Lo Un Is) (append item-vars (append '(Nn Xo Bc Sh Be Lv Sl) (append (more 'words '()) own-classes)))))
			(define F1
				(let* ((F ((more 'chain pushed-chain) F (sym "Pushed") pushed-items (append chain-vars '(Xt Xn))))
						(F (put F 'decls (cons (list 'def (sym "Items") 'pub (def-text (sym "Items") `((,@vars Is class)) 'class (made-text (with-words items (append own-lists (list any-types (string->symbol next-names)))))) #false) (get F 'decls '()))))
						(F (put F 'decls (cons (list 'def (sym "Ending") 'local (def-text (sym "Ending") `((,@next-classes class) (b set) (dummy m set)) 'wff ends) #false) (get F 'decls '()))))
						(F (add-theorem F (sym "EndingAll") `((,@next-classes class) (b set) (bound m set)) (str goes-on " -> " ends) (named 'Lid)))
						(F (add-theorem F (sym "EndingOf") `((,@next-classes class) (b set) (bound m set)) (str ends " -> " goes-on) (named 'Lid)))
						(F (add-theorem F (sym "StackPast") '((A class))
							(str #"pNat A -> ~ paLT (pAdd A " (number-text (field "blocks")) ") (pAdd (pAdd A " (number-text (field "stack")) ") " (number-text octets) ")") '(:steps (by lia)))))
					(add-theorem F (sym "Loads") `((M A S ,@item-vars E X class) ,@item-sets) (str #"pNat A /\ " high " -> " loads)
						(let* ((puts `(Lsyl (blr_headAt ,(num (offset op)) ,@(map hyp-of item-vars)) (iand ,(at-field 'anl "current") ,(on 'anr 'anr 'anl))))
								(field-at (λ (f i) (placed f (apply pth (append (cons puts (map (λ (_) 'anr) (iota 0 1 i))) (if (= i 7) '() '(anl))))))))
							(named `(iand ,(on 'anr 'anl) (iand ,(field-at "b" 4) (iand ,(field-at "c" 5) (iand ,(field-at "d" 6) ,(field-at "v" 7))))))))))

			# --What the way writes is in these spans
			(define way-spans (list '("A" "top" "stack") (list bottom 0 octets) '("A" "block-count" "blocks-seen") '("A" "slot" "slots")))
			(define (at-of k) (if (string? k) (field k) k))
			(define changes
				(foldr (λ (x r) (if r (str "(blm_and " x " " r ")") x)) #false
					(map (λ (s) (str "(blm_span (pAdd " (car s) " " (number-text (at-of (cadr s))) ") (pAdd " (car s) " " (number-text (at-of (caddr s))) "))")) way-spans)))
			(define F2
				(add-theorem F1 (sym "Writes") '((A class)) (str "pNat A -> blm_less " changes " " wrote)
					(let* ((f (λ (name) (at-field 'Lid name))) (plus (λ (k) `(Lsyl blr_fieldNat (iand ,(f "stack") ,(n k)))))
							(in (λ (i p) `(Lsyl blm_lessSpan ,(foldr (λ (_ p) `(Lsyl blm_underRight ,p)) (if (= i 3) p `(Lsyl blm_underLeft ,p)) (iota 0 1 i)))))
							(whole (λ (i) (let* ((s (list-ref spans i)) (a (f (car s))) (b (f (cadr s)))) (in i `(Lsyl blm_underEnds (iand (iand (iand ,a ,b) (iand ,a ,b)) (iand (Lsyl ordIrrefl ,a) (Lsyl ordIrrefl ,b)))))))))
						(named `(Lsyl blm_lessAnd (iand ,(whole 0) (Lsyl blm_lessAnd (iand
							,(in 1 `(Lsyl blm_underEnds (iand (iand (iand ,(plus 0) ,(plus octets)) (iand ,(f "stack") ,(f "blocks"))) (iand (Lsyl blr_startPlus ,(f "stack")) ,(sym "StackPast")))))
							(Lsyl blm_lessAnd (iand ,(whole 2) ,(whole 3)))))))))))

			# --The end
			(define left
				(list (str "mem_raw_loadRel m (pAdd A blf_top) u8 " top-then) (word-at "m" "block_count" "(pAdd u1 Bc)") (word-at "m" "slot" "(pAdd u1 Cv)") (stored-text pushed-items)))
			(define F3
				(add-theorem F2 (sym "Post") `((,@end-classes class) (b set) (bound m q g l s j w k z i t a c v o p x n u h d f set) ,@all-sets)
					(str "((" given #" /\ blm_same " wrote #" M m) /\ " (conj left) ") -> " post)
					(let* ((g (under '(anl anl))) (ordered (g 'anl 'anl 'anr)) (ready (g 'anl 'anl 'anl)) (book (g 'anr 'anl 'anr 'anl 'anl)) (fits (g 'anr 'anl 'anr 'anl 'anr)) (off (g 'anr 'anl 'anr 'anr)) (wrote-m (on 'anl 'anr))
							(nat-n (fst (snd `(Lsyl blm_loadBits ,(fst book))))) (low-arena (pth ready 'anr 'anl 'anr))
							(two-fits `(iand (Lsyl blr_twoNat ,nat-n) (mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl blr_twoMore ,nat-n))) ,(fst fits))))
							(got (λ (i) (part i (length left) 'anr))) (off-now `(Lsyl (!! blr_splitsSlotAll m) ,off)) (count (pth off-now 'anl 'anl 'anl 'anl))
							(recorded `(Lsyl blm_sameLess (iand ,(region-less ordered spans recording-spans) ,wrote-m)))
							(slotted `(Lsyl blm_sameLess (iand ,(region-less ordered spans slotting-spans) ,wrote-m)))
							(far-types `(Lsyl blm_farLess (iand ,(region-far ordered spans '(("types" "places"))) (Lsyl blr_roomTypes (iand ,ordered ,two-fits)))))
							(spares `(iand ,(region-far ordered spans '(("numbers" "types"))) ,far-types))
							(before `(iand (iand (iand ,ordered (iand ,nat-n (Lsyl blr_belowNext ,nat-n))) ,low-arena) (iand (iand ,wrote-m ,spares) ,book)))
							(wide `(Lmpd ,(fst book) (Lsyl (!! blt_loadStays x blm_addSet) (iand ,wrote-m
								(iand ,(at-field `(Lsyl bls_natA ,ordered) "wide") ,(region-far-word ordered "wide" (region-far ordered spans wide-span) wide-span))))))
							(after `(iand ,before ,wide)) (grown `(Lsyl blr_stillBook ,after))
							(firm `(Lsyl (blr_recordFirm blm_addSet) (iand (iand ,ordered ,recorded) (iand (iand ,(fst count) ,(got 1)) (Lsyl blr_notLess ,(pth count 'anr 'anl))))))
							(first-types `(Lsyl (!! blr_firstTypes j w k z) (iand (iand (Lsyl bls_natA ,ordered) ,grown) ,(snd fits))))
							(types `(Lsyl (!! blr_wordsFrom j w k z) (iand (Lsyl (!! blr_anyWords_2 j w x z) (iand (iand ,ordered ,low-arena) ,first-types))
								(Lsyl blr_typesIn (iand ,ordered (iand ,(n 2) (La1i ,(le 2 names))))))))
							(numbers `(Lsyl (!! blr_namesFromWords j w c h z) (iand (iand ,(pth grown 'anr 'anl) (Lsyl blr_numbersIn ,ordered))
								(iand (iand (iand ,(n names) ,(n 1)) (La1i ,(le 1 names))) ,(n 2)))))
							(words ((more 'word-proof (λ (ordered recorded limit lists) lists)) ordered recorded (g 'anr 'anl 'anl) `(iand ,types ,numbers))))
						(named `(iand
							(iand ,recorded (iand ,(got 0) (Lsyl (!! ,(sym "Pushed") g l s j k hIs ,@(map hyp-of chain-vars) blr_anySet ,from-set) (iand (iand ,ordered ,words) ,(got 3)))))
							(iand
								(iand (Lmpd ,grown (Lsyl (!! blr_lispSays n x) (La1i (iani xSetS (iani (iani hNn hXo) (xSetP hNn hXo))))))
									(Lsyl (!! blr_stillLast d f u v i j k w x hM xSetS hNn) (iand (iand (La1i (xSetP hNn hXo)) ,firm) ,after)))
								(Lmpd (iand ,slotted (iand ,(got 1) ,(got 2))) (Lsyl (!! eal m) (Lsyl anr ,off-now)))))))))

			# --The block
			(define (row-ok k) (str "blp_ok P L R " block-id " M " run " b " k))
			(define total (str "(pAdd " steps " N)"))
			# what the way needs, from the proof TO of what is given
			(define (known to)
					(let* ((nat-a (to 'anl 'anl 'anl 'anr 'anl 'anl 'anl)) (own-item (to 'anl 'anr)) (limit (to 'anr 'anl 'anl)) (off-now `(Lsyl (!! blr_splitsSlotAll m) ,(to 'anr 'anl 'anr 'anr)))
							(counted (pth off-now 'anl 'anl)) (slot (pth off-now 'anl 'anr)) (bc (pth counted 'anl 'anl)) (sh (pth counted 'anl 'anr)) (be (snd counted)) (way-in (to 'anr 'anr 'anl))
							(nat-of (λ (load) (fst (snd `(Lsyl blm_loadBits ,load))))) (nat-sh (nat-of (fst sh)))
							(lv `(iand ,(pth sh 'anr 'anl) (Lsyl blr_labelBelow (iand (iand (iand ,(pth sh 'anr 'anl) ,nat-sh) ,(pth sh 'anr 'anr)) ,(pth bc 'anr 'anr)))))
							(low-slot `(iand ,(nat-of (fst slot)) (Lsyl blr_slotUnder (iand (iand ,(nat-of (fst slot)) ,(nat-of (pth slot 'anr 'anl))) (iand ,(pth slot 'anr 'anr) (Lsyl blr_slotLess ,(pth slot 'anr 'anl)))))))
							(area (pth way-in 'anr 'anr 'anl))
							(stack-at (λ (k) (if (= k 0) `(Lsyl blm_baseBits ,area) `(Lsyl (blm_atBits ,(bkM-nat k) ,(le k octets)) ,area))))
							(slot-sum (λ (k) (if (= k 0) same `(opsSym (Lsyl blr_slotSum (iand (iand ,nat-a (iand ,(n k) ,(n item))) (La1i ,(bkM-add k item))))))))
							(items-given (list-ref way 2))
							(backs (map (λ (i) (cons (take i 3) (let ((k (caddr (caddr i)))) `(iand ,(slot-sum k) (iand ,(stack-at (+ k item)) ,(stack-at k))))))
								(filter (λ (i) (and (eq? (car i) 'fact) (pair? (cadr i)) (eq? (car (cadr i)) 'sub) (pair? (caddr i)) (eq? (car (caddr i)) 'at) (eq? (cadr (caddr i)) 'Pv))) items-given))))
						(append backs (append (limit-facts limit nat-a)
							(append (map (λ (f) (cons (list 'load 'A (current f)) (loaded f own-item))) fields)
								(list (cons at-work (fst own-item)) (cons '(below Cv) low-slot) (cons '(load A "slot") (fst slot)) (cons '(load A "slots") (pth slot 'anr 'anl))
									(cons '(fact (eq Cv Cv)) same) (cons '(fact (ltu Cv Sl)) (pth slot 'anr 'anr))
									(cons '(below Bc) (snd bc)) (cons '(load A "block-count") (fst bc)) (cons '(load A "shift") (fst sh)) (cons '(load A "blocks-end") (fst be))
									(cons '(word Lv) (below-word blocks lv)) (cons '(fact (sub Bc Sh)) `(iand ,(pth sh 'anr 'anr) (iand ,(below-word blocks (snd bc)) ,(below-word blocks lv)))) (cons '(fact (ltu Bc Be)) (snd be))
									(cons '(load A "top") (fst way-in)) (cons '(base Pv) area) (cons '(apart A 0 "stack") (pth way-in 'anr 'anr 'anr))
									(cons '(apart A "blocks" "args") `(orld (Lsyl ,(sym "StackPast") ,nat-a)))))))))
			(define post-bound '(q g l s j w k z i t a c v o p x n u h d f))
			(define lift-bound '(w m q g l s j k z i t a c v o p x n u h d f y))
			(define whole-binders `((,@end-classes class) (b set) (bound ,@lift-bound set) ,@all-sets))
			(define F4
				(if (assq 'whole besides) ((more 'whole #false) F3 whole-binders given total known `(!! ,(sym "Post") m ,@post-bound ,@set-names))
					(add-theorem F3 (sym "Whole") whole-binders (str given " -> " (row-ok total))
						(let* ((ready (on 'anl 'anl 'anl)) (nat-a (pth ready 'anr 'anl 'anl 'anl)))
							(named `(Lsyl (!! ,way-in-name m hM) (iand ,ready (iand
								(!! iald m (exp (Lmpd
									(Lsyl (!! ,(sym "Post") m ,@post-bound ,@set-names)
										(iand (iand anl (Lsyl blm_sameLess (iand (Lsyl ,(sym "Writes") (Lsyl ,nat-a anl)) ,(on 'anr 'anl)))) ,(on 'anr 'anr)))
									(Lsyl (!! eal m) (Lsyl (Lsyl (!! ,(sym "EndingAll") m) ,(on 'anr 'anr 'anr)) anl)))))
								,(needs (list-ref way 2) (known on))))))))))

			# --The row
			(define at-work-text (str "(pr (blt_with " put-text " E X) Is)"))
			(define splits
				(str "blr_splits M A S Zs (blr_lispPlaces A) Is " post-items " " (number-text octets) " (blr_lispNames A) (blr_lispLater A) Lo " names-now " " names-now " Un " block-id " " steps " P L R N b"))
			(define lift-classes (append '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Lo E X Is Un Rn P L R N) (append item-vars (append '(Bc Sh Be Lv Sl) own-classes))))
			(define row-sets (filter (λ (s) (not (memq (car s) '(hNn hXo)))) all-sets))
			(define lift-sets (map set-of '(B C O G Z)))
			(define (lift known-as grown y)
				(str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs (blr_lispPlaces A) (" known-as " A) (" grown " A) Lo "
					put-text " E X Is " y " Un " post-items " " y " Rn " steps " mz " block-id " P L R N b"))
			(define splits-off (str "(pr M (pr Un " at-work-text ") e. Lo -> " off ")"))
			(define lift-text (str "(" limits #" /\ (" fits #" /\ " splits-off ")) -> " (lift "blr_lispNames" "blr_lispLater" names-now)))
			# whatever the loop knows: 2 more names for those in the memory
			(define row-text (str "(" limits #" /\ " splits-off ") -> " (lift "blr_lispRanked" "blr_later" "Y")))
			(define row-bound (append lift-bound '(n2 x2)))
			(let* ((F (add-theorem F4 (sym "Split") `((,@next-classes ,@(more 'counts '()) class) (b set) (bound m set)) (str "(" way-in " -> " ends " -> " (row-ok total) ") -> " splits) (named 'Lid)))
					(F (add-theorem F (sym "Lift") `((,@lift-classes Nn Xo class) (b set) (bound ,@lift-bound set) ,@all-sets ,@lift-sets) lift-text
						(let* ((code (offset op)) (op-set (num code)) (rest (apply pS (map hyp-of item-vars))) (in (under '(anl anl anr))) (ready (in 'anl 'anl)))
							(named `(Lsyl (blr_liftFirst hA hB hC hO hG hZ hIs) (iand
								(iand (La1i (ax_mp (ax_mp (iani ,(le (offset "blc_op-program") code) ,(bkM-lt code (offset "blc_op-fill"))) (blr_recordOf ,op-set ,rest)) (blr_recordFirst ,op-set ,rest ,(le (offset "blc_up") code))))
									(iand ,(n octets) (La1i ,(le octets (* item (offset "blc_most-pushes"))))))
								(exp (Lsyl (!! ,(sym "Split") m) (exp (exp
									(Lsyl (!! ,(sym "Whole") ,@lift-bound ,@set-names) (iand
										(iand (iand ,ready ,(in 'anr 'anl)) (Lsyl (,(sym "Loads") ,@(map car item-sets)) (iand ,(pth ready 'anr 'anl 'anl 'anl) ,(in 'anl 'anr))))
										(iand (iand ,((more 'inner-proof (λ (limit nat-a high) limit)) (on 'anl 'anl 'anl 'anl) (pth ready 'anr 'anl 'anl 'anl) (in 'anl 'anr)) (iand
												(iand (Lsyl (!! blr_lispKnows n x hM hNn hXo) ,(in 'anr 'anr 'anl)) ,(on 'anl 'anl 'anl 'anr 'anl)) (Lmpd ,(in 'anr 'anr 'anr 'anl) ,(on 'anl 'anl 'anl 'anr 'anr))))
											(iand anlr (Lsyl (!! ,(sym "EndingOf") m) anr)))))))))))))))
					(F (add-theorem F (sym "LiftStays")`((,@lift-classes Y class) (b set) (bound ,@row-bound set) ,@row-sets ,(set-of 'Y) ,@lift-sets) row-text
						(named `(Lsyl (blr_liftStays hM hY) (Lsyl (!! blr_liftEachOf n2 x2) (!! iald n2 (!! iald x2 (exp
							(Lsyl (!! ,(sym "Lift") ,@lift-bound ,@(map (λ (s) (if (memq s '(hNn hXo)) 'xSetS s)) set-names) ,@(map car lift-sets)) (iand anll (iand anrr anlr))))))))))))
				(add-public F (sym "Row") `((,@lift-classes Y class) (b set) ,@row-sets ,(set-of 'Y) ,@lift-sets) row-text
					(with-dummies ,(names-of (length row-bound)) (cons (sym "LiftStays") (append (map car row-sets) (cons 'hY (map car lift-sets))))))))

		(define F (slot-row F "word" "blc_op-word" '(Cv Vv Lv) word-items word-way (str #"(pNat Vv /\ paLT Vv " (number-text small) ")")
			(λ (p nat-a) (list (cons '(below Vv) p) (cons (list 'fact (list 'ltu 'Vv small)) (snd p)))) '()))
		(define F (slot-row F "two" "blc_op-two" '(Bv Cv Dv Vv Lv) two-items two-way (str #"((paLT Bv Cv /\ paLT Dv Cv) /\ (pNat Vv /\ paLT Vv " (number-text few-kinds) "))")
			(λ (p nat-a) (list (cons '(fact (ltu Bv Cv)) (pth p 'anl 'anl)) (cons '(fact (ltu Dv Cv)) (pth p 'anl 'anr)) (cons '(below Vv) (snd p)) (cons (list 'fact (list 'ltu 'Vv few-kinds)) (pth p 'anr 'anr)))) '()))
	))
