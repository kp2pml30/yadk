# `row-enter`: when all constants are there, the program calls the runtime with `rt` and its first block. From here on the records are those of bodies
(define-library (backend baseline proof enter-row)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps needs)
		(only (backend baseline proof headways) item current at-work size-of words-of)
		(only (backend baseline proof objects) add-public)
		(backend baseline proof regions)
		(only (backend baseline proof splits) made-text pushed-chain recording-spans)
		(only (backend baseline proof steadies) jump-to typed typed-set)
		(prefix (only (backend baseline proof cuts) F) backend/baseline/proof/cuts:)
		(prefix (only (backend baseline proof steadies) F) backend/baseline/proof/steadies:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/enter-row"))
		(import-unit F backend/baseline/proof/cuts:F)
		(import-unit F backend/baseline/proof/steadies:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))
		(define (up p) `(Lsyl ,p anl))
		(define (after-facts i p) (fold (λ (p _) (snd p)) p (iota 0 1 i)))
		(define op (offset "blc_op-enter"))
		(define deepest (* item (offset "blc_most-pushes")))
		(define order "bls_order A B C O S")
		(define stack "(pAdd A blf_stack)")
		(define run "(sxd_from1 (cgr_w A mz))")
		(define (sym-of v) (string->symbol (str "h" (symbol->string v))))
		(define (sets-of vs) (map (λ (v) (list (sym-of v) (str "xSet " (symbol->string v)))) vs))
		(define (at-field p name) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) ,(n (field name)))))

		# --The way
		(define (items words) (list (jump-to 2 2 words) (list "any-addr" 0 3 'Bv 0 0 0)))
		(define octets (size-of (items 'Ws)))
		(define oc (number-text octets))
		(define args-at (field "args"))
		(define enter-way
			(list "blr_enter_way" "row-enter"
				(list '(grouped) at-work (list 'load 'A (current "b") 'Bv) '(load A "slot" Sl) '(load A "slots" Sl) '(fact (eq Sl Sl) yes "Sl = Sl") '(load A "wide" Nn)
					'(load A "block-count" Bc) '(load A "top" (at Pv 0)) (list 'base 'Pv octets) (list 'apart 'A 0 "stack" 'Pv 0 octets) (list 'apart 'A "blocks" "numbers" 'Pv 0 octets))
				'((at A 0)) '() (list 'spans '(A "top" "stack") (list 'Pv 0 octets) '(A "stage" "slot") '(A "args" "numbers"))
				(append (list (list 'load 'A "top" (list 'at 'Pv octets)) '(load A "wide" Nn) '(load A "block-count" Bc) '(load A "stage" 2) '(load A "slot" Sl) '(load A "slots" Sl)
						(list 'load 'A args-at 2) (list 'load 'A (+ args-at 8) 3))
					(foldr append '() (zip (λ (i xs) (map (λ (w) (list 'load 'Pv (+ (* item i) (car w)) (cdr w))) (words-of xs))) (iota 0 1 2) (items 'Ws))))
				(ok-goal "next" '("A"))))
		(define steps (number-text (apply way-steps enter-way)))
		(define F (apply way (cons F enter-way)))

		# --The items
		(define F (pushed-chain F 'blr_enterPushed (items 'Ws) '(Bv Ws)))
		(define entered (list (number-text 2) (number-text 3)))
		(define F (put F 'decls (cons (list 'def 'blr_enterItems 'pub (def-text 'blr_enterItems '((Bv Is class)) 'class (made-text (items (string->symbol (typed entered))))) #false) (get F 'decls '()))))
		(define to-come "(blr_enterItems Bv Is)")

		# --What `Lo` has to give
		(define (word-at m f v) (str "mem_raw_loadRel " m " (pAdd A blf_" f ") u8 " v))
		(define on-text
			(str "(" (word-at "M" "block_count" "Bc") #" /\ (" (word-at "M" "slot" "Sl") #" /\ " (word-at "M" "slots" "Sl") #")) /\ A. m ((blm_same (blr_recording A) M m /\ (" (word-at "m" "block_count" "Bc")
				#" /\ ((" (word-at "m" "stage" "u2") #" /\ (" (word-at "m" "slot" "Sl") #" /\ " (word-at "m" "slots" "Sl") #")) /\ blr_lispBook m A Nx Tx))) -> pr m (pr Un Js) e. Lo)"))
		(def F pub blr_entersOn ((Lo M A Un Js Nx Tx Bc Sl class) (dummy m set)) wff on-text)
		(theorem F blr_entersOnAll ((Lo M A Un Js Nx Tx Bc Sl class) (bound m set)) (str "blr_entersOn Lo M A Un Js Nx Tx Bc Sl -> " on-text) (named 'Lid))
		(define goes (str "blr_entersOn Lo M A Un " to-come " Nn Xt Bc Sl"))

		# --What it writes
		(define spans '(("top" "stack") ("stack" "blocks") ("stage" "slot") ("args" "numbers")))
		(define wrote (region-text spans))
		(define (numeral-span f t) (str "(blm_span (pAdd A " (number-text (field f)) ") (pAdd A " (number-text (field t)) "))"))
		(define changes
			(str "(blm_and " (numeral-span "top" "stack") " (blm_and (blm_span (pAdd " stack " mz) (pAdd " stack " " oc ")) (blm_and " (numeral-span "stage" "slot") " " (numeral-span "args" "numbers") ")))"))
		(define stack-fits `(iand (iand bls_natA ,(n octets)) (La1i ,(le octets deepest))))
		(theorem F blr_enterWrites ((A B C O S class)) (str order " -> blm_less " changes " " wrote)
			(let ((a (at-field 'Lid "stack")))
				(named `(Lsyl blm_lessAnd (iand ,(region-less 'Lid '(("top" "stack")) spans) (Lsyl blm_lessAnd (iand
					(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underLeft (Lsyl blm_underEnds (iand
						(iand (iand (Lsyl blr_fieldNat (iand ,a ,(n 0))) (Lsyl blr_fieldNat (iand ,a ,(n octets)))) (iand ,a ,(at-field 'Lid "blocks")))
						(iand (Lsyl blr_headPlus ,a) (Lsyl blr_headUnder ,stack-fits)))))))
					,(region-less 'Lid (drop spans 2) spans))))))))

		# --The whole row
		(define known "(pr Nn Xt)")
		(define (load f v) (str "mem_raw_loadRel M (pAdd A " (number-text (current f)) ") u8 " v))
		(define loads
			(str "(mem_raw_loadRel M (pAdd A " (number-text (field "item")) ") u8 (pAdd A " (number-text (field "current")) #") /\ (" (load "a" "An") #" /\ (" (load "b" "Bv") #" /\ (" (load "c" "Cv") #" /\ " (load "v" "Vv") "))))"))
		(define limits #"(pNat Nn /\ ~ paLT blc_names (ms (ms Nn)))")
		(theorem F blr_enterTypes ((A B C O S K class))
			(str order #" /\ (pNat K /\ ~ paLT blc_names K) -> blm_less (blm_span (pAdd A blf_types) (pAdd (pAdd A blf_types) (pMul u8 K))) (blm_span (pAdd A blf_types) (pAdd A blf_places))")
			(let* ((nats '(iand (Lsyl bls_natA anl) anrl)) (types (at-field 'anl "types")))
				(named `(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand (iand ,types (Lsyl blr_endNat ,nats)) (iand ,types ,(at-field 'anl "places")))
					(iand (Lsyl ordIrrefl ,types) (Lsyl blr_endBelow (iand ,nats anrr)))))))))
		(define ending (str "blr_steadyEnding P L R N M A S Zs Lo Un Is " to-come " " oc " Nn Xt b"))
		(define way-in
			(str "(mem_raw_loadRel M (pAdd A blf_top) u8 " stack #" /\ (blr_fitsIn A " stack " " oc #" /\ (blm_area M " stack " " oc #" /\ blm_apart (pAdd A mz) (pAdd A blf_stack) (pAdd " stack " mz) (pAdd " stack " " oc "))))"))
		(define given (str #"(((blm_ready P L M A N /\ " order #") /\ " loads #") /\ ((" limits #" /\ (blr_lispBook M A Nn Xt /\ " goes #")) /\ (" way-in #" /\ " ending ")))"))
		(define total (str "(pAdd " steps " N)"))
		(define row-sets (sets-of '(M A Is Xt Nn Bv Bc)))
		(define row-bound '(m g l s j k w z q i v u d f x))
		(define F (add-theorem F 'blr_enterRow `((P L R N M A B C O S Zs Lo Un Is Nn An Bv Cv Vv Xt Bc Sl class) (b set) (bound ,@row-bound set) ,@row-sets)
			(str given " -> blp_ok P L R bln_row_enter M " run " b " total)
			(let* ((ready (on 'anl 'anl 'anl)) (ordered (on 'anl 'anl 'anr)) (item-p (on 'anl 'anr)) (nn (on 'anr 'anl 'anl)) (book (on 'anr 'anl 'anr 'anl)) (way-p (on 'anr 'anr 'anl)) (low (pth ready 'anr 'anl 'anr))
					(goes-now `(Lsyl (!! blr_entersOnAll m) ,(on 'anr 'anl 'anr 'anr))) (at-start (fst goes-now)) (got (λ (i) (fst (after-facts i 'anr))))
					(wrote-m `(Lsyl blm_sameLess (iand (Lsyl blr_enterWrites ,(up ordered)) ,(got 0)))) (recorded `(Lsyl blm_sameLess (iand ,(region-less (up ordered) spans recording-spans) ,wrote-m)))
					(k-fits `(iand (Lsyl blr_twoNat ,(up (fst nn))) (mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl blr_twoMore ,(up (fst nn))))) ,(up (snd nn)))))
					(any-bound `(iand ,(up (fst nn)) (Lsyl blr_belowNext ,(up (fst nn)))))
					(spares `(iand ,(region-far (up ordered) spans '(("numbers" "types"))) (Lsyl blm_farLess (iand ,(region-far (up ordered) spans '(("types" "places"))) (Lsyl blr_enterTypes (iand ,(up ordered) ,k-fits))))))
					(after `(iand (iand (iand (iand ,(up ordered) ,any-bound) ,(up low)) (iand (iand ,wrote-m ,spares) ,(up book))) ,(got 2))) (new-book `(Lsyl blr_stillBook ,after))
					(firm `(Lsyl (blr_recordFirm hBc) (iand (iand ,(up ordered) ,recorded) (iand (iand ,(up (fst at-start)) ,(got 3)) (Lsyl ordIrrefl ,(fst (snd `(Lsyl blm_loadBits ,(got 3)))))))))
					(words `(Lsyl (!! blr_argsStay j w k z) (iand ,(up ordered) (Lsyl (!! blr_argWords_2 j w x z) (iand (iand ,(up ordered) ,(up low)) (iand ,(got 7) ,(got 8)))))))
					(grown `(Lsyl (!! blr_enterPushed g l s j k hIs hBv ,(typed-set (list (num 2) (num 3)))) (iand (iand ,(up ordered) ,words) ,(after-facts 9 'anr))))
					(post `(iand (iand ,recorded (iand ,(got 1) ,grown)) (iand
						(iand (Lmpd ,new-book (Lsyl (!! blr_lispSays k x) (La1i (iani xSetS (iani (iani hNn hXt) (xSetP hNn hXt))))))
							(Lsyl (!! blr_stillLast d f u v i j k w x hM xSetS hNn) (iand (iand (La1i (xSetP hNn hXt)) ,firm) ,after)))
						(Lmpd (iand ,recorded (iand ,(got 3) (iand (iand ,(got 4) (iand ,(got 5) ,(got 6))) ,new-book))) (Lsyl (!! eal m) ,(up (snd goes-now))))))))
				(named `(Lsyl (!! blr_enter_way_in m hM) (iand ,ready (iand
					(!! iald m (exp (Lmpd ,post (Lsyl (!! eal m) ,(up `(Lsyl (!! blr_steadyEndingAll m) ,(on 'anr 'anr 'anr)))))))
					,(needs (list-ref enter-way 2)
						(list (cons at-work (fst item-p)) (cons (list 'load 'A (current "b")) (pth item-p 'anr 'anr 'anl)) (cons '(load A "slot") (pth at-start 'anr 'anl)) (cons '(load A "slots") (pth at-start 'anr 'anr))
							(cons '(fact (eq Sl Sl)) '(La1i mEqId)) (cons '(load A "wide") (fst book)) (cons '(load A "block-count") (fst at-start))
							(cons '(load A "top") (fst way-p)) (cons '(base Pv) (pth way-p 'anr 'anr 'anl)) (cons '(apart A 0 "stack") (pth way-p 'anr 'anr 'anr))
							(cons '(apart A "blocks" "numbers") `(orld (Lsyl blr_headUnder (iand (iand (Lsyl bls_natA ,ordered) ,(n octets)) (La1i ,(le octets deepest)))))))))))))))
		(define ends
			(str "A. m (((blm_same (blr_recording A) M m /\\ (mem_raw_loadRel m (pAdd A blf_top) u8 (pAdd " stack " " oc #") /\ blr_grows m A S Zs (blr_lispPlaces A) " stack " (pAdd " stack " " oc ") Is " to-come #")) /\ ((pr m " known
				#" e. (blr_lispNames A) /\ pr " known #" (pr M m) e. (blr_lispLater A)) /\ pr m (pr Un " to-come ") e. Lo)) -> blp_ok P L R bln_next m " run " b N)"))
		(define F (add-theorem F 'blr_enterSplit `((P L R N M A S Zs Lo Un Is Nn Bv Xt class) (b set) (bound m set))
			(str "(" way-in " -> " ends " -> blp_ok P L R bln_row_enter M " run " b " total ") -> blr_splits M A S Zs (blr_lispPlaces A) Is " to-come " " oc
				" (blr_lispNames A) (blr_lispLater A) Lo " known " " known " Un bln_row_enter " steps " P L R N b") (named 'Lid)))
		(define lift-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Lo E X Is Un Rn P L R N Fn An Bv Cv Dv Vv Nn Xt Bc Sl))
		(define lift-sets (append row-sets (sets-of '(Fn An Cv Dv Vv B C O G Z))))
		(define record "(blt_put blc_op_enter Fn An Bv Cv Dv Vv)")
		(define record-sets (cons (num op) (map sym-of '(Fn An Bv Cv Dv Vv))))
		(define lift-text
			(str "(" limits #" /\ (pr M (pr Un (pr (blt_with " record " E X) Is)) e. Lo -> " goes ")) -> blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs "
				"(blr_lispPlaces A) (blr_lispNames A) (blr_lispLater A) Lo " record " E X Is " known " Un " to-come " " known " Rn " steps " mz bln_row_enter P L R N b"))
		(define F (add-theorem F 'blr_enterLift `((,@lift-classes class) (b set) (bound ,@row-bound set) ,@lift-sets) lift-text
			(let* ((rest (apply pS (cdr record-sets))) (h (λ steps (apply on (append '(anl anl anl) steps)))) (in (λ steps (apply on (append '(anl anl anr) steps)))) (ready (in 'anl 'anl)))
				(named `(Lsyl (blr_liftFirst hA hB hC hO hG hZ hIs) (iand
					(iand (La1i (ax_mp (ax_mp (iani ,(le (offset "blc_op-program") op) ,(bkM-lt op (offset "blc_op-fill"))) (blr_recordOf ,(num op) ,rest)) (blr_recordFirst ,(num op) ,rest ,(le (offset "blc_up") op))))
						(iand ,(n octets) (La1i ,(le octets deepest))))
					(exp (Lsyl (!! blr_enterSplit m) (exp (exp (Lsyl (!! blr_enterRow ,@row-bound ,@(map car row-sets)) (iand
						(iand (iand ,ready ,(in 'anr 'anl)) (Lsyl (blr_headLoads ,@record-sets) (iand ,(pth ready 'anr 'anl 'anl 'anl) ,(in 'anl 'anr))))
						(iand (iand ,(h 'anl) (iand (Lsyl (!! blr_lispKnows j x hM hNn hXt) ,(in 'anr 'anr 'anl)) (Lmpd ,(in 'anr 'anr 'anr 'anl) ,(h 'anr))))
							(iand anlr (Lsyl (!! blr_steadyEndingOf m) anr)))))))))))))))
		(define F (add-public F 'blr_enterStarts `((,@lift-classes class) (b set) ,@lift-sets) lift-text (with-dummies ,(names-of (length row-bound)) (cons 'blr_enterLift (map car lift-sets)))))
	))
