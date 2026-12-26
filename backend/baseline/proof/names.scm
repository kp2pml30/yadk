# The ways of the rows of `objects.myair` that give a new name and push 1 item: the 1st block goes to `assign`, the block behind it pushes
(define-library (backend baseline proof names)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem le)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps needs below-word sum-text)
		(only (backend baseline proof objects) current conj part at-work a-name fields field-text field-hyp field-set item-text vars-of set-binders nothing lifted operand current-name
			bottom-op back-to-it any-op push-way gives closed)
		(only (backend baseline proof knows) with-stash)
		(prefix (only (backend baseline proof knows) F) backend/baseline/proof/knows:))
	(export F rows behind called addr-behind asks asks-way asks-text asks-classes new-name plain-name octets stash-name)
	(begin
		(define F (unit "backend/baseline/proof/names"))
		(import-unit F backend/baseline/proof/knows:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define names (offset "blc_names"))

		# --A new name, from 1 up to 2 below what the runtime has: 1 less is what the block compares
		(define new-end (- names 2))
		(def F blr_isNew ((X class)) wff (str #"(pNat X /\ ~ X = mz) /\ paLT X " (number-text new-end)))
		(theorem F blr_newOver ((X class)) (str #"(pNat X /\ ~ X = mz) /\ paLT X " (number-text new-end) " -> paLT mz X") '(Lsyl (sylc ordNonzero anl anr) anl))
		(theorem F blr_newPart ((X I class)) (str #"((pNat X /\ paLT X " (number-text new-end) #") /\ pNat I) /\ pAdd (ms mz) I = X -> paLT I " (number-text (- new-end 1)) #" /\ pAdd I u1 = X")
			(proof (by lia :cert (((0 1) (1 1)) ((0 1))))))
		(theorem F blr_newLess ((X class)) (str #"pNat X /\ paLT X " (number-text new-end) " -> paLT X " (number-text names)) (proof (by lia :cert ((0 1)))))
		(theorem F blr_newKnown ((X class)) "blr_isNew X -> blr_isKnown X" '(iand anll (Lsyl blr_newLess (iand anll anr))))
		(define (sub-text z x) (str "(pAdd " z " u1 = " x #" /\ (yb_bits u40 " x #" /\ yb_bits u40 " z "))"))
		(theorem F blr_newFrom ((X class) (bound z set)) (str #"blr_isNew X -> E. z ((pNat z /\ paLT z " (number-text (- new-end 1)) #") /\ " (sub-text "z" "X") ")")
			(let* ((nat-x (on 'anl 'anl 'anl)) (below (on 'anl 'anr)) (nat-z '(Lsyl indNatCv anrl)) (parts `(Lsyl blr_newPart (iand (iand (iand ,nat-x ,below) ,nat-z) anrr))) (small `(iand ,nat-z ,(fst parts))))
				(named `(Lmpd blr_newOver (!! eximd z (exp (iand ,small (iand ,(snd parts) (iand ,(below-word new-end `(iand ,nat-x ,below)) ,(below-word (- new-end 1) small))))))))))

		# --The way of the 1st block, for the name Ax
		(define new-items
			(list (list 'below 'Ax names) (list 'load 'A (current "a") 'Ax) (list 'below 'Zx (- new-end 1)) (list 'fact '(sub Ax 1) 'Zx (sub-text "Zx" "Ax"))
				(list 'fact (list 'ltu 'Zx (- new-end 1)) 'yes (str "paLT Zx " (number-text (- new-end 1))))))
		(define place-key (list 'fact (list 'add (list 'at 'A (field "known")) '(lin 0 (16 Ax)))))
		(define place-items
			(list (list 'below 'Sk (expt 2 40)) '(load A "scope" Sk) '(base Qc 16) (append place-key '((at Qc 0) "cgr_sum (pAdd A blf_known) (pAdd mz (pMul u10 Ax)) Qc"))))
		# a value is a number or a name; STASH has what else is stored
		(define (value-text v) (if (number? v) (number-text v) (symbol->string v)))
		(define (asks-way name block through items kind value back stash)
			(define at-stash (λ (i) (+ (field "assign-frame") (* 8 (+ i 1)))))
			(list name block (append (list at-work) (append new-items (append items place-items))) '((at A 0)) through '(span A "assign-frame" "args")
				(cons (list 'load 'A "assign-frame" (list 'word back)) (zip (λ (v i) (list 'load 'A (at-stash i) v)) stash (iota 0 1 (length stash))))
				(ok-goal "assign" (list "A" "Qc" (sum-text kind '(65536 Sk)) (value-text value)))))

		# --What is given of a row: (TEXT KEYED BEHIND), KEYED from its proof and the proofs of the words of the item by the number of the field, of `scope` and of the `area` to
		# what `needs` wants, BEHIND what the 2nd block needs of it, #false or (GIVEN . CONV) with CONV from the proof here to the one there
		(define new-name (list "blr_isNew Ax" (λ (p at) '()) (cons (operand 'Ax) (λ (p) `(Lsyl blr_newKnown ,p)))))
		(define (plain-name v) (let ((o (operand v))) (list (car o) (λ (p at) ((cdr o) p #false)) (cons o (λ (p) p)))))
		(define (any-word v) (list (str "yb_bits u40 " (symbol->string v)) (λ (p at) '()) #false))
		(define (word-is p word) `(mpbid ,(congr 'congr_mem_raw_loadRel same same same p) ,word))
		(define (asks-text given head kind value back stash block steps)
			(str (conj (map car given)) #" /\ (blm_ready P L M A N /\ blr_high M A S " (item-text head) " E X) -> " (with-stash "blr_asks" stash) " M A Ax "
				(value-text kind) " " (value-text value) (foldr (λ (v r) (str " " (value-text v) r)) "" stash) " bln_" (mm0-name back) " bln_" (mm0-name block) " " (number-text steps) " P L R N b"))
		(define asks-classes '(M A S E X P L R N))
		(define (asks-steps the-way) (apply way-steps the-way))
		# `new-name` is the 1st of GIVEN. OF are more names in it
		(define (asks F name the-way head given kind value back stash of)
			(let* ((all (on 'anl 'anl 'anl 'anl)) (ready (on 'anl 'anl 'anl 'anr 'anl)) (high (on 'anl 'anl 'anl 'anr 'anr)) (less (on 'anl 'anl 'anr)) (scope (on 'anl 'anr)) (nat-a (pth ready 'anr 'anl 'anl 'anl))
					(cur `(Lsyl blr_fieldNat (iand ,nat-a (La1i ,(bkM-nat (field "current")))))) (puts `(Lsyl (blr_headAt ,@(map field-set head)) (iand ,cur ,(pth high 'anr 'anl))))
					(word (λ (i) (part (list-ref '(0 1 3 4 5 6 7) i) 8 puts))) (count (length given)) (new (part 0 count all)) (known `(Lsyl blr_newKnown ,new))
					(place `(Lsyl blr_knownPlace (iand ,(snd ready) ,known)))
					(field-at (λ (i) (cond ((eq? i 'area) (snd ready)) ((eq? i 'scope) (fst scope)) ((= i 0) (word 0))
						(else `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,(current-name (list-ref fields i)) ,nat-a) same same) ,(word i))))))
					(loads (zip (λ (f i) (cons (list 'load 'A (if (= i 0) "current" (current f))) (field-at i))) fields (iota 0 1 7)))
					(keyed (foldr append '() (zip (λ (g i) ((cadr g) (part i count all) field-at)) given (iota 0 1 count))))
					(vars (append (vars-of head) of)))
				(add-theorem F name `((,@asks-classes ,@vars class) (b set) (bound z s m set) (hM "xSet M") ,@(set-binders vars))
					(asks-text given head kind value back stash (cadr the-way) (asks-steps the-way))
					(named `(Lmpd (Lsyl (!! blr_newFrom z) ,(part 0 count 'anl)) (!! opsElim z (exp (!! iald s (exp (exp (Lsyl (,(string->symbol (str (car the-way) "_in")) hM) (iand ,ready (iand anr
						,(needs (list-ref the-way 2)
							(append keyed (append loads
								`(((load A "item") . ,(fst high)) ((below Ax) . ,known) ((below Zx) . ,(fst less)) ((fact (sub Ax 1)) . ,(snd less)) ((fact (ltu Zx ,(- new-end 1))) . ,(pth less 'anl 'anr))
									((load A "scope") . ,(fst scope)) ((below Sk) . ,(snd scope)) ((base Qc) . ,(fst place)) (,place-key . ,(snd place)))))))))))))))))))

		# --More steps, for a block with several ways
		(define (stash-name s stash) (string->symbol (with-stash s stash)))
		(define (more-steps F stash)
			(let* ((words (foldr (λ (v r) (str " " (symbol->string v) r)) "" stash)) (text (λ (steps) (str (with-stash "blr_asks" stash) " M A Xn Kd Vx" words " Bn Bl " steps " P L R N b"))))
				(add-theorem F (stash-name "blr_asksMore" stash)
					`((M A Xn Kd Vx ,@stash Bn Bl Kt Km P L R N class) (b set) (bound s m g j set) (hM "xSet M") (hS "pNat Kt") (hK "pNat Km") (hL "~ paLT Km Kt"))
					(str #"(pNat A /\ pNat N) /\ " (text "Kt") " -> " (text "Km"))
					(named `(!! iald s (exp (exp (Lmpd
						(Lmpd anr (Lmpd anlr (Lsyl (!! eal s) (Lsyl (!! ,(stash-name "blr_asksAll" stash) s m) ,(on 'anl 'anl 'anr)))))
						(Lsyl (!! blr_more g j hM hK hS hL) (iand (Lsyl blr_args1 ,(on 'anl 'anl 'anl 'anl)) ,(on 'anl 'anl 'anl 'anr)))))))))))
		(define F (fold more-steps F '(() (Sv) (Sv Sw))))

		# --The rows, each (NAME HEAD GIVEN BLOCK BACK KIND VALUE PUSHED ASKS-STEPS GIVES-STEPS): NAME_asks is about the 1st block, NAME_gives about the one behind
		(define (called name s) (string->symbol (str (symbol->string name) s)))
		(define (behind given) (filter (λ (x) x) (map caddr given)))
		(define (one F name head given block back kind value pushed items words)
			(let ((w (push-way (str (symbol->string name) "_push") back '() items words)))
				(values (gives (apply way (cons F w)) (called name "_gives") w head pushed (map car (behind given))) (apply way-steps w))))
		(define (row-of name head given block back kind value pushed asks-steps gives-steps) (list name head given block back kind value pushed asks-steps gives-steps))
		(define (new-in head pushed) (let ((vs (vars-of head))) (filter (λ (v) (not (memq v vs))) (vars-of head pushed))))
		(define (plain F rows name head given block back kind value pushed asks-items items words)
			(lets ((w (asks-way (str (symbol->string name) "_ask") block '() asks-items kind value back '())) (F (asks (apply way (cons F w)) (called name "_asks") w head given kind value back '() (new-in head pushed)))
					(F steps (one F name head given block back kind value pushed items words)))
				(values F (cons (row-of name head given block back kind value pushed (apply way-steps w) steps) rows))))
		(define lifted-head (list (cons "(pAdd Op blc_up)" 'blm_addSet) 'Fn 'Ax 'Bx 'Cx 'Dx 'Fv))
		(define some-op (list (car any-op) (λ (p at) '()) (cons any-op (λ (p) p))))
		(define (load-field f v) (list 'load 'A (current f) v))
		(define (up v) (list 'lin 2 (list 1 v)))
		(define (closed-as s n) (cons s (num n)))
		(define a (a-name 'Ax "a"))
		(define b (a-name 'Bx "b"))
		(define c (a-name 'Cx "c"))
		(define d (a-name 'Dx "d"))

		# `row-lift-1` looks at the octets of a `load`, 1 or 8, and of no other op
		(define any-load (offset "blc_any-load"))
		(define op-load (offset "blc_op-load"))
		(define lift-1 "row-lift-1")
		(define lift-1-back "row-lift-1+85")
		(define lift-1-pushed (list 'Op 'Fn (lifted 'Ax) (lifted 'Bx) nothing nothing 'Fv))
		(define lift-1-given (list new-name some-op (plain-name 'Bx) (list "(Op = blc_op_load -> blt_isSize Fn)" #false #false)))
		(define not-load (list "~ (pAdd Op blc_up) = blc_any_load" (λ (p at) (list (cons (list 'fact (list 'eq 'Xv any-load)) p))) #false))
		(define a-load
			(list "Op = blc_op_load" (λ (p at) (list (cons '(load A "current") (word-is `(mEqTrd (sylc pAddEq ,p ,same) (La1i ,(bkM-add op-load (offset "blc_up")))) (at 0))))) #false))
		(define (octets n) (list (str "Fn = " (number-text n)) (λ (p at) (list (cons (list 'load 'A (current "n")) (word-is p (at 1))))) #false))
		(define other-op (list (list new-name some-op (plain-name 'Bx) not-load)
			(asks-way "blr_lift1_other" lift-1 '("row-lift-1+91") (append b (list '(load A "current" Xv) (list 'fact (list 'eq 'Xv any-load) 'no (str "~ Xv = " (number-text any-load))))) 0 0 lift-1-back '())))
		(define (load-of n) (list (list new-name some-op (plain-name 'Bx) a-load (octets n))
			(asks-way (str "blr_lift1_load" (number->string n)) lift-1 '("row-lift-1+103" "row-lift-1+91") (append b (list (list 'load 'A "current" any-load) (list 'load 'A (current "n") n)))
				0 0 lift-1-back '())))
		(define lift-1-ways (list other-op (load-of 1) (load-of 8)))
		(define lift-1-steps (fold (λ (m x) (max m (asks-steps (cadr x)))) 0 lift-1-ways))
		(define (case-name x) (string->symbol (str (car (cadr x)) "Asks")))
		(define F (fold (λ (F x) (asks (apply way (cons F (cadr x))) (case-name x) (cadr x) lifted-head (car x) 0 0 lift-1-back '() '(Op))) F lift-1-ways))
		(define is-load (str "pAdd X " (number-text (offset "blc_up")) " = " (number-text any-load)))
		(theorem F blr_isLoad ((X class)) (str "pNat X /\\ " is-load " -> X = " (number-text op-load)) (proof (by lia :cert ((0 1)))))
		(theorem F blr_notLoad ((X class)) (str "pNat X /\\ ~ X = " (number-text op-load) " -> ~ " is-load) '(mtd anr (exp (Lsyl blr_isLoad (iand anll anr)))))
		(define F
			(let* ((vars (vars-of lifted-head lift-1-pushed)) (at (λ (k . steps) (apply on (append (map (λ (_) 'anl) (iota 0 1 k)) steps)))) (given (λ (k i) (part i 4 (at k 'anl)))) (ready (λ (k) (at k 'anr 'anl)))
					(use (λ (k x facts) (let ((steps (asks-steps (cadr x))))
						`(Lsyl (!! blr_asksMore s m g j hM ,(bkM-nat steps) ,(bkM-nat lift-1-steps) ,(le steps lift-1-steps)) (iand (iand ,(pth (ready k) 'anr 'anl 'anl 'anl) ,(pth (ready k) 'anl 'anr))
							(Lsyl (!! ,(case-name x) z s m hM ,@(map field-hyp vars)) (iand ,(foldr (λ (p r) (if r `(iand ,p ,r) p)) #false (append (list (given k 0) (given k 1) (given k 2)) facts)) ,(at k 'anr)))))))))
				(add-theorem F 'blr_lift1_asks `((,@asks-classes ,@vars class) (b set) (bound z s m g j set) (hM "xSet M") ,@(set-binders vars))
					(asks-text lift-1-given lifted-head 0 0 lift-1-back '() lift-1 lift-1-steps)
					`(Lmpd (La1i em) (eord
						(exp (Lmpd (Lmpd anr ,(given 1 3)) (eord (exp ,(use 2 (cadr lift-1-ways) '(anlr anr))) (exp ,(use 2 (caddr lift-1-ways) '(anlr anr))))))
						(exp ,(use 1 (car lift-1-ways) (list `(Lsyl blr_notLoad (iand ,(pth (given 1 1) 'anl) anr))))))))))

		(define made
			(lets
				((F rows (plain F '() 'blr_liftConst '(Fo Fn Ax Fb Fc Fd Fv) (list new-name (any-word 'Fv)) "row-const" "row-const+65" 2 'Fv
						(list (closed-as "blc_op_const" (offset "blc_op-const")) 'Fn (lifted 'Ax) nothing nothing nothing 'Fv)
						(list (load-field "v" 'Fv)) (append a (list (load-field "n" 'Fn) (load-field "v" 'Fv))) (list (offset "blc_op-const") 'Fn 0 (up 'Ax) 0 0 0 'Fv)))
					(F rows (plain F rows 'blr_liftEmpty '(Fo Fn Ax Fb Fc Fd Fv) (list new-name) "row-empty" "row-empty+55" 1 0
						(list (closed-as "blc_op_const" (offset "blc_op-const")) (closed 64) (lifted 'Ax) nothing nothing nothing nothing)
						'() a (list (offset "blc_op-const") 64 0 (up 'Ax) 0 0 0 0)))
					(F steps (one F 'blr_lift1 lifted-head lift-1-given lift-1 lift-1-back 0 0 lift-1-pushed
						(append bottom-op (append a (append b (list (load-field "n" 'Fn) (load-field "v" 'Fv))))) (list 'Zv 'Fn 0 (up 'Ax) (up 'Bx) 0 0 'Fv)))
					(rows (cons (row-of 'blr_lift1 lifted-head lift-1-given lift-1 lift-1-back 0 0 lift-1-pushed lift-1-steps steps) rows))
					(F rows (plain F rows 'blr_lift2 lifted-head (list new-name some-op (plain-name 'Bx) (plain-name 'Cx)) "row-lift-2" "row-lift-2+88" 0 0
						(list 'Op 'Fn (lifted 'Ax) (lifted 'Bx) (lifted 'Cx) nothing nothing)
						(append b c) (append bottom-op (append a (append b (append c (list (load-field "n" 'Fn)))))) (list 'Zv 'Fn 0 (up 'Ax) (up 'Bx) (up 'Cx) 0 0)))
					(F rows (plain F rows 'blr_lift3 lifted-head (list new-name some-op (plain-name 'Bx) (plain-name 'Cx) (plain-name 'Dx)) "row-lift-3" "row-lift-3+101" 0 0
						(list 'Op nothing (lifted 'Ax) (lifted 'Bx) (lifted 'Cx) (lifted 'Dx) nothing)
						(append b (append c d)) (cons back-to-it (append bottom-op (append a (append b (append c d))))) (list 'Zv 0 0 (up 'Ax) (up 'Bx) (up 'Cx) (up 'Dx) 0))))
				(cons F rows)))
		(define rows (cdr made))

		# `row-addr` also looks at how many blocks there are
		(define under-count (list #"(mem_raw_loadRel M (pAdd A blf_block_count) u8 Tk /\ paLT Bx Tk)"
			(λ (p at) (list (cons '(load A "block-count") (fst p)) (cons '(fact (ltu Bx Tk)) (snd p)))) #false))
		(define most-block (- (expt 2 64) 1))
		(define next-block
			(let ((given (cons (str #"(pNat Bx /\ paLT Bx " (number-text most-block) ")") (λ (p op) (list (cons (list 'below 'Bx most-block) p))))))
				(list (car given) (λ (p at) '()) (cons given (λ (p) p)))))
		(define addr-head '(Fo Fn Ax Bx Fc Fd Fv))
		(define addr-pushed (list (closed-as "blc_op_addr" (offset "blc_op-addr")) nothing (lifted 'Ax) (cons "(pAdd u1 Bx)" 'blm_addSet) nothing nothing nothing))
		(define addr-way (asks-way "blr_liftAddr_ask" "row-addr" '() (list (load-field "b" 'Bx) '(load A "block-count" Tk) '(fact (ltu Bx Tk) yes "paLT Bx Tk")) 0 0 "row-addr+68" '()))
		(define F (asks (apply way (cons (car made) addr-way)) 'blr_liftAddr_asks addr-way addr-head (list new-name under-count) 0 0 "row-addr+68" '() '(Tk)))
		(define addr-made
			(lets ((F steps (one F 'blr_liftAddr addr-head (list new-name next-block) "row-addr" "row-addr+68" 0 0 addr-pushed
					(append a (list (load-field "b" 'Bx) (list 'below 'Bx most-block))) (list (offset "blc_op-addr") 0 0 (up 'Ax) '(lin 1 (1 Bx)) 0 0 0))))
				(cons F steps)))
		(define F (car addr-made))
		(define addr-behind (row-of 'blr_liftAddr addr-head '() "row-addr" "row-addr+68" 0 0 addr-pushed (asks-steps addr-way) (cdr addr-made)))
	))
