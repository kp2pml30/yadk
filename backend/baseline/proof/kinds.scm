# The 2nd part of `row-new`: behind the names, whether both sizes are known, small and not 0 together. The memory stays as it is
(define-library (backend baseline proof kinds)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem le)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof ways) way way-steps needs below-word)
		(only (backend baseline proof objects) current at-work part)
		(only (backend baseline proof blockways) stays nat-of front)
		(only (backend baseline proof checks) ops-text ok-at name-args small-name)
		(prefix (only (backend baseline proof sums) F) backend/baseline/proof/sums:)
		(prefix (only (backend baseline proof checks) F) backend/baseline/proof/checks:))
	(export F flag-args words-of here-text small-sum kinds-steps sizes-steps)
	(begin
		(define F (unit "backend/baseline/proof/kinds"))
		(import-unit F backend/baseline/proof/sums:F)
		(import-unit F backend/baseline/proof/checks:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define names (offset "blc_names"))
		(define half (expt 2 32))
		(define half-text (number-text half))
		(define blocks (expt 2 40))
		(define blocks-text (number-text blocks))
		(define kinds 65536)
		(define kinds-text (number-text kinds))

		# --The args of the blocks behind the loop, with the flag F, a bit
		(define (flag-args f) (str "(sxd_cons (pr (yb_bv u1) " (number-text f) ") (cgr_w A (cgr_w Ax (cgr_w Bx (cgr_w Va (cgr_w Vb mz))))))"))
		(define (a-cons w x r) `(ax_mp ,r (ax_mp (xSetP ,(pS (num 0) (num w)) ,x) sxd_consSet)))
		(define (args-set xs) `(ax_mp ,(foldr (λ (x r) (a-cons (car x) (cadr x) r)) (num 0) xs) sxd_from1Set))
		(define (flag-set f) (args-set (cons (list 1 (num f)) (map (λ (h) (list 64 h)) '(hA hAx hBx hVa hVb)))))
		# those of the loop at E, from the proof that it is a number
		(define (names-set nat-e)
			`(Lsyl sxd_from1Set (sylc sxd_consSet (Lsyl blr_setPair (iand (La1i ,(pS (num 0) (num 64))) (Lsyl ws_natSet ,nat-e))) (La1i ,(foldr (λ (h r) (a-cons 64 h r)) (num 0) '(hA hAx hBx))))))
		(define (flag-goal block f)
			(cons (str "blp_ok P L R bln_" (mm0-name block) " m (sxd_from1 " (flag-args f) ") b N") `(blp_ok P L R (,(string->symbol (str "bln_" (mm0-name block)))) m x b N)))

		# --What the words of a name say: its kind K, its number V and the block G where it is set, and the block at work Sk
		(define (words-of x k g v)
			(str "((bla_words M (blr_knownName A " x ") (pAdd " k " (pMul " kinds-text " " g ")) " v #" /\ (pNat " g #" /\ paLT " g " " blocks-text #")) /\ (mem_raw_loadRel M (pAdd A blf_scope) u8 Sk /\ (pNat " k #" /\ paLT " k " " kinds-text ")))"))
		(define (here-text k g) (str "(" k #" = u2 /\ " g " = Sk)"))
		(theorem F blr_nameSmall ((X class)) (str "pNat X /\\ paLT X " (number-text small-name) " -> pNat X /\\ paLT X " (number-text names)) (proof (by lia :cert (#false ((0 1))))))

		# --The ways from the end of the loop, by what the 2 names are
		(define (place-key q x) (list 'fact (list 'add (list 'at 'A (field "known")) (list 'lin 0 (list 16 x)))))
		# X with its words at Q; KIND is the number 2, a name of another kind, or #false where only the number is read
		(define (name-items x q k g v kind here)
			(append
				(list (list 'below x small-name) (list 'base q 16)
					(append (place-key q x) (list (list 'at q 0) (str "cgr_sum (pAdd A blf_known) (pAdd mz (pMul u10 " (symbol->string x) ")) " (symbol->string q)))) (list 'load q 8 v))
				(if kind
					(append (list (list 'below g blocks) (list 'load q 0 (if (number? kind) (list 'lin kind (list kinds g)) (list 'lin 0 (list 1 k) (list kinds g))))
							(append (list 'fact (list 'eq g 'Sk)) (if here (list 'yes (str (symbol->string g) " = Sk")) (list 'no (str "~ " (symbol->string g) " = Sk")))))
						(if (number? kind) '()
							(cons (list 'below k kinds) (if here (list (list 'fact (list 'eq k 2) 'no (str "~ " (symbol->string k) " = u2"))) '()))))
					'())))
		(define (a-items kind here) (name-items 'Ax 'Qa 'Ka 'Ga 'Va kind here))
		(define (b-items kind here) (name-items 'Bx 'Qb 'Kb 'Gb 'Vb kind here))
		(define both-through '("row-new+789" "row-new+781"))
		(define (kinds-way name items through f)
			(list (str "blr_new_" name) "check-names"
				(append (list at-work (list 'below 'Iv names) (list 'load 'A (current "e") 'Iv) '(fact (ltu Iv Iv) no "~ paLT Iv Iv") '(load A "scope" Sk)) items)
				'(Iv (at A 0) Ax Bx) through '(still) '() (flag-goal "row-new+770" f)))
		# each (WAY A-HERE A-NUMBER B-HERE B-NUMBER), #true, #false or 'any
		(define both-way (kinds-way "both" (append (a-items 2 #true) (b-items 2 #true)) both-through 1))
		(define b-other-way (kinds-way "b_other" (append (a-items 2 #true) (b-items 'Kb #true)) both-through 0))
		(define b-else-way (kinds-way "b_else" (append (a-items 2 #true) (b-items 'Kb #false)) both-through 0))
		(define a-other-way (kinds-way "a_other" (append (a-items 'Ka #true) (b-items #false #false)) '("row-new+789") 0))
		(define a-else-way (kinds-way "a_else" (append (a-items 'Ka #false) (b-items #false #false)) '("row-new+789") 0))
		(define kinds-ways (list both-way b-other-way b-else-way a-other-way a-else-way))
		(define F (fold (λ (F w) (apply way (cons F w))) F kinds-ways))
		(define kinds-steps (fold (λ (k w) (max k (apply way-steps w))) 0 kinds-ways))

		(define (steps-of k) (str "(pAdd " (number-text k) " N)"))
		(define kinds-classes '(M A B C O S Fi E X P L R N Ax Bx Ka Ga Va Kb Gb Vb Sk))
		(define kinds-sets '((hM "xSet M") (hA "xSet A") (hAx "xSet Ax") (hBx "xSet Bx") (hVa "xSet Va") (hVb "xSet Vb")))
		(define kinds-given (str "((" front #" /\ paLT E " (number-text names) #") /\ (" ops-text #" /\ (" (words-of "Ax" "Ka" "Ga" "Va") #" /\ " (words-of "Bx" "Kb" "Gb" "Vb") ")))"))
		(define all-here (str "(" (here-text "Ka" "Ga") #" /\ " (here-text "Kb" "Gb") ")"))
		(define (behind f) (ok-at "row-new+770" (flag-args f) "N"))
		(define names-end (ok-at "check-names" (name-args "E") (steps-of kinds-steps)))
		(define F (add-theorem F 'blr_newKinds `((,@kinds-classes class) (b set) (bound m g j set) ,@kinds-sets)
			(str kinds-given " -> (" all-here " -> " (behind 1) ") /\\ (~ " all-here " -> " (behind 0) ") -> " names-end)
			# K cases deep, behind what is given and the 2 ends
			(let* ((given (λ (k . steps) (apply pth (cons (up (+ k 1)) steps)))) (ends (λ (k) (at (+ k 1) 1))) (ready (λ (k) (given k 'anl 'anl 'anl 'anl))) (high (λ (k) (given k 'anl 'anl 'anl 'anr)))
					(count (λ (k) `(Lsyl blr_headCount (Lsyl blr_highHead ,(high k))))) (nat-e (λ (k) (nat-of (count k)))) (nat-a (λ (k) (pth (ready k) 'anr 'anl 'anl 'anl)))
					(name-keys (λ (k x q g kind-name op words is-2 cases)
						(let* ((place `(Lsyl blr_knownPlace (iand ,(snd (ready k)) (Lsyl blr_nameSmall ,op)))) (cells (pth words 'anl 'anl)))
							(append
								(list (cons (list 'below x) op) (cons (list 'base q) (fst place)) (cons (place-key q x) (snd place)) (cons (list 'load q 8) (snd cells)) (cons (list 'below g) (pth words 'anl 'anr))
									(cons (list 'load q 0) (if is-2 `(mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl Taddeq1 ,is-2)) ,(fst cells)) (fst cells)))
									(cons (list 'below kind-name) (pth words 'anr 'anr)))
								cases))))
					(use (λ (w k flag end a-2 a-cases b-2 b-cases)
						(let ((words-a (given k 'anr 'anr 'anl)) (words-b (given k 'anr 'anr 'anr)) (steps (apply way-steps w)))
							`(Lmpd
								(Lsyl (!! ,(string->symbol (str (car w) "_in")) m hM) (iand ,(ready k) (iand ,(stays end)
									,(needs (list-ref w 2)
										(append (list (cons at-work `(Lsyl blr_highLoad ,(high k))) (cons '(below Iv) `(iand ,(nat-e k) ,(given k 'anl 'anr)))
												(cons (list 'load 'A (current "e")) `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl blr_current_e ,(nat-a k)) same same) ,(count k)))
												(cons '(fact (ltu Iv Iv)) `(Lsyl ordIrrefl ,(nat-e k))) (cons '(load A "scope") (pth words-a 'anr 'anl)))
											(append (name-keys k 'Ax 'Qa 'Ga 'Ka (given k 'anr 'anl 'anl) words-a a-2 a-cases) (name-keys k 'Bx 'Qb 'Gb 'Kb (given k 'anr 'anl 'anr) words-b b-2 b-cases)))))))
								(Lsyl (!! blr_more g j hM ,(bkM-nat kinds-steps) ,(bkM-nat steps) ,(le steps kinds-steps)) (iand ,(names-set (nat-e k)) ,(pth (ready k) 'anl 'anr)))))))
					# the end with the flag 0, where PATH of `all-here` is not so
					(not-here (λ (k path no) `(Lmpd (mtd ,no (exp ,(apply on (cons 'anr path)))) ,(snd (ends k)))))
					(case-of (λ (yes no) `(Lmpd (La1i em) (eord (exp ,yes) (exp ,no))))))
				`(exp ,(case-of
					(case-of
						(case-of
							(case-of
								(use both-way 4 1 `(Lmpd (iand (iand ,(at 4 2) ,(at 4 1)) (iand anr ,(at 4 3))) ,(fst (ends 4))) (at 4 2) (list (cons '(fact (eq Ga Sk)) (at 4 1))) 'anr (list (cons '(fact (eq Gb Sk)) (at 4 3))))
								(use b-other-way 4 0 (not-here 4 '(anr anl) 'anr) (at 4 2) (list (cons '(fact (eq Ga Sk)) (at 4 1))) #false (list (cons '(fact (eq Gb Sk)) (at 4 3)) (cons '(fact (eq Kb 2)) 'anr))))
							(use b-else-way 3 0 (not-here 3 '(anr anr) 'anr) (at 3 2) (list (cons '(fact (eq Ga Sk)) (at 3 1))) #false (list (cons '(fact (eq Gb Sk)) 'anr))))
						(use a-other-way 2 0 (not-here 2 '(anl anl) 'anr) #false (list (cons '(fact (eq Ga Sk)) (at 2 1)) (cons '(fact (eq Ka 2)) 'anr)) #false '()))
					(use a-else-way 1 0 (not-here 1 '(anl anr) 'anr) #false (list (cons '(fact (eq Ga Sk)) 'anr)) #false '()))))))

		# --The ways of the sizes, by the flag F, LESS: how many of them are small, and whether the sum is 0
		(define small-a (str "paLT Va " half-text))
		(define small-b (str "paLT Vb " half-text))
		(define (sizes-way f less zero)
			(define (is-less v yes) (list 'fact (list 'ltu v half) (if yes 'yes 'no) (str (if yes "" "~ ") "paLT " (symbol->string v) " " half-text)))
			(list (str "blr_new_size_" (number->string f) (number->string less) (if zero "z" "s")) "row-new+770"
				(append (list '(word Va) '(word Vb) '(word Zs) (list 'below 'Ax small-name) (list 'below 'Bx small-name))
					(append (if (= less 0) (list (is-less 'Va #false)) (list (is-less 'Va #true) (is-less 'Vb (= less 2))))
						(list '(fact (add Va Vb) Zs "(paRem (pAdd Va Vb) (pow2 u40) Zs /\\ yb_bits u40 Zs)" wrap) (if zero '(fact (eq Zs 0) yes "Zs = mz") '(fact (eq Zs 0) no "~ Zs = mz")))))
				(list (list 1 f) '(at A 0) 'Ax 'Bx 'Va 'Vb) (if (= f 1) '("row-new+767" "row-new+766") '("row-new+767")) '(still) '() (flag-goal "row-new+764" (if (and (= f 1) (= less 2) (not zero)) 1 0))))
		(define sizes-ways (foldr append '() (map (λ (f) (foldr append '() (map (λ (less) (list (sizes-way f less #true) (sizes-way f less #false))) '(0 1 2)))) '(0 1))))
		(define F (fold (λ (F w) (apply way (cons F w))) F sizes-ways))
		(define sizes-steps (fold (λ (k w) (max k (apply way-steps w))) 0 sizes-ways))

		(define sizes-classes '(M A B C O S Fi E X P L R N Ax Bx Va Vb))
		(define sizes-sets '((hM "xSet M") (hA "xSet A") (hAx "xSet Ax") (hBx "xSet Bx") (hVa "xSet Va") (hVb "xSet Vb")))
		(define sizes-given (str "(" front #" /\ (" ops-text #" /\ (yb_bits u40 Va /\ yb_bits u40 Vb)))"))
		(define small-sum (str "(" small-a #" /\ (" small-b #" /\ ~ pAdd Va Vb = mz))"))
		(define (flagged f) (ok-at "row-new+764" (flag-args f) "N"))
		(define (sizes-end f) (ok-at "row-new+770" (flag-args f) (steps-of sizes-steps)))
		(theorem F blr_smallSum ((V W class)) (str #"(pNat V /\ paLT V " half-text #") /\ (pNat W /\ paLT W " half-text #") -> pNat (pAdd V W) /\ paLT (pAdd V W) " (number-text (* 2 half)))
			(proof (by lia :cert (#false ((0 1) (1 1))))))
		# K deep behind what is given, which is at `anl anl`, and the end
		(define (sizes-in k . steps) (apply pth (cons (up (+ k 1)) steps)))
		(define (word-at k path) (apply sizes-in (append (list k 'anl 'anr 'anr) path)))
		(define (nat-at k path) (fst (snd (word-at k path))))
		(define (sizes-use f less zero k rem is a b)
			(let* ((w (sizes-way f less zero)) (ready (sizes-in k 'anl 'anl 'anl 'anl)) (steps (apply way-steps w)))
				`(Lmpd
					(Lsyl (!! ,(string->symbol (str (car w) "_in")) m hM) (iand ,ready (iand ,(stays (at (+ k 1) 1))
						,(needs (list-ref w 2) (list (cons '(word Va) (word-at k '(anl))) (cons '(word Vb) (word-at k '(anr))) (cons '(word Zs) (snd rem)) (cons '(below Ax) (sizes-in k 'anl 'anr 'anl 'anl)) (cons '(below Bx) (sizes-in k 'anl 'anr 'anl 'anr))
							(cons (list 'fact (list 'ltu 'Va half)) a) (cons (list 'fact (list 'ltu 'Vb half)) b) (cons '(fact (add Va Vb)) rem) (cons '(fact (eq Zs 0)) is))))))
					(Lsyl (!! blr_more g j hM ,(bkM-nat sizes-steps) ,(bkM-nat steps) ,(le steps sizes-steps)) (iand (La1i ,(flag-set f)) ,(pth ready 'anl 'anr))))))
		(define (exact k a b)
			`(Lsyl blr_sumExact (iand ,same ,(below-word (* 2 half) `(Lsyl blr_smallSum (iand (iand ,(nat-at k '(anl)) ,a) (iand ,(nat-at k '(anr)) ,b)))))))
		(define (by-cases yes no) `(Lmpd (La1i em) (eord (exp ,yes) (exp ,no))))
		(define (sizes-cases f last)
			(let ((any (λ (less k a b)
					`(Lmpd (Lsyl (!! blr_sumRem z) (iand ,(nat-at k '(anl)) ,(nat-at k '(anr)))) (!! opsElim z (exp ,(by-cases
						(sizes-use f less #true (+ k 2) (at (+ k 2) (+ k 1)) 'anr (a (+ k 2)) (b (+ k 2)))
						(sizes-use f less #false (+ k 2) (at (+ k 2) (+ k 1)) 'anr (a (+ k 2)) (b (+ k 2))))))))))
				`(exp ,(by-cases
					(by-cases
						(by-cases (sizes-use f 2 #true 3 (exact 3 (at 3 1) (at 3 2)) 'anr (at 3 1) (at 3 2)) last)
						(any 1 2 (λ (k) (at k 1)) (λ (k) (at k 2))))
					(any 0 1 (λ (k) (at k 1)) (λ (k) #false))))))
		(define (add-sizes F name more f out proof)
			(add-theorem F name `((,@sizes-classes class) (b set) (bound m g j z set) ,@sizes-sets) (str "(" sizes-given #" /\ " more ") -> " (flagged out) " -> " (sizes-end f)) proof))
		(define F (add-sizes F 'blr_sizesFree "T." 0 0 (sizes-cases 0 (sizes-use 0 2 #false 3 (exact 3 (at 3 1) (at 3 2)) 'anr (at 3 1) (at 3 2)))))
		(define F (add-sizes F 'blr_sizesNot (str "~ " small-sum) 1 0 (sizes-cases 1 `(sylc absurd ,(sizes-in 3 'anr) (iand ,(at 3 1) (iand ,(at 3 2) anr))))))
		(define F (add-sizes F 'blr_sizesSmall small-sum 1 1
			(let ((a (sizes-in 0 'anr 'anl)) (b (sizes-in 0 'anr 'anr 'anl))) `(exp ,(sizes-use 1 2 #false 0 (exact 0 a b) (sizes-in 0 'anr 'anr 'anr) a b)))))

		# --Both parts: the flag says that the 2 names are known sizes, small and not 0 together
		(define flag-steps (str "(pAdd " (number-text kinds-steps) " " (steps-of sizes-steps) ")"))
		(define names-flagged (ok-at "check-names" (name-args "E") flag-steps))
		(define known-sizes (str "(" all-here #" /\ " small-sum ")"))
		(define flag-given
			(let* ((given (λ steps (apply pth (cons 'Lid (cons 'anl (cons 'anl steps)))))) (ready (given 'anl 'anl 'anl 'anl)))
				`(iand (iand (iand (iand (Lsyl blr_readyWith (iand ,ready (sylc pAddNat ,(n sizes-steps) ,(pth ready 'anl 'anr)))) ,(given 'anl 'anl 'anl 'anr)) ,(given 'anl 'anl 'anr)) ,(given 'anl 'anr)) ,(given 'anr))))
		# 1 deep
		(define sizes-from
			(let* ((given (λ steps (apply pth (cons (up 3) steps)))) (bits (λ (path) `(Lsyl blm_loadBits ,(apply given (append path '(anl anl anr)))))))
				`(iand ,(given 'anl 'anl) (iand ,(given 'anr 'anl) (iand ,(bits '(anr anr anl)) ,(bits '(anr anr anr)))))))
		(define (add-flag F name more f here-end other-end)
			(add-theorem F name `((,@kinds-classes class) (b set) (bound m g j z set) ,@kinds-sets) (str "(" kinds-given #" /\ " more ") -> " (flagged f) " -> " names-flagged)
				`(exp (Lmpd (iand (exp ,here-end) (exp ,other-end)) (Lsyl (!! blr_newKinds m g j ,@(map car kinds-sets)) ,flag-given)))))
		(define (by-sizes name more) `(Lmpd ,(at 2 1) (Lsyl (!! ,name m g j z ,@(map car sizes-sets)) (iand ,sizes-from ,more))))
		(define F (add-flag F 'blr_sizesTold known-sizes 1 (by-sizes 'blr_sizesSmall (pth (up 2) 'anr 'anr)) `(sylc absurd anr ,(pth (up 2) 'anr 'anl))))
		(define F (add-flag F 'blr_sizesUntold (str "~ " known-sizes) 0 (by-sizes 'blr_sizesNot `(mtd ,(pth (up 2) 'anr) (exp (iand ,(on 'anl 'anr) anr)))) (by-sizes 'blr_sizesFree '(La1i tru))))
	))
