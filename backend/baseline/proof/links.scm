# Contracts from ways and other contracts, 1 step after another, whatever the program keeps in its struct
#
# A step is a function from a state to (PROOF STEPS USED): PROOF of the goal there, the numbers of steps of all ways and calls to come, and how many of
# the names of `pool` they bind. A state has, by name:
#   mem next               the set of its memory, and how many names of `pool` are bound
#   proofs                 the keys whose values are proofs in the context of the step, so `lifted` takes these into the next one
#   words                  (KEY . PROOF) for each word that is known, KEY as in the items (load A KEY ..) of a way
#   layout has nat-n area  proofs of `yb_layout P L`, `blb_has P`, `pNat N` and `blm_area M A K`, K the size of the struct at A
#   size field             K, and the procedure from the name of a field to its offset
# and all that the relation of the program to its memory needs, which only a CHANGE looks at: ((CHANGE STATE) IN MEMORY POST) is the state behind a way,
# from IN, the state lifted, the name of the new memory and the proofs (POST I) of what the way says, the 0th that of `blm_same`
#   (via WAY KEYED CHANGE NEXT)           a way of ways.scm; (KEYED STATE) proves its items as in `needs`, without the words
#   (link STEPS USED CHANGE SHAPE NEXT)   any theorem of STEPS steps that binds USED names: ((CHANGE STATE) IN) is the state behind it, and (SHAPE STATE READY REST)
#                                         the proof of the goal from that of `blm_ready` and that of the goal behind
#   (passing EQUAL NEXT)                  in front of a call whose arguments the way has in another form
#   (returned WAY NEXT)                   in front of the first way behind a call
#   (known KEY PROOF NEXT)                1 more proof; (with-extra NEXT) for the condition `P /\ EXTRA`, of which the steps see P
#   (exchange KEY NAME SLOT COUNT EQ NEXT)  the argument SLOT of the COUNT ones of NAME, which KEY has, is another one by (EQ STATE)
(define-library (backend baseline proof links)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof ways) way-steps needs)
		(prefix (only (backend baseline proof spans) F) backend/baseline/proof/spans:))
	(export F args-text with-args with-results pool set-all has word-at name-at number-of up1 lifted ready steps-nat words-behind area-behind joined via link passing returned known with-extra
		exchange add-linked)
	(begin
		(define F (unit "backend/baseline/proof/links"))
		(import-unit F backend/baseline/proof/spans:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))

		# --Spans within spans
		(theorem F blr_fieldNat ((A K class)) #"pNat A /\ pNat K -> pNat (pAdd A K)" '(imp pAddNat))
		(define F (congr-lemmas F '((blm_span 2 #f))))
		(theorem F blm_underEnds ((X Y V W class)) #"((pNat X /\ pNat Y) /\ (pNat V /\ pNat W)) /\ (~ paLT X V /\ ~ paLT W Y) -> blm_under X Y (blm_span V W)"
			(let ((v `(Lsyl blm_natIs ,(on 'anl 'anr 'anl))) (w `(Lsyl blm_natIs ,(on 'anl 'anr 'anr))))
				`(mpbid ,(congr 'congr_blm_under same same (congr 'congr_blm_span v w))
					(Lsyl (blm_underSpan (blm_setSet) (blm_setSet)) (iand (iand ,(on 'anl 'anl) (iand (mpbird (Lsyl bNatCong ,v) ,(on 'anl 'anr 'anl)) (mpbird (Lsyl bNatCong ,w) ,(on 'anl 'anr 'anr))))
						(iand (mpbird (noteqd (Lsyl ordLtCongR ,v)) ,(on 'anr 'anl)) (mpbird (noteqd ,(congr 'congr_paLT w same)) ,(on 'anr 'anr))))))))
		(theorem F blr_wordEnd ((A C E class)) #"(pNat A /\ pNat C) /\ pAdd C u8 = E -> pAdd A E = pAdd (pAdd A C) u8" (proof (by lia :cert ((0 -1)))))
		(theorem F blm_underWord ((A C E T class) (h "pAdd C u8 = E")) #"(pNat A /\ pNat C) /\ blm_under (pAdd A C) (pAdd A E) T -> blm_under (pAdd A C) (pAdd (pAdd A C) u8) T"
			`(mpbid ,(congr 'congr_blm_under same '(Lsyl blr_wordEnd (iand anl (La1i h))) same) anr))

		# --Arguments that are known as numbers, words that stay, and more steps
		(define (args-text xs) (str "(sxd_from1 " (foldr (λ (x r) (str "(cgr_w " x " " r ")")) "mz" xs) ")"))
		(define type64 (pS (num 0) (num 64)))
		(define (args-set n) `(ax_mp ,(foldr (λ (_ r) `(ax_mp ,r (ax_mp (xSetP ,type64 ,V) sxd_consSet))) (num 0) (iota 0 1 n)) sxd_from1Set))
		(define (conj-text xs) (foldr (λ (x r) (if r (str x #" /\ (" r ")") x)) #false xs))
		(theorem F blr_natSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		# `blr_argsN`: those of N numbers are a set; `blr_equalN`: a run with equal ones
		(define F (fold (λ (F n)
			(define (named-by c) (map (λ (i) (str c (number->string i))) (iota 1 1 (+ n 1))))
			(define (symbols xs) (map string->symbol xs))
			(define old (named-by "X"))
			(define new (named-by "x"))
			(define (equal xs ys) (conj-text (zip (λ (x y) (str x " = " y)) xs ys)))
			(define (name s) (string->symbol (str s (number->string n))))
			(let* ((F (add-theorem F (name "blr_argsC") (list (append (symbols old) '(class)) (append (symbols new) '(set)))
							(str (equal new old) " -> (xSet " (args-text new) " <-> xSet " (args-text old) ")") '(:steps (by congr))))
					(F (add-theorem F (name "blr_args") (list (append (symbols old) '(class))) (str (conj-text (map (λ (x) (str "pNat " x)) old)) " -> xSet " (args-text old))
						(foldr (λ (i p) `(!! opsUse ,(string->symbol (list-ref new i)) (Lsyl blr_natSet (Lsyl ,(part i n 'Lid) ,(up i))) ,p))
							`(mpbid (Lsyl ,(name "blr_argsC") ,(foldr (λ (i r) (if r `(iand ,(at n i) ,r) (at n i))) #false (iota 1 1 (+ n 1)))) (La1i ,(args-set n))) (iota 0 1 n)))))
				(fold (λ (F g) (add-theorem F (name (car g)) (list (append '(P L R I M N) (append (symbols old) (append (symbols (named-by "Y")) '(class)))) '(b set))
						(str (equal old (named-by "Y")) " -> (" (cdr g) " P L R I M " (args-text old) " b N <-> " (cdr g) " P L R I M " (args-text (named-by "Y")) " b N)") '(:steps (by congr))))
					F '(("blr_equal" . "blp_ok") ("blr_leads" . "blp_leads")))))
			F (iota 1 1 6)))
		(theorem F blr_upto ((P L R I M G S T class) (b set) (bound g j set) (hM "xSet M")) #"xSet G /\ (pNat T /\ ~ paLT T S) -> blp_ok P L R I M G b S -> blp_ok P L R I M G b T"
			(let ((args (congr 'congr_blp_ok same same same same same '(Lsyl anr anl) same same)))
				`(!! opsUse g anl (exp (mpbid ,args (sylc (!! blp_lessOk j hM ,V) (Lsyl anr anll) (mpbird ,args anr)))))))
		(theorem F blr_wordStays ((M N S Q X class) (bound x set) (hQ "xSet Q")) #"blm_same S M N /\ (pNat Q /\ blm_clear Q S) -> mem_raw_loadRel M Q u8 X -> mem_raw_loadRel N Q u8 X"
			(let ((load (congr 'congr_mem_raw_loadRel same same same 'anr)))
				`(exp (!! opsUse x (Lsyl blr_natSet ,(fst (snd '(Lsyl blm_loadBits anr)))) (mpbid ,load (Lmpd (mpbird ,load anlr) (Lsyl (blm_sameLoad hQ xSetS) anll)))))))

		(define (all-equal lemma equal) `(Lsyl ,(string->symbol (str lemma (number->string (length equal)))) ,(foldr (λ (e r) (let ((e (or e same))) (if r `(iand ,e ,r) e))) #false equal)))
		# `blp_ok` with the arguments as EQUAL says, each a proof or #false, and `blp_leads` with the results
		(define (with-args equal p) `(mpbid ,(all-equal "blr_equal" equal) ,p))
		(define (with-results equal p) (if (find (λ (e) e) equal) `(mpbird ,(all-equal "blr_leads" equal) ,p) p))

		# --The state
		(define pool (map (λ (i) (string->symbol (str "v" (number->string i)))) (iota 0 1 120)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (has st k) (let ((p (assq k st))) (if p (cdr p) (error "links: not in the state" k))))
		(define (word-at st key) (cdr (or (assoc key (has st 'words)) (error "links: no word at" key))))
		(define (set-all st . kvs)
			(let loop ((st st) (kvs kvs)) (if (null? kvs) st (loop (cons (cons (car kvs) (cadr kvs)) (filter (λ (p) (not (eq? (car p) (car kvs)))) st)) (cddr kvs)))))
		(define (up1 p) (and p `(Lsyl ,p anl)))
		(define (lifted st)
			(map (λ (p) (cond
				((eq? (car p) 'words) (cons 'words (map (λ (w) (cons (car w) (up1 (cdr w)))) (cdr p))))
				((memq (car p) (has st 'proofs)) (cons (car p) (up1 (cdr p)))) (else p))) st))
		(define (name-at st i) (list-ref pool (+ (has st 'next) i)))
		(define (number-of st k) (if (string? k) ((has st 'field) k) k))
		(define (steps-nat st steps) (foldr (λ (c r) `(sylc pAddNat ,(n c) ,r)) (has st 'nat-n) steps))
		(define (ready st steps) `(iand (iand (iand ,(has st 'layout) ,(has st 'has)) ,(steps-nat st steps)) ,(has st 'area)))
		# STEP, `blm_same` from the state IN on, with what the state has of the memory before
		(define (joined in step) (if (has in 'same) `(Lsyl blm_sameThen (iand ,(has in 'same) ,step)) step))
		# those words of IN whose offsets are KEPT? behind STEP, `blm_same S M N`: (CLEAR K) proves `pNat Q /\ blm_clear Q S` for the word Q at the offset K
		(define (words-behind in x kept? step clear)
			(map (λ (w) (cons (car w) `(Lmpd ,(cdr w) (Lsyl (!! blr_wordStays ,x blm_addSet) (iand ,step ,(clear (number-of in (car w))))))))
				(filter (λ (w) (kept? (number-of in (car w)))) (has in 'words))))
		(define (area-behind in step) `(Lsyl (blm_sameArea hA (xSetN ,(bkM-nat (has in 'size)))) (iand ,step ,(has in 'area))))

		# --Steps
		(define (link steps used change shape next)
			(λ (st)
				(let ((rest (next ((change st) (lifted st)))))
					(list (shape st (ready st (cadr rest)) (car rest)) (cons steps (cadr rest)) (max (caddr rest) (+ (has st 'next) used))))))
		(define (way-name way) (string->symbol (str (car way) "_in")))
		(define (via way keyed change next)
			(λ (st)
				(let* ((ends (list-ref way 6)) (count (+ 1 (length ends))) (m (name-at st 0)) (post (λ (i) (part i count 'anr))))
					((link (apply way-steps way) 1 (λ (st) (λ (in) ((change st) in m post)))
						(λ (st ready rest) `(Lsyl (!! ,(way-name way) ,m ,(has st 'mem)) (iand ,ready (iand (!! iald ,m (exp ,rest))
							,(needs (caddr way) (append (keyed st) (map (λ (w) (cons (list 'load 'A (car w)) (cdr w))) (has st 'words))))))))
						next) st))))
		(define (passing equal next)
			(λ (st) (let ((rest (next st))) (cons `(mpbird ,(all-equal "blr_equal" (map (λ (e) (and e (e st))) equal)) ,(car rest)) (cdr rest)))))
		# `blp_leads` at the word of the block of WAY, which has a theorem of `way-go`
		(define (returned way next)
			(λ (st) (let ((rest (next st))) (cons `(Lmpd ,(car rest) (Lsyl ,(string->symbol (str (car way) "_go")) (iand ,(has st 'layout) ,(has st 'has)))) (cdr rest)))))
		(define (known key proof next) (λ (st) (next (set-all st 'proofs (cons key (has st 'proofs)) key (proof st)))))
		(define (with-extra next) (known 'extra (λ (st) (snd (has st 'pre))) (λ (st) (next (set-all st 'pre (fst (has st 'pre)))))))
		(define (exchange key name slot count eq next)
			(λ (st) (next (set-all st key `(mpbid ,(apply congr (cons name (map (λ (i) (if (= i slot) (eq st) same)) (iota 0 1 count)))) ,(has st key))))))

		# --A contract
		(define (steps-text steps) (foldr (λ (c r) (str "(pAdd " (number-text c) " " r ")")) "N" steps))
		# the theorem NAME: TEXT says `blp_ok` in at most MOST steps, where CHAIN from the state START has the goal but for the arguments, as each of EQUAL says, or #false.
		# NATS prove that the arguments are numbers, and NAT-N that N is. No more than USED names are bound
		(define (add-linked F name binders text most used nats equal nat-n start chain)
			(let* ((done (chain start)) (steps (cadr done)) (total (fold + 0 steps)) (sum (string->symbol (str name "_sum"))))
				(if (or (> total most) (> (caddr done) used)) (error (str "links: too much in " name) (list total most (caddr done) used)))
				(let ((F (add-theorem F sum '((N class)) (str "pNat N -> ~ paLT (pAdd " (number-text most) " N) " (steps-text steps)) '(:steps (by lia)))))
					(add-theorem F (string->symbol name) binders text
						`(Lmpd ,(with-args equal (car done))
							(Lsyl (!! blr_upto ,(car pool) ,(cadr pool) hM) (iand (Lsyl ,(string->symbol (str "blr_args" (number->string (length nats))))
									,(foldr (λ (p r) (if r `(iand ,p ,r) p)) #false nats))
								(iand (sylc pAddNat ,(n most) ,nat-n) (Lsyl ,sum ,nat-n)))))))))
))
