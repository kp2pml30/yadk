# The end of a word behind #, 1 theorem for each own number from 13 to 23
(define-library (frontend lisp reader proof consts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) number)
		(only (frontend lisp reader proof owns) letters turned hash-shape)
		(prefix (only (frontend lisp reader proof owns) F) frontend/lisp/reader/proof/owns:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/consts"))
		(import-unit F frontend/lisp/reader/proof/owns:F)
		(define (pair p q) `(sylc xPairEq ,p ,q))
		(define (cat . xs) (string->symbol (foldr (λ (x s) (str x s)) "" xs)))
		(define nil-set (tset '(0 . 0)))
		(define hash-set (num-set 35))

		# -- The characters before the last one
		(theorem F lrnBehindFromC ((H G L M class)) #"H = G -> (lrn_behind H L M <-> lrn_behind G L M)" (proof (by congr)))
		(theorem F lrnBehindToC ((H C D M L X Y Z class)) #"C = X /\ (D = Y /\ M = Z) -> (lrnBehindTo H C D L M <-> lrnBehindTo H X Y L Z)" (proof (by congr)))
		(theorem F lrnBehindToHashC ((H G C D M L class)) #"H = G -> (lrnBehindTo H C D L M <-> lrnBehindTo G C D L M)" (proof (by congr)))
		(theorem F lrnPeelSet ((c d m l set)) #"lrn_behind sxt_hash l (lm_pair c (lm_pair d m)) -> lrnBehindTo sxt_hash c d l m"
			`(!! opsUse h (La1i ,hash-set) (mpbid (Lsyl lrnBehindToHashC anr) (Lsyl lrnBehindTwoOf (mpbird (Lsyl lrnBehindFromC anr) anl)))))
		(theorem F lrnPeel ((C D M X class) (l set) (hc #"xSet C") (hd #"xSet D") (hm #"xSet M"))
			#"lrn_behind sxt_hash l X /\ X = lm_pair C (lm_pair D M) -> lrnBehindTo sxt_hash C D l M"
			(let ((is (tr (snd (up 3)) (pair refl (pair (sym (at 3 1)) (pair refl (pair (sym (at 3 2)) (sym (at 3 3)))))))))
				`(!! opsUse c (La1i hc) (!! opsUse d (La1i hd) (!! opsUse m (La1i hm)
					(mpbid (Lsyl lrnBehindToC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lrnPeelSet
						(mpbid (Lsyl lrnBehindC (iand ,refl ,is)) ,(fst (up 3))))))))))
		(theorem F lrnPeelLast ((C class) (l set) (hc #"xSet C")) #"lrn_behind sxt_hash l (lm_pair C lm_nil) -> l = lm_nil"
			`(!! opsUse h (La1i ,hash-set) (!! opsUse c (La1i hc) (Lsyl lrn_behindOne
				(mpbird (Lsyl lrnBehindFromC ,(at 2 1)) (mpbird (Lsyl lrnBehindC (iand ,refl ,(pair refl (pair (at 2 2) refl)))) ,(up 2)))))))

		# -- The end of the word L, turned round B, which is the datum V, the symbol with the number I
		(theorem F lrnMadeHash ((t set) (V class)) #"lr_hashed t V -> lr_made sxt_hash t V" (with-dummies (o1 s1) `(orrd (orld (iand ,refl Lid)))))
		(theorem F lrnHashedC ((A B V class)) #"A = B -> (lr_hashed A V <-> lr_hashed B V)" (proof (by congr)))
		(theorem F lrnOpensNot ((C L K class)) #"(L = K /\ ~ K = lp_c2 lt_c8 sxt_u lm_nil) /\ lr_opensOctets C L -> ~ C = C"
			`(sylc absurd ,(snd 'anl) ,(tr (sym (fst 'anl)) (snd 'anr))))
		(theorem F lrnNotOpens ((C L K class)) #"L = K /\ ~ K = lp_c2 lt_c8 sxt_u lm_nil -> ~ lr_opensOctets C L" '(lrnNotOf lrnOpensNot))
		(theorem F lrnStopConst ((Y T I V L B class) (c l k q set) (hb #"xSet B") (hv #"xSet V"))
			(str "((paLT c u80 /\\ ~ lr_inner c) /\\ (l = L /\\ ~ L = lp_c2 lt_c8 sxt_u lm_nil)) /\\ ((lrn_onto L lm_nil B /\\ lr_hashed B V) /\\ lrn_symbol Y I V) -> "
				"lrnStop Y T c (lr_const l) k mz I q")
			`(Lsyl (lrnStopPut hv) (iand (orld (iand ,refl ,(snd 'anr)))
				(!! lrnGoHeldAll y1 (Lsyl (!! lhtHeldHeld r1) (iand
					(Lsyl (!! lhtStays r1 xSetS (xSetP ,(num-set 19) xSetS) xSetS (xSetP ,(num-set 22) (xSetP (xSetP xSetS ,nil-set) ,hash-set)) xSetS)
						(iand ,(fst (fst 'anl)) (Lsyl (lhtEndConst xSetS) (iand ,(snd (fst 'anl)) (Lsyl lrnNotOpens ,(snd 'anl))))))
					(!! opsUse t (La1i hb) (Lsyl (!! lhtRunHeld r1 xSetS) (Lsyl (lrnTurnRun ,nil-set ,hash-set hv) (iand
						(mpbird (Lsyl lrnOntoC (iand ,(down (fst (snd 'anl))) (iand ,refl anr))) ,(down (fst (fst 'anr))))
						(Lsyl lrnMadeHash (mpbird (Lsyl lrnHashedC anr) ,(down (snd (fst 'anr)))))))))))))))

		# -- The words: number, characters, datum, number of the symbol, the place among the datums of `lr_hashed`
		(define (form . place) (λ (p) `(orld (orrd (iand ,refl ,(foldr (λ (s p) (list s p)) refl place))))))
		(define words
			`((13 "quote" "lt_quote" 13 ,(form 'orld 'orld 'orld)) (14 "lambda" "lt_lambda" 14 ,(form 'orld 'orld 'orrd))
				(15 "if" "lt_if" 15 ,(form 'orld 'orrd 'orld)) (16 "letrec" "lt_letrec" 16 ,(form 'orld 'orrd 'orrd))
				(17 "seq" "lt_seq" 17 ,(form 'orrd 'orld)) (18 "let" "lt_letWord" 18 ,(form 'orrd 'orrd))
				(19 "t" "lp_true" 19 ,(λ (p) `(orld (orld (orld (iand (orld ,refl) ,refl)))))) (20 "true" "lp_true" 19 ,(λ (p) `(orld (orld (orld (iand (orrd ,refl) ,refl))))))
				(21 "f" "lm_false" 21 ,(λ (p) `(orld (orld (orrd (iand (orld ,refl) ,refl)))))) (22 "false" "lm_false" 21 ,(λ (p) `(orld (orld (orrd (iand (orrd ,refl) ,refl))))))))
		(define (text l) (if (null? l) "lm_nil" (str "(lp_c " (number (car l)) " " (text (cdr l)) ")")))
		# G -> x = the list CS, from the proof P of `lrn_behind sxt_hash x (CS, then #)`
		(define (peeled cs p)
			(if (null? cs) `(Lsyl (lrnPeelLast ,(tset '(8 . 35))) ,p)
				(let ((next (append (cdr cs) '(35))) (k (cat "k" (length cs))))
					(open `(Lsyl (lrnPeel ,(tset (cons 8 (car cs))) ,(tset (cons 8 (car next))) ,(tset (letters (cdr next)))) (iand ,p ,refl))
						(list (list k) (tr (fst 'anr) (pair refl (pair refl (peeled (cdr cs) (snd 'anr))))))))))
		(define (add-word u w)
			(let* ((n (car w)) (cs (string->list (cadr w))) (back (reverse cs)) (value (list-ref w 2)) (l (text back)))
				(let*
					((u (add-theorem u (cat "lrnPeeled" n) '((l set)) (str "lrn_behind sxt_hash l " (text (append back '(35))) " -> l = " l) (peeled back 'Lid)))
						(u (add-theorem u (cat "lrnHashed" n) '() (str "lr_hashed " (text cs) " " value) (with-dummies (d1 d2 d3 d4 d5 d6) `(ax_mp tru ,((list-ref w 4) #true)))))
						(u (add-theorem u (cat "lrnNoOctets" n) '() (str "~ " l " = lp_c2 lt_c8 sxt_u lm_nil") '(:steps (by ground)))))
					u)))
		(define F (fold add-word F words))
		(define F (add-theorem F 'lrnPeeled23 '((l set)) (str "lrn_behind sxt_hash l " (text (append (reverse (string->list "u8")) '(35))) " -> l = lp_c2 lt_c8 sxt_u lm_nil")
				(peeled (reverse (string->list "u8")) 'Lid)))

		# -- For the leaf: the symbols with a #, and the booleans
		(define (whole w) (cons 35 (string->list (cadr w))))
		(define (add-named u w)
			(let* ((n (car w)) (cs (whole w)) (l (text (reverse cs))) (value (list-ref w 2)) (stmt (str "lrn_named " l " " value)))
				(case n
					((20 22) u)
					((19) (add-theorem u (cat "lrnNamed" n) '() stmt (with-dummies (d1) `(ax_mp tru (orld (orld (iand ,refl ,refl)))))))
					((21) (add-theorem u (cat "lrnNamed" n) '() stmt (with-dummies (d1) `(ax_mp tru (orld (orrd (iand ,refl ,refl)))))))
					(else
						(add-theorem (add-theorem u (cat "lrnNoBool" n) '() (str "~ " l " = lrn_true /\\ ~ " l " = lrn_false") '(:steps (by ground)))
							(cat "lrnNamed" n) '() stmt
							`(ax_mp tru (Lsyl (lrnNamedPut ,(tset (letters cs))) (La1i (iani ,(cat "lrnNoBool" n) (iani ,(turned (reverse cs) '()) mEqId))))))))))
		(define F (fold add-named F words))

		# -- The end of each word
		(define (word-of n) (let loop ((ws words)) (if (= (caar ws) n) (car ws) (loop (cdr ws)))))
		(define (leaves t) (if (pair? t) (+ (leaves (car t)) (leaves (cdr t))) 1))
		# the place of the own word N in `lrn_hashes`
		(define (own-place n p)
			(let loop ((t hash-shape) (p p) (k (- n 13)))
				(if (pair? t) (let ((l (leaves (car t)))) (if (< k l) (loop (car t) (fst p) k) (loop (cdr t) (snd p) (- k l)))) p)))
		(define (statement-of n) (str "((pr w " (number n) " e. Y /\\ lrn_spells mz w m) /\\ lrn_behind sxt_hash l m)"))
		# G -> l = the characters without the #, from the proofs of `lrn_owns Y` and of what is behind it
		(define (chars-of n cs owns given)
			`(Lsyl ,(cat "lrnPeeled" n) (mpbid (Lsyl lrnBehindC (iand ,refl
						(Lsyl (lrn_ownIs ,(num-set n) ,(tset (letters (append (reverse cs) '(35))))) (iand (iand ,(snd (fst owns)) ,(own-place n (fst (snd owns)))) ,(fst given)))))
					,(snd given))))
		(define (value-set n cs) (case n ((19 20) (tset '(7 . 0))) ((21 22) (tset '(1 . 0))) (else (tset (cons 10 (letters (cons 35 cs)))))))
		(define (add-end u w)
			(let* ((n (car w)) (cs (string->list (cadr w))) (value (list-ref w 2)) (as (list-ref w 3)) (named (whole (word-of as))) (owns (snd 'anl)))
				(add-theorem u (cat "lrnConst" n) '((Y T class) (c l w m k q set))
					(str "((paLT c u80 /\\ ~ lr_inner c) /\\ lrn_owns Y) /\\ " (statement-of n) " -> lrnStop Y T c (lr_const l) k mz " (number as) " q")
					`(Lsyl (lrnStopConst ,(tset (letters cs)) ,(value-set n cs))
						(iand (iand ,(fst 'anl) (iand ,(chars-of n cs owns 'anr) (La1i ,(cat "lrnNoOctets" n))))
							(iand (La1i (iani ,(turned (reverse cs) '()) ,(cat "lrnHashed" n)))
								(Lsyl (lrnOwnSymbol ,(tset (letters (reverse named)))) (iand ,(own-place as (fst (snd owns))) (La1i ,(cat "lrnNamed" as))))))))))
		(define F (fold add-end F words))
		(define F (add-theorem F 'lrnConst23 '((Y class) (l w m set)) (str "lrn_owns Y /\\ " (statement-of 23) " -> l = lp_c2 lt_c8 sxt_u lm_nil")
				(chars-of 23 (string->list "u8") 'anl 'anr)))
))
