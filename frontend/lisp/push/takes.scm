# What the grammar's reader does with an ASCII character, for the texts that the pushing takes: each kind of step as a run that can
# be put before another run
(define-library (frontend lisp push takes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source steps) wits)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push dec) F) frontend/lisp/push/dec:)
		(prefix (only (frontend lisp push export read) F) frontend/lisp/push/export/read:)
		(prefix (only (backend amd64-bootstrap proof sx oct) F) backend/amd64-bootstrap/proof/sx/oct:)
		(prefix (only (frontend lisp source one-datum) F) frontend/lisp/source/one-datum:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/takes"))
		(import-unit F frontend/lisp/push/dec:F)
		(import-unit F frontend/lisp/push/export/read:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/oct:F)
		(import-unit F frontend/lisp/source/one-datum:F)
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(define (state l m k) `(xSetP ,l (xSetP ,m ,k)))
		(define (octet c l) `(xSetP ,(num-set 2) (xSetP (xSetP ,(num-set 8) ,c) ,l)))
		# P proves the I-th of N disjuncts, A \/ B \/ C being (A \/ B) \/ C
		(define (in-or i n p) (cond ((= n 1) p) ((= i n) `(orrd ,p)) (else `(orld ,(in-or i (- n 1) p)))))
		# names for what is bound in the other disjuncts
		(define (unused n p) (with-dummies ,(take '(d1 d2 d3 d4 d5 d6 d7) n) p))
		# E. NAMES behind those of ENV, for classes that SETS prove to be sets: BODY gets of each name that it is its class, and the new ENV
		(define (put env names sets body)
			(lets ((n (length env)) (env (append env (zip cons names (iota (+ n 1) 1 (+ n (length names) 1))))))
				(foldr (λ (xs p) `(!! xPut ,(car xs) ,(cdr xs) ,p)) (body (λ (x) (at (length env) (cdr (assq x env)))) env) (zip cons names sets))))
		(define (by-names names sets body) (put '() names sets (λ (is env) (body is (length env)))))

		# -- An edge
		(theorem F lhtBack ((R S T class) (y set) (hs #"xSet S") (ht #"xSet T")) #"pr S T e. R /\ sm_ends R T y -> sm_ends R S y"
			(open 'anr
				(list '(t)
					(wits '((s hs))
						`(Lsyl (!! iex s) (iand anr (Lsyl io_chainCons (iand
							(Lsyl (bi2i xEdge) (Lmpd ,(downs 2 'anl) (Lsyl xElL ,(pair (sym 'anr) (sym (down (fst 'anr)))))))
							,(down (snd 'anr))))))))))
		(theorem F lhtEdge ((X Y class) (hx #"xSet X") (hy #"xSet Y")) #"loStep X Y -> pr X Y e. lr_step"
			(wits '((x hx) (y hy))
				`(Lmpd (Lsyl (bi1i xEdge) (Lsyl (bi2i loStepAt) (mpbird (Lsyl loStepC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))) (Lsyl xElL ,(pair (at 2 1) (at 2 2))))))
		(theorem F lhtTakeC ((C M K N J D L H O P class)) #"C = D /\ (M = L /\ (K = H /\ (N = O /\ J = P))) -> (lr_take C M K N J <-> lr_take D L H O P)" (proof (by congr)))
		(theorem F lhtStayC ((C M K N J D L H O P class)) #"C = D /\ (M = L /\ (K = H /\ (N = O /\ J = P))) -> (lr_stay C M K N J <-> lr_stay D L H O P)" (proof (by congr)))
		(theorem F lhtAloneC ((M K N J L H O P class)) #"M = L /\ (K = H /\ (N = O /\ J = P)) -> (lr_alone M K N J <-> lr_alone L H O P)" (proof (by congr)))
		(theorem F lhtLtC ((C D class)) #"C = D -> (paLT C u80 <-> paLT D u80)" (proof (by congr)))
		(define (four is) `(iand ,(is 'm) (iand ,(is 'k) (iand ,(is 'n) ,(is 'j)))))
		(define (at3 l m k) (pair l (pair m k)))
		(define (steps rune? body)
			(unused (if rune? 7 3)
				`(orld ,(put '() '(l m k n j) '(hl hm hk hn hj) (λ (is env) `(iand ,(at3 (sym (is 'l)) (sym (is 'm)) (sym (is 'k))) ,(body is env)))))))
		(define (rune-by l-is take cong side to)
			(steps #true
				(λ (is env)
					`(orld ,(put env '(c r) '(hc hr) (λ (is env)
						`(iand ,(in-or 1 4 `(iand (mpbird (Lsyl lhtLtC ,(is 'c)) ,(downs 7 'anl)) ,(l-is is)))
							(,side (iand (mpbird (Lsyl ,cong (iand ,(is 'c) ,(four is))) ,(downs 7 'anr)) ,(to is))))))))))
		(define (code c l) (pair refl (pair (pair refl c) l)))
		(theorem F lhtTakeStep ((C R M K N J class) (hl #"xSet (lp_c C R)") (hc #"xSet C") (hr #"xSet R") (hm #"xSet M") (hk #"xSet K") (hn #"xSet N") (hj #"xSet J"))
			#"paLT C u80 /\ lr_take C M K N J -> loStep (lr_at3 (lp_c C R) M K) (lr_at3 R N J)"
			(rune-by (λ (is) (tr (is 'l) (code (sym (is 'c)) (sym (is 'r))))) 'take 'lhtTakeC 'orld
				(λ (is) (at3 (sym (is 'r)) (sym (is 'n)) (sym (is 'j))))))
		(theorem F lhtStayStep ((C R M K N J class) (hl #"xSet (lp_c C R)") (hc #"xSet C") (hr #"xSet R") (hm #"xSet M") (hk #"xSet K") (hn #"xSet N") (hj #"xSet J"))
			#"paLT C u80 /\ lr_stay C M K N J -> loStep (lr_at3 (lp_c C R) M K) (lr_at3 (lp_c C R) N J)"
			(rune-by (λ (is) (tr (is 'l) (code (sym (is 'c)) (sym (is 'r))))) 'stay 'lhtStayC 'orrd
				(λ (is) (at3 (sym (is 'l)) (sym (is 'n)) (sym (is 'j))))))
		(theorem F lhtAloneStep ((L M K N J class) (hl #"xSet L") (hm #"xSet M") (hk #"xSet K") (hn #"xSet N") (hj #"xSet J"))
			#"lr_alone M K N J -> loStep (lr_at3 L M K) (lr_at3 L N J)"
			(steps #false (λ (is env) `(orrd (iand (mpbird (Lsyl lhtAloneC ,(four is)) ,(up (length env))),(at3 (sym (is 'l)) (sym (is 'n)) (sym (is 'j))))))))

		# -- Runs to Y from M and K, by N and J: one that takes C, one that looks at it, and one that does neither
		(def F local lhtPathOne ((C M K N J R class) (y set)) wff #"sm_ends lr_step (lr_at3 R N J) y -> sm_ends lr_step (lr_at3 (lp_c C R) M K) y")
		(def F local lhtPath ((C M K N J class) (y set) (dummy r set)) wff #"A. r lhtPathOne C M K N J r y")
		(def F local lhtRunOne ((M K N J R class) (y set)) wff #"sm_ends lr_step (lr_at3 R N J) y -> sm_ends lr_step (lr_at3 R M K) y")
		(def F local lhtHeld ((C M K N J class) (y set) (dummy r set)) wff #"A. r lhtRunOne M K N J (lp_c C r) y")
		(def F local lhtRun ((M K N J class) (y set) (dummy r set)) wff #"A. r lhtRunOne M K N J r y")
		(define (back from to edge) `(!! iald r (exp (Lsyl (lhtBack ,from ,to) (iand (Lsyl (lhtEdge ,from ,to) (Lsyl ,edge anl)) anr)))))
		(define here (octet 'hc 'xSetS))
		(theorem F lhtTakes ((bound r set) (y set) (C M K N J class) (hc #"xSet C") (hm #"xSet M") (hk #"xSet K") (hn #"xSet N") (hj #"xSet J"))
			#"paLT C u80 /\ lr_take C M K N J -> lhtPath C M K N J y"
			(back (state here 'hm 'hk) (state 'xSetS 'hn 'hj) `(lhtTakeStep ,here hc xSetS hm hk hn hj)))
		(theorem F lhtStays ((bound r set) (y set) (C M K N J class) (hc #"xSet C") (hm #"xSet M") (hk #"xSet K") (hn #"xSet N") (hj #"xSet J"))
			#"paLT C u80 /\ lr_stay C M K N J -> lhtHeld C M K N J y"
			(back (state here 'hm 'hk) (state here 'hn 'hj) `(lhtStayStep ,here hc xSetS hm hk hn hj)))
		(theorem F lhtAlone ((bound r set) (y set) (M K N J class) (hm #"xSet M") (hk #"xSet K") (hn #"xSet N") (hj #"xSet J"))
			#"lr_alone M K N J -> lhtRun M K N J y"
			(back (state 'xSetS 'hm 'hk) (state 'xSetS 'hn 'hj) '(lhtAloneStep xSetS hm hk hn hj)))

		# -- One run behind another one
		(theorem F lhtPathOneC ((C M K N J R S class) (y set)) #"R = S -> (lhtPathOne C M K N J R y <-> lhtPathOne C M K N J S y)" (proof (by congr)))
		(theorem F lhtRunOneC ((M K N J R S class) (y set)) #"R = S -> (lhtRunOne M K N J R y <-> lhtRunOne M K N J S y)" (proof (by congr)))
		(theorem F lhtHeldOneC ((C M K N J R S class) (y set)) #"R = S -> (lhtRunOne M K N J (lp_c C R) y <-> lhtRunOne M K N J (lp_c C S) y)" (proof (by congr)))
		(theorem F lhtPathAt ((C M K N J class) (r y set)) #"lhtPath C M K N J y -> lhtPathOne C M K N J r y" (use-all '(r1) '(r) 'lhtPathOneC))
		(theorem F lhtHeldAt ((C M K N J class) (r y set)) #"lhtHeld C M K N J y -> lhtRunOne M K N J (lp_c C r) y" (use-all '(r1) '(r) 'lhtHeldOneC))
		(theorem F lhtRunAt ((M K N J class) (r y set)) #"lhtRun M K N J y -> lhtRunOne M K N J r y" (use-all '(r1) '(r) 'lhtRunOneC))
		(theorem F lhtRunHeld ((bound r set) (y set) (C M K N J class) (hc #"xSet C")) #"lhtRun M K N J y -> lhtHeld C M K N J y"
			`(!! iald r ,(wits (list (list 's here)) `(mpbid (Lsyl lhtRunOneC anr) (Lsyl lhtRunAt anl)))))
		(define (behind first second) `(!! iald r (exp (Lmpd (Lmpd anr (Lsyl ,second ,(down 'anr))) (Lsyl ,first ,(down 'anl))))))
		(theorem F lhtRunRun ((bound r set) (y set) (M K N J O P class)) #"lhtRun M K N J y /\ lhtRun N J O P y -> lhtRun M K O P y" (behind 'lhtRunAt 'lhtRunAt))
		(theorem F lhtHeldHeld ((bound r set) (y set) (C M K N J O P class)) #"lhtHeld C M K N J y /\ lhtHeld C N J O P y -> lhtHeld C M K O P y" (behind 'lhtHeldAt 'lhtHeldAt))
		(theorem F lhtHeldPath ((bound r set) (y set) (C M K N J O P class)) #"lhtHeld C M K N J y /\ lhtPath C N J O P y -> lhtPath C M K O P y" (behind 'lhtHeldAt 'lhtPathAt))
		(theorem F lhtPathRun ((bound r set) (y set) (C M K N J O P class)) #"lhtPath C M K N J y /\ lhtRun N J O P y -> lhtPath C M K O P y" (behind 'lhtPathAt 'lhtRunAt))

		# -- What is taken between datums
		(define (opening i p) (unused (case i ((3) 1) ((9) 3) (else 4)) `(orld (orld (iand ,refl ,(in-or i 12 p))))))
		(define plain `(iand (iand Lid ,refl) ,refl))
		(theorem F lhtWhite ((C K class)) #"lr_white C -> lr_take C lr_none K lr_none K" (opening 1 plain))
		(theorem F lhtOpen ((C K class)) #"C = sxt_open -> lr_take C lr_none K lr_none (pr (lr_open mz lm_nil) K)" (opening 2 plain))
		(theorem F lhtTurnC ((A B W X Y Z class)) #"A = X /\ (B = Y /\ W = Z) -> lr_turn A B W = lr_turn X Y Z" (proof (by congr)))
		(theorem F lhtClose ((C W A K class) (hw #"xSet W") (ha #"xSet A") (hk #"xSet K"))
			#"C = sxt_close /\ ~ W = u1 -> lr_take C lr_none (pr (lr_open W A) K) (lr_turn A lm_nil W) K"
			(opening 3
				`(iand anl (orld
					,(by-names '(w a k) '(hw ha hk) (λ (is n)
						`(iand (iand ,(pair (pair refl (pair (sym (is 'w)) (sym (is 'a)))) (sym (is 'k))) (mpbird (noteqd (Lsyl Teqeq1 ,(is 'w))) ,(downs n 'anr)))
							(iand (Lsyl lhtTurnC (iand ,(sym (is 'a)) (iand ,refl ,(sym (is 'w))))) ,(sym (is 'k))))))))))
		(theorem F lhtCloseShut ((C A D K class) (ha #"xSet A") (hd #"xSet D") (hk #"xSet K"))
			#"C = sxt_close -> lr_take C lr_none (pr (lr_shut A D) K) (lr_turn A D mz) K"
			(opening 3
				`(iand Lid (orrd
					,(by-names '(a d k) '(ha hd hk) (λ (is n)
						(let ((a (sym (is 'a))) (d (sym (is 'd))) (k (sym (is 'k))))
							`(iand ,(pair (pair refl (pair a d)) k) (iand (Lsyl lhtTurnC (iand ,a (iand ,d ,refl))) ,k)))))))))
		(theorem F lhtDot ((C K class)) #"C = lr_point -> lr_take C lr_none K lr_dot K" (opening 11 plain))
		(theorem F lhtTick ((C K class)) #"C = sxt_tick -> lr_take C lr_none K lr_none (pr (lr_mark lr_quote) K)" (opening 4 plain))
		(theorem F lhtDouble ((C K class)) #"C = lr_double -> lr_take C lr_none K (lr_text lr_double lm_nil) K"
			(opening 7 `(iand (iand (orld Lid) ,(pair refl (pair '(Lsyl Teqcom Lid) refl))) ,refl)))
		(theorem F lhtHash ((C K class)) #"C = sxt_hash -> lr_take C lr_none K lr_hash K" (opening 8 plain))
		(theorem F lhtDigitC ((C D E class)) #"D = E -> (sxt_digit lr_ten C D <-> sxt_digit lr_ten C E)" (proof (by congr)))
		# E. of the digit D, which P proves to be one
		(define (digit p made) `(!! xPut d hd (iand (mpbird (Lsyl lhtDigitC anr) ,(down p)) ,made)))
		(theorem F lhtDigit ((C D K class) (hd #"xSet D")) #"sxt_digit lr_ten C D -> lr_take C lr_none K (lr_num sxt_plus D) K"
			(opening 9 `(iand ,(digit 'Lid (pair refl (pair refl (sym 'anr)))) ,refl)))
		(theorem F lhtSign ((C K class)) #"C = sxt_plus \/ C = sxt_minus -> lr_take C lr_none K (lr_sign C) K" (opening 10 plain))
		(def F local lhtLetter ((C class)) wff #"lr_inner C /\ ~ (sxt_decimal C \/ (C = sxt_plus \/ sxt_from sxt_minus C lr_point))")
		(theorem F lhtWord ((C K class)) #"lhtLetter C -> lr_take C lr_none K (lr_word (lp_c C lm_nil)) K" (opening 12 plain))

		# -- What is taken by a word or a number
		(define (word n i p) (unused n `(orld (orrd (iand ,(in-or i 4 p) ,refl)))))
		(theorem F lhtSignDigit ((C S D K class) (hs #"xSet S") (hd #"xSet D")) #"sxt_digit lr_ten C D -> lr_take C (lr_sign S) K (lr_num S D) K"
			(word 2 1 (by-names '(s) '(hs) (λ (is n)
				`(iand ,(pair refl (sym (is 's))) (orld ,(digit (up n) (pair refl (pair (down (sym (is 's))) (sym 'anr))))))))))
		(theorem F lhtSignWord ((C S K class) (hs #"xSet S")) #"lr_inner C /\ ~ sxt_decimal C -> lr_take C (lr_sign S) K (lr_word (lp_c2 C S lm_nil)) K"
			(word 3 1 (by-names '(s) '(hs) (λ (is n)
				`(iand ,(pair refl (sym (is 's))) (orrd (iand ,(up n) ,(pair refl (code refl (code (sym (is 's)) refl))))))))))
		(theorem F lhtMoreC ((N M D E class)) #"N = M /\ D = E -> pAdd (pMul lr_ten N) D = pAdd (pMul lr_ten M) E" (proof (by congr)))
		(theorem F lhtNumber ((C S N D K class) (hs #"xSet S") (hn #"xSet N") (hd #"xSet D"))
			#"sxt_digit lr_ten C D -> lr_take C (lr_num S N) K (lr_num S (pAdd (pMul lr_ten N) D)) K"
			(word 1 2 (by-names '(s n) '(hs hn) (λ (is n)
				`(iand ,(pair refl (pair (sym (is 's)) (sym (is 'n))))
					,(digit (up n) (pair refl (pair (down (sym (is 's))) `(Lsyl lhtMoreC (iand ,(down (sym (is 'n))) ,(sym 'anr)))))))))))
		(theorem F lhtPointedC ((L M class)) #"L = M -> (lr_pointed L <-> lr_pointed M)" (proof (by congr)))
		(theorem F lhtWordMore ((C L K class) (hl #"xSet L")) #"lr_inner C /\ ~ (sxt_decimal C /\ lr_pointed L) -> lr_take C (lr_word L) K (lr_word (lp_c C L)) K"
			(word 3 3 (by-names '(l) '(hl) (λ (is n)
				`(iand ,(pair refl (sym (is 'l)))
					(iand (iand ,(down 'anl) (mpbird (noteqd (aneq2d (Lsyl lhtPointedC ,(is 'l)))),(down 'anr))) ,(pair refl (code refl (sym (is 'l))))))))))

		# -- What is taken behind a #, in a comment and in a string
		(define (hash n i p) (unused n `(orrd (orld (orrd (iand ,refl ,(in-or i 6 p)))))))
		(define (after-hash p) (hash 2 1 `(iand ,refl ,p)))
		(theorem F lhtHashSpace ((C K class)) #"C = sxt_space -> lr_take C lr_hash K lr_line K" (after-hash `(orld (orld (orld (iand Lid ,refl))))))
		(theorem F lhtHashLine ((C K class)) #"sxt_lineEnd C -> lr_take C lr_hash K lr_none K" (after-hash `(orld (orld (orrd (iand Lid ,refl))))))
		(theorem F lhtHashWord ((C K class)) #"sxt_letter C -> lr_take C lr_hash K (lr_const (lp_c C lm_nil)) K" (after-hash `(orrd (orrd (iand Lid ,refl)))))
		(theorem F lhtConstMore ((C L K class) (hl #"xSet L")) #"lr_inner C -> lr_take C (lr_const L) K (lr_const (lp_c C L)) K"
			(hash 1 4 (by-names '(l) '(hl) (λ (is n) `(iand ,(pair refl (sym (is 'l))) (iand ,(up n) ,(pair refl (code refl (sym (is 'l))))))))))
		(theorem F lhtOpensC ((C L M class)) #"L = M -> (lr_opensOctets C L <-> lr_opensOctets C M)" (proof (by congr)))
		(theorem F lhtOctets ((C L K class) (hl #"xSet L")) #"lr_opensOctets C L -> lr_take C (lr_const L) K lr_none (pr (lr_open lt_c8 lm_nil) K)"
			(unused 1 `(orrd (orld (orld (orrd (iand
				,(by-names '(l) '(hl) (λ (is n) `(iand ,(pair refl (sym (is 'l))) (mpbird (Lsyl lhtOpensC ,(is 'l)) ,(up n))))) (iand ,refl ,refl))))))))
		(theorem F lhtLineEnd ((C K class)) #"sxt_lineEnd C -> lr_take C lr_line K lr_none K" (hash 2 2 `(iand ,refl (orld (iand Lid ,refl)))))
		(theorem F lhtLineMore ((C K class)) #"~ sxt_lineEnd C -> lr_take C lr_line K lr_line K" (hash 2 2 `(iand ,refl (orrd (iand Lid ,refl)))))
		(define (string p)
			(unused 3 `(orrd (orrd (iand
				,(in-or 1 6 (by-names '(w l) `(,(num-set 34) hl) (λ (is n) `(iand ,(pair refl (pair (sym (is 'w)) (sym (is 'l)))) ,(p is n))))) ,refl)))))
		(theorem F lhtTextEnd ((C L K class) (hl #"xSet L")) #"C = lr_double -> lr_take C (lr_text lr_double L) K (lr_turn L lm_nil lr_double) K"
			(string (λ (is n) `(orld (orld (iand ,(tr (up n) (sym (is 'w))) (Lsyl lhtTurnC (iand ,(sym (is 'l)) (iand ,refl ,(sym (is 'w)))))))))))
		(theorem F lhtTextMore ((C L K class) (hl #"xSet L")) #"~ C = lr_double /\ ~ C = lr_escapes -> lr_take C (lr_text lr_double L) K (lr_text lr_double (lp_c C L)) K"
			(string (λ (is n)
				`(orrd (iand (iand (mpbird (noteqd (Lsyl Teqeq2 ,(is 'w))),(downs n 'anl)) ,(downs n 'anr)) ,(pair refl (pair (sym (is 'w)) (code refl (sym (is 'l))))))))))

		# -- What ends before a character that is in no word
		(define (stay n i p) (unused n `(orrd (iand anl (orld (iand ,refl ,(in-or i 5 p)))))))
		(theorem F lhtSymC ((S X L M class)) #"S = X /\ L = M -> lr_give (lp_sym (lp_c S L)) = lr_give (lp_sym (lp_c X M))" (proof (by congr)))
		(theorem F lhtEndSign ((C S K class) (hs #"xSet S")) #"~ lr_inner C /\ T. -> lr_stay C (lr_sign S) K (lr_give (lp_sym (lp_c S lm_nil))) K"
			(stay 6 1 (by-names '(s) '(hs) (λ (is n) `(iand ,(pair refl (sym (is 's))) (Lsyl lhtSymC (iand ,(sym (is 's)) ,refl)))))))
		(theorem F lhtNumC ((S N V X M W class)) #"S = X /\ (N = M /\ V = W) -> (lr_number S N V <-> lr_number X M W)" (proof (by congr)))
		(theorem F lhtEndNumber ((C S N V K class) (hs #"xSet S") (hn #"xSet N") (hv #"xSet V")) #"~ lr_inner C /\ lr_number S N V -> lr_stay C (lr_num S N) K (lr_give V) K"
			(stay 4 2 (by-names '(s n v) '(hs hn hv) (λ (is n)
				`(iand ,(pair refl (pair (sym (is 's)) (sym (is 'n))))
					(iand (mpbird (Lsyl lhtNumC (iand ,(is 's) (iand ,(is 'n) ,(is 'v)))) ,(downs n 'anr)) ,(pair refl (sym (is 'v)))))))))
		(theorem F lhtUnitC ((L M class)) #"L = M -> (lr_unit L <-> lr_unit M)" (proof (by congr)))
		(theorem F lhtEndWord ((C L K class) (hl #"xSet L")) #"~ lr_inner C /\ ~ lr_unit L -> lr_stay C (lr_word L) K (lr_turn L lm_nil lr_bar) K"
			(stay 6 3 (by-names '(l) '(hl) (λ (is n)
				`(iand ,(pair refl (sym (is 'l))) (iand (mpbird (noteqd (Lsyl lhtUnitC ,(is 'l))),(downs n 'anr)) (Lsyl lhtTurnC (iand ,(sym (is 'l)) (iand ,refl ,refl)))))))))
		(theorem F lhtEndConst ((C L K class) (hl #"xSet L")) #"~ lr_inner C /\ ~ lr_opensOctets C L -> lr_stay C (lr_const L) K (lr_turn L lm_nil sxt_hash) K"
			(stay 6 4 (by-names '(l) '(hl) (λ (is n)
				`(iand ,(pair refl (sym (is 'l))) (iand (mpbird (noteqd (Lsyl lhtOpensC ,(is 'l))) ,(downs n 'anr)) (Lsyl lhtTurnC (iand ,(sym (is 'l)) (iand ,refl ,refl)))))))))
		(theorem F lhtEndDot ((C S B A K class) (hb #"xSet B") (ha #"xSet A") (hk #"xSet K"))
			#"~ lr_inner C /\ S = lm_pair B A -> lr_stay C lr_dot (pr (lr_open mz S) K) lr_none (pr (lr_tail S) K)"
			(unused 4 `(orrd (iand anl (orrd ,(by-names '(a b k) '(ha hb hk) (λ (is n)
				(let ((s (tr (downs n 'anr) (pair refl (pair (sym (is 'b)) (sym (is 'a)))))) (k (sym (is 'k))))
					`(iand (iand ,refl ,(pair (pair refl (pair refl s)) k)) (iand ,refl ,(pair (pair refl s) k)))))))))))

		# -- What needs no character
		(theorem F lhtTurn ((X A B W K class) (hx #"xSet X") (ha #"xSet A") (hb #"xSet B") (hw #"xSet W"))
			#"lr_alone (lr_turn (lm_pair X A) B W) K (lr_turn A (lm_pair X B) W) K"
			(unused 3 `(ax_mp tru (orld (orld ,(by-names '(a b c w) '(ha hb hx hw) (λ (is n)
				(let ((o (λ (x) (sym (is x)))))
					`(iand (Lsyl lhtTurnC (iand ,(pair refl (pair (o 'c) (o 'a))) (iand ,(o 'b) ,(o 'w))))
						(iand (Lsyl lhtTurnC (iand ,(o 'a) (iand ,(pair refl (pair (o 'c) (o 'b))) ,(o 'w)))) ,refl))))))))))
		(theorem F lhtMadeC ((W B V X C Y class)) #"W = X /\ (B = C /\ V = Y) -> (lr_made W B V <-> lr_made X C Y)" (proof (by congr)))
		(theorem F lhtMade ((B W V K class) (hb #"xSet B") (hw #"xSet W") (hv #"xSet V")) #"lr_made W B V -> lr_alone (lr_turn lm_nil B W) K (lr_give V) K"
			(unused 4 `(orld (orrd ,(by-names '(b w v) '(hb hw hv) (λ (is n)
				`(iand (Lsyl lhtTurnC (iand ,refl (iand ,(sym (is 'b)) ,(sym (is 'w)))))
					(iand (mpbird (Lsyl lhtMadeC (iand ,(is 'w) (iand ,(is 'b) ,(is 'v)))) ,(up n)) (iand ,(pair refl (sym (is 'v))) ,refl)))))))))
		(theorem F lhtGiveMark ((V X K class) (hv #"xSet V") (hx #"xSet X") (hk #"xSet K")) #"lr_alone (lr_give V) (pr (lr_mark X) K) (lr_give (lp_two X V)) K"
			(unused 4 `(ax_mp tru (orrd ,(by-names '(v k) '(hv hk) (λ (is n)
				`(iand ,(pair refl (sym (is 'v))) (orld (orld (!! xPut x hx
					,(let ((v (down (sym (is 'v)))) (k (down (sym (is 'k)))) (x (sym 'anr)))
						`(iand ,(pair (pair refl x) k) (iand ,(pair refl (pair refl (pair x (pair refl (pair v refl))))) ,k)))))))))))))
		(theorem F lhtGiveList ((V W A K class) (hv #"xSet V") (hw #"xSet W") (ha #"xSet A") (hk #"xSet K"))
			#"lr_alone (lr_give V) (pr (lr_open W A) K) lr_none (pr (lr_open W (lm_pair V A)) K)"
			(unused 3 `(ax_mp tru (orrd ,(by-names '(v k) '(hv hk) (λ (is n)
				`(iand ,(pair refl (sym (is 'v))) (orld (orrd (!! xPut w hw (!! xPut a ha
					,(let ((v (downs 2 (sym (is 'v)))) (k (downs 2 (sym (is 'k)))) (w (sym (at 2 1))) (a (sym (at 2 2))))
						`(iand ,(pair (pair refl (pair w a)) k) (iand ,refl ,(pair (pair refl (pair w (pair refl (pair v a)))) k)))))))))))))))
		(theorem F lhtGiveTail ((V A K class) (hv #"xSet V") (ha #"xSet A") (hk #"xSet K"))
			#"lr_alone (lr_give V) (pr (lr_tail A) K) lr_none (pr (lr_shut A V) K)"
			(unused 4 `(ax_mp tru (orrd ,(by-names '(v k) '(hv hk) (λ (is n)
				`(iand ,(pair refl (sym (is 'v))) (orrd (!! xPut a ha
					,(let ((v (down (sym (is 'v)))) (k (down (sym (is 'k)))) (a (sym 'anr)))
						`(iand ,(pair (pair refl a) k) (iand ,refl ,(pair (pair refl (pair a v)) k)))))))))))))
		# the end of the text
		(theorem F lhtEndStep ((A class) (ha #"xSet A")) #"loStep (lr_at3 lm_nil lr_none (pr (lr_open u1 A) mz)) (lr_at3 lm_nil (lr_turn A lm_nil mz) mz)"
			(unused 7 `(ax_mp tru (orrd ,(by-names '(a) '(ha) (λ (is n)
				`(iand ,(at3 refl refl (pair (pair refl (pair refl (sym (is 'a)))) refl)) ,(at3 refl `(Lsyl lhtTurnC (iand ,(sym (is 'a)) (iand ,refl ,refl))) refl))))))))))
