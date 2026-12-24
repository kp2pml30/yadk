# The next octet of a text, for both readers, by what is being read
(define-library (frontend lisp push nexts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push letters) mp* is-nat value is-word)
		(only (frontend lisp push bytes) text-name)
		(only (frontend lisp push gives) datum-set chars-set nil-set turn-set give-set set-of-node)
		(only (frontend lisp push tokens) go path held text-set word-set const-set code num-token-set cons-set)
		(only (frontend lisp push starts) cat digit-set)
		(prefix (only (frontend lisp push starts) F) frontend/lisp/push/starts:)
		(prefix (only (frontend lisp push units) F) frontend/lisp/push/units:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/nexts"))
		(import-unit F frontend/lisp/push/starts:F)
		(import-unit F frontend/lisp/push/units:F)
		(define nat-set 'sxd_natvSet)
		(define none (num-set 0))

		# -- Behind a datum
		(theorem F lhnAfter ((c s r j o set) (D M class))
			#"(sx_isNat c /\ sx_isLDatum D) /\ (lhgAt s r j o /\ (lhcEnds (natv c) -> lhtHeld (natv c) M j (lr_give (lpd_datum D)) j o)) -> lhkGo (natv c) (lps_after D c (lps_class c) s r) M j o"
			(let*
				((class '(Lsyl anl anr)) (fact '(Lsyl anr anr)) (first '(Lsyl anl anl)) (second '(Lsyl anr anl))
					(is (λ (class) (mp* 'lps_afterEq refl refl class refl refl)))
					(bad (λ (q) `(Lsyl lhkGoBad ,(tr (is class) `(La1i ,(cat "lhsAfter" q))))))
					(ends (λ (q ends)
						(open `(Lsyl lhgGiveOf (iand ,(snd first) ,(fst second)))
							(list '() `(Lsyl lhkGoBad ,(tr (is (down class)) `(Lsyl ,(cat "lhsLost" q) anr))))
							(list '(e1 r1 j1)
								`(Lsyl lhkGoHeld (iand
									(Lsyl (!! lhtHeldHeld r2) (iand ,(down `(Lmpd ,ends ,(snd second))) (Lsyl (!! lhtRunHeld r2 ,nat-set) ,(snd (snd 'anr)))))
									(mpbird
										(Lsyl lhkGoC (iand
											,(tr (is (down class)) (tr `(Lsyl ,(cat "lhsThen" q) ,(fst 'anr)) (sym (mp* 'lps_startEq refl (down class) refl refl))))
											,refl))
										(Lsyl lhsStart (iand ,(down (fst first)) ,(fst (snd 'anr)))))))))))
					(bracket (λ (n) `(mpbird (Lsyl lhcEndsC ,fact) (La1i ,(cat "lhcEnds" n))))))
				`(Lmpd (Lsyl anl anl) (exp (lhcClass ,(bad 'lhInner) ,(ends 'lhLine (snd (snd fact))) ,(ends 'lhSpace (snd (snd fact))) ,(ends 'lhOpen (bracket 40)) ,(ends 'lhClose (bracket 41))
					,@(map bad '(lhDigit lhSign lhHash lhQuote lhDot lhDouble lhBad)))))))

		# -- The steps of the pushing
		(define (lit n) (cond ((= n 0) '(sx_Z)) ((even? n) `(sx_B0 ,(lit (quotient n 2)))) (else `(sx_B1 ,(lit (quotient n 2))))))
		(define (class= q) `(wceq (sx_head Q) (,(cat "sym_" q))))
		(define (class-not q) (list 'wn (class= q)))
		(define (true t) `(wceq ,t (sx_True)))
		(define (is n) (true `(nat_eq C ,(lit n))))
		(define (is-not n) (list 'wn (is n)))
		(define ascii (true `(nat_lt C ,(lit 128))))
		(define in-word '(lhDigit lhSign lhInner))
		(define no-word (map class-not in-word))
		(define letter (true `(lps_within C ,(lit 97) ,(lit 122))))
		(define hashed '(lps_step__1 (sx_lkConst A)))
		(define no-const (append no-word (list `(wceq ,hashed (sx_None)))))
		(define octets (true `(lps_same A (sx_Cons ,(lit 56) (sx_Cons ,(lit 117) (sx_Nil))))))
		(generate F (λ (env mutation)
			(define (row name vars hyps q t) (equation env (list name (append '(C) (if (eq? q 'Q) '(Q) '()) vars '(S K)) hyps `(lps_step C ,q ,t S K)) 'lps_within))
			(define (rows name vars t) (map (λ (q) (row (cat name q) vars '() (list (cat "sx_" q)) t)) in-word))
			(append
				(list
					(row 'lhnNoneE '() '() 'Q '(sx_lkNone))
					(row 'lhnNoteLine '() (list (class= 'lhLine)) 'Q '(sx_lkNote))
					(row 'lhnNoteMore '() (list (class-not 'lhLine) ascii) 'Q '(sx_lkNote))
					(row 'lhnNoteBad '() (list (class-not 'lhLine) (list 'wn ascii)) 'Q '(sx_lkNote))
					(row 'lhnHashLine '() (list (class= 'lhLine)) 'Q '(sx_lkHash))
					(row 'lhnHashNote '() (list (class-not 'lhLine) (is 32)) 'Q '(sx_lkHash))
					(row 'lhnHashWord '() (list (class-not 'lhLine) (is-not 32) letter) 'Q '(sx_lkHash))
					(row 'lhnHashBad '() (list (class-not 'lhLine) (is-not 32) (list 'wn letter)) 'Q '(sx_lkHash))
					(row 'lhnConstEnd '(A D) (append no-word (list `(wceq ,hashed (sx_Some D)))) 'Q '(sx_lkConst A))
					(row 'lhnConstOctets '(A) (append no-const (list (class= 'lhOpen) octets)) 'Q '(sx_lkConst A))
					(row 'lhnConstOther '(A) (append no-const (list (class= 'lhOpen) (list 'wn octets))) 'Q '(sx_lkConst A))
					(row 'lhnConstBad '(A) (append no-const (list (class-not 'lhOpen))) 'Q '(sx_lkConst A))
					(row 'lhnSignEnd '(A) no-word 'Q '(sx_lkSign A))
					(row 'lhnNumberDigit '(A B) '() '(sx_lhDigit) '(sx_lkNumber A B))
					(row 'lhnNumberEnd '(A B) (list (class-not 'lhDigit)) 'Q '(sx_lkNumber A B))
					(row 'lhnWordUnit '(A) (append no-word (list (true '(lps_unit__p A)))) 'Q '(sx_lkWord A))
					(row 'lhnWordEnd '(A) (append no-word (list (list 'wn (true '(lps_unit__p A))))) 'Q '(sx_lkWord A))
					(row 'lhnTextEnd '(A) (list (class= 'lhDouble)) 'Q '(sx_lkText A))
					(row 'lhnTextEscape '(A) (list (class-not 'lhDouble) (is 92)) 'Q '(sx_lkText A))
					(row 'lhnTextMore '(A) (list (class-not 'lhDouble) (is-not 92) ascii) 'Q '(sx_lkText A))
					(row 'lhnTextBad '(A) (list (class-not 'lhDouble) (is-not 92) (list 'wn ascii)) 'Q '(sx_lkText A)))
				# behind a dot
				(cons (row 'lhnDotOut '() '((wn (wceq (sx_head K) (sym_lnList)))) 'Q '(sx_lkDot))
					(cons (equation env '(lhnDotFirst (C Q S E R) ((wn (wceq (sx_head S) (sym_ldPair)))) (lps_step C Q (sx_lkDot) S (sx_lnList E R))))
						(map (λ (q) (equation env (list (cat "lhnDot" q) '(C S E R) '((wceq (sx_head S) (sym_ldPair))) `(lps_step C (,(cat "sx_" q)) (sx_lkDot) S (sx_lnList E R)))))
							'(lhSpace lhLine lhHash lhOpen lhClose lhQuote lhDot lhDouble lhDigit lhSign lhInner lhBad))))
				(rows "lhnConst" '(A) '(sx_lkConst A))
				(rows "lhnSign" '(A) '(sx_lkSign A))
				(rows "lhnWord" '(A) '(sx_lkWord A)))))

		# G = (the octet is a number, and S, R and J belong together) and what is known of the token
		(define g-typed (fst 'anl))
		(define g-at (snd 'anl))
		(define (bad p) (list 'Lsyl 'lhkGoBad p))
		(define (kept eq tok p t n) (go eq tok (car p) (cadr p) t 'xSetS 'xSetS n 'xSetS))
		(define (below n eq) `(mpbird (Lsyl lhtLtC ,eq) (La1i ,(lt n 128))))
		(define (is-char n typed p) `(Lsyl (lhcIs ,(is-nat n) ,(value n)) (iand ,typed ,p)))
		(theorem F lhnBelowC ((C A B class)) #"A = B -> (paLT C A <-> paLT C B)" (proof (by congr)))
		(theorem F lhnAscii ((C class)) #"sx_isNat C /\ nat_lt C (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) = sx_True -> paLT (natv C) u80"
			`(mpbid (La1i (ax_mp ,(value 128) lhnBelowC)) (mpbid ,(mp* 'sxa_ltV 'anl `(La1i ,(is-nat 128))) anr)))
		(theorem F lhnLineLt ((C class)) #"sxt_lineEnd C -> paLT C u80" (cases* 'Lid (below 10 'anr) (below 13 'anr)))
		(theorem F lhnNoLine ((C class)) #"sx_isNat C /\ ~ sx_head (lps_class C) = sym_lhLine -> ~ sxt_lineEnd (natv C)"
			`(mtand anr ,(tr '(Lsyl sx_headEq (Lsyl lhcLineHead (iand (Lsyl anl anl) anr))) '(La1i sx_headNode))))
		(theorem F lhnNoDouble ((C class)) #"sx_isNat C /\ ~ sx_head (lps_class C) = sym_lhDouble -> ~ natv C = lr_double"
			`(mtand anr ,(tr '(Lsyl sx_headEq (Lsyl lhcOnly34 (iand (Lsyl anl anl) anr))) '(La1i sx_headNode))))

		(theorem F lhnNone ((c s r j o set)) #"sx_isNat c /\ lhgAt s r j o -> lhkGo (natv c) (lps_step c (lps_class c) sx_lkNone s r) lr_none j o"
			`(mpbird (Lsyl lhkGoC (iand (La1i lhnNoneE) ,refl)) lhsStart))

		# -- Behind a #, and in a comment. Each test T of the pushing is one more fact
		(define (test p q) (cases* '(La1i em) p q))
		(define (known d) (reverse (map (λ (k) (downs k 'anr)) (iota 0 1 d))))
		(define line-token (tset '(9 . 0)))
		(define hash-token (tset '(8 . 0)))
		(define (take d ascii by m n) (list (downs d 'anr) (path ascii by m 'xSetS n 'xSetS)))
		(define (typed d) (downs d 'anl))
		(theorem F lhnNote ((c s r j o set)) #"sx_isNat c /\ lhgAt s r j o -> lhkGo (natv c) (lps_step c (lps_class c) sx_lkNote s r) lr_line j o"
			(test
				(let ((line `(Lsyl lhcLineOf (iand ,(typed 1) anr))))
					(kept '(Lsyl lhnNoteLine anr) '(La1i lhkTokNone) (take 1 `(Lsyl lhnLineLt ,line) `(Lsyl lhtLineEnd ,line) line-token none) 'sx_lkNone_set none))
				(test
					(kept (apply mp* (cons 'lhnNoteMore (known 2))) '(La1i lhkTokNote)
						(take 2 `(Lsyl lhnAscii (iand ,(typed 2) anr)) `(Lsyl lhtLineMore (Lsyl lhnNoLine (iand ,(typed 2) ,(down 'anr)))) line-token line-token) 'sx_lkNote_set line-token)
					(bad (apply mp* (cons 'lhnNoteBad (known 2)))))))
		(define nil-word '(ax_mp sx_Nil_set (ax_mp ws_setSet sx_Cons_set)))
		(theorem F lhnLetter ((C class))
			#"sx_isNat C /\ lps_within C (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))))) (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z))))))) = sx_True -> sxt_letter (natv C) /\ paLT (natv C) u80"
			(let ((from `(lhcFrom ,(is-nat 97) ,(is-nat 122) ,(value 97) ,(value 122))))
				`(iand (orld (orld ,from)) ,(snd `(Lsyl lhcRange97 (iand (Lsyl natvNat anl) ,from))))))
		(theorem F lhnHash ((c s r j o set)) #"sx_isNat c /\ lhgAt s r j o -> lhkGo (natv c) (lps_step c (lps_class c) sx_lkHash s r) lr_hash j o"
			(let*
				((step (λ (name d) (apply mp* (cons name (known d))))) (space (is-char 32 (typed 2) 'anr)) (letter `(Lsyl lhnLetter (iand ,(typed 3) anr))) (word (const-set (code nat-set nil-set))))
				(test
					(let ((line `(Lsyl lhcLineOf (iand ,(typed 1) anr))))
						(kept '(Lsyl lhnHashLine anr) '(La1i lhkTokNone) (take 1 `(Lsyl lhnLineLt ,line) `(Lsyl lhtHashLine ,line) hash-token none) 'sx_lkNone_set none))
					(test
						(kept (step 'lhnHashNote 2) '(La1i lhkTokNote) (take 2 (below 32 space) `(Lsyl lhtHashSpace ,space) hash-token line-token) 'sx_lkNote_set line-token)
						(test
							(kept (step 'lhnHashWord 3) `(Lsyl lhkTokConstOne ,(typed 3)) (take 3 (snd letter) `(Lsyl lhtHashWord ,(fst letter)) hash-token word) `(ax_mp ,nil-word sx_lkConst_set) word)
							(bad (step 'lhnHashBad 3)))))))

		# -- Behind a dot, which only a list with a datum may have
		(theorem F lhnDotC ((C M K N J L class) (o set)) #"K = L -> (lhtHeld C M K N J o <-> lhtHeld C M L N J o)" (proof (by congr)))
		(theorem F lhnStartC ((C D Q M R J S K class) (o set)) #"R = S /\ J = K -> (lhkGo C (lps_start D Q M R) lr_none J o <-> lhkGo C (lps_start D Q M S) lr_none K o)" (proof (by congr)))
		(theorem F lhnStart ((c s o set) (R J class) (hr #"xSet R") (hj #"xSet J")) #"sx_isNat c /\ lhgAt s R J o -> lhkGo (natv c) (lps_start c (lps_class c) s R) lr_none J o"
			`(!! opsUse r1 (La1i hr) (!! opsUse j1 (La1i hj)
				(mpbid (Lsyl lhnStartC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lhsStart (iand ,(fst (up 2))
					(mpbird (Lsyl lhgAtC (iand ,refl (iand ,(at 2 1) ,(at 2 2)))) ,(snd (up 2)))))))))
		(theorem F lhnDot ((c s r j o set)) #"sx_isNat c /\ lhgAt s r j o -> lhkGo (natv c) (lps_step c (lps_class c) sx_lkDot s r) lr_dot j o"
			(let*
				((out (λ (kind eq)
						(bad `(Lsyl lhnDotOut (mpbird (noteqd (Lsyl Teqeq1 ,(tr `(Lsyl sx_headEq ,eq) '(La1i sx_headNode)))) (La1i ,(sx-sym-ne kind 'lnList)))))))
					# in a list: behind what is open, that it is a list, that S is no empty one, and the class of the octet
					(opened (downs 3 'anr)) (list-is (downs 2 'anr)) (pair-is (down 'anr)) (class (fst 'anr)) (fact (snd 'anr)) (typed (downs 4 'anl)) (here (downs 4 'anr))
					(whole `(Lmpd ,pair-is (Lsyl lhdWholeAll ,(fst (fst here)))))
					(pair-of (tr `(Lsyl lwkDatumC ,(fst whole)) (mp* 'lpd_datumPair (fst (snd whole)) (snd (snd whole)))))
					(step (λ (q) (tr (mp* 'lps_stepEq refl class refl refl (fst list-is)) `(Lsyl ,(cat "lhnDot" q) ,pair-is))))
					(lost (λ (q) (bad (step q))))
					(around (let ((types (snd (fst opened)))) `(iand ,(fst types) (iand ,(snd types) ,(snd (snd opened))))))
					(tail-open `(xSetP (xSetP ,(num-set 1) ,datum-set) xSetS))
					(ends (λ (q ends)
						`(Lsyl lhkGoHeld (iand
							(mpbird (Lsyl lhnDotC ,(tr (fst (snd opened)) `(sylc xPairEq ,(snd list-is) ,refl)))
								(Lsyl (!! lhtStays r1 ,nat-set ,(tset '(6 . 0)) (xSetP (xSetP ,none (xSetP ,none ,datum-set)) xSetS) ,none ,tail-open)
									(iand ,(snd ends) (Lsyl (lhtEndDot ,datum-set ,datum-set xSetS) (iand ,(fst ends) ,pair-of)))))
							(mpbird (Lsyl lhkGoC (iand ,(tr (step q) (sym (tr (mp* 'lps_startEq refl class refl refl) `(La1i ,(cat "lhsStart" q))))) ,refl))
								(Lsyl (lhnStart (ax_mp ws_setSet (ax_mp ws_setSet sx_lnTail_set)) ,tail-open) (iand ,typed (Lsyl lhgOpenTail (iand ,(fst here) ,around)))))))))
					(blank (snd (snd fact))))
				(open `(Lsyl (lhgInv xSetS ,datum-set xSetS) ,(snd (snd 'anr)))
					(list '() (out 'lnTop (fst 'anr)))
					(list '(d1 k1 f1 j1)
						(open (fst (fst 'anr))
							(list '()
								(test
									`(Lmpd ,(downs 3 'anl) (exp (lhcClass ,(lost 'lhInner) ,(ends 'lhLine blank) ,(ends 'lhSpace blank)
										,(ends 'lhOpen `(mpbird (Lsyl lhcEndsC ,fact) (La1i lhcEnds40)))
										,@(map lost '(lhClose lhDigit lhSign lhHash lhQuote lhDot lhDouble lhBad)))))
									(bad (tr (mp* 'lps_stepEq refl refl refl refl (fst pair-is)) '(Lsyl lhnDotFirst anr)))))
							(list '() (out 'lnOctets (fst 'anr)))
							(list '() (out 'lnTail (fst 'anr)))
							(list '(e1) (out 'lnShut (fst (fst 'anr))))))
					(list '(k1 j1) (out 'lnMark (fst (fst 'anr)))))))

		# -- What the octet may end: the state is `lps_after` by EQ behind a datum by DT, and HELD is the run, behind `lhcEnds`
		(define (ending d eq dt held)
			`(mpbird (Lsyl lhkGoC (iand ,eq ,refl)) (Lsyl lhnAfter (iand (iand ,(downs d g-typed) ,dt) (iand ,(downs d g-at) (exp ,held))))))
		# a digit, a sign, another character of a word, or none of these
		(theorem F lhnSplit ((G P wff) (C class)
				(digit #"G /\ (lps_class C = sx_lhDigit /\ sxt_decimal (natv C)) -> P")
				(sign #"G /\ (lps_class C = sx_lhSign /\ (natv C = sxt_plus \/ natv C = sxt_minus)) -> P")
				(inner #"G /\ (lps_class C = sx_lhInner /\ lhcWord (natv C)) -> P")
				(other #"G /\ (~ sx_head (lps_class C) = sym_lhDigit /\ (~ sx_head (lps_class C) = sym_lhSign /\ ~ sx_head (lps_class C) = sym_lhInner)) -> P"))
			#"G /\ sx_isNat C -> P"
			(let*
				((head (tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)))
					(no (λ (q) (λ (k) `(mpbird (noteqd (Lsyl Teqeq1 ,head)) (La1i ,(sx-sym-ne q k))))))
					(else (λ (q) (let ((n (no q))) `(Lsyl other (iand anl (iand ,(n 'lhDigit) (iand ,(n 'lhSign) ,(n 'lhInner)))))))))
				`(lhcClass inner ,(else 'lhLine) ,(else 'lhSpace) ,(else 'lhOpen) ,(else 'lhClose) digit sign ,(else 'lhHash) ,(else 'lhQuote) ,(else 'lhDot) ,(else 'lhDouble) ,(else 'lhBad))))
		# behind the case of `lhnSplit`
		(define c-class '(Lsyl anl anr))
		(define c-fact '(Lsyl anr anr))
		(define c-typed (down g-typed))
		(define c-at (down g-at))
		(define c-token (down 'anr))
		(define (step-of q eq) (tr (mp* 'lps_stepEq refl c-class refl refl refl) `(La1i ,(cat eq q))))
		(define (more eq tok ascii by m n t) (go eq tok c-at (path ascii by m 'xSetS n 'xSetS) t 'xSetS 'xSetS n 'xSetS))
		(define c-digit `(Lsyl lhwDigit (iand ,c-typed ,c-fact)))
		(define digit-in `(Lsyl lhkInDigit (iand (Lsyl natvNat ,c-typed) ,c-fact)))
		(define word-in `(Lsyl lhkInWord ,c-fact))
		(define sign-in `(Lsyl lhkInSign ,c-fact))
		(define three (list (fst 'anr) (fst (snd 'anr)) (snd (snd 'anr))))
		(define (split digit sign inner other) `(Lmpd ,g-typed (exp (lhnSplit ,digit ,sign ,inner ,other))))
		(theorem F lhnHashed ((L R class)) #"lps_hashed L = R -> lps_step__1 (sx_lkConst L) = R" (tr '(La1i (ax_mp sx_arg1Node lps_hashedEq)) 'Lid))
		(theorem F lhnConst ((c s r j o l set))
			#"(sx_isNat c /\ lhgAt s r j o) /\ sx_isList sxt_Nat l -> lhkGo (natv c) (lps_step c (lps_class c) (sx_lkConst l) s r) (lr_const (lpd_chars l)) j o"
			(let*
				((token (const-set chars-set)) (longer (const-set (code nat-set chars-set))) (octets-open `(xSetP (xSetP ,(num-set 0) (xSetP ,(num-set 56) ,nil-set)) xSetS))
					(word (λ (q in)
						(more (step-of q "lhnConst") `(Lsyl (lhkTokConstMore xSetS) (iand ,c-typed ,c-token)) (snd in)
							`(Lsyl (lhtConstMore ,chars-set) ,(fst (fst in))) token longer `(ax_mp ,cons-set sx_lkConst_set))))
					# behind D facts, the last of which are the tests
					(step (λ (name d) (apply mp* (cons name (append (map (λ (p) (downs (- d 1) p)) three)
						(let ((k (known (- d 1)))) (cons `(Lsyl lhnHashed ,(car k)) (cdr k))))))))
					(open? `(Lsyl lhcOpenOf (iand ,(downs 3 c-typed) ,(down 'anr)))))
				(split (word 'lhDigit digit-in) (word 'lhSign sign-in) (word 'lhInner word-in)
					(cases* `(Lsyl lhpOption ,(mp* 'lps_hashedTy c-token))
						(test
							(test
								(go (step 'lhnConstOctets 4) '(La1i lhkTokNone) `(Lsyl lhgOpenOctets ,(downs 3 c-at))
									(path (below 40 open?) `(Lsyl (lhtOctets ,chars-set) (Lsyl lhpOctets (iand (iand ,(downs 3 c-token) anr) ,open?))) token 'xSetS none octets-open)
									'sx_lkNone_set 'sx_ldNil_set (set-of-node 'sx_lnOctets_set 'ws_setSet 'ws_setSet) none octets-open)
								(bad (step 'lhnConstOther 4)))
							(bad (step 'lhnConstBad 3)))
						(let ((says `(Lsyl lhpHashed (iand ,(down c-token) anr))))
							(ending 2 (step 'lhnConstEnd 2) (fst says)
								`(Lsyl (!! lhtHeldHeld r1) (iand
									,(held (snd 'anr) `(Lsyl (lhtEndConst ,chars-set) (iand ,(fst 'anr) (Lsyl (ax_mp anr con3) ,(down (snd (snd says)))))) token
										(turn-set chars-set nil-set (num-set 35)))
									(Lsyl (!! lhtRunHeld r1 ,nat-set) (Lsyl lhgHash ,(down `(iand ,(down c-token) anr))))))))))))
		(theorem F lhnHeldC ((C M K N J O class) (o set)) #"N = O -> (lhtHeld C M K N J o <-> lhtHeld C M K O J o)" (proof (by congr)))
		(theorem F lhnSign ((c s r j o a set))
			#"(sx_isNat c /\ lhgAt s r j o) /\ (sx_isNat a /\ (natv a = sxt_plus \/ natv a = sxt_minus)) -> lhkGo (natv c) (lps_step c (lps_class c) (sx_lkSign a) s r) (lr_sign (natv a)) j o"
			(let*
				((token `(xSetP ,(num-set 1) ,nat-set)) (ta (fst c-token)) (c45 (is-nat 45)) (eq-set `(ax_mp (ax_mp ,c45 sx_indSet) (ax_mp ws_setSet nat_eqSet)))
					(word (λ (q in out)
						(more (step-of q "lhnSign") `(Lsyl lhkTokTwo (iand (iand ,c-typed ,ta) ,(snd (fst in)))) (snd in) `(Lsyl (lhtSignWord ,nat-set) (iand ,(fst (fst in)) ,out))
							token (word-set (code nat-set (code nat-set nil-set))) `(ax_mp (ax_mp ,nil-word (ax_mp ws_setSet sx_Cons_set)) sx_lkWord_set)))))
				(split
					(more (step-of 'lhDigit "lhnSign")
						`(Lsyl (lhkTokNumber ,eq-set ,digit-set ,nat-set) (iand (iand ,(mp* 'nat_eqTy ta `(La1i ,c45)) ,(mp* 'nat_subTy c-typed `(La1i ,(is-nat 48)))) (Lsyl lhwSignedOf ,ta)))
						(snd digit-in) `(Lsyl (lhtSignDigit ,nat-set ,nat-set) ,c-digit) token (num-token-set nat-set nat-set) `(ax_mp ,digit-set (ax_mp ,eq-set sx_lkNumber_set)))
					(word 'lhSign sign-in `(Lsyl lhkSignOut ,c-fact))
					(word 'lhInner word-in `(Lsyl lhkNoDigit ,c-fact))
					(ending 1 (apply mp* (cons 'lhnSignEnd three)) `(Lsyl sx_isLDatum_ldSym (Lsyl lhkAlone ,ta))
						`(mpbird (Lsyl lhnHeldC (Lsyl lhgGiveC ,(tr `(Lsyl lpd_datumSym (Lsyl lhkAlone ,(down ta))) `(Lsyl lwkNameC (Lsyl lhkSym ,(down ta))))))
							,(held (snd 'anr) `(Lsyl (lhtEndSign ,nat-set) (iand ,(fst 'anr) (La1i tru))) token (give-set `(xSetP ,(num-set 10) ,(code nat-set nil-set)))))))))
		(theorem F lhnNumberC ((S N M class)) #"N = M -> lr_num S N = lr_num S M" (proof (by congr)))
		(theorem F lhnTakeC ((C M K N J O class)) #"N = O -> (lr_take C M K N J <-> lr_take C M K O J)" (proof (by congr)))
		(theorem F lhnNumber ((c s r j o a b l set))
			#"(sx_isNat c /\ lhgAt s r j o) /\ ((sx_isBool a /\ sx_isNat b) /\ lhwSigned a l) -> lhkGo (natv c) (lps_step c (lps_class c) (sx_lkNumber a b) s r) (lr_num l (natv b)) j o"
			(let*
				((token (num-token-set 'xSetS nat-set)) (more-set '(ax_mp ws_setSet (ax_mp ws_setSet lps_moreSet))) (tb (snd (fst c-token)))
					(end (λ (no) (ending 1 `(Lsyl lhnNumberEnd ,no) (mp* 'lps_numberTy (fst (fst c-token)) tb)
						(held (snd 'anr) `(Lsyl (lhtEndNumber xSetS ,nat-set ,datum-set) (iand ,(fst 'anr) (Lsyl lhwNumber ,(down c-token)))) token (give-set datum-set)))))
					(no-digit (λ (q) (end `(mpbird (noteqd (Lsyl Teqeq1 ,(tr `(Lsyl sx_headEq ,c-class) '(La1i sx_headNode)))) (La1i ,(sx-sym-ne q 'lhDigit)))))))
				(split
					(more (tr (mp* 'lps_stepEq refl c-class refl refl refl) '(La1i lhnNumberDigit))
						`(Lsyl (lhkTokNumber xSetS ,more-set xSetS) (iand (iand ,(fst (fst c-token)) ,(mp* 'lps_moreTy tb c-typed)) ,(snd c-token)))
						(snd digit-in)
						`(mpbird (Lsyl lhnTakeC (Lsyl lhnNumberC (Lsyl lhwMore (iand ,tb ,c-typed)))) (Lsyl (lhtNumber xSetS ,nat-set ,nat-set) ,c-digit))
						token token `(ax_mp ,more-set (ax_mp ws_setSet sx_lkNumber_set)))
					(no-digit 'lhSign) (no-digit 'lhInner) (end (fst 'anr)))))
		(theorem F lhnWord ((c s r j o l set))
			#"(sx_isNat c /\ lhgAt s r j o) /\ (sx_isList sxt_Nat l /\ ~ lr_pointed (lpd_chars l)) -> lhkGo (natv c) (lps_step c (lps_class c) (sx_lkWord l) s r) (lr_word (lpd_chars l)) j o"
			(let*
				((token (word-set chars-set)) (tl (fst c-token))
					(word (λ (q in)
						(more (step-of q "lhnWord") `(Lsyl (lhkTokMore xSetS) (iand (iand ,c-typed ,tl) ,(snd (fst in)))) (snd in)
							`(Lsyl (lhtWordMore ,chars-set) (iand ,(fst (fst in)) (Lsyl (ax_mp anr con3) ,(snd c-token)))) token (word-set (code nat-set chars-set)) `(ax_mp ,cons-set sx_lkWord_set)))))
				(split (word 'lhDigit digit-in) (word 'lhSign sign-in) (word 'lhInner word-in)
					(test
						(bad (apply mp* (cons 'lhnWordUnit (append (map down three) '(anr)))))
						(let ((tl (down tl)))
							(ending 2 (apply mp* (cons 'lhnWordEnd (append (map down three) '(anr)))) `(Lsyl sx_isLDatum_ldSym ,(mp* 'lps_reverseTy tl '(La1i sx_isList_Nil)))
								`(Lsyl (!! lhtHeldHeld r1) (iand
									,(held (snd 'anr) `(Lsyl (lhtEndWord ,chars-set) (iand ,(fst 'anr) ,(down `(Lsyl lhuUnit (iand ,tl anr))))) token (turn-set chars-set nil-set (num-set 124)))
									(Lsyl (!! lhtRunHeld r1 ,nat-set) (Lsyl lhgWord ,(down tl)))))))))))
		(theorem F lhnText ((c s r j o l set))
			#"(sx_isNat c /\ lhgAt s r j o) /\ sx_isList lhbAscii l -> lhkGo (natv c) (lps_step c (lps_class c) (sx_lkText l) s r) (lr_text lr_double (lpd_chars l)) j o"
			(let ((token (text-set chars-set)) (double `(Lsyl lhcDoubleOf (iand ,c-typed anr))) (step (λ (name d) (apply mp* (cons name (known d))))))
				(test
					`(Lsyl lhkGoGiven (iand
						(Lsyl (!! lhtPathRun r1) (iand
							,(path (below 34 double) `(Lsyl (lhtTextEnd ,chars-set) ,double) token 'xSetS (turn-set chars-set nil-set (num-set 34)) 'xSetS)
							(Lsyl lhgText ,c-token)))
						(mpbird (Lsyl lhsGivenC (Lsyl lhnTextEnd anr)) (Lsyl lhgGiveOf (iand
							,(mp* 'sx_isLDatum_ldTyped `(La1i ,(is-word text-name)) `(Lsyl sx_isLDatum_ldBytes ,(mp* 'lps_reverseTy (fst `(Lsyl abs_octSeq (Lsyl lhbBytes ,c-token))) '(La1i sx_isList_Nil))))
							,c-at)))))
					(test (bad (step 'lhnTextEscape 2))
						(test
							(let* ((typed (downs 3 g-typed)) (ascii `(Lsyl lhnAscii (iand ,typed anr))))
								(go (step 'lhnTextMore 3) `(Lsyl lhkTokTextMore (iand (Lsyl lhbAsciiI (iand ,typed ,ascii)) ,(downs 3 'anr))) (downs 3 g-at)
									(path ascii
										`(Lsyl (lhtTextMore ,chars-set) (iand (Lsyl lhnNoDouble (iand ,typed ,(downs 2 'anr)))
											(mtand ,(down 'anr) (Lsyl (lhcMakes ,(is-nat 92) ,(value 92)) (iand ,(down typed) anr)))))
										token 'xSetS (text-set (code nat-set chars-set)) 'xSetS)
									`(ax_mp ,cons-set sx_lkText_set) 'xSetS 'xSetS (text-set (code nat-set chars-set)) 'xSetS))
							(bad (step 'lhnTextBad 3)))))))

		# -- Any token
		(theorem F lhnStep ((c s r j o t m set)) #"sx_isNat c /\ (lhkTok t m /\ lhgAt s r j o) -> lhkGo (natv c) (lps_step c (lps_class c) t s r) m j o"
			(let*
				((known '(iand (Lsyl anl anl) (Lsyl anr (Lsyl anr anl))))
					(as (λ (is p) `(mpbird (Lsyl lhkGoC (iand ,(mp* 'lps_stepEq refl refl (fst is) refl refl) ,(snd is))) ,p)))
					(plain (λ (lemma) (list '() (as 'anr `(Lsyl ,lemma ,known)))))
					(with (λ (names lemma) (list names (as (fst 'anr) `(Lsyl ,lemma (iand ,known ,(snd 'anr))))))))
				(open (fst 'anr) (plain 'lhnNone) (plain 'lhnNote) (plain 'lhnHash) (plain 'lhnDot)
					(with '(a1) 'lhnConst) (with '(a1) 'lhnSign) (with '(a1 b1 l1) 'lhnNumber) (with '(a1) 'lhnWord) (with '(a1) 'lhnText))))))
