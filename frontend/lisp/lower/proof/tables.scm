# The tables of symbols and constants of the pass are those that the runtime and the simulation want
(define-library (frontend lisp lower proof tables)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(mm0 env)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend lisp push letters) mp* list-ind is-nat value digits number word is-word word-chars)
		(only (frontend sx baseline proof queue-calls) calls)
		(prefix (only (frontend lisp lower proof parts) F) frontend/lisp/lower/proof/parts:)
		(prefix (only (frontend lisp push places) F) frontend/lisp/push/places:)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/tables"))
		(import-unit F frontend/lisp/lower/proof/parts:F)
		(import-unit F frontend/lisp/push/places:F)
		(import-unit F frontend/lisp/lower/proof/linked:F)
		(define V 'xSetS)
		(define any '(La1i xSetS))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define (el-set p) `(Lsyl sxx_elSet ,p))
		(define (never p q) `(sylc absurd ,p ,q))
		(define ty '(La1i sxt_LConstSized))
		(define (cat . xs) (string->symbol (fold (λ (s x) (string-append s (if (symbol? x) (symbol->string x) x))) "" xs)))

		(def F lz_symbolAt ((N M K class) (dummy w i set)) wff #"E. w E. i ((M = lpd_chars w /\ K = natv i) /\ (sx_isList sxt_Nat w /\ s_lz_index w N sx_Z = sx_Some i))")
		(def F lz_symbolsOf ((N class) (dummy m k set)) class #"relationClass m k (lz_symbolAt N m k)")
		(def F lz_constAt ((S K V class) (dummy c i set)) wff #"E. c E. i ((K = natv i /\ V = lpd_const c) /\ (sx_isLConst c /\ s_lz_index c S sx_Z = sx_Some i))")
		(def F lz_constsOf ((S class) (dummy k v set)) class #"relationClass k v (lz_constAt S k v)")
		(def F lz_consts ((Q class)) class #"s_lz_lower_cs Q")
		(def F lz_symbols ((Q class)) class #"s_lz_symbols (lz_consts Q) s_lz_names")

		# -- Members of the tables

		(theorem F lztSymAtC ((N A B C D class)) #"A = C /\ B = D -> (lz_symbolAt N A B <-> lz_symbolAt N C D)" (proof (by congr)))
		(theorem F lztConAtC ((N A B C D class)) #"A = C /\ B = D -> (lz_constAt N A B <-> lz_constAt N C D)" (proof (by congr)))
		(define (at-rel cong)
			`(ax_mp (!! relationAt a b (exp (Lsyl ,cong (iand ,(eqs 'anl) ,(eqs 'anr))))) (ax_mp (ax_mp xEdge bicom) bitr)))
		(theorem F lztSymAt ((N class) (m k set)) #"pr m k e. lz_symbolsOf N <-> lz_symbolAt N m k" (at-rel 'lztSymAtC))
		(theorem F lztConAt ((N class) (m k set)) #"pr m k e. lz_constsOf N <-> lz_constAt N m k" (at-rel 'lztConAtC))
		(theorem F lztSymC ((N W I U J class))
			#"W = U /\ I = J -> (((lpd_chars W = lpd_chars W /\ natv I = natv I) /\ (sx_isList sxt_Nat W /\ s_lz_index W N sx_Z = sx_Some I)) <-> ((lpd_chars W = lpd_chars U /\ natv I = natv J) /\ (sx_isList sxt_Nat U /\ s_lz_index U N sx_Z = sx_Some J)))"
			(proof (by congr)))
		(theorem F lztPairC ((A B C D X class)) #"A = C /\ B = D -> (pr A B e. X <-> pr C D e. X)" (proof (by congr)))
		(theorem F lztIndexEq ((X Y S class)) #"X = Y -> s_lz_index X S sx_Z = s_lz_index Y S sx_Z" (proof (by congr)))
		(theorem F lztConstEq ((X Y class)) #"X = Y -> lpd_const X = lpd_const Y" (proof (by congr)))
		(define (typed-in p) `(mpbird (Lsyl sx_indCong ,(at 4 1)) ,(downs 4 p)))
		(define (index-in p) (tr `(Lsyl lztIndexEq ,(at 4 1)) (tr (downs 4 p) (sym `(Lsyl sx_Some_eq ,(at 4 2))))))
		(define num-in (tr (at 4 4) `(Lsyl natvEq ,(sym (at 4 2)))))
		(theorem F lztSymIn ((N W I class)) #"(sx_isList sxt_Nat W /\ sx_isNat I) /\ s_lz_index W N sx_Z = sx_Some I -> pr (lpd_chars W) (natv I) e. lz_symbolsOf N"
			(gets 0 `((c1 ,(set-of '(Lsyl anl anl))) (i1 ,(set-of '(Lsyl anr anl))) (a (La1i sxd_spSet)) (b (La1i sxd_natvSet)))
				`(mpbid (Lsyl lztPairC (iand ,(at 4 3) ,(at 4 4))) (Lsyl (bi2i lztSymAt) (Lsyl (!! iex c1) (Lsyl (!! iex i1) (iand
					(iand ,(tr (at 4 3) `(Lsyl lwiCharsC ,(sym (at 4 1)))) ,num-in) (iand ,(typed-in '(Lsyl anl anl)) ,(index-in 'anr)))))))))
		(theorem F lztConIn ((S C I V class)) #"((sx_isLConst C /\ sx_isNat I) /\ s_lz_index C S sx_Z = sx_Some I) /\ (xSet V /\ lpd_const C = V) -> pr (natv I) V e. lz_constsOf S"
			(gets 0 `((c1 ,(set-of '(Lsyl anl (Lsyl anl anl)))) (i1 ,(set-of '(Lsyl anr (Lsyl anl anl)))) (a (Lsyl anl anr)) (b (La1i sxd_natvSet)))
				`(mpbid (Lsyl lztPairC (iand ,(at 4 4) ,(at 4 3))) (Lsyl (bi2i lztConAt) (Lsyl (!! iex c1) (Lsyl (!! iex i1) (iand
					(iand ,num-in ,(tr (at 4 3) (to (sym (downs 4 '(Lsyl anr anr))) `(Lsyl lztConstEq ,(at 4 1)))))
					(iand ,(typed-in '(Lsyl anl (Lsyl anl anl))) ,(index-in '(Lsyl anr anl))))))))))

		# -- A symbol has 1 number, and a number 1 symbol

		(theorem F lztSomeSame ((X S N M class)) #"s_lz_index X S sx_Z = sx_Some N /\ s_lz_index X S sx_Z = sx_Some M -> N = M"
			`(Lsyl sx_Some_inj1 ,(tr (sym 'anl) 'anr)))
		# 2 members of the table of N, w at i and v at j
		(define (two-in then)
			`(!! iald m (!! iald n (!! iald k (exp
				,(open `(Lsyl (bi1i lztSymAt) (Lsyl anl anr)) (list '(w i) (open `(Lsyl (bi1i lztSymAt) (Lsyl anr (Lsyl anr anl))) (list '(v j) then)))))))))
		(define names-t '(ax_mp sxt_NatSized sxt_ListSized))
		(define m-of (fst (fst 'anr))) (define k-of (snd (fst 'anr))) (define w-of (fst (snd 'anr))) (define i-of (snd (snd 'anr)))
		(theorem F lztOneNumber ((N class)) #"lz_oneNumber (lz_symbolsOf N)"
			`(ax_mp tru ,(two-in
				(let ((same `(Lsyl lwiChars (iand (iand ,(down w-of) ,w-of) ,(tr (sym (down m-of)) m-of)))))
					(tr (down k-of) (tr `(Lsyl natvEq (Lsyl lztSomeSame (iand ,(down i-of) ,(tr `(Lsyl lztIndexEq ,same) i-of)))) (sym k-of)))))))
		(theorem F lztOneName ((N class)) #"sx_isList (sxt_List sxt_Nat) N -> lz_oneName (lz_symbolsOf N)"
			(let* ((s (downs 3 'Lid)) (has (λ (d) `(Lsyl (lzpHasOf ,names-t) (iand (iand ,(set-of (downs d w-of)) ,s) ,(downs d i-of)))))
					(nums (tr (sym (down k-of)) k-of)))
				(two-in (tr (down m-of) (tr `(Lsyl lwiCharsC
					(Lmpd (iand (mpbid (Lsyl skqPosC ,nums) (Lsyl anr ,(has 1))) (Lsyl anr ,(has 0)))
						(sylc (!! skqSpec y (imeqd (aneqd skqPosC skqPosC) biidd)) (La1i sxd_natvSet) (Lsyl (!! skqSame y u) ,s)))) (sym m-of))))))

		# -- The fixed numbers, by the evaluator

		(define (num n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (num (quotient n 2)))))
		(define (nums ns) (foldr (λ (n l) (list 'sx_Cons (num n) l)) '(sx_Nil) ns))
		(define names '((117 116 102 56) (112 117 114 101) (98 105 110 100) (111 112) (119 114 105 116 101) (114 101 97 100) (102 97 105 108)))
		(define (sym-term l) (list 'sx_ldSym (nums l)))
		(define (two-term a b) `(sx_ldPair ,a (sx_ldPair ,b (sx_ldNil))))
		(define ok (sym-term '(79 107)))
		(define slots `((0 ,ok) (1 (sx_ldNil)) (3 ,(two-term ok '(sx_ldNil))) (7 ,(two-term (sym-term '(69 114 114)) (sym-term '(105 111)))) (8 (sx_ldTrue)) (9 (sx_ldFalse))))
		(define (options env)
			(let* ((all (map symbol->string (caddr (env-names env))))
					(ends? (λ (s p) (let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s (- n m) n) p)))))
					(pick (λ (p) (map string->symbol (filter (λ (s) (ends? s p)) all)))))
				(list
					(cons 'intros
						(append '(sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el sx_isList_Nil sx_isList_Cons sx_isLDatum_ldNil sx_isLDatum_ldTrue sx_isLDatum_ldFalse sx_isLDatum_ldSym sx_isLDatum_ldPair
								sx_isLConst_lvDatum sx_isLConst_el sx_isList_el ws_prSet)
							(filter (λ (n) (equal? (substring (symbol->string n) 0 3) "sx_")) (pick "_set")) (pick "__rc_set") (pick "__rc_stepSet")))
					(cons 'rules (append '(ws_fstPr ws_sndPr) (pick "__rc_app")))
					(cons 'congs (append '(sx_indCong rec_appEqA) (pick "__rcEq")))
					'(ctors ws_pr))))
		(generate F (λ (env mutation)
			(map (λ (d) (cons 'local (cdr d)))
				(sx-eval-goals env 'lzte
					(append
						(zip (λ (l i) `(,(cat 'lztName (number->string i)) (s_lz_index ,(nums l) (s_lz_names) (sx_Z)) (sx_Some ,(num i)))) names (iota 0 1 7))
						(map (λ (s) `(,(cat 'lztSlot (number->string (car s)))
							(s_lz_index (sx_lvDatum ,(cadr s)) (s_lz_adds (s_lz_known) (sx_Nil)) (sx_Z)) (sx_Some ,(num (car s))))) slots))
					(options env)))))

		# -- The names of all symbols are the fixed ones with more behind them

		(define sized-cell '(sx_sized (sx_Cons C L)))
		(define cell-sets '((ws_isSet C) (ws_isSet L) (ws_isSet S)))
		(define (call l) (list 's_lz_symbols l 'S))
		(define is-datum '(wceq (sx_head C) (sym_lvDatum)))
		(define is-symbol '(wceq (sx_head (sx_arg1 C)) (sym_ldSym)))
		(generate F (λ (env mutation)
			(calls env '()
				`((lztSymsN (S) ((sx_sized (sx_Nil)) (ws_isSet S)) ,(call '(sx_Nil)))
					(lztSymsYes (C L S) (,sized-cell ,@cell-sets ,is-datum ,is-symbol) ,(call '(sx_Cons C L)))
					(lztSymsKind (C L S) (,sized-cell ,@cell-sets ,is-datum (wn ,is-symbol)) ,(call '(sx_Cons C L)))
					(lztSymsPrim (C L S) (,sized-cell ,@cell-sets (wn ,is-datum)) ,(call '(sx_Cons C L)))))))
		(theorem F lztSymTy ((X class)) #"sx_head X = sym_ldSym /\ sx_isLDatum X -> sx_isList sxt_Nat (sx_arg1 X)"
			(split '((((((((ldNil . ldTrue) . ldFalse) . ldInt) . ldNeg) . ldSym) . ldBytes) . ldTyped) . ldPair) '(Lsyl sx_isLDatumInv anr)
				(λ (kind p d)
					(define (no q) (never `(La1i ,(sx-sym-ne kind 'ldSym)) (tr (sym q) (downs d 'anl))))
					(case kind
						((ldSym) (snd p))
						((ldNil ldTrue ldFalse) (no (tr `(Lsyl sx_headEq ,p) '(La1i sx_headNode))))
						(else (no (fst p)))))))
		(theorem F lztWordTy ((C class)) #"sx_isLConst C /\ (sx_head C = sym_lvDatum /\ sx_head (sx_arg1 C) = sym_ldSym) -> sx_isList sxt_Nat (sx_arg1 (sx_arg1 C))"
			(cases* '(Lsyl sx_isLConstInv anl) `(Lsyl lztSymTy (iand ,(down (snd 'anr)) ,(snd 'anr)))
				(never `(La1i ,(sx-sym-ne 'lvPrim 'lvDatum)) (tr (sym (fst 'anr)) (down (fst 'anr))))))
		(def F local lztAdds ((X class) (dummy y set)) wff #"A. y (sx_isList (sxt_List sxt_Nat) y -> lzlMore (sxt_List sxt_Nat) y (s_lz_symbols X y))")
		(theorem F lztAddsC ((X Y class)) #"X = Y -> (lztAdds X <-> lztAdds Y)" (proof (by congr)))
		(theorem F lztAddsAtC ((X S K class))
			#"S = K -> ((sx_isList (sxt_List sxt_Nat) S -> lzlMore (sxt_List sxt_Nat) S (s_lz_symbols X S)) <-> (sx_isList (sxt_List sxt_Nat) K -> lzlMore (sxt_List sxt_Nat) K (s_lz_symbols X K)))"
			(proof (by congr)))
		(theorem F lztAddsAt ((X S class)) #"lztAdds X /\ sx_isList (sxt_List sxt_Nat) S -> lzlMore (sxt_List sxt_Nat) S (s_lz_symbols X S)"
			`(Lmpd anr (sylc (!! skqSpec y lztAddsAtC) ,(set-of 'anr) anl)))
		(theorem F lztAddsAll ((X class) (bound y set)) #"sx_isList sxt_LConst X -> lztAdds X"
			(list-ind 'lztAddsC `(!! ax_gen y (mpbird (Lsyl lzlMoreC (Lsyl lztSymsN (iand (La1i (ax_mp sx_isList_Nil (ax_mp sxt_LConstSized sx_isListSized))) ,any))) (lzlMoreSame ,names-t)))
				(let* ((c '(Lsyl anl (Lsyl anl anl))) (l '(Lsyl anr (Lsyl anl anl))) (facts `(iand (iand (iand (Lsyl (ax_mp sxt_LConstSized sx_isListSized) (sylc sx_isList_Cons ,c ,l)) ,(el-set c)) ,(set-of l)) ,any))
						(skip (λ (d eq . more) `(mpbird (Lsyl lzlMoreC (Lsyl ,eq ,(fold (λ (l r) (list 'iand l r)) (downs d facts) more))) ,(downs d '(Lsyl lztAddsAt (iand (Lsyl anr anl) anr))))))
						(word `(Lsyl lztWordTy (iand (Lsyl sx_isLConst_elE ,(downs 2 c)) (iand ,(down 'anr) anr)))) (word-in `(Lsyl sx_isList_el ,word))
						(next `(sxn_syl3 s_lz_addTy ,word-in ,(downs 2 'anr) (La1i ,names-t))))
					`(!! iald y (exp ,(cases* '(La1i em)
						(cases* '(La1i em)
							`(mpbird (Lsyl lzlMoreC (Lsyl lztSymsYes (iand (iand ,(downs 2 facts) ,(down 'anr)) anr)))
								(Lsyl (lzlMoreOn ,names-t) (iand (iand ,(downs 2 'anr) (Lsyl (lzlMoreAdd ,names-t) (iand ,word-in ,(downs 2 'anr))))
									(Lsyl lztAddsAt (iand ,(downs 2 '(Lsyl anr anl)) ,next)))))
							(skip 2 'lztSymsKind (down 'anr) 'anr))
						(skip 1 'lztSymsPrim 'anr)))))))

		# -- The fixed numbers in the tables of a program

		(theorem F lztNamedC ((M A B K Y class)) #"A = B -> ((M = lp_sym A /\ pr A K e. Y) <-> (M = lp_sym B /\ pr B K e. Y))" (proof (by congr)))
		(theorem F lztNamed ((N W I K M class))
			#"(((sx_isList sxt_Nat W /\ sx_isNat I) /\ s_lz_index W s_lz_names sx_Z = sx_Some I) /\ (lp_sym (lpd_chars W) = M /\ natv I = K)) /\ lzlMore (sxt_List sxt_Nat) s_lz_names N -> lz_isNamed (lz_symbolsOf N) M K"
			(let ((w (λ (d) (downs d '(Lsyl anl (Lsyl anl (Lsyl anl anl)))))) (i (λ (d) (downs d '(Lsyl anr (Lsyl anl (Lsyl anl anl)))))))
				`(Lsyl (!! skqWith m lztNamedC) (iand (La1i sxd_spSet) (iand ,(sym '(Lsyl anl (Lsyl anr anl)))
					(mpbid (Lsyl lztPairC (iand ,refl (Lsyl anr (Lsyl anr anl)))) (Lsyl lztSymIn (iand (iand ,(w 0) ,(i 0))
						,(open 'anr (list '(x) (tr `(Lsyl lzlIndexC ,(snd 'anr))
							`(Lmpd ,(downs 1 '(Lsyl anr (Lsyl anl anl))) (Lsyl (lzlKept ,names-t) (iand ,(set-of (w 1)) (iand (La1i s_lz_namesTy) ,(fst 'anr))))))))))))))))
		(theorem F lztSlotted ((S D I J V class))
			#"(((sx_isLDatum D /\ sx_isNat I) /\ s_lz_index (sx_lvDatum D) (s_lz_adds s_lz_known sx_Nil) sx_Z = sx_Some I) /\ (lpd_datum D = V /\ natv I = J)) /\ lzlMore sxt_LConst (s_lz_adds s_lz_known sx_Nil) S -> pr J V e. lz_constsOf S"
			(let* ((d '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (c `(Lsyl sx_isLConst_lvDatum ,d)) (eq '(Lsyl anl (Lsyl anr anl))) (kept '(sxn_syl3 s_lz_addsTy (La1i s_lz_knownTy) (La1i sx_isList_Nil) (La1i sxt_LConstSized))))
				`(mpbid (Lsyl lztPairC (iand (Lsyl anr (Lsyl anr anl)) ,refl)) (Lsyl lztConIn (iand
					(iand (iand ,c (Lsyl anr (Lsyl anl (Lsyl anl anl))))
						,(open 'anr (list '(x) (tr `(Lsyl lzlIndexC ,(snd 'anr))
							`(Lmpd ,(downs 1 '(Lsyl anr (Lsyl anl anl))) (Lsyl (lzlKept sxt_LConstSized) (iand ,(set-of (down c)) (iand ,kept ,(fst 'anr)))))))))
					(iand (sylc sxb_setEq ,eq (La1i sxd_trSet)) ,(tr '(La1i lpd_constDatum) eq)))))))
		(theorem F lztConsEq ((A B C D class)) #"A = B /\ C = D -> lm_pair A C = lm_pair B D" (proof (by congr)))
		# the typing and the value of a closed datum
		(define (sym-is l) `(ax_mp ,(is-word l) sx_isLDatum_ldSym))
		(define (sym-value l) `(mEqTr (ax_mp ,(is-word l) lpd_datumSym) (ax_mp ,(word-chars l) lwkNameC)))
		(define (pair-is a b) `(ax_mp ,b (ax_mp ,a sx_isLDatum_ldPair)))
		(define (pair-value a av b bv) `(mEqTr (ax_mp ,b (ax_mp ,a lpd_datumPair)) (ax_mp (iani ,av ,bv) lztConsEq)))
		(define nil-is 'sx_isLDatum_ldNil)
		(define (two-is a b) (pair-is a (pair-is b nil-is)))
		(define (two-value a av b bv) (pair-value a av (pair-is b nil-is) (pair-value b bv nil-is 'lpd_datumNil)))
		(define ok-is (sym-is '(79 107)))
		(define ok-value (sym-value '(79 107)))
		(theorem F pub lz_tablesOf ((Q class)) #"sx_isList sxt_LBlock Q -> lz_namesOf (lz_symbolsOf (lz_symbols Q)) /\ lz_slotsOf (lz_constsOf (lz_consts Q))"
			(let* ((cs '(Lsyl lzpCsGood Lid)) (cs-list (fst (fst cs)))
					(ns `(Lsyl lztAddsAt (iand (Lsyl (!! lztAddsAll y) ,cs-list) (La1i s_lz_namesTy))))
					(name (λ (i) (let ((l (list-ref names i)))
						`(Lsyl lztNamed (iand (La1i (iani (iani (iani ,(is-word l) ,(is-nat i)) ,(cat 'lztName (number->string i))) (iani (ax_mp ,(word-chars l) lwkNameC) ,(value i)))) ,ns)))))
					(slot (λ (i is val) `(Lsyl lztSlotted (iand (La1i (iani (iani (iani ,is ,(is-nat i)) ,(cat 'lztSlot (number->string i))) (iani ,val ,(value i)))) ,(snd cs)))))
					(e '(69 114 114)) (io '(105 111)))
				`(iand
					(iand (iand (Lsyl lztOneName ,(mp* 's_lz_symbolsTy cs-list '(La1i s_lz_namesTy))) (La1i lztOneNumber))
						(iand (iand ,(name 0) ,(name 1)) (iand (iand ,(name 2) ,(name 3)) (iand ,(name 4) (iand ,(name 5) ,(name 6))))))
					(iand (iand ,(slot 0 ok-is ok-value) ,(slot 1 nil-is 'lpd_datumNil))
						(iand ,(slot 3 (two-is ok-is nil-is) (two-value ok-is ok-value nil-is 'lpd_datumNil))
							(iand ,(slot 7 (two-is (sym-is e) (sym-is io)) (two-value (sym-is e) (sym-value e) (sym-is io) (sym-value io)))
								(iand ,(slot 8 'sx_isLDatum_ldTrue 'lpd_datumTrue) ,(slot 9 'sx_isLDatum_ldFalse 'lpd_datumFalse))))))))
		))
