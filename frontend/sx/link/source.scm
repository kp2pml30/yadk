# The rules of rules.scm and match.scm for a decoded program (frontend sx source dec) and the values of an exported one: C is
# the table of constructors, L the program. That the parts of an expression are well formed follows from the whole's
(define-library (frontend sx link source)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(frontend sx text terms)
		(prefix (only (frontend sx link match) F) frontend/sx/link/match:)
		(prefix (only (frontend sx link value) F) frontend/sx/link/value:)
		(prefix (only (frontend sx source dec) F) frontend/sx/source/dec:))
	(export F)
	(begin
		(define F (unit "frontend/sx/link/source"))
		(import-unit F frontend/sx/link/match:F)
		(import-unit F frontend/sx/link/value:F)
		(import-unit F frontend/sx/source/dec:F)
		(define (str . l) (foldr string-append "" l))
		(define (sym* . l) (string->symbol (apply str l)))
		(define (set thm) `(ax_mp ,thm Lid))
		(define nat 'sxd_natvSet)
		(define-values (exp-set pat-set rows-set val-set vals-set) (values 'srd_expSet 'srd_patSet 'srd_rowsSet 'slk_valSet 'slk_valsSet))
		(define (prm a b) `(sylc xPairEq ,a ,b))

		# -- The parts of a well formed node: constructor and its fields' types, of a type
		(define pats '((pAny) (pNil) (pVar Nat) (pCon Nat SPat) (pArg SPat SPat)))
		(define exps
			'((eNil) (eVar Nat) (eLet Nat SExp SExp) (eCon Nat SExp) (eCall Nat SExp) (eMatch SExp Rows SExp) (eArg SExp SExp)))
		(define (is ty x) (if (eq? ty 'Rows) (str "sx_isList sxt_SRow " x) (str "sx_is" (symbol->string ty) " " x)))
		(define fields '("X" "Y" "Z"))
		(define (parts-text sh) (let loop ((ts (cdr sh)) (xs fields)) (str (is (car ts) (car xs)) (if (null? (cdr ts)) "" (str " /\\ (" (loop (cdr ts) (cdr xs)) ")")))))
		(define (node-text sh) (foldr (λ (tx r) (str tx r)) "" (cons (str "sx_" (symbol->string (car sh))) (map (λ (x) (str " " x)) (take fields (length (cdr sh)))))))
		(define (sname s) (str "sym_" (symbol->string s)))
		# ~ sym_S = sym_T, the lemma in the order of the type
		(define (heads-ne order s t)
			(let ((s-first? (memq t (memq s order))))
				(if s-first? (sym* (sname s) "_ne_" (symbol->string t)) `(sxn_necom ,(sym* (sname t) "_ne_" (symbol->string s))))))
		(define (parts-proof inv shapes order sh)
			(define (fact j n p)
				(let ((one (λ (p) `(mpbid (La1i (ax_mp ,(sym* "sx_arg" (number->string j 10) "Node") sx_indCong)) ,p))))
					(if (= j n) (one p) `(iand ,(one (fst p)) ,(fact (+ j 1) n (snd p))))))
			(define (other s head) `(sylc absurd (La1i ,(heads-ne order (car sh) s)) ,(tr2 '(La1i sx_headNode) head)))
			(apply open
				(cons inv
					(map (λ (c)
							(list '()
								(cond ((eq? (car c) (car sh)) (fact 1 (length (cdr sh)) (snd 'anr)))
									((null? (cdr c)) (other (car c) '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))
									(else (other (car c) (fst 'anr))))))
						shapes))))
		(define-values (pat-order exp-order) (values '(pAny pVar pCon pNil pArg) '(eVar eLet eCon eCall eMatch eNil eArg)))
		(define (add u name binders stmt value)
			(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons value binders)) (get u 'decls '()))))
		(define (add-parts u ty inv shapes order)
			(fold
				(λ (u sh)
					(add u (sym* "slk_" (symbol->string (car sh)) "Parts") `((,@(map string->symbol (take fields (length (cdr sh)))) class))
						(str "sx_is" ty " (" (node-text sh) ") -> " (parts-text sh)) (parts-proof inv shapes order sh)))
				u (filter (λ (sh) (pair? (cdr sh))) shapes)))
		(define F (add-parts F "SPat" 'sx_isSPatInv pats pat-order))
		(define F (add-parts F "SExp" 'sx_isSExpInv exps exp-order))
		(theorem F slk_rowsParts ((X Y class)) #"sx_isList sxt_SRow (sx_Cons X Y) -> sx_isSRow X /\ sx_isList sxt_SRow Y"
			(open 'sx_isListInv
				(list '() '(sylc absurd (La1i sym_Cons_ne_Nil) (mEqTrd (opsSym (La1i sx_headNode)) (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))))
				(list '()
					`(iand (Lsyl sx_isSRow_elE (mpbid (La1i (ax_mp sx_arg1Node sxx_elEq)) ,(fst (snd 'anr))))
						(mpbid (La1i (ax_mp sx_arg2Node sx_indCong)) ,(snd (snd 'anr)))))))
		(theorem F slk_rowParts ((X Y class)) #"sx_isSRow (sx_row X Y) -> sx_isSPat X /\ sx_isNat Y"
			`(Lsyl (iand (mpbid (La1i (ax_mp sx_arg1Node sx_indCong)) anl) (mpbid (La1i (ax_mp sx_arg2Node sx_indCong)) anr)) (Lsyl anr sx_isSRowInv)))
		(define (part p) `(ax_mp ,p Lid))

		# -- What an expression gives as a value of the exported function, and a spine as a list of them
		# the decoding of an expression by the well formed whole
		(define (curried rule ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,rule ,(car ps)) (cdr ps)))
		(define (decoded rule parts n) (if (= n 1) `(Lsyl ,rule ,parts) (let loop ((k n) (p parts) (r '())) (if (= k 1) (curried rule (reverse (cons p r))) (loop (- k 1) (snd p) (cons (fst p) r))))))
		(theorem F slkDecVar ((X class)) #"sx_isSExp (sx_eVar X) -> srd_exp (sx_eVar X) = sxm_var (natv X)" (decoded 'srd_expVar 'slk_eVarParts 1))
		(theorem F slkDecLet ((X A B class)) #"sx_isSExp (sx_eLet X A B) -> srd_exp (sx_eLet X A B) = sxm_let (natv X) (srd_exp A) (srd_exp B)"
			(decoded 'srd_expLet 'slk_eLetParts 3))
		(theorem F slkDecCon ((T A class)) #"sx_isSExp (sx_eCon T A) -> srd_exp (sx_eCon T A) = sxm_con (natv T) (srd_exp A)" (decoded 'srd_expCon 'slk_eConParts 2))
		(theorem F slkDecCall ((N A class)) #"sx_isSExp (sx_eCall N A) -> srd_exp (sx_eCall N A) = sxm_call (natv N) (srd_exp A)"
			(decoded 'srd_expCall 'slk_eCallParts 2))
		(theorem F slkDecMatch ((A R B class)) #"sx_isSExp (sx_eMatch A R B) -> srd_exp (sx_eMatch A R B) = sxm_match (srd_exp A) (srd_rows R) (srd_exp B)"
			(decoded 'srd_expMatch 'slk_eMatchParts 3))
		(theorem F slkDecArg ((A B class)) #"sx_isSExp (sx_eArg A B) -> srd_exp (sx_eArg A B) = sxm_arg (srd_exp A) (srd_exp B)" (decoded 'srd_expArg 'slk_eArgParts 2))
		(theorem F slkDecPVar ((X class)) #"sx_isSPat (sx_pVar X) -> srd_pat (sx_pVar X) = sxm_pVar (natv X)" (decoded 'srd_patVar 'slk_pVarParts 1))
		(theorem F slkDecPCon ((T Q class)) #"sx_isSPat (sx_pCon T Q) -> srd_pat (sx_pCon T Q) = sxm_pCon (natv T) (srd_pat Q)" (decoded 'srd_patCon 'slk_pConParts 2))
		(theorem F slkDecPArg ((Q R class)) #"sx_isSPat (sx_pArg Q R) -> srd_pat (sx_pArg Q R) = sxm_pArg (srd_pat Q) (srd_pat R)" (decoded 'srd_patArg 'slk_pArgParts 2))
		(theorem F slkDecRow ((Q J R class)) #"sx_isList sxt_SRow (sx_Cons (sx_row Q J) R) -> srd_rows (sx_Cons (sx_row Q J) R) = sxd_cons (pr (srd_pat Q) (natv J)) (srd_rows R)"
			`(mEqTrd ,(decoded 'srd_rowsCons 'slk_rowsParts 2) (sylc sxd_consEq (La1i srd_rowRow) ,refl)))
		(define (dec thm) `(La1i (ax_mp he ,thm)))

		# -- What an expression gives as a value of the exported function, and a spine as a list of them
		(def F local slk_gv ((C L E M X class)) wff #"slk_ok X /\ slk_ev (srd_prog L) (srd_exp E) M (slk_val C X)")
		(def F local slk_gvs ((C L E M X class)) wff #"slk_oks X /\ slk_ev (srd_prog L) (srd_exp E) M (slk_vals C X)")
		(def F local slk_run ((C L N Y X class)) wff #"slk_ok X /\ slk_fn (srd_prog L) (natv N) (slk_vals C Y) (slk_val C X)")
		(def F local slk_sel ((C L R B V M X class)) wff #"slk_ok X /\ slk_arms (srd_prog L) (srd_rows R) (srd_exp B) (slk_val C V) M (slk_val C X)")
		(theorem F slkEvAsK ((P E D M V W class) (k set)) #"E = D /\ V = W -> (slk_to P (sxm_ev E M k) (sxm_rt V k) <-> slk_to P (sxm_ev D M k) (sxm_rt W k))"
			'(:steps (by congr)))
		(theorem F slkEvAs ((P E D M V W class)) #"E = D /\ V = W -> (slk_ev P E M V <-> slk_ev P D M W)" '(!! aleqd k slkEvAsK))
		(define (as e v p) `(mpbird (Lsyl slkEvAs (iand ,e ,v)) ,p))
		(define num '(ax_mp sxd_natvSet Lid))
		(define expS '(ax_mp srd_expSet Lid))
		(define valS '(ax_mp slk_valSet Lid))
		(define valsS '(ax_mp slk_valsSet Lid))
		(define patS '(ax_mp srd_patSet Lid))
		(define rowsS '(ax_mp srd_rowsSet Lid))
		(theorem F slk_gvVar ((G wff) (C L N M X class) (he #"sx_isSExp (sx_eVar N)") (hg #"xSet M") (o #"G -> slk_ok X") (a #"G -> pr (natv N) (slk_val C X) e. M"))
			#"G -> slk_gv C L (sx_eVar N) M X"
			`(iand o ,(as (dec 'slkDecVar) refl `(slk_evVar ,num ,valS hg a))))
		(theorem F slk_gvLet
			((G wff) (C L N A B M X Y class) (he #"sx_isSExp (sx_eLet N A B)") (hg #"xSet M") (h1 #"G -> slk_gv C L A M X")
				(h2 #"G -> slk_gv C L B (yb_set M (natv N) (slk_val C X)) Y"))
			#"G -> slk_gv C L (sx_eLet N A B) M Y"
			`(iand (Lsyl anl h2) ,(as (dec 'slkDecLet) refl `(slk_evLet ,num ,expS ,expS hg ,valS (Lsyl anr h1) (Lsyl anr h2)))))
		(theorem F slk_gvCon
			((G wff) (C L T A M S X class) (h #"slk_names C") (he #"sx_isSExp (sx_eCon T A)") (hs #"ws_isSet S") (t #"sxb_ap C S = natv T") (hg #"xSet M")
				(h1 #"G -> slk_gvs C L A M X"))
			#"G -> slk_gv C L (sx_eCon T A) M (sx_node S X)"
			`(iand (Lsyl (slk_okNode hs) (Lsyl anl h1))
				,(as (dec 'slkDecCon) `(mEqTrd (Lsyl (slk_valNode h hs) (Lsyl anl h1)) ,(prm '(La1i t) refl))
					`(slk_evCon ,num ,expS hg ,valsS (Lsyl anr h1)))))
		(theorem F slk_gvNil ((G wff) (C L M class) (hg #"xSet M")) #"G -> slk_gvs C L sx_eNil M mz"
			`(iand (La1i slk_oksNil) ,(as '(La1i srd_expNil) '(La1i slk_valsNil) '(slk_evNil hg))))
		(theorem F slk_gvArg
			((G wff) (C L A B M X Y class) (h #"slk_names C") (he #"sx_isSExp (sx_eArg A B)") (hg #"xSet M") (h1 #"G -> slk_gv C L A M X")
				(h2 #"G -> slk_gvs C L B M Y"))
			#"G -> slk_gvs C L (sx_eArg A B) M (ws_pr X Y)"
			`(iand (sylc slk_oksCons (Lsyl anl h1) (Lsyl anl h2))
				,(as (dec 'slkDecArg) '(sylc (slk_valsCons h) (Lsyl anl h1) (Lsyl anl h2))
					`(slk_evArg ,expS ,expS hg ,valS ,valsS (Lsyl anr h1) (Lsyl anr h2)))))
		(theorem F slk_gvCall
			((G wff) (C L N A M X Y class) (he #"sx_isSExp (sx_eCall N A)") (hg #"xSet M") (h1 #"G -> slk_gvs C L A M Y") (h2 #"G -> slk_run C L N Y X"))
			#"G -> slk_gv C L (sx_eCall N A) M X"
			`(iand (Lsyl anl h2) ,(as (dec 'slkDecCall) refl `(slk_evCall ,num ,expS hg (Lsyl anr h1) (Lsyl anr h2)))))
		(theorem F slk_gvMatch
			((G wff) (C L A R B M V X class) (he #"sx_isSExp (sx_eMatch A R B)") (hg #"xSet M") (h1 #"G -> slk_gv C L A M V")
				(h2 #"G -> slk_sel C L R B V M X"))
			#"G -> slk_gv C L (sx_eMatch A R B) M X"
			`(iand (Lsyl anl h2) ,(as (dec 'slkDecMatch) refl `(slk_evArms ,expS ,rowsS ,expS hg ,valS (Lsyl anr h1) (Lsyl anr h2)))))

		# -- Patterns: a value that fits, or a list of them for a spine, and one that does not
		(def F local slk_fit ((C Q X M H class)) wff #"sxm_binds (srd_pat Q) (slk_val C X) M H")
		(def F local slk_fits ((C Q X M H class)) wff #"sxm_binds (srd_pat Q) (slk_vals C X) M H")
		(def F local slk_no ((C Q X class)) wff #"slk_miss (srd_pat Q) (slk_val C X)")
		(def F local slk_nos ((C Q X class)) wff #"slk_miss (srd_pat Q) (slk_vals C X)")
		(theorem F slkMissIs ((P Q V W class)) #"P = Q /\ V = W -> (slk_miss P V <-> slk_miss Q W)"
			`(!! aleqd g (!! aleqd h (noteqd (Lsyl smBindC (iand (iand anl anr) (iand ,refl ,refl)))))))
		(define (fit q v p) `(mpbird (Lsyl smBindC (iand (iand ,q ,v) (iand ,refl ,refl))) ,p))
		(define (no q v p) `(mpbird (Lsyl slkMissIs (iand ,q ,v)) ,p))
		# the value of X, a node by I with fields that are fine, or of a list by the 2 proofs OK
		(define node= '(mEqTrd (Lsyl slk_valEq (Lsyl anl i)) (Lsyl (slk_valNode h hs) (Lsyl anr i))))
		(theorem F slk_fitAny ((G wff) (C X M class) (hg #"xSet M")) #"G -> slk_fit C sx_pAny X M M" (fit '(La1i srd_patAny) refl `(slk_bindAny ,valS hg)))
		(theorem F slk_fitVar ((G wff) (C N X M class) (he #"sx_isSPat (sx_pVar N)") (hg #"xSet M"))
			#"G -> slk_fit C (sx_pVar N) X M (yb_set M (natv N) (slk_val C X))" (fit (dec 'slkDecPVar) refl `(slk_bindVar ,num ,valS hg)))
		(theorem F slk_fitCon
			((G wff) (C T Q S X Y M H class) (h #"slk_names C") (he #"sx_isSPat (sx_pCon T Q)") (hs #"ws_isSet S") (t #"sxb_ap C S = natv T") (hg #"xSet M")
				(hh #"xSet H") (i #"G -> X = sx_node S Y /\ slk_oks Y") (h1 #"G -> slk_fits C Q Y M H"))
			#"G -> slk_fit C (sx_pCon T Q) X M H"
			(fit (dec 'slkDecPCon) (tr node= (prm '(La1i t) refl)) `(slk_bindCon ,num ,patS ,valsS hg hh h1)))
		(theorem F slk_fitNil ((G wff) (C M class) (hg #"xSet M")) #"G -> slk_fits C sx_pNil mz M M"
			(fit '(La1i srd_patNil) '(La1i slk_valsNil) '(slk_bindNil hg)))
		(theorem F slk_fitArg
			((G wff) (C Q R X Y M K H class) (h #"slk_names C") (he #"sx_isSPat (sx_pArg Q R)") (hg #"xSet M") (hk #"xSet K") (hh #"xSet H")
				(o1 #"G -> slk_ok X") (o2 #"G -> slk_oks Y") (h1 #"G -> slk_fit C Q X M K") (h2 #"G -> slk_fits C R Y K H"))
			#"G -> slk_fits C (sx_pArg Q R) (ws_pr X Y) M H"
			(fit (dec 'slkDecPArg) '(sylc (slk_valsCons h) o1 o2) `(slk_bindArg ,patS ,patS ,valS ,valsS hg hk hh h1 h2)))
		(theorem F slk_noIn
			((G wff) (C T Q S X Y class) (h #"slk_names C") (he #"sx_isSPat (sx_pCon T Q)") (hs #"ws_isSet S") (hc #"ws_isSet (sxb_ap C S)")
				(i #"G -> X = sx_node S Y /\ slk_oks Y") (h1 #"G -> slk_nos C Q Y"))
			#"G -> slk_no C (sx_pCon T Q) X"
			(no (dec 'slkDecPCon) node= `(slk_missIn ,num ,patS (ax_mp hc Lid) ,valsS h1)))
		(theorem F slk_noLeft
			((G wff) (C Q R X Y class) (h #"slk_names C") (he #"sx_isSPat (sx_pArg Q R)") (o1 #"G -> slk_ok X") (o2 #"G -> slk_oks Y") (h1 #"G -> slk_no C Q X"))
			#"G -> slk_nos C (sx_pArg Q R) (ws_pr X Y)"
			(no (dec 'slkDecPArg) '(sylc (slk_valsCons h) o1 o2) `(slk_missLeft ,patS ,patS ,valS ,valsS h1)))
		(theorem F slk_noRight
			((G wff) (C Q R X Y class) (h #"slk_names C") (he #"sx_isSPat (sx_pArg Q R)") (o1 #"G -> slk_ok X") (o2 #"G -> slk_oks Y") (h1 #"G -> slk_nos C R Y"))
			#"G -> slk_nos C (sx_pArg Q R) (ws_pr X Y)"
			(no (dec 'slkDecPArg) '(sylc (slk_valsCons h) o1 o2) `(slk_missRight ,patS ,patS ,valS ,valsS h1)))
		(theorem F slkNamesInjC ((C S class) (s set) (h #"slk_names C") (hs #"ws_isSet S")) #"sxb_ap C s = sxb_ap C S -> s = S"
			`(!! opsUse s1 (La1i (! xSetS s)) (!! opsUse t1 (La1i (ax_mp hs Lid))
				(mEqTrd (mEqTrd (opsSym ,(at 2 1))
						(Lsyl (!! slkNamesInj s1 t1 h) (mEqTrd (sylc sxb_apEq ,refl ,(at 2 1)) (mEqTrd ,(up 2) (sylc sxb_apEq ,refl (opsSym ,(at 2 2)))))))
					,(at 2 2)))))
		# a value with another constructor: whatever its fields, as 2 constructors have 2 numbers
		(theorem F slk_noCon0
			((C T Q S X class) (s l set) (h #"slk_names C") (he #"sx_isSPat (sx_pCon T Q)") (hs #"ws_isSet S") (t #"sxb_ap C S = natv T"))
			#"(~ sx_head X = S) /\ (X = sx_node s l /\ slk_oks l) -> slk_no C (sx_pCon T Q) X"
			(no (dec 'slkDecPCon) `(mEqTrd (Lsyl slk_valEq (Lsyl anl anr)) (Lsyl (slk_valNode h ws_setSet) (Lsyl anr anr)))
				`(slk_missCon ,num ,patS (ax_mp (ax_mp (ax_mp ws_setSet (ax_mp h ian)) slkNamesSet) Lid) ,valsS
					(inotda (sylc absurd (Lsyl anl anl)
						(mEqTrd (mEqTrd (Lsyl sx_headEq (Lsyl anl (Lsyl anr anl))) (La1i sx_headNode))
							(Lsyl (slkNamesInjC h hs) (mEqTrd anr (opsSym (La1i t))))))))))
		(theorem F slk_noCon
			((G wff) (C T Q S X class) (h #"slk_names C") (he #"sx_isSPat (sx_pCon T Q)") (hs #"ws_isSet S") (t #"sxb_ap C S = natv T")
				(o #"G -> slk_ok X") (n #"G -> ~ sx_head X = S"))
			#"G -> slk_no C (sx_pCon T Q) X"
			(open '(Lsyl (bi1i (!! slkNodeIs s l)) (Lsyl (ax_mp (! slkParts X mz) anl) (Lsyl anr o)))
				(list '(s l) '(Lsyl (slk_noCon0 h he hs t) (iand (Lsyl n anl) anr)))))

		# -- The rows from one on, B the bodies
		(theorem F slk_body0 ((A B class) (he #"sx_isSExp (sx_eArg A B)")) #"sxm_nth (natv sx_Z) (srd_exp (sx_eArg A B)) (srd_exp A)"
			`(ax_mp (slk_nth0 ,expS ,expS) (bi2i (ax_mp (ax_mp mEqId (ax_mp (ax_mp (ax_mp he slkDecArg) (ax_mp natv_Z ian)) ian)) smNthC))))
		(theorem F slk_bodyS ((I J A B D class) (he #"sx_isSExp (sx_eArg A B)") (e #"ms (natv I) = natv J") (h #"sxm_nth (natv I) (srd_exp B) (srd_exp D)"))
			#"sxm_nth (natv J) (srd_exp (sx_eArg A B)) (srd_exp D)"
			`(ax_mp (slk_nthS ,num ,num ,expS ,expS ,expS e h) (bi2i (ax_mp (ax_mp mEqId (ax_mp (ax_mp (ax_mp he slkDecArg) (ax_mp mEqId ian)) ian)) smNthC))))
		(define rows-of `(La1i (ax_mp he slkDecRow)))
		(theorem F slkArmsC ((P R S B V M W class)) #"R = S -> (slk_arms P R B V M W <-> slk_arms P S B V M W)"
			`(aneqd srdTableC (!! exeqd j (!! exeqd h (!! exeqd a (aneq1d (aneq1d (Lsyl slkFirstC (iand (iand (iand Lid ,refl) ,refl) (iand ,refl ,refl))))))))))
		(theorem F slk_selHit
			((G wff) (C L Q J R B D V M H X class) (he #"sx_isList sxt_SRow (sx_Cons (sx_row Q J) R)") (hh #"xSet H")
				(n #"sxm_nth (natv J) (srd_exp B) (srd_exp D)") (f #"G -> slk_fit C Q V M H") (e #"G -> slk_gv C L D H X"))
			#"G -> slk_sel C L (sx_Cons (sx_row Q J) R) B V M X"
			`(iand (Lsyl anl e) (mpbird (Lsyl slkArmsC ,rows-of)
				(slk_armHit ,patS ,num hh ,expS (La1i (ax_mp (ax_mp he (Lsyl anr slk_rowsParts)) srdRowsTable)) f n (Lsyl anr e)))))
		(theorem F slk_selMiss
			((G wff) (C L Q J R B V M X class) (he #"sx_isList sxt_SRow (sx_Cons (sx_row Q J) R)") (hg #"xSet M") (n #"G -> slk_no C Q V")
				(e #"G -> slk_sel C L R B V M X"))
			#"G -> slk_sel C L (sx_Cons (sx_row Q J) R) B V M X"
			`(iand (Lsyl anl e) (mpbird (Lsyl slkArmsC ,rows-of) (slk_armMiss ,patS ,num hg n (Lsyl anr e)))))

		# -- A function of the program, from its entry
		(theorem F slk_runFun
			((G wff) (C L N Q B Y H X class) (at #"pr (natv N) (srd_fun (sx_fun Q B)) e. srd_prog L") (hh #"xSet H") (f #"G -> slk_fits C Q Y mz H")
				(e #"G -> slk_gv C L B H X"))
			#"G -> slk_run C L N Y X"
			`(iand (Lsyl anl e)
				(slk_fnI ,num ,patS ,expS ,valsS hh (iand (La1i (ax_mp at (ax_mp (ax_mp srd_funFun (ax_mp mEqId xPairEq)) xElL))) f) (Lsyl anr e))))))
