# The inference rules the evaluator (bootstrap sx eval eval) builds its proofs from
(define-library (bootstrap sx eval lemmas)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx enc types) F) bootstrap/sx/enc/types:)
		(prefix (only (bootstrap sx rec size) F) bootstrap/sx/rec/size:)
		(prefix (only (bootstrap sx export base) F) bootstrap/sx/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/lemmas"))
		(import-unit F bootstrap/sx/enc/types:F)
		(import-unit F bootstrap/sx/rec/size:F)
		(import-unit F bootstrap/sx/export/base:F)
		(theorem F pub sxe_sym ((A B class) (h #"A = B")) #"B = A"
			'(ax_mp h Teqcom))
		(theorem F pub sxe_neTr ((A B C class) (h #"A = B") (k #"~ B = C")) #"~ A = C"
			'(mt (bi1i (ax_mp h Teqeq1)) k))
		(theorem F pub sxe_eqJoin ((A B C class) (h #"A = C") (k #"B = C")) #"A = B"
			'(mEqTr h (ax_mp k Teqcom)))
		(theorem F pub sxe_neJoin ((A B C D class) (h #"A = C") (k #"B = D") (n #"~ C = D")) #"~ A = B"
			'(sxe_neTr h (sxn_necom (sxe_neTr k (sxn_necom n)))))
		(theorem F pub sxe_ifT ((p wff) (A B class) (h #"p")) #"ws_if p A B = A"
			'(ax_mp h ws_ifT))
		(theorem F pub sxe_ifF ((p wff) (A B class) (h #"~ p")) #"ws_if p A B = B"
			'(ax_mp h ws_ifF))
		(theorem F pub sxe_neCar ((X Y L M class) (h #"~ X = Y")) #"~ ws_pr X L = ws_pr Y M"
			'(mt (Lsyl anl ws_prInj) h))
		(theorem F pub sxe_neCdr ((X Y L M class) (h #"~ L = M")) #"~ ws_pr X L = ws_pr Y M"
			'(mt (Lsyl anr ws_prInj) h))
		(theorem F pub sxe_neNode ((S A B class) (h #"~ A = B")) #"~ sx_node S A = sx_node S B"
			'(sxe_neCdr h))
		(theorem F pub sxe_eqCong ((A B C D class) (h #"A = C") (k #"B = D")) #"A = B <-> C = D"
			'(ax_mp (ax_mp k Teqeq2) (ax_mp (ax_mp h Teqeq1) bitr)))
		(theorem F pub sxe_nanL ((a b wff) (h #"~ a")) #"~ (a /\ b)" '(mt anl h))
		(theorem F pub sxe_nanR ((a b wff) (h #"~ b")) #"~ (a /\ b)" '(mt anr h))
		(theorem F pub sxe_orL ((a b wff) (h #"a")) #"a \/ b" '(ax_mp h orl))
		(theorem F pub sxe_orR ((a b wff) (h #"b")) #"a \/ b" '(ax_mp h orr))
		(theorem F pub sxe_nor ((a b wff) (h #"~ a") (k #"~ b")) #"~ (a \/ b)" '(mpbir notor (iani h k)))
		(theorem F pub sxe_notnot ((a wff) (h #"a")) #"~~a" '(ax_mp h notnot1))
		(theorem F pub sxe_msNe ((A B class) (h #"pNat A") (k #"pNat B") (n #"~ A = B")) #"~ ms A = ms B"
			'(mt (ax_mp (ax_mp k (ax_mp h pPeano2)) bi1) n))
		# sx_sized of values, for the guards of structural recursion; symbols are numerals
		(theorem F pub sxe_tb0Nat ((A class) (h #"pNat A")) #"pNat (Tb0 A)" '(ax_mp h (ax_mp h pAddNat)))
		(theorem F pub sxe_tb1Nat ((A class) (h #"pNat A")) #"pNat (Tb1 A)" '(ax_mp (sxe_tb0Nat h) pSuccNat))
		(theorem F pub sxe_sized ((S L class) (h #"ws_isSet S") (k #"ws_isSet L") (l #"sx_lsized L")) #"sx_sized (sx_node S L)"
			'(ax_mp (ax_mp l (ax_mp k (ax_mp h sx_sizedNode))) anl))
		(theorem F pub sxe_lsized ((A T class) (h #"ws_isSet A") (k #"ws_isSet T") (l #"sx_sized A") (m #"sx_lsized T"))
			#"sx_lsized (ws_pr A T)"
			'(ax_mp (ax_mp m (ax_mp l (ax_mp k (ax_mp h sx_lsizedCons)))) anl))
		# a value's sethood and size as 1 fact, sxe_okN for a constructor of N arguments
		(def F sxe_ok ((X class)) wff #"ws_isSet X /\ sx_sized X")
		(def F sxe_lok ((L class)) wff #"ws_isSet L /\ sx_lsized L")
		(theorem F pub sxe_okSet ((X class) (h #"sxe_ok X")) #"ws_isSet X" '(ax_mp h anl))
		(theorem F pub sxe_okSized ((X class) (h #"sxe_ok X")) #"sx_sized X" '(ax_mp h anr))
		(theorem F local sxe_lokZ () #"sxe_lok mz" '(iani sx_nilSet sx_lsizedZ))
		(theorem F local sxe_lokC ((A T class) (a #"sxe_ok A") (t #"sxe_lok T")) #"sxe_lok (ws_pr A T)"
			'(iani (ax_mp (ax_mp t anl) (ax_mp (sxe_okSet a) ws_prSet))
				(sxe_lsized (sxe_okSet a) (ax_mp t anl) (sxe_okSized a) (ax_mp t anr))))
		(theorem F local sxe_okN ((S L class) (h #"ws_isSet S") (l #"sxe_lok L")) #"sxe_ok (sx_node S L)"
			'(iani (ax_mp (ax_mp l anl) (ax_mp h ws_prSet)) (sxe_sized h (ax_mp l anl) (ax_mp l anr))))
		# and back: of a node's arguments, of their first and of the others
		(theorem F pub sxe_okArgs ((S L class) (h #"sxe_ok (sx_node S L)")) #"sxe_lok L"
			'(iani (ax_mp (ax_mp (sxe_okSet h) sxx_sndSet) (ax_mp ws_sndPr sxx_setEq))
				(ax_mp (ax_mp (ax_mp (sxe_okSized h) sxz_nodeInv) (Lsyl anl anr)) (bi1i (ax_mp ws_sndPr sx_lsizedEq)))))
		(theorem F pub sxe_lokHead ((A T class) (h #"sxe_lok (ws_pr A T)")) #"sxe_ok A"
			'(iani (ax_mp (ax_mp (ax_mp h anl) sxx_fstSet) (ax_mp ws_fstPr sxx_setEq)) (ax_mp (ax_mp (ax_mp h anr) sxz_consInv) anl)))
		(theorem F pub sxe_lokTail ((A T class) (h #"sxe_lok (ws_pr A T)")) #"sxe_lok T"
			'(iani (ax_mp (ax_mp (ax_mp h anl) sxx_sndSet) (ax_mp ws_sndPr sxx_setEq)) (ax_mp (ax_mp (ax_mp h anr) sxz_consInv) (Lsyl anl anr))))
		(define (ok-sym s i) (string->symbol (string-append s (number->string i))))
		(generate F
			(λ (env m)
				(map
					(λ (n)
						(let ((is (iota 1 1 (+ n 1))))
							(list 'pub
								(list 'theorem (ok-sym "sxe_ok" n) (map (λ (x) (list 'reg x 'class '())) (cons 'S (map (λ (i) (ok-sym "A" i)) is)))
									(cons '(h (ws_isSet S)) (map (λ (i) (list (ok-sym "a" i) (list 'sxe_ok (ok-sym "A" i)))) is))
									(list 'sxe_ok (list 'sx_node 'S (fold (λ (l i) (list 'ws_pr (ok-sym "A" i) l)) '(mz) (reverse is)))))
								(list 'sxe_okN 'h (fold (λ (p i) (list 'sxe_lokC (ok-sym "a" i) p)) 'sxe_lokZ (reverse is))))))
					(iota 0 1 7))))))
