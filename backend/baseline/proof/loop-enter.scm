# From `next` to `go` or `flush` with the invariant, for all ops at once
#
#   lw_enter_way               the way alone, without the invariant
#   lc_enter                   `lc_next` at `next` becomes `lc_go` at `go`, where no comparison waits or the branch on it comes, and at `flush`
(define-library (backend baseline proof loop-enter)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls run-names)
		(only (backend baseline proof states) arguments-of types-of variables-of sets)
		(only (backend baseline proof closed) block-of set-of-block set-of-list)
		(only (backend baseline proof loop-inside) keeps-K keeps-All to-All)
		(only (backend baseline proof loop-way) V layer found facts-at state-at at off same never place end-terms bits-A)
		(only (backend baseline proof loop-gone) run-text)
		(only (backend baseline proof loop-body) state-text)
		(only (backend baseline proof loop-go) rename all-sets inside in-place)
		(prefix (only (backend baseline proof loop-go) F) backend/baseline/proof/loop-go:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-enter"))
		(import-unit F backend/baseline/proof/loop-go:F)
		(define cat string-append)
		(define text term->text)
		(define next (block-of 'next))
		(define here (state-at 'next 'M '(A)))
		(define rec (at 'M 8))
		(define op (list 'yw_get 'M rec))
		(define dec number->string)
		(define ends (end-terms 'M 'M rec (place rec (list 'yw_get 'M (off rec 16)))))
		(define next-facts (facts-at 'next 'M '(A)))
		(define (q-to x) (cat "Q → " (text x)))
		(define (fact x) (list 'Lsyl (found next-facts x) 'kn))
		(define on-op (list (list 'lt (q-to (list 'paLT op (num 37)))) (list 'nz (q-to (never (same op (num 0)))))))
		(define one-set '(yz_set_from1 (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number))))
		(define F
			(add-decls F
				(list
					(lemma 'lw_enter_way 'local
						(append (list '(Q wff) (append '(P L K E J M H) (append run-names '(class))) '(bound n set) '(has "blb_has P") keeps-K '(links "Q → yw_links P L") '(refuses "lc_refuses E")
								'(sm "is_set M") '(sh "is_set H") (list 'l layer) (list 'in (q-to (list 'wcel here 'K))) (list 'more (q-to (never (same rec '(yw_get M A))))))
							(append on-op (list (list 'open (q-to (never (same (at 'M (field "body")) (num 0))))) (list 'go (text (cadr (car ends)))) (list 'flush (text (cadr (cadr ends)))))))
						(q-to (list 'wcel here V))
						(list 'k (q-to next-facts) (list 'Lsyl (list 'ax_mp 'l (ilist '!! 'lk_next (append (sets (variables-of next)) '(sm sh)))) 'in))
						(list 'body (q-to (list 'yi_body 'P 'L V 'E (arguments-of next) '(blb_next) 'M 'H)) '(!! lw_way n has keeps links refuses sm sh l in k more lt nz open go flush))
						(list 'at (cat "pr bln_next (pr (" (text (types-of next)) ") blb_next) ∈ P") '(ax_mp has blb_at_next))
						(list 'Lsyl '(ob_to_if ym_pair_set)
							(list 'exp (list 'ob_to_block (set-of-block 'next) (set-of-list (arguments-of next)) one-set 'ym_pair_set 'keeps 'at '(Lsyl links anl) '(La1i (iani sm sh)) '(lc_there lg_next) '(Lsyl body anl))))))))

		# --With the invariant, in its letters
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define letters '(("K" "All") ("E" "Exit") ("J" "Ends") ("H" "Tr") ("Blocks" "C") ("Count" "(natv Z)") ("Opens" "U") ("Opens_end" "J") ("Out" "H")))
		(define (mine t) (rename letters (text t)))
		(define held (at 'n (field "held")))
		(define (state m) (cat "yv_state " m " A" run-text))
		(define (at-block b m) (cat "pair bln_" b " (pair (yp_1 A) (pair " m " Tr))"))
		(define waits (text (never (same held (num 0)))))
		(define waits-not (cat "(" (text (same held (num 0))) " ∨ (" (text (same (at 'n 24) (num 19))) " ∧ " (text (same (at 'n 56) (at 'n (field "held_x")))) "))")) # or the branch on it comes
		(define (goes name cond) # the premise on the block NAME
			(list (string->symbol (cat "to_" name)) (cat "Q ∧ ((yi_memory n ∧ " (state "n") ") ∧ (lc_go O W Y F Z In A H B C U J Source n ∧ " cond ")) → " (at-block name "n") " ∈ " to-All)))
		(define Q1 (cat "((Q ∧ " state-text ") ∧ " inside ")"))
		(define once '(Lsyl anl anl)) # from Q1 to Q
		(define (up h) (of h once))
		# the steps for the end at the block NAME, from what the way did
		(define (end-steps name end cond cond-by)
			(define G (cadr (cadr end)))
			(define g (rename (list (list "Q" Q1)) (mine G)))
			(define (tag s) (string->symbol (cat name "_" s)))
			(define (shown s x by) (list (tag s) (cat g " → " x) by))
			(define came '(Lsyl anl anr)) (define rest '(Lsyl anr anr))
			(define item (caddr (cadr (caddr G))))
			(define (word f) (at 'n (+ 24 f))) (define (word-by f) (if (= f 0) op (list 'yw_get 'M (off rec f))))
			(define (same-word f) (list (list (tag (cat "j" (dec f))) (cat (mine item) " → " (text (same (word f) (word-by f)))) (list 'by 'taut item)) (shown (cat "i" (dec f)) (text (same (word-by f) (word f))) (list 'opsSym (of (tag (cat "j" (dec f))) (tag "it"))))))
			(append
				(list
					(shown "wy" "lc_way M n A" (of once came)) (shown "it" (mine item) (of 'anr came)) (shown "nn" (mine (caddr (cadr (cadr (caddr G))))) (of '(Lsyl anr anl) came))
					(list (tag "wm") "lc_way M n A → yi_memory n" '(Lsyl anl Lid)) (shown "mn" "yi_memory n" (of (tag "wm") (tag "wy")))
					(shown "sn" (state "n") (of '(Lsyl anl anr) rest))
					(shown "go" "lc_go O W Y F Z In A H B C U J Source n"
						(append '(!! lc_go_at) (append all-sets
							(append '((yz_lift m1) (yz_lift b1) (yz_lift s1a) src ob i0 (yz_lift rd) (yz_lift mk) (yz_lift bl1) (yz_lift st1) (yz_lift anr)) (list (tag "wy") (tag "it") (tag "nn") (tag "sn") (of once rest)))))))
				(append (foldr (λ (f r) (append (same-word f) r)) '() '(0 32))
					(list
						(shown "co" cond (cond-by tag (of '(Lsyl anr anl) rest)))
						(list (tag "end") (cat g " → " (at-block name "n") " ∈ " to-All)
							(of (string->symbol (cat "to_" name)) (list 'iand (of once 'anl) (list 'iand (list 'iand (tag "mn") (tag "sn")) (list 'iand (tag "go") (tag "co"))))))))))
		(define F
			(add-decls F
				(list
					(apply lemma (append (list 'lc_enter 'local
						(append (list '(Q wff) '(P L Exit All Ends Tr O W Y F A In Stop C Z U J H End Source B M class) (append '(bound n) (append all-sets '(set))) '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(refuses "lc_refuses Exit") '(su "is_set M") '(sh "is_set Tr")
								(list 'l (cat "lc_layer All L A" run-text)) '(src "yi_memory Source") '(ob "bytes_seq O Y") '(i0 "lc_moved O In Source ∧ Stop = pAdd In Y") '(bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1") (list 'inn (cat "Q → " (at-block "next" "M") " ∈ All"))
								'(iv "Q → lc_next O W Y F Z In A H B C U J M") '(bo "Q → yp_field M A blf_body = u1"))
							(append (map (λ (h) (list (car h) (rename letters (cadr h)))) on-op) (list (goes "go" waits-not) (goes "flush" waits))))
						(cat "Q → " (at-block "next" "M") " ∈ " to-All))
						(append
							(list
								(list 'kn (cat "Q → " (mine next-facts)) (of (list 'ax_mp 'l (ilist '!! 'lk_next (append (sets (variables-of next)) '(su sh)))) 'inn))
								'(m0 "Q → yi_memory M" (Lsyl anl kn)) (list 'b0 "Q → yb_bits u40 A" (fact bits-A)) (list 's0 (cat "Q → " (state "M")) '(Lsyl (Lsyl anl anr) kn))
								(list 'm1 (cat Q1 " → yi_memory M") (up 'm0)) (list 'b1 (cat Q1 " → yb_bits u40 A") (up 'b0)) (list 's1a (cat Q1 " → " (state "M")) (up 's0))
								(list 'bl1 (cat Q1 " → pr z1 z3 ∈ W → word_below (natv Z) z1") (up 'bl)) (list 'in1 (cat Q1 " → " (at-block "next" "M") " ∈ All") (up 'inn)) (list 'st1 (cat Q1 " → " state-text) '(Lsyl anr anl))
								(list 'pn (cat Q1 " → pNat p") (path 'anl 'anl 'anl 'lc_state_is 'st1)) (list 'nx (cat Q1 " → yp_field M A blf_next = pAdd In p") (path 'anr 'anl 'anl 'lc_state_is 'st1))
								(list 'om (cat Q1 " → yp_field M A blf_open = lc_record_at U c") (path 'anl 'anl 'anl 'anr 'anr 'lc_state_is 'st1))
								(list 'mk (cat Q1 " → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End") (list 'lc_marks one-set 'su 'sh '(La1i l) 'in1 'om))
								(list 'rd (cat Q1 " → yj_read Source M A In Stop") (list 'lw_reads (set-of-block 'next) (set-of-list (arguments-of next)) 'su 'sh 'l 'lw_not_left_next 'in1))
								(list 'pin (cat Q1 " → pNat In ∧ pNat p") '(iand (lc_in_nat m1 b1 s1a) pn))
								# the record isn't the end of the input
								(list 'sa (cat Q1 " → " (rename '(("P" "p")) in-place)) (append '(!! lc_body_same) (append (take (drop all-sets 12) 29) '(src ob i0 rd pin (Lsyl (Lsyl anl anl) anr)))))
								(list 'mo1 (cat Q1 " → " (text (never (same rec '(yw_get M A))))) '(lc_not_end_at m1 b1 s1a nx pn (Lsyl (Lsyl anl anr) sa)))
								(list 'ne "¬ u1 = mz" (bkM-ne 1 0)) '(cb "yp_field M A blf_body = u1 → (yp_field M A blf_body = mz ↔ u1 = mz)" Teqeq1) '(nb "Q → ¬ yp_field M A blf_body = mz" (by taut bo ne cb)))
							(append (end-steps "go" (car ends) waits-not (λ (tag w) (list 'lw_or_same (tag "i0") (tag "i32") w)))
								(append (end-steps "flush" (cadr ends) waits (λ (tag w) w))
									(list (list 'en (cat Q1 " → " (at-block "next" "M") " ∈ " to-All) (append '(!! lw_enter_way n has keeps) (list (up 'links) 'refuses 'su 'sh 'l 'in1 'mo1 (up 'lt) (up 'nz) (up 'nb) 'go_end 'flush_end)))
										'(!! lc_inside_case v c e d p i k g s1 r x iv bo en))))))))))
		))
