# The invariant where the 1st arm of a branch opens: M is the memory at the branch and N that behind it, where the record of the branch is there and `open` is behind it
#
#   lc_rest_split              `lc_rest` with 1 more open branch, whose 2nd arm waits
(define-library (backend baseline proof loop-split)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-fork) more)
		(prefix (only (backend baseline proof loop-arms) F) backend/baseline/proof/loop-arms:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-split"))
		(import-unit F backend/baseline/proof/loop-arms:F)
		(define cat string-append)
		(define (read m f) (cat "yp_field " m " A blf_" f))
		(define (kept f) (cat "Q → " (read "N" f) " = " (read "M" f)))
		(define (word-at f) (cat "(yw_get N (pAdd (lc_record_at U c) blf_branch_" f "))"))
		(define own (cat "(pair " (word-at "quad") " (pair (pAdd (natv Z) c) mz))"))
		(define (rest-parts m v n s p i)
			(cat "((" (read m "open") " = lc_record_at U " n " ∧ " (read m "body") " = u1) ∧ (" (read m "entry_count") " = mz ∧ " (read m "longest") " = blc_most)) ∧ (((lc_waiting " v " " n " ∧ lc_arms_read O W Y F " v ") ∧ (lc_records " m " A U " v " ∧ lc_gens " m " A U J " n " " p ")) ∧ (lc_sites " m " U Z " s " " n " ∧ (lc_known W " m " C Z D " i " u1 ∧ lc_first " m " A C D " p " " i " u1)))"))
		(define (moved name f w) (list name (cat (read "N" f) " = " (read "M" f) " → (" (read "N" f) " = " w " ↔ " (read "M" f) " = " w ")") '(by congr)))
		(define F
			(add-decls F
				(list
					(lemma 'lc_rest_split 'local
						(list '(Q wff) '(O W Y F Z A C U J M N V S R D P I L X Out End class) '(c m n b h q f set) '(bound l v x y p k i g r d o t j s e w set)
							'(nn "Q → ((pNat A ∧ pNat U) ∧ (pNat J ∧ pNat c)) ∧ pNat (yp_field M A blf_last_block)") '(al "Q → yv_alike M N U (lc_record_at U c)") '(sn "Q → lc_seen M N C Z") '(pa "Q → lc_past M N A J") '(fo "Q → yp_field M A blf_opens = U")
							'(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) Out End") '(bl "Q → pr l x ∈ W → word_below (natv Z) l") '(pl "Q → (pNat P ∧ pNat L) ∧ ¬ paLT L P") '(iy "Q → (pNat I ∧ pNat X) ∧ ¬ paLT X I") '(s1 "Q → S ⊆ R") '(s2 "Q → pair p (pair l k) ∈ R → pair p (pair l k) ∈ S ∨ paLT l (natv Z)")
							'(oo "Q → yp_field N A blf_open = lc_record_at U (ms c)") (list 'e2 (kept "body")) (list 'e3 (kept "entry_count")) (list 'e4 (kept "longest")) (list 'fl (cat (kept "last_block") " ∧ " (read "N" "gen") " = " (read "M" "gen")))
							# the new record
							'(zn "Q → pNat (natv Z)") '(rc "Q → lc_record N A (lc_record_at U c) b ∧ lc_types n h") '(rd "Q → lc_body O W Y F V c m n q f") (list 'ge (cat "Q → " (word-at "gen") " = " (read "M" "gen"))) (list 'qn (cat "Q → pNat " (word-at "quad")))
							'(re "Q → lc_rest O W Y F Z A C U J M V c S D P I u1"))
						(cat "Q → lc_rest O W Y F Z A C U J N " more " (ms c) (adjoin_class R " own ") D L X u1")
						(list 'un (cat "lc_rest O W Y F Z A C U J M V c S D P I u1 → " (rest-parts "M" "V" "c" "S" "P" "I")) 'Lid) (list 'hh (cat "Q → " (rest-parts "M" "V" "c" "S" "P" "I")) '(Lsyl un re))
						'(nu "Q → pNat U ∧ pNat c" (by taut nn)) '(nj "Q → pNat J" (by taut nn)) '(nc "Q → pNat c" (by taut nn)) '(np "Q → ((pNat P ∧ pNat L) ∧ pNat (yp_field M A blf_last_block)) ∧ ¬ paLT L P" (by taut nn pl))
						# the branches that were open
						'(r1 "Q → lc_records N A U V" (!! lc_records_step i k g r x p d o t v y j s e w nu al nj pa (by taut hh fo) mk (by taut hh) (by taut hh)))
						'(r2 "Q → lc_gens N A U J c L" (!! lc_gens_step i g t x k v nu al pa np fl (by taut hh)))
						'(r3 "Q → lc_sites N U Z R c" (!! lc_sites_step p l k i nu al s1 s2 (by taut hh)))
						'(kn "Q → lc_known W M C Z D I u1" (by taut hh)) '(r4 "Q → lc_known W N C Z D X u1" (!! lc_known_step l v y x sn bl iy kn)) '(fr "Q → lc_first M A C D P I u1" (by taut hh)) '(r5 "Q → lc_first N A C D L X u1" (!! lc_first_step l v x y sn bl kn fr))
						# and the new one
						(list 'w1 (cat "Q → lc_waiting " more " (ms c)") '(Lsyl lc_waiting_more (by taut hh))) (list 'w2 (cat "Q → lc_arms_read O W Y F " more) '(Lsyl lc_read_more (iand (by taut hh) rd)))
						(list 'w3 (cat "Q → lc_records N A U " more) '(Lsyl lc_records_more (iand r1 rc)))
						(list 'ug (cat "lc_gens M A U J c P → (¬ paLT P (pMul blc_size_record (" (read "M" "last_block") ")) ∧ ¬ paLT (" (read "M" "last_block") ") (" (read "M" "gen") ")) ∧ (lc_aged M A J (" (read "M" "last_block") ") ∧ ∀ i (word_below c i → ¬ paLT (" (read "M" "last_block") ") (yw_get M (pAdd (lc_record_at U i) blf_branch_gen))))") 'Lid)
						(list 'gs (cat "lc_gens M A U J c P → ¬ paLT (" (read "M" "last_block") ") (" (read "M" "gen") ")") '(Lsyl (Lsyl anr anl) ug))
						(list 'cg (cat (read "N" "last_block") " = " (read "M" "last_block") " ∧ " (word-at "gen") " = " (read "M" "gen") " → (paLT (" (read "N" "last_block") ") " (word-at "gen") " ↔ paLT (" (read "M" "last_block") ") (" (read "M" "gen") "))") '(by congr anl anr))
						'(w4 "Q → lc_gens N A U J (ms c) L" (Lsyl lc_gens_more (iand (iand nc r2) (by taut hh gs cg fl ge))))
						(list 'w5 (cat "Q → lc_sites N U Z (adjoin_class R " own ") (ms c)") '(Lsyl lc_sites_more (iand (iand (iand nc zn) qn) r3)))
						(moved 'm2 "body" "u1") (moved 'm3 "entry_count" "mz") (moved 'm4 "longest" "blc_most")
						(list 'ff (cat "Q → (" (read "N" "open") " = lc_record_at U (ms c) ∧ " (read "N" "body") " = u1) ∧ (" (read "N" "entry_count") " = mz ∧ " (read "N" "longest") " = blc_most)") '(by taut hh oo e2 e3 e4 m2 m3 m4))
						(list 'zz (cat "Q → " (rest-parts "N" more "(ms c)" (cat "(adjoin_class R " own ")") "L" "X")) '(iand ff (iand (iand (iand w1 w2) (iand w3 w4)) (iand w5 (iand r4 r5)))))
						(list 'yy (cat "Q → lc_rest O W Y F Z A C U J N " more " (ms c) (adjoin_class R " own ") D L X u1") 'zz)
						'yy))))
		))
