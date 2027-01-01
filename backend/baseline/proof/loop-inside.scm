# The states of the run between two states of the loop are in `ob_K`, outside of which the program doesn't keep the class of layer 1
#
#   lg_BLOCK                            all states of the block are in `ob_K`, for the blocks of the loop's way and of the rows
#   keeps-K, to-K, keeps-All, to-All    what the program keeps and where its states are, by the names of layer 1 and by those of the rows
(define-library (backend baseline proof loop-inside)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-walks) way-blocks row-blocks)
		(only (backend baseline proof regs-inside) block-inside)
		(prefix (only (backend baseline proof open-to) F) backend/baseline/proof/open-to:)
		(prefix (only (backend baseline proof regs-inside) F) backend/baseline/proof/regs-inside:))
	(export F keeps-K to-K keeps-All to-All)
	(begin
		(define F (unit "backend/baseline/proof/loop-inside"))
		(import-unit F backend/baseline/proof/open-to:F)
		(import-unit F backend/baseline/proof/regs-inside:F)
		(define keeps-K '(keeps "yk_part P L (inter_class K (ob_K A Out End)) K yk_all"))
		(define keeps-All '(keeps "yk_part P L (inter_class All (ob_K A H End)) All yk_all"))
		(define to-K '(ob_to P L K (ob_K A Out End) E J))
		(define to-All "ob_to P L All (ob_K A H End) Exit Ends")
		(define F
			(add-decls F
				(append (map block-inside (append way-blocks (cons 'go row-blocks)))
					(list
						# the state at a block, and a class of such states
						(lemma 'lc_there 'local '((Q wff) (B A M H G class) (h "yp_in B ⊆ G")) "Q → pair B (pair A (pair M H)) ∈ G" '(La1i (yp_in_by h)))
						(lemma 'lc_there_as 'local '((B A M H G class) (x set) (h "yp_in B ⊆ G")) "x = pair B (pair A (pair M H)) → x ∈ G"
							'(e "x = pair B (pair A (pair M H)) → pair B (pair A (pair M H)) = x" Teqcom) '(c "pair B (pair A (pair M H)) = x → pair B (pair A (pair M H)) ∈ G → x ∈ G" xElL) '(i "pair B (pair A (pair M H)) ∈ G" (yp_in_by h)) '(by taut e c i))
						(lemma 'lc_loop_there 'local '((K W G class) (bound x set) (h "x ∈ W → x ∈ G")) "(inter_class K W) ⊆ G"
							'(n "x ∈ inter_class K W ↔ x ∈ K ∧ x ∈ W" in_inter) '(z "T. → x ∈ inter_class K W → x ∈ G" (by taut n h)) '(ax_mp tru (!! yk_sub x z)))))))
		))
