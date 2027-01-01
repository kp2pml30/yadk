# The words of the blocks to which procedures return, and of the rows: each says which block it is
(define-library (backend baseline proof targets)
	(import (owl toplevel)
		(core file)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof terms) mm0-name types-text)
		(only (backend baseline proof code) compiler-blocks)
		(only (backend baseline proof formulas) returns-of decls-text)
		(only (backend baseline proof shape-calls) shape-calls)
		(only (backend baseline proof record-forms) row-blocks)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:)
		(prefix (only (backend baseline proof code) F) backend/baseline/proof/code:))
	(export F mm0 target)
	(begin
		(define F (unit "backend/baseline/proof/targets"))
		(import-unit F backend/baseline/proof/calls:F)
		(import-unit F backend/baseline/proof/code:F)
		(define str string-append)

		(theorem F pub yv_target_at ((Q wff) (P L S B V W class) (e #"Q → V = W") (h #"Q → yw_target P L S B W")) #"Q → yw_target P L S B V"
			(proof (c #"V = W → (yw_target P L S B V ↔ yw_target P L S B W)" (by congr)) (by taut c e h)))
		# yv_target_BLOCK
		(define (target F block)
			(define name (mm0-name (car block)))
			(define types (types-text (caddr block)))
			(define n (string->symbol (str "yv_target_" name)))
			(define b (str "bln_" name))
			(define body (str "blb_" name))
			(define at (str "pr " b " (pr " types " " body ") ∈ P"))
			(define binders '((Q wff) (P L class) (has #"blb_has P") (l #"Q → yw_links P L") (a #"Q → yw_alone L")))
			(define statement (str "Q → yw_target P L " types " " b " (yw_word L " b ")"))
			(put F 'decls
				(cons
					(list 'theorem n 'pub (assert-text "theorem" n binders statement)
						(cons
							(list ':steps (list 'b (str "is_set " b) (list 'ax_mp (bkM-nat (cadr block)) 'yn_number)) (list 'k (str "is_set " body) 'ym_pair_set)
								(list 'h (str "blb_has P → " at) (string->symbol (str "blb_at_" name)))
								(list 't (str "(yw_links P L ∧ yw_alone L) ∧ " at " → yw_target P L " types " " b " (yw_word L " b ")") '(yw_target_word b k)) '(by taut h t has l a))
							binders))
					(get F 'decls '()))))
		(define returns (foldr (λ (p r) (append (returns-of (car p)) r)) '() shape-calls))
		(define F (fold (λ (F b) (let ((n (string->symbol (mm0-name (car b))))) (if (or (memq n returns) (memq n row-blocks)) (target F b) F))) F compiler-blocks))
		(define mm0 (decls-text F '("calls.mm0" "code.mm0") "Written by `../tests/safe.sh`: the words of the blocks to which procedures return, and of the rows. Each says which block it is"))))
