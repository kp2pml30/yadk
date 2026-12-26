# The item of a row in ways that read its op, the 1st word, which lies at the item itself: there the item is the base Qo, and in the others a number Pi
#
#   (op-items OP) and (op-field Q NAME V)    in place of `item` of aluwalks.scm, and of `item-items`; `behind-text` for Qo and Q as there
#   (op-words STATE TEXT? PROOFS)            their proofs in a row, TEXT? if the way writes a text: PROOFS are those of `item-proofs` or `text-proofs` for the other fields
(define-library (backend baseline proof opitems)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof rowchains) item-at item-items item-proofs)
		(only (backend baseline proof itemfree) text-proofs)
		(prefix (only (backend baseline proof itemfree) F) backend/baseline/proof/itemfree:))
	(export F op-items op-field op-words)
	(begin
		(define F (unit "backend/baseline/proof/opitems"))
		(import-unit F backend/baseline/proof/itemfree:F)
		(define str string-append)
		(define at-op '(at Qo 0))
		(define (op-items op) `((load A "item" ,at-op) (base Qo 8) (load Qo 0 ,op)))
		# the items or the proofs of `item-items`, whose sum is of Pi, for Qo
		(define (at-base i)
			(if (and (eq? (car i) 'fact) (eq? (cadr (cadr i)) 'Pi)) (cons 'fact (cons (list 'add at-op (caddr (cadr i))) (cddr i))) i))
		(define (op-field q name v)
			(map (λ (i) (if (eq? (car i) 'fact) (let ((k (caddr (cadr i)))) (list 'fact (list 'add at-op k) (caddr i) (str "cgr_sum Qo " (str (number-text k) (str " " (symbol->string q)))))) i))
				(item-items q name v)))

		# --What lies at the item and 0 octets more lies at the item
		(theorem F blr_opAreaC ((M P Q class)) "P = Q -> (blm_area M P u8 <-> blm_area M Q u8)" (proof (by congr)))
		(theorem F blr_opArea ((M P class)) #"pNat P /\ blm_area M (pAdd P mz) u8 -> blm_area M P u8" '(mpbid (Lsyl blr_opAreaC (Dadd02 anl)) anr))
		(theorem F blr_opLoadC ((M P Q X class)) "P = Q -> (mem_raw_loadRel M P u8 X <-> mem_raw_loadRel M Q u8 X)" (proof (by congr)))
		(theorem F blr_opLoad ((M P X class)) #"pNat P /\ mem_raw_loadRel M (pAdd P mz) u8 X -> mem_raw_loadRel M P u8 X" '(mpbid (Lsyl blr_opLoadC (Dadd02 anl)) anr))
		(theorem F blr_opApartC ((X Y P Q class)) "P = Q -> (blm_apart X Y (pAdd P mz) (pAdd P u8) <-> blm_apart X Y (pAdd Q mz) (pAdd Q u8))" (proof (by congr)))
		(theorem F blr_opApart ((X Y P class)) #"pNat P /\ blm_apart X Y (pAdd (pAdd P mz) mz) (pAdd (pAdd P mz) u8) -> blm_apart X Y (pAdd P mz) (pAdd P u8)"
			'(mpbid (Lsyl blr_opApartC (Dadd02 anl)) anr))
		(define (op-words st text? proofs)
			(define load (item-at st))
			(define nat (fst (snd `(Lsyl blm_loadBits ,load))))
			(define all ((if text? text-proofs item-proofs) st 'Qo "op"))
			(define (by key lemma) (cons key `(Lsyl ,lemma (iand ,nat ,(cdr (assoc key all))))))
			(append (list (cons '(load A "item") load) (by '(base Qo) 'blr_opArea) (by '(load Qo 0) 'blr_opLoad))
				(append (if text? (list (by '(apart A "pos" "out-end" Qo) 'blr_opApart) (by '(apart O 0 16 Qo) 'blr_opApart)) '())
					(map (λ (p) (cons (at-base (car p)) (cdr p))) proofs))))
))
