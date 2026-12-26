# The parts of the reader's arena behind its struct, for a text of Q octets: where each starts, and their order
(define-library (frontend lisp reader proof arena)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof regions) regions)
		(only (frontend lisp source fine) add-theorem)
		(prefix (only (backend baseline proof links) F) backend/baseline/proof/links:))
	(export F parts by-parts part-at)
	(begin
		(define F (unit "frontend/lisp/reader/proof/arena"))
		(import-unit F backend/baseline/proof/links:F)
		(define str string-append)
		(define (cat . xs) (string->symbol (apply str xs)))
		(define size (offset "blc_size_reader"))

		(def F lrc_part ((S K B Q class)) class "pAdd B (pAdd (pMul S Q) K)")
		(def F lrc_steps_at ((A Q class)) class "pAdd A blc_size_reader")
		# (NAME BEFORE PART): NAME starts behind BEFORE, whose size the shares of PART say
		(define rows '(("nodes" "steps_at" "step") ("symbols" "nodes" "node") ("undones" "symbols" "symbol") ("todos" "undones" "undone") ("consts_at" "todos" "todo") ("out" "consts_at" "const")))
		(define (part-text before part) (str "lrc_part blc_" part "_share blc_" part "_slack (lrc_" before " A Q) Q"))
		(def F lrc_nodes ((A Q class)) class (part-text "steps_at" "step"))
		(def F lrc_symbols ((A Q class)) class (part-text "nodes" "node"))
		(def F lrc_undones ((A Q class)) class (part-text "symbols" "symbol"))
		(def F lrc_todos ((A Q class)) class (part-text "undones" "undone"))
		(def F lrc_consts_at ((A Q class)) class (part-text "todos" "todo"))
		(def F lrc_out ((A Q class)) class (part-text "consts_at" "const"))

		(theorem F lrcPartNat ((S K B Q class)) #"(pNat S /\ pNat K) /\ (pNat B /\ pNat Q) -> pNat (lrc_part S K B Q)" (proof (by lia)))
		(theorem F lrcBehind ((B W class)) #"pNat B /\ pNat W -> ~ paLT (pAdd B W) B" (proof (by lia)))
		(theorem F lrcPartUp((S K B Q class)) #"(pNat S /\ pNat K) /\ (pNat B /\ pNat Q) -> ~ paLT (lrc_part S K B Q) B"
			'(Lsyl lrcBehind (iand anrl (sylc pAddNat (sylc pMulNat anll anrr) anlr))))
		(theorem F lrcPartsUpTo ((X Y Z class)) #"((pNat X /\ pNat Y) /\ pNat Z) /\ (~ paLT Y X /\ ~ paLT Z Y) -> ~ paLT Z X" (proof (by lia :cert ((0 1) (1 1)))))

		(define base #"pNat A /\ pNat Q")
		(define (nat name) (cat "lrc_nat_" name))
		(define (up name) (cat "lrc_up_" name))
		(define (pair x y) (cat "lrc_" x "_to_" y))
		(define (sizes part before) `(iand (La1i (iani ,(bkM-nat (offset (str "blc_" part "-share"))) ,(bkM-nat (offset (str "blc_" part "-slack"))))) (iand ,(nat before) anr)))
		(define parts (cons "steps_at" (map car rows)))

		# -- Each start is a number
		(define F
			(fold (λ (F r) (add-theorem F (nat (car r)) '((A Q class)) (str base " -> pNat (lrc_" (car r) " A Q)") `(Lsyl lrcPartNat ,(sizes (caddr r) (cadr r)))))
				(add-theorem F (nat "steps_at") '((A Q class)) (str base " -> pNat (lrc_steps_at A Q)") `(sylc pAddNat anl (La1i ,(bkM-nat size)))) rows))

		# -- X is not above Y, for each 2 of them
		(define (pair-text x y) (str base " -> ~ paLT (lrc_" y " A Q) (lrc_" x " A Q)"))
		(define-values (F pairs)
			(let rows-from ((F F) (rs rows) (pairs '()))
				(if (null? rs) (values F pairs)
					(let* ((r (car rs)) (y (car r)) (before (cadr r))
							(F (add-theorem F (pair before y) '((A Q class)) (pair-text before y) `(Lsyl lrcPartUp ,(sizes (caddr r) before))))
							(below (map car (filter (λ (p) (equal? (cdr p) before)) pairs)))
							(F (fold (λ (F x) (add-theorem F (pair x y) '((A Q class)) (pair-text x y)
								`(Lsyl lrcPartsUpTo (iand (iand (iand ,(nat x) ,(nat before)) ,(nat y)) (iand ,(pair x before) ,(pair before y)))))) F below)))
						(rows-from F (cdr rs) (append (map (λ (x) (cons x y)) (cons before below)) pairs))))))

		# -- And no field is above one
		(define (up-text y) (str "(" base #") /\ (pNat K /\ ~ paLT blc_size_reader K) -> ~ paLT (lrc_" y " A Q) (pAdd A K)"))
		(define F (add-theorem F (up "steps_at") '((A Q K class)) (up-text "steps_at") `(Lsyl blm_addLe (iand (iand (iand anll anrl) (La1i ,(bkM-nat size))) anrr))))
		(define F
			(fold (λ (F r) (add-theorem F (up (car r)) '((A Q K class)) (up-text (car r))
				`(Lsyl lrcPartsUpTo (iand (iand (iand (sylc pAddNat anll anrl) (Lsyl ,(nat (cadr r)) anl)) (Lsyl ,(nat (car r)) anl)) (iand ,(up (cadr r)) (Lsyl ,(pair (cadr r) (car r)) anl)))))) F rows))
		(theorem F lrc_nat_arena ((A Q class)) (str base " -> pNat A") 'anl)

		# -- An end of a region is the number of octets behind A, the name of a field, "reader", or a part's name as a symbol
		(define (part-at e) (cond ((symbol? e) e) ((number? e) e) ((equal? e "reader") size) (else (offset (str "blf_reader_" e)))))
		(define by-parts
			(regions part-at size 'lrc_nat_arena (map (λ (p) (list (cat p) (nat p) (up p))) parts)
				(map (λ (p) (cons (cons (cat (car p)) (cat (cdr p))) (pair (car p) (cdr p)))) pairs)))
))
