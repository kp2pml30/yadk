# What is left of the code of a jump's arguments in the middle of each loop of `arguments`, as functions of the lists that the
# loops have. `ag_first M L J`: the 1st time around, M are the moves ahead and L those put off. `ag_again`: the 2nd time.
# `ag_pend D J`: the fetches for D, the last one kept first. `ag_tally M B`: how many of M read B, which is what `reads` holds.
# `ag_at M I`: the move of M with I moves behind it
(define-library (backend baseline proof args-lists)
	(import (owl toplevel)
		(core file)
		(bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-baseline select) sx-bl-select)
		(only (backend object proof eval) equation)
		(prefix (only (backend amd64-baseline proof argeqs) F) backend/amd64-baseline/proof/argeqs:)
		(prefix (only (backend amd64-baseline proof moveeqs) F) backend/amd64-baseline/proof/moveeqs:))
	(export F)
	(begin
		(define-sx sx-ag-lists (sx-bl-select)
			(define-fn (ag-tally (ms (List Move)) (b Nat)) Nat
				(match ms ('Nil 'Z) (('Cons ('move _ s) r) (if (nat-eq s b) (nat-inc (ag-tally r b)) (ag-tally r b)))))
			(define-fn (ag-one (m Move) (r (List Move)) (is (List Ins))) (List Ins) (match m (('move d _) (bl-fetch d (list-len r) is))))
			(define-fn (ag-pend (ms (List Move)) (is (List Ins))) (List Ins)
				(match ms ('Nil is) (('Cons m r) (ag-one m r (ag-pend r is)))))
			(define-fn (ag-at (ms (List Move)) (i Nat)) Move
				(match ms ('Nil '(move 0 0)) (('Cons m r) (if (nat-eq i (list-len r)) m (ag-at r i)))))
			(define-fn (ag-again(ms (List Move)) (late (List Move)) (is (List Ins))) (List Ins)
				(match (bl-sort ms late) (('sorted q c) (bl-seq q (bl-via c 0 is)))))
			(define-fn (ag-first (ms (List Move)) (late (List Move)) (is (List Ins))) (List Ins)
				(match (bl-sort ms late) (('sorted p l) (bl-seq p (ag-again l 'Nil is))))))
		(define F (unit "backend/baseline/proof/args-lists"))
		(import-unit F backend/amd64-baseline/proof/argeqs:F)
		(import-unit F backend/amd64-baseline/proof/moveeqs:F)
		# all of it is for the proofs only
		(generate F (λ (env param) (map (λ (item) (cons 'local (cdr item))) ((sx-export sx-ag-lists "" '()) env param))))
		(define (moves m) `(sx_isList (sxt_Move) ,m))
		(define full '(sx_Cons X R))
		(define (is a b) (list 'wceq a b))
		(define goals
			`((ag_tallyNil (B) (,(moves '(sx_Nil)) (ws_isSet B)) (ag_tally (sx_Nil) B))
				(ag_tallyCons (X R B) (,(moves full) (ws_isSet B)) (ag_tally ,full B))
				(ag_pendNil (J) (,(moves '(sx_Nil)) (ws_isSet J)) (ag_pend (sx_Nil) J))
				(ag_pendCons (X R J) (,(moves full) (ws_isSet J)) (ag_pend ,full J))
				(ag_atCons (X R I) (,(moves full) (ws_isSet I)) (ag_at ,full I))
				(ag_againIs (M L J) () (ag_again M L J))
				(ag_firstIs (M L J) () (ag_first M L J))))
		(define shut '(bl_rr bl_rc bl_keep bl_fetch bl_sort bl_seq bl_via ag_again list_len nat_add nat_inc nat_eq))
		(generate F (λ (env mutation)
			(map (λ (r) (apply equation (append (list env r) (remove (λ (f) (eq? f (car (cadddr r)))) shut)))) goals)))))
