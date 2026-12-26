# Rows of rank 0 that write code, by rowchains.scm: they have `blt_text Vf Ls TEXT I In`, and TEXT is what the chain has to write
#
# (add-emit-run F NAME CLASSES HYPS BLOCK ITEM TO LEFT PRE TEXT MOST USED CHAIN) is `add-run` for such a row, where TO has the state and the widths behind it. The text of
# the chain is TEXT at the start, and (has STATE 'pre) proves PRE
#   (ended NEXT)                          in front of `finish-row`, where no text is left: the place is In, whose set is hJ
# (add-emit-row F NAME CLASSES HYPS BLOCK ITEM TO LEFT PRE TEXT MOST BOUND HEAD INNER) is `blr_row` from it, as `add-row`: the PRE that INNER gets proves `PRE /\ blt_text ..`,
# which the run wants too, as its hypotheses HYPS and then hJ
(define-library (backend baseline proof emitrows)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof links) set-all has)
		(only (backend baseline proof rowchains) add-run add-row)
		(prefix (only (backend baseline proof rowchains) F) backend/baseline/proof/rowchains:)
		(prefix (only (backend baseline proof branchtest) F) backend/baseline/proof/branchtest:)
		(prefix (only (backend baseline proof comes) F) backend/baseline/proof/comes:))
	(export F add-emit-run add-emit-row ended)
	(begin
		(define F (unit "backend/baseline/proof/emitrows"))
		(import-unit F backend/baseline/proof/rowchains:F)
		(import-unit F backend/baseline/proof/branchtest:F)
		(import-unit F backend/baseline/proof/comes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))

		(theorem F blr_onBy ((I L E class)) #"(pNat I /\ pNat L) /\ pAdd (pAdd I mz) L = E -> ~ paLT E I" (proof (by lia :cert ((0 1)))))
		(theorem F blr_textGrows ((V Ls X I J class)) #"blt_text V Ls X I J -> pNat J /\ ~ paLT J I"
			`(iand ,(on 'anl 'anl 'anr) (Lsyl blr_onBy (iand (iand ,(on 'anl 'anl 'anl) (Lsyl natvNat (sylc list_lenTy ,(on 'anr 'anl) (La1i abs_byteSized)))) ,(on 'anr 'anr 'anr)))))

		(define place "In")
		(define place-set '((hJ "xSet In")))
		(define (with-text pre text) (str "(" pre #") /\ blt_text Vf Ls " text " I " place))
		(define (behind to) (list (car to) (cadr to) place))
		# the text that is given, in place of the empty one
		(define (comes next)
			(λ (st) (let ((pre (has st 'pre)))
				(next (set-all st 'pre (fst pre) 'core `(Lsyl blr_coreComes (iand (iand ,(has st 'core) ,(pth (has st 'rest) 'anl 'anl 'anl)) ,(snd pre))))))))
		(define (ended next)
			(λ (st)
				(let* ((core (has st 'core)) (to (core-of core 'to)) (is `(Lsyl blr_noText (iand ,(pth to 'anr 'anl 'anr) (iand ,(core-of core 'nat-i) ,(pth to 'anr 'anr))))) (ahead (has st 'ahead)))
					(next (set-all st 'core `(mpbid ,(apply congr (cons 'congr_bls_core (map (λ (i) (if (= i 9) is same)) (iota 0 1 18)))) ,core)
						'ahead (and ahead `(mtbird (Lsyl word_ltCongL (opsSym ,is)) ,ahead)))))))
		(define (add-emit-run F name more hyps block item to left pre text most used chain)
			(add-run F name (append more (list (string->symbol place))) (append hyps place-set) block item (behind to) left (with-text pre text) most used
				(λ (core) `(Lsyl blr_textGrows ,(snd 'anr))) (comes chain)))
		(define (add-emit-row F name more hyps block item to left pre text most bound-names head inner)
			(add-row F name (append more (list (string->symbol place))) (append hyps place-set) block item (behind to) left (with-text pre text) most bound-names head inner))
))
