# The words that the ways of aluwalks.scm read, proved in a run from what it knows of the item's names and of its width
#
# NAME is a proof of `blt_isName`, WIDTH of `blt_isWidth N`, and LESS of `sx_isNat Nn /\ (pNat Nm /\ pAdd (ms mz) Nm = N)`
#   (with-item STATE WORDS)                WORDS and that of the item's place
#   (name-words STATE Q FIELD V NAME)      those of `name-items`
#   (sub-words STATE LESS WIDTH)           those of `width-items`
#   (place-words STATE NAME PLACE)         those of `wide-items` without the bound of Nw; PLACE proves (place-of Y W), the place of the name Y with the width W
#   (below-reg STATE)                      that the register that `take` gave is below 16
(define-library (backend baseline proof letwords)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend baseline proof ways) below-word)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof fetches) reg-nat)
		(only (backend baseline proof chains) has)
		(only (backend baseline proof rowchains) item-at item-proofs)
		(only (backend baseline proof letrows) next-reg)
		(prefix (only (backend baseline proof knownsinks) F) backend/baseline/proof/knownsinks:)
		(prefix (only (backend baseline proof letrows) F) backend/baseline/proof/letrows:))
	(export F with-item name-words sub-words place-words place-of below-reg width-below width-65)
	(begin
		(define F (unit "backend/baseline/proof/letwords"))
		(import-unit F backend/baseline/proof/knownsinks:F)
		(import-unit F backend/baseline/proof/letrows:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		(theorem F blr_widthPos ((J N class)) #"pNat J /\ pAdd (ms mz) J = N -> paLT mz N" (proof (by lia :cert ((0 1)))))
		(theorem F pub blr_widthUpTo ((J N class)) #"(pNat J /\ pAdd (ms mz) J = N) /\ blt_isWidth N -> paLT mz N /\ (paLT N u40 \/ N = u40)"
			`(iand (Lsyl blr_widthPos anl) (Lmpd (Lsyl blr_twoSides (iand (iand (La1i ,(bkM-nat 64)) ,(on 'anr 'anl 'anl)) ,(on 'anr 'anr))) (eord (exp (orrd anr)) (exp (orld anr))))))

		(define (sides width) `(iand ,(pth width 'anl 'anl) ,(snd width)))
		(define (width-65 width) `(Lsyl blr_width65 ,(sides width)))
		(define (width-below width) `(Lsyl blr_width256 ,(sides width)))
		(define (below-reg st) `(iand ,(reg-nat (next-reg st)) (Lsyl anr ,(next-reg st))))
		(define (with-item st words) (cons (cons '(load A "item") (item-at st)) words))
		(define (name-words st q field v name) (append (item-proofs st q field) (list (cons `(below ,v 4096) (snd name)) (cons `(fact (ltu ,v 4096)) (snd (snd name))))))
		(define (sub-words st less width)
			(let* ((nats `(iand (iand (iand ,(pth less 'anr 'anl) ,(pth width 'anl 'anl)) ,(pth less 'anr 'anr)) ,(snd width))) (last `(Lsyl blr_widthLess ,nats)))
				(append (item-proofs st 'Qn "n") (list (cons '(below Nw) (width-65 width)) (cons '(below Nm) last) (cons '(fact (ltu Nm 64)) (snd last))
					(cons '(fact (sub Nw 1)) `(iand (Lsyl blr_widthSum ,nats) (iand ,(below-word 65 (width-65 width)) ,(below-word 64 last))))))))
		(define (place-of y w)
			(foldr str "" (list #"((pNat T /\ paLT T u100) /\ mem_raw_loadRel M (blk_name A (natv " y ")) u8 (pAdd T (pAdd (pMul u100 " w ") (pMul u10000 G))))")))
		(define (place-words st name place)
			(let ((at `(iand ,(has st 'area) ,(snd name))))
				(list (cons '(below T 256) (fst place)) (cons '(below G) (core-of (has st 'core) 'gen-below)) (cons '(name Y Q) `(Lsyl blr_nameSum ,at)) (cons '(base Q) `(Lsyl blr_nameArea ,at)) (cons '(load Q 0) (snd place)))))
))
