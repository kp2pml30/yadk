# Names that live on while others are bound, for the walks of walk.scm that ask for it: 1 proof for all lets of a piece
(define-library (backend baseline proof startkeeps)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/startkeeps"))
		(import-unit F backend/baseline/proof/steps:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define kept "A. a A. w ((pNat a /\\ paLT a K) -> pr a w e. G -> pr a w e. H)")
		(define (kept-at a w p) `(Lsyl (!! eal ,w) (Lsyl (!! eal ,a) (Lsyl (!! blm_keepsAll ,a ,w) ,p))))

		# H has all names below K as G has them
		(def F blm_keeps ((K G H class) (dummy a w set)) wff kept)
		(theorem F blm_keepsAll ((K G H class) (bound a w set)) (string-append "blm_keeps K G H -> " kept) (named 'Lid))
		(theorem F blm_keepsIs ((K G H class) (bound a w set)) (string-append kept " -> blm_keeps K G H") (named 'Lid))
		(theorem F blm_keepsSelf ((K G class) (bound a w set)) "T. -> blm_keeps K G G" (named '(Lsyl (!! blm_keepsIs a w) (!! iald a (!! iald w (La1i (La1i Lid)))))))
		(theorem F blm_keepsOther ((A X K class)) #"paLT A K /\ ~ paLT X K -> ~ A = X"
			`(casesd (exp (sylc absurd ,(on 'anl 'anr) (mpbid (Lsyl word_ltCongL anr) ,(on 'anl 'anl)))) (exp anr)))
		(theorem F blm_keepsSet ((K G H X V class) (bound a w set)) #"blm_keeps K G H /\ ~ paLT X K -> blm_keeps K G (yb_set H X V)"
			(named `(Lsyl (!! blm_keepsIs a w) (!! iald a (!! iald w (exp (exp (Lsyl (bi2i (obl_setAt xSetS xSetS)) (orrd (iand
				(Lsyl blm_keepsOther (iand ,(on 'anl 'anr 'anr) ,(on 'anl 'anl 'anr)))
				(Lmpd anr (Lmpd ,(on 'anl 'anr) ,(kept-at 'a 'w (on 'anl 'anl 'anl))))))))))))))
		(theorem F blm_keepsOne ((K G H class) (bound a w set)) #"blm_keeps K G H /\ (pNat a /\ paLT a K) -> pr a w e. G -> pr a w e. H"
			(named `(Lmpd anr ,(kept-at 'a 'w 'anl))))
		(theorem F blm_keepsAt ((K G H A W class) (hA "xSet A") (hW "xSet W")) #"blm_keeps K G H /\ (pNat A /\ paLT A K) -> pr A W e. G -> pr A W e. H"
			(of-names '((a hA) (w hW)) '(imp (and (blm_keeps K G H) (and (pNat a) (paLT a K))) (imp (wcel (pr a w) G) (wcel (pr a w) H))) '(!! blm_keepsOne a w)))
))
