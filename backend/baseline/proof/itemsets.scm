# The spans where the words of an item may be are a set, and the item at work from its place and these
(define-library (backend baseline proof itemsets)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend baseline proof items) wits)
		(prefix (only (logic bytes sets) F) logic/bytes/sets:)
		(prefix (only (logic nat peano logic ind) F) logic/nat/peano/logic/ind:)
		(prefix (only (backend baseline proof shapes) F) backend/baseline/proof/shapes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/itemsets"))
		(import-unit F backend/baseline/proof/shapes:F)
		(import-unit F logic/bytes/sets:F)
		(import-unit F logic/nat/peano/logic/ind:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# --A relation between numbers is a set
		(theorem F blr_finite ((t set) (bound n set)) "pNat t -> finiteNat t" '(!! eex n (mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl)))
		(define (counted v side) `(mpbird (Lsyl (!! omegaFinite ,v) (Lsyl om anl)) (Lsyl (!! blr_finite n) ,(on 'anr 'anr side))))
		(theorem F blr_pairIn ((bound t x y n set) (G (wff t)) (O P Q set) (om "G -> zOmega O") (pp "G -> iPowerBound O P") (pq "G -> iPowerBound P Q") (hm #"G -> E. x E. y (zOp x y t /\ (pNat x /\ pNat y))")) "G -> t es. Q"
			`(Lmpd hm (!! opsElim x (!! opsElim y (exp (Lmpd ,(on 'anr 'anl) (bsOp (Lsyl pp anl) (Lsyl pq anl) ,(counted 'x 'anl) ,(counted 'y 'anr))))))))
		(theorem F blr_spansSet ((R class) (bound s t o p q x y n set) (h #"t ec. R -> E. x E. y (zOp x y t /\ (pNat x /\ pNat y))")) "T. -> E. s s = R"
			`(Lmpd (La1i (!! omegaExists o)) (!! opsElim o (exp (Lmpd (La1i (!! powerBound p)) (!! opsElim p (exp (Lmpd (La1i (!! powerBound q)) (!! opsElim q (exp
				(Lsyl (!! bsSep s t) (!! iald t (exp (!! blr_pairIn t x y n ,(on 'anl 'anl 'anl 'anr) ,(on 'anl 'anl 'anr) ,(on 'anl 'anr) (Lsyl h anr)))))))))))))))
		(define spans-set `(ax_mp tru (!! blr_spansSet s t o p q x y n (Lsyl (!! eximi x (!! eximi y (iand anl ,(on 'anr 'anl)))) (bi1i relationBit)))))
		(theorem F pub blr_apartSet ((A P S class)) "xSet (blr_apart A P S)" (named spans-set))
		(theorem F pub blr_outsideSet ((A S class)) "xSet (blr_outside A S)" (named spans-set))

		# --The item at work
		(define F (congr-lemmas F '((blt_work 6 #t))))
		(define (placed p t) (str "(mem_raw_loadRel M (pAdd A blf_item) u8 " p #" /\ blm_far (blr_behind A S) " t #") /\ blt_work M " t " " p " Fi E X"))
		(theorem F blr_itemC ((M A S Fi E X P T class) (p t set)) (str #"p = P /\ t = T -> (" (placed "p" "t") " <-> " (placed "P" "T") ")") (proof (by congr)))
		(theorem F blr_itemSet ((M A S Fi E X class) (bound p t set)) (str (placed "p" "t") " -> blr_item M A S Fi E X") (named (ex '(p t) 'Lid)))
		(theorem F pub blr_itemOf ((M A S Fi E X P T class) (hP "xSet P") (hT "xSet T")) (str (placed "P" "T") " -> blr_item M A S Fi E X")
			(named `(ax_mp tru ,(wits '((p hP) (t hT)) `(mpbid (imeqd (Lsyl blr_itemC (iand ,(at 2 1) ,(at 2 2))) (La1i Lbiid)) (La1i (!! blr_itemSet p t)))))))
))
