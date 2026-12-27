# The layout that is to be proved gives each block an address of its own
(define-library (backend baseline proof waitlayout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (bootstrap sx lib context) tr sym)
		(backend object proof tac)
		(only (backend baseline proof items) wits)
		(prefix (only (backend baseline proof whole) F) backend/baseline/proof/whole:)
		(prefix (only (backend baseline proof refined) F) backend/baseline/proof/refined:)
		(prefix (only (backend baseline proof waitprices) F) backend/baseline/proof/waitprices:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/waitlayout"))
		(import-unit F backend/baseline/proof/whole:F)
		(import-unit F backend/baseline/proof/refined:F)
		(import-unit F backend/baseline/proof/waitprices:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define Z0 (num 0))
		(define (from k . steps) (apply pth (cons (up k) steps)))
		(define (with x e body) `(Lmpd ,e (!! opsElim ,x (exp ,body))))

		# --The blocks below Nb are those of X
		(define (numbered b) (str "((pNat " b #" /\ paLT " b " Nb) <-> E. c pr " b " c e. X)"))
		(def F local bcn_numbered ((X Nb class) (dummy b c set)) wff (str "A. b " (numbered "b")))
		(theorem F bcn_numberedC ((X Nb class) (b k set) (bound c set)) (str "b = k -> (" (numbered "b") " <-> " (numbered "k") ")") '(:steps (by congr)))
		(theorem F bcn_numberedAll ((X Nb class) (bound b c set)) (str "bcn_numbered X Nb -> A. b " (numbered "b")) (named 'Lid))
		(theorem F bcn_numberedAt ((X Nb class) (k set) (bound c set)) (str #"bcn_numbered X Nb /\ (pNat k /\ paLT k Nb) -> E. c pr k c e. X")
			(named (wits `((b1 ,S)) `(Lmpd ,(from 1 'anr) (Lsyl bi1 (mpbid (Lsyl (!! bcn_numberedC c) anr) (Lsyl (!! eal b1) (Lsyl (!! bcn_numberedAll b1 c) ,(from 1 'anl)))))))))

		# --1 home, 1 block
		(theorem F bcn_homeC ((Ls Y Z W X class)) #"Y = Z /\ W = X -> (blt_home Ls Y W <-> blt_home Ls Z X)" (proof (by congr)))
		(theorem F bcn_homeOf ((Ls X class) (l c set)) "blt_address Ls l X -> blt_home Ls (pr l c) X"
			(named `(!! xPut o1 ,S (!! xPut u1 ,S (iand (sylc xPairEq (opsSym ,(at 2 1)) (opsSym ,(at 2 2))) (mpbird (Lsyl blt_addressC ,(at 2 1)) ,(up 2)))))))
		(theorem F bcn_apartOne ((Ls X class) (l m c d x set))
			#"(blt_apart Ls X /\ (pr l c e. X /\ pr m d e. X)) /\ (blt_address Ls l x /\ blt_address Ls m x) -> l = m"
			(let* ((pair `(La1i (xSetP ,S ,S))) (in (λ (i side) `(sylc xElL (opsSym ,(at 3 i)) ,(from 3 'anl 'anr side)))) (home (λ (i side) `(mpbird (Lsyl bcn_homeC (iand ,(at 3 i) ,(at 3 3))) (Lsyl bcn_homeOf ,(from 3 'anr side))))))
				(named `(!! opsUse y1 ,pair (!! opsUse z1 ,pair (!! opsUse w1 (La1i ,S) ,(fst `(xInjD ,S ,S ,S ,S ,(tr (sym (at 3 1))
					`(Lsyl (!! blt_apartAt y1 z1 w1) (iand ,(from 3 'anl 'anl) (iand (iand ,(in 1 'anl) ,(in 2 'anr))
						(iand ,(home 1 'anl) ,(home 2 'anr)))))
					(at 3 2))))))))))
		(theorem F bcn_aloneFrom ((Ls X Nb class)) #"blt_apart Ls X /\ bcn_numbered X Nb -> bcn_alone Ls Nb"
			(named `(!! iald l (!! iald m (!! iald x (exp
				,(with 'c1 `(Lsyl (!! bcn_numberedAt c1) (iand ,(on 'anl 'anr) ,(on 'anr 'anl 'anl)))
					(with 'd1 `(Lsyl (!! bcn_numberedAt d1) (iand ,(from 1 'anl 'anr) ,(from 1 'anr 'anl 'anr)))
						`(Lsyl bcn_apartOne (iand (iand ,(from 2 'anl 'anl) (iand ,(from 1 'anr) anr)) ,(from 2 'anr 'anr)))))))))))

		(theorem F bcn_startIs ((F class)) "F = pr blc_op_start mz -> blt_isStart F" (named `(!! xPut t ,Z0 ,(tr 'anl `(sylc xPairEq ,same (opsSym anr))))))
		(theorem F pub bcn_layoutAlone ((N Nb Rr En Y Co Cc Cb Ct Cw R X J L V T class) (hV "xSet V") (hX "xSet X") (hJ "xSet J")) "blt_layout N Nb Rr En Y Co Cc Cb Ct Cw R X J L V T -> bcn_alone L Nb"
			(let* ((start (pS S Z0 Z0)) (lies `(Lsyl (blt_shownBlocks ,Z0 (blt_pairSet ,Z0) (blt_pairSet ,start) (xSetN ,(nat #xBA)) hX ,Z0 hJ)
						(Lsyl anl (Lmpd (Lsyl bcn_startIs anr) (Lsyl (!! eal f1) ,(from 1 'anr)))))))
				(named `(!! opsUse f1 (La1i (xSetP (xSetN ,(nat 80)) ,Z0)) ,(with 'b1 `(Lsyl (!! blt_fitsOf b1) ,(from 1 'anl 'anr 'anl))
					`(Lsyl bcn_aloneFrom (iand
						(Lsyl anr (Lsyl anr (Lsyl anl (Lsyl blt_laidOut (iand (iand ,(from 2 'anl 'anl) (La1i hV)) (iand anr (Lsyl ,lies anl)))))))
						,(from 2 'anl 'anr 'anr 'anl))))))))
))
