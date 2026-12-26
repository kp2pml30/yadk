# The numbers of the blocks in the records are what the simulation asks of the codes
(define-library (backend baseline proof codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(backend object proof tac)
		(prefix (only (backend baseline proof records) F) backend/baseline/proof/records:)
		(prefix (only (frontend lisp lower proof entries) F) frontend/lisp/lower/proof/entries:)
		(prefix (only (frontend lisp lower proof turns) F) frontend/lisp/lower/proof/turns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/codes"))
		(import-unit F backend/baseline/proof/records:F)
		(import-unit F frontend/lisp/lower/proof/entries:F)
		(import-unit F frontend/lisp/lower/proof/turns:F)
		(define str string-append)
		(define S 'xSetS)
		(define body-set (tset '(2 . b)))
		(define rest-set (tset '(0 . (b . t))))

		(define runtime-is #"(M = lz_atEnd /\ K = lz_finishBlock \/ (M = lz_atRun /\ K = lz_runBlock \/ M = lz_atThen /\ K = lz_thenBlock))")
		(def F local blz_codeRest ((W M B class) (dummy t set)) wff #"E. t (M = lz_ofBlock B t /\ lz_hasRest W B t)")
		(def F local blz_numbered ((W M B class)) wff #"M = lz_ofBody B /\ lz_hasBody W B \/ blz_codeRest W M B")
		(def F blz_numberAt ((W N M K class) (dummy b t set)) wff
			(str runtime-is #" \/ E. b (pr b K e. N /\ (M = lz_ofBody b /\ lz_hasBody W b \/ E. t (M = lz_ofBlock b t /\ lz_hasRest W b t)))"))
		(def F blz_codes ((W N class) (dummy m k set)) class #"relationClass m k (blz_numberAt W N m k)")
		(theorem F blz_numberAtC ((W N A B C D class)) #"A = C /\ B = D -> (blz_numberAt W N A B <-> blz_numberAt W N C D)" (proof (by congr)))
		(theorem F blz_codesAt ((W N class) (m k set)) #"pr m k e. blz_codes W N <-> blz_numberAt W N m k"
			(named '(ax_mp (!! relationAt a b (exp (Lsyl blz_numberAtC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))) (ax_mp (ax_mp xEdge bicom) bitr))))
		(theorem F blz_codesIn ((W N M K class) (hm #"xSet M") (hk #"xSet K")) #"pr M K e. blz_codes W N <-> blz_numberAt W N M K"
			(named `(ax_mp tru (!! opsUse m (La1i hm) (!! opsUse k (La1i hk)
				(bitrd (bicomd (Lsyl lzcPairC (iand ,(at 2 1) ,(at 2 2)))) (bitrd (La1i blz_codesAt) (Lsyl blz_numberAtC (iand ,(at 2 1) ,(at 2 2))))))))))

		# --What an entry tells
		(theorem F blz_numberInC ((A B K N class)) "A = B -> (pr A K e. N <-> pr B K e. N)" (proof (by congr)))
		(define row '(:steps (by decide lz_hasBody lz_hasRest (same lzcBodyC lzcRestC))))
		(theorem F blz_endRow ((W N class) (q set)) "blz_numberAt W N lz_atEnd q -> q = lz_finishBlock" row)
		(theorem F blz_runRow ((W N class) (q set)) "blz_numberAt W N lz_atRun q -> q = lz_runBlock" row)
		(theorem F blz_thenRow ((W N class) (q set)) "blz_numberAt W N lz_atThen q -> q = lz_thenBlock" row)
		(theorem F blz_bodyRow ((W N class) (b q set)) #"blz_numberAt W N (lz_ofBody b) q -> pr b q e. N /\ lz_hasBody W b" row)
		(theorem F blz_restRow ((W N class) (b t q set)) #"blz_numberAt W N (lz_ofBlock b t) q -> pr b q e. N /\ lz_hasRest W b t" row)

		# --The entries
		(theorem F blz_numberedC ((W M A B class)) "A = B -> (blz_numbered W M A <-> blz_numbered W M B)" (proof (by congr)))
		(theorem F blz_restC ((B S T class)) "S = T -> lz_ofBlock B S = lz_ofBlock B T" (proof (by congr)))
		(theorem F blz_numberOf ((W N M class) (b q set) (bound b1 set)) #"pr b q e. N /\ blz_numbered W M b -> blz_numberAt W N M q"
			(named `(orrd (!! xPut b1 ,S (iand (mpbird (Lsyl blz_numberInC anr) (Lsyl anl anl)) (mpbird (Lsyl blz_numberedC anr) (Lsyl anr anl)))))))
		(theorem F blz_restOf ((W class) (b t set) (bound t1 set)) "lz_hasRest W b t -> blz_numbered W (lz_ofBlock b t) b"
			(named `(orrd (!! xPut t1 ,S (iand (opsSym (Lsyl blz_restC anr)) (mpbird (Lsyl lzcRestC (iand ,same anr)) anl))))))
		(theorem F pub blz_codesBody ((W N class) (b q set)) #"pr (lz_ofBody b) q e. blz_codes W N <-> pr b q e. N /\ lz_hasBody W b"
			(named `(ax_mp (ibii blz_bodyRow (Lsyl (!! blz_numberOf b1) (iand anl (orld (iand ,same anr))))) (ax_mp (blz_codesIn ,body-set ,S) bitr))))
		(theorem F pub blz_codesRest ((W N class) (b t q set)) #"pr (lz_ofBlock b t) q e. blz_codes W N <-> pr b q e. N /\ lz_hasRest W b t"
			(named `(ax_mp (ibii blz_restRow (Lsyl (!! blz_numberOf b1) (iand anl (Lsyl (!! blz_restOf t1) anr)))) (ax_mp (blz_codesIn ,rest-set ,S) bitr))))

		# --All that the simulation asks
		# the entry M of the runtime is at K alone, IN is the place of this in the def
		(define (fixed row m k in)
			`(ibida (Lsyl ,row (Lsyl (bi1i (blz_codesIn ,(tset m) ,S)) anr)) (mpbird (Lsyl lzcPairC (iand ,same anr)) (La1i (ax_mp ,in (bi2i (blz_codesIn ,(tset m) ,(tset k))))))))
		(define eqs '(iani mEqId mEqId))
		(theorem F blz_codesFixed ((W N class)) "lz_codesOf (blz_codes W N)"
			(named `(!! ax_gen q (ax_mp tru (iand ,(fixed 'blz_endRow '(1 . 0) 5 `(ax_mp (ax_mp ,eqs orl) orl))
				(iand ,(fixed 'blz_runRow '(1 . 1) 31 `(ax_mp (ax_mp (ax_mp ,eqs orl) orr) orl)) ,(fixed 'blz_thenRow '(1 . 2) 35 `(ax_mp (ax_mp (ax_mp ,eqs orr) orr) orl))))))))
		(theorem F pub blz_codesEntered ((W N class)) "lz_entered (blz_codes W N) W"
			(named '(ax_mp (iani (!! ax_gen b (!! ax_gen q (Lsyl anr (bi1i blz_codesBody)))) (!! ax_gen b (!! ax_gen t (!! ax_gen q (Lsyl anr (bi1i blz_codesRest)))))) (!! lzcEnteredOf b t q k))))
		(theorem F pub blz_codesLinked ((W N Y L class)) #"lz_namesOf Y /\ lz_slotsOf L -> lz_linked Y (blz_codes W N) L"
			'(iand (La1i (iani blz_codesFixed (ax_mp blz_codesEntered lz_enteredNumbered))) Lid))
		(theorem F blz_numbersOne ((W N K class) (bound b q k set)) #"blv_numbers W N K -> pr b q e. N /\ pr b k e. N -> q = k"
			(named `(Lsyl (!! eal k) (Lsyl (!! eal q) (Lsyl (!! eal b) ,(pth 'anl 'anr))))))
		(theorem F blz_numberOne ((W N K class) (b q r set) (bound b1 q1 k1 set)) #"blv_numbers W N K /\ (pr b q e. N /\ pr b r e. N) -> q = r"
			(let ((in (λ (i p) `(mpbird (Lsyl lzcPairC (iand ,(at 3 1) ,(at 3 i))) (Lsyl ,p ,(up 3))))))
				`(!! opsUse b1 (La1i ,S) (!! opsUse q1 (La1i ,S) (!! opsUse k1 (La1i ,S)
					(mEqTrd (opsSym ,(at 3 2)) (mEqTrd (Lmpd (iand ,(in 2 (pth 'anr 'anl)) ,(in 3 (pth 'anr 'anr))) (Lsyl (!! blz_numbersOne b1 q1 k1) (Lsyl anl ,(up 3)))) ,(at 3 3))))))))
		(theorem F pub blz_codesOnly ((W N K class) (b t q set)) #"blv_numbers W N K /\ pr (lz_ofBlock b t) q e. blz_codes W N -> lz_onlyBlock (blz_codes W N) (lz_ofBlock b t) q"
			(let ((number (λ (p) (fst `(Lsyl (bi1i blz_codesRest) ,p)))))
				(named `(!! iald r (exp (Lsyl (!! blz_numberOne b1 q1 k1) (iand (Lsyl anl anl) (iand ,(number 'anr) ,(number '(Lsyl anr anl))))))))))
	))
