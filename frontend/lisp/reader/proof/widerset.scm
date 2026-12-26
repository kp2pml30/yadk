# The records of blocks where the set of all blocks has 1 more: the blocks are pairs, though the set may have more than pairs
(define-library (frontend lisp reader proof widerset)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(prefix (only (frontend lisp reader proof closing) F) frontend/lisp/reader/proof/closing:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/widerset"))
		(import-unit F frontend/lisp/reader/proof/closing:F)

		# -- The types of the parameters are sets
		(define (tag k) `(xSetP ,(num-set k) ,(num-set 0)))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(theorem F lrlBodySet () "xSet lpd_body" (cons-set (tag 4) (cons-set (tag 5) (num-set 0))))
		(theorem F lrlIsSetC ((N M class)) "N = M -> (xSet N <-> xSet M)" (proof (by congr)))
		(theorem F lrlLambdaSet () "xSet blv_lambdaTypes" '(ax_mp tru (mpbid (Lsyl lrlIsSetC lrlBodyTypes) (La1i lrlBodySet))))
		(theorem F lrlFrameSet ((E class)) "pNat E -> xSet (blv_frameTypes (pAdd E (Tb1 u1)))" '(mpbid (Lsyl lrlIsSetC lrlRestTypes) (La1i lraRestSet)))
		(theorem F lrlFramePair ((E class) (k set)) "pNat E -> xSet (pr (blv_frameTypes (pAdd E (Tb1 u1))) k)"
			`(!! opsUse t1 lrlFrameSet (mpbird (Lsyl lrlIsSetC (sylc xPairEq (opsSym anr) ,refl)) (La1i (xSetP xSetS xSetS)))))

		# -- 1 block
		(theorem F lrlPairInC ((Z X Y class) (k set)) "Y = X -> (pr k Y e. Z <-> pr k X e. Z)" (proof (by congr)))
		(theorem F lrlSomeOf ((Z Y class) (k set) (hY "xSet Y")) "pr k Y e. Z -> lrlSome Z k" '(!! xPut w1 hY (mpbird (Lsyl lrlPairInC anr) anl)))
		(theorem F lrlPairMore ((Z X Y class) (b k set)) #"(~ lrlSome Z b /\ xSet Y) /\ pr k Y e. Z -> pr k Y e. yb_set Z b X"
			`(!! opsUse y1 (Lsyl anr anl) (mpbird (Lsyl lrlPairInC (opsSym anr)) (Lsyl (bi2i (obl_setAt xSetS xSetS)) (orrd (iand
				(Lsyl inot (exp (sylc absurd ,(downs 2 '(Lsyl anl anl)) (mpbid (Lsyl lrlSomeC anr) (Lsyl (lrlSomeOf xSetS) ,(down '(mpbird (Lsyl lrlPairInC anr) (Lsyl anr anl))))))))
				(mpbird (Lsyl lrlPairInC anr) (Lsyl anr anl))))))))
		(theorem F lrlBlockMore ((O C L Z X U V class) (b k set)) #"~ lrlSome Z b /\ blv_codeBlock O Z C L U k V -> blv_codeBlock O (yb_set Z b X) C L U k V"
			(open `(Lsyl lrlBlockIs anr) (list '(a1 k1 w1) (cases* (snd 'anr)
				`(Lsyl (!! lrlPutLambda a1 k1 w1) (iand ,(down (fst 'anr)) (iand (iand (Lsyl lrlPairMore (iand (iand ,(downs 2 'anl) (La1i (xSetP lrlLambdaSet xSetS))) ,(fst (fst 'anr)))) ,(snd (fst 'anr))) ,(snd 'anr))))
				(open 'anr (list '(e1) (let ((record (snd (fst 'anr))))
					`(Lsyl (!! lrlPutFrameOf a1 k1 w1 e1) (iand ,(downs 2 (fst 'anr)) (iand (iand
						(Lsyl lrlPairMore (iand (iand ,(downs 3 'anl) (Lsyl lrlFramePair (Lsyl lrlRecordSize ,(fst record)))) ,(fst (fst 'anr)))) ,record) ,(snd 'anr)))))))))))

		# -- All of them
		(define groups '((O Z G C L class) (b set)))
		(define tuple (λ (vs) (str "pr (pr " (car vs) " " (cadr vs) ") " (caddr vs))))
		(define claim (λ (vs) (str "(~ lrlSome Z b -> blv_codeBlocks O (yb_set Z b G) C L " (cadr vs) " " (car vs) " " (caddr vs) ")")))
		(define F (with-class F "lrlGrown" groups '(u d v) tuple '((u . d) . v) claim))
		(theorem F lrlGrownKept ((O Z G C L class) (b i u d v set) (bound z set))
			#"A. z (z es. i -> z ec. lrlGrownAll O Z G C L b) /\ pr (pr u d) v e. i -> pr (pr u d) v e. lrlGrownAll O Z G C L b"'(:steps (by decide lrlGrownAll)))
		(define put-set `(smSetSet xSetS (xSetP xSetS ,(num-set 0))))
		(theorem F lrlGrownStep ((O Z G C L class) (b i y u d v set) (bound z set))
			(str #"(A. z (z es. i -> z ec. lrlGrownAll O Z G C L b) /\ lrlBlocksEdge O Z C L i y) /\ y = pr (pr u d) v -> " (claim '("u" "d" "v")))
			(let* ((same (λ (is set)
						(let* ((parts `(xInjD (xSetP xSetS xSetS) xSetS (xSetP xSetS ,set) xSetS ,(tr (sym (snd 'anl)) is))) (first `(xInjD xSetS xSetS xSetS ,set ,(fst parts))))
							`(Lsyl lrlBlocksC (iand ,(snd first) (iand ,(fst first) ,(snd parts))))))))
				(open (snd 'anl)
					(list '(u1) `(exp (mpbird ,(down (same 'anr (num-set 0))) (Lsyl lrl_blocksNone (La1i mEqId)))))
					(list '(u1 b1 d1 v1 w1) (let ((one (fst (fst (fst 'anr)))))
						`(exp (mpbird ,(down (same (snd 'anr) put-set)) (Lsyl lrl_blocksMore (iand (iand ,(down (fst one)) (Lsyl lrlBlockMore (iand anr ,(down (snd one)))))
							(Lmpd anr ,(down `(Lsyl lrlGrownUse (Lsyl (!! lrlGrownKept z) (iand ,(fst (fst 'anl)) ,(snd (fst 'anr))))))))))))))))
		(define F (in-class F "lrlGrown" groups '(u d v) tuple claim "blv_codeBlocksRule O Z C L" 'lrlBlocksAt))
		(theorem F lrlBlocksGrown ((O C L Z X class) (b d u v set)) #"~ lrlSome Z b /\ blv_codeBlocks O Z C L d u v -> blv_codeBlocks O (yb_set Z b X) C L d u v"
			'(Lmpd anl (Lsyl lrlGrownEach anr)))
		(theorem F lrlGrownOnC ((O W C L D U V d1 u1 v1 class)) #"D = d1 /\ (U = u1 /\ V = v1) -> (blv_codeBlocks O W C L D U V <-> blv_codeBlocks O W C L d1 u1 v1)" (proof (by congr)))
		(theorem F pub lrl_blocksGrown ((O C L Z X D U V class) (b set) (bound w set) (hD "xSet D") (hU "xSet U") (hV "xSet V"))
			#"~ (E. w pr b w e. Z) /\ blv_codeBlocks O Z C L D U V -> blv_codeBlocks O (yb_set Z b X) C L D U V"
			(let ((is `(Lsyl lrlGrownOnC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))))
				`(!! opsUse d3 (La1i hD) (!! opsUse u3 (La1i hU) (!! opsUse v3 (La1i hV)
					(mpbid ,is (Lsyl lrlBlocksGrown (iand ,(fst (up 3)) (mpbird ,is ,(snd (up 3)))))))))))
))
