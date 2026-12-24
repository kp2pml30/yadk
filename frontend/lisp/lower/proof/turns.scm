# The block `return`: on in the block that the continuation names
(define-library (frontend lisp lower proof turns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(except (frontend sx baseline proof exec) F)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof blocks) block-of)
		(prefix (only (frontend lisp lower proof waits) F) frontend/lisp/lower/proof/waits:)
		(prefix (only (frontend lisp lower proof ops) F) frontend/lisp/lower/proof/ops:)
		(prefix (only (frontend lisp lower proof blocks) F) frontend/lisp/lower/proof/blocks:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/turns"))
		(import-unit F frontend/lisp/lower/proof/blocks:F)
		(import-unit F frontend/lisp/lower/proof/waits:F)
		(import-unit F frontend/lisp/lower/proof/ops:F)
		(define V 'xSetS)
		(define THREE (set-of-types (list ANY ANY ANY)))
		(define any (cons ANY `(La1i ,V)))
		(define stmt
			(flat #"((lz_storeOnce H /\ lz_storeOk H) /\ (lz_codeIn C H k mz Q /\ lz_onlyBlock C Q N)) /\
				(skv_is P N (pr lz_types3 J) /\ skr_run I T P R H M (lz_anys3 k z x) J S) ->
				skr_first I T P R H M (lz_anys3 x k z) lzb_26 S"))
		(theorem F pub lz_firstSets ((Q wff) (I T P R H M G K B class) (h #"Q /\ (xSet H /\ xSet M) -> skr_first I T P R H M G K B"))
			#"Q -> skr_first I T P R H M G K B"
			'(exp (Lmpd anr (Lsyl h (iand anl (Lsyl anl anr))))))
		(def F lz_onlyBlock ((C Q N class) (dummy q set)) wff #"A. q (pr Q q e. C -> q = N)")
		(theorem F lzOnlyAt ((C Q N class) (bound q set)) #"lz_onlyBlock C Q N -> pr Q q e. C -> q = N" (all-of '(q) 'Lid))
		(theorem F lzCodeE ((C B c class) (bound q set)) #"lz_code C B c -> E. q (pr B q e. C /\ c = yo_ofCode lz_sig q)" 'Lid)
		(theorem F lzTurns ((I T P R C H M Q N J S class) (x k z set) (bound c q set) (hN #"xSet N") (hJ #"xSet J")) stmt
			(let*
				((k26 (cadr (block-of 26))) (l5 (cadddr k26)) (l6 (cadddr l5)) (go (cadddr l6)) (args (caddr go))
					(e4 (put-word 4 '(La1i pZeroNat)(enter (list any any any)))) (e5 (cons `(5 (La1i (xSetP ,ANY ,V)) #t) e4))
					(e6 (cons (list 6 `(La1i (xSetP (xSetP ,(num 1) ,THREE) hN)) #t) e5))
					(is-n `(Lmpd ,(fst (at 3 3)) (Lsyl (!! lzOnlyAt q) ,(pth (up 3) 'anl 'anr 'anr)))))
				`(lz_firstSets ,(uses '(c) `(Lsyl (!! lzWaitCodeE c) ,(pth 'anl 'anl 'anr 'anl)) (uses '(q) '(Lsyl (!! lzCodeE q) (Lsyl anr anr))
					(cons 'skr_letFirst (cdr (run-let k26 BV64 (const-op (at 3 1) 0)
						(run-let l5 ANY `(Lsyl (lz_opSlot ,(num 2) ,(num 4) ,(num 0)) (iand (iand ,(at 3 1) ,(pth (up 3) 'anl 'anl))
								(iand (iand ,(look e4 2) ,(look e4 4)) ,(fst (at 3 2)))))
							(run-let l6 `(xSetP ,(num 1) ,THREE)
								`(Lsyl (skv_opCast ,(num 5) ,THREE) (iand ,(at 3 1) (iand (La1i hN) (mpbid (Lsyl lzAtObject (mEqTrd ,(snd (at 3 3)) (Lsyl xEq2 (Lsyl xEq2 ,is-n)))) ,(look e5 5)))))
								`(skr_jumpInd hN ,(num 6) ,(set-of-args args) ,THREE hJ (Lsyl skv_okFrom ,(args-ok e6 args)) ,(from1 'skv_argsFrom (args-are e6 args))
									,(from1 'skv_typesFrom (types-are (list any any any))) ,(look e6 6) ,(pth (up 3) 'anr 'anl) ,(pth (up 3) 'anr 'anr))))))))))))
		(theorem F pub lz_turns ((I T P R C H M Q N J S class) (x k z set) (hN #"xSet N") (hJ #"xSet J")) stmt
			'(!! lzTurns c q hN hJ))
		))
