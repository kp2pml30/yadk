# The ops of values and objects, each with its 1 outcome
(define-library (frontend sx baseline proof values)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof words) F) frontend/sx/baseline/proof/words:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/values"))
		(import-unit F frontend/sx/baseline/proof/words:F)
		(define V 'xSetS)
		(def F skv_obj ((H O R B S D class)) wff
			#"(xSet O /\ ((xSet R /\ xSet B) /\ (xSet S /\ xSet D))) /\ skv_is H O (yo_object yo_refKind R B S D)")
		(define ANY `(xSetP ,(num 2) ,(num 0)))
		(define BV64 `(xSetP ,(num 0) ,(num 64)))

		(theorem F skvOpI ((Q wff) (P F H M G V O N class) (bound v i n e set) (is #"Q -> xSet V /\ (xSet O /\ xSet N)")
				(do #"Q -> yo_op P F H M G V O N mz") (only #"Q /\ yo_op P F H M G v i n e -> (v = V /\ i = O) /\ (n = N /\ e = mz)"))
			#"Q -> skv_op P F H M G V O N"
			'(iand is (iand do (!! iald v @ !! iald i @ !! iald n @ !! iald e @ exp only))))
		# an op that gives a value and leaves store and memory, by STEP and by the inversion INV of it, whose P /\ (i = H /\ (n = M /\
		# e = mz)) has bound names, so that it is in no context; V proves from P that v is the value
		(define (value-op v-set step inv v)
			(let ((r `(Lsyl ,inv anr)))
				`(!! skvOpI v i n e (iand (La1i ,v-set) anl) ,step (iand (iand ,(v (fst r)) ,(fst (snd r))) ,(snd (snd r))))))
		(theorem F skvConstS ((P H M G class) (k x set) (bound v i n e set))
			#"(xSet H /\ xSet M) /\ yb_bits k x -> skv_op P (yb_const k x) H M G (pr (yb_bv k) x) H M"
			(value-op `(xSetP (xSetP ,(num 0) ,V) ,V) `(Lsyl (obp_opConst ,V ,V) anr) 'obp_opConstE snd))
		(define (at-names specs whole goal small)
			(with-sets specs (λ (d lf rl eq) (lf goal `(Lsyl ,small ,(rl whole (up d)))))))
		(theorem F pub skv_opConst ((P H M G N X class) (hN #"xSet N"))
			#"(xSet H /\ xSet M) /\ yb_bits N X -> skv_op P (yb_const N X) H M G (pr (yb_bv N) X) H M"
			(at-names `((k (La1i hN)) (x (Lsyl abpD_natSet ,(pth 'anr 'anr 'anl))))
				'(and (and (xSet H) (xSet M)) (yb_bits k x)) '(skv_op P (yb_const k x) H M G (pr (yb_bv k) x) H M) '(!! skvConstS v i n e)))
		(theorem F skvAddrS ((P H M G class) (b s k set) (bound v i n e s1 k1 set))
			#"(xSet H /\ xSet M) /\ skv_is P b (pr s k) -> skv_op P (yb_addr b) H M G (pr (yb_code s) b) H M"
			(value-op `(xSetP (xSetP ,(num 1) ,V) ,V) `(Lsyl (obp_opAddr ,V ,V ,V) (Lsyl skv_val anr)) '(!! obp_opAddrE s1 k1)
				(λ (p) (uses '(s1 k1) p
					`(mEqTrd ,(snd 'anr) (Lsyl xEq1 (Lsyl xEq2 ,(fst `(Lsyl (skvTyped ,V ,V ,V ,V) (iand ,(snd (up 2)) ,(fst 'anr)))))))))))
		(theorem F pub skv_opAddr ((P H M G B S K class) (hB #"xSet B") (hS #"xSet S") (hK #"xSet K"))
			#"(xSet H /\ xSet M) /\ skv_is P B (pr S K) -> skv_op P (yb_addr B) H M G (pr (yb_code S) B) H M"
			(at-names '((b (La1i hB)) (s (La1i hS)) (k (La1i hK)))
				'(and (and (xSet H) (xSet M)) (skv_is P b (pr s k))) '(skv_op P (yb_addr b) H M G (pr (yb_code s) b) H M) '(!! skvAddrS v i n e s1 k1)))

		(define (inj a b c d e) `(xInjD ,a ,b ,c ,d ,e))
		(define CODE (pS (num 0) V V))
		(theorem F skvCastS ((P H M G class) (a s b set) (bound v i n e b1 set))
			#"(xSet H /\ xSet M) /\ skv_is G a (pr yo_any (yo_ofCode s b)) -> skv_op P (yo_cast s a) H M G (pr (yb_code s) b) H M"
			(value-op `(xSetP (xSetP ,(num 1) ,V) ,V) `(Lsyl (obp_opCast ,V ,V ,V) (Lsyl skv_val anr)) '(!! obp_opCastE b1)
				(λ (p) (uses '(b1) p
					`(mEqTrd ,(snd 'anr) (Lsyl xEq2 ,(snd (inj V V V V (snd (inj (num 0) `(xSetP ,V ,V) (num 0) `(xSetP ,V ,V)
						(snd `(Lsyl (skvTyped ,ANY ,CODE ,ANY ,CODE) (iand ,(snd (up 2)) ,(fst 'anr))))))))))))))
		(theorem F pub skv_opCast ((P H M G A S B class) (hA #"xSet A") (hS #"xSet S"))
			#"(xSet H /\ xSet M) /\ (xSet B /\ skv_is G A (pr yo_any (yo_ofCode S B))) -> skv_op P (yo_cast S A) H M G (pr (yb_code S) B) H M"
			(with-sets `((a (La1i hA)) (s (La1i hS)) (b ,(pth 'anr 'anl)))
				(λ (d lf rl eq) (lf '(skv_op P (yo_cast s a) H M G (pr (yb_code s) b) H M)
					`(Lsyl (!! skvCastS v i n e b1)
						(iand ,(fst (up d)) ,(rl '(skv_is G a (pr yo_any (yo_ofCode s b))) (pth (up d) 'anr 'anr))))))))

		# An object known to be at o is the one found there
		(define OBJ `(xSetP ,(num 1) ,V))
		(define OBJECT (pS V V V V V))
		(define REF (pS (num 1) V V V V))
		(theorem F skvObjSame ((H class) (o r b s d o1 k1 r1 b1 s1 d1 set))
			#"skv_is H o (yo_object yo_refKind r b s d) /\ (o1 = o /\ yo_has H o1 k1 r1 b1 s1 d1) -> (k1 = yo_refKind /\ r1 = r) /\ (b1 = b /\ (s1 = s /\ d1 = d))"
			`(!! opsUse w (La1i ,OBJECT)
				,(let* ((q (inj V (pS V V V V) (num 1) (pS V V V V)
									`(mEqTrd (opsSym anr) (Lsyl skv_only (iand ,(fst 'anl)
										(mpbird (Lsyl skrElL (sylc xPairEq (opsSym ,(pth 'anl 'anr 'anl)) anr)) ,(pth 'anl 'anr 'anr)))))))
						(q2 (inj V (pS V V V) V (pS V V V) (snd q))) (q3 (inj V (pS V V) V (pS V V) (snd q2))) (q4 (inj V V V V (snd q3))))
					`(iand (iand ,(fst q) ,(fst q2)) (iand ,(fst q3) (iand ,(fst q4) ,(snd q4)))))))
		(theorem F skvReadSlotS ((P H M G class) (a j o r b s d w x set) (bound v i n e o1 k1 r1 b1 s1 d1 p1 x1 set))
			#"(xSet H /\ xSet M) /\ ((skv_is G a (pr yo_any (yo_ofObj o)) /\ skv_is H o (yo_object yo_refKind r b s d)) /\ ((skv_is G j (pr (yb_bv u40) w) /\ paLT w r) /\ skv_is s w x)) -> skv_op P (yo_readSlot a j) H M G (pr yo_any x) H M"
			(value-op `(xSetP ,ANY ,V)
				`(Lsyl (obp_opReadSlot ,V ,V ,V ,V ,V ,V ,V ,V ,V) (iand
					(iand (Lsyl skv_val ,(pth 'anr 'anl 'anl)) (Lsyl skv_val ,(pth 'anr 'anl 'anr)))
					(iand (Lsyl skv_val ,(pth 'anr 'anr 'anl 'anl)) (iand ,(pth 'anr 'anr 'anl 'anr) (Lsyl skv_val ,(pth 'anr 'anr 'anr))))))
				'(!! obp_opReadSlotE o1 k1 r1 b1 s1 d1 p1 x1)
				(λ (p) (uses '(o1 k1 r1 b1 s1 d1 p1 x1) p
					(let ((known (snd (up 2))))
						(note `(Lsyl skvObjSame (iand ,(pth known 'anl 'anr)
								(iand ,(snd (inj (num 1) V (num 1) V
										(snd `(Lsyl (skvTyped ,ANY ,OBJ ,ANY ,OBJ) (iand ,(pth known 'anl 'anl) ,(fst (fst 'anr)))))))
									,(snd (fst 'anr)))))
							(renamed
								`((s1 . ,(pth 'anr 'anr 'anr 'anl))
									(p1 . ,(snd `(Lsyl (skvTyped ,BV64 ,V ,BV64 ,V) (iand ,(pth (snd (up 3)) 'anr 'anl 'anl) ,(pth (at 2 1) 'anr 'anl))))))
								(λ (lf rl eq)
									`(mEqTrd ,(pth (at 2 1) 'anr 'anr 'anr) (Lsyl xEq2 (Lsyl skv_only (iand ,(pth (snd (up 3)) 'anr 'anr)
										,(lf '(wcel (pr p1 x1) s1) (pth (at 2 1) 'anr 'anr 'anl 'anr))))))))))))))
		(theorem F pub skv_opReadSlot ((P H M G A I O R B S D W X class) (hA #"xSet A") (hI #"xSet I"))
			#"(xSet H /\ xSet M) /\ ((skv_is G A (pr yo_any (yo_ofObj O)) /\ skv_obj H O R B S D) /\ ((skv_is G I (pr (yb_bv u40) W) /\ paLT W R) /\ (xSet W /\ skv_is S W X))) -> skv_op P (yo_readSlot A I) H M G (pr yo_any X) H M"
			(let ((obj (pth 'anr 'anl 'anr)))
				(with-sets `((a (La1i hA)) (j (La1i hI)) (o ,(pth obj 'anl 'anl)) (r ,(pth obj 'anl 'anr 'anl 'anl)) (b ,(pth obj 'anl 'anr 'anl 'anr))
						(s ,(pth obj 'anl 'anr 'anr 'anl)) (d ,(pth obj 'anl 'anr 'anr 'anr)) (w ,(pth 'anr 'anr 'anr 'anl))
						(x (Lsyl skv_set ,(pth 'anr 'anr 'anr 'anr))))
					(λ (n lf rl eq) (let ((c (snd (up n))))
						(lf '(skv_op P (yo_readSlot a j) H M G (pr yo_any x) H M)
							`(Lsyl (!! skvReadSlotS v i n e o1 k1 r1 b1 s1 d1 p1 x1) (iand ,(fst (up n)) (iand
								(iand ,(rl '(skv_is G a (pr yo_any (yo_ofObj o))) (pth c 'anl 'anl)) ,(rl '(skv_is H o (yo_object yo_refKind r b s d)) (pth c 'anl 'anr 'anr)))
								(iand (iand ,(rl '(skv_is G j (pr (yb_bv u40) w)) (pth c 'anr 'anl 'anl)) ,(rl '(paLT w r) (pth c 'anr 'anl 'anr)))
									,(rl '(skv_is s w x) (pth c 'anr 'anr 'anr))))))))))))
))
