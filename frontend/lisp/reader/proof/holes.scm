# Records with holes: a constant's op is written before its slot is known. What the memory says is said of all memories that have it filled
(define-library (frontend lisp reader proof holes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp reader proof carried) F) frontend/lisp/reader/proof/carried:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/holes"))
		(import-unit F frontend/lisp/reader/proof/carried:F)
		(define hole "(pAdd p (pMul u8 u4)) u8")
		(def F lrl_apart ((A K B N class)) wff #"~ paLT A (pAdd B N) \/ ~ paLT B (pAdd A K)")
		(def F lrl_span ((I J A K class)) wff #"((pNat I /\ pNat J) /\ (pNat A /\ pNat K)) /\ (~ paLT A I /\ ~ paLT J (pAdd A K))")
		(def F lrl_clear ((H A K class) (dummy p x set)) wff (str "A. p A. x (pr p x e. H -> lrl_apart A K " hole ")"))
		(def F lrl_but ((M N I J H class) (dummy a k set)) wff #"A. a A. k (lrl_span I J a k /\ lrl_clear H a k -> bytes_slice M a k = bytes_slice N a k)")
		(def F lrl_filled ((N K H class) (dummy p x s set)) wff #"A. p A. x (pr p x e. H -> E. s (pr s x e. K /\ blv_word N p u4 s))")
		(def F lrl_fills ((M C L I J H N D K class)) wff #"(lrl_but M N I J H /\ (lrc_less C D /\ lrc_less L K)) /\ lrl_filled N K H")
		(def F lrl_newer ((H K J class) (dummy p x set)) wff #"A. p A. x (pr p x e. K -> (pr p x e. H \/ (pNat p /\ ~ paLT p J)))")
		(def F lrl_alone ((H P class) (dummy q x set)) wff #"A. q A. x (pr q x e. H -> (q = P \/ (pNat q /\ lrl_apart P u40 q u40)))")
		(def F lrl_done ((N E I J K H class) (dummy p x s set)) wff
			(flat (str #"A. p A. x (pr p x e. H -> (pr p x e. K \/ E. s ((pr s x e. E /\ blv_word N p u4 s) /\ (lrl_span I J " hole #" /\ lrl_clear K " hole #"))))")))

		# -- What they give for 1 hole or span: folded, as the names that they bind are taken
		(def F local lrlHoleHas ((N K P X class) (dummy s set)) wff #"E. s (pr s X e. K /\ blv_word N P u4 s)")
		(def F local lrlHoleDone ((N E I J K P X class) (dummy s set)) wff
			(flat #"E. s ((pr s X e. E /\ blv_word N P u4 s) /\ (lrl_span I J (pAdd P (pMul u8 u4)) u8 /\ lrl_clear K (pAdd P (pMul u8 u4)) u8))"))
		(def F local lrlClearAt ((H A K P X class)) wff "pr P X e. H -> lrl_apart A K (pAdd P (pMul u8 u4)) u8")
		(def F local lrlButAt ((M N I J H A K class)) wff #"lrl_span I J A K /\ lrl_clear H A K -> bytes_slice M A K = bytes_slice N A K")
		(def F local lrlFilledAt ((N K H P X class)) wff "pr P X e. H -> lrlHoleHas N K P X")
		(def F local lrlNewerAt ((H K J P X class)) wff #"pr P X e. K -> (pr P X e. H \/ (pNat P /\ ~ paLT P J))")
		(def F local lrlAloneAt ((H P Q X class)) wff #"pr Q X e. H -> (Q = P \/ (pNat Q /\ lrl_apart P u40 Q u40))")
		(def F local lrlDoneAt ((N E I J K H P X class)) wff #"pr P X e. H -> (pr P X e. K \/ lrlHoleDone N E I J K P X)")
		(theorem F lrlClearC ((H A K P X Q Y class)) #"P = Q /\ X = Y -> (lrlClearAt H A K P X <-> lrlClearAt H A K Q Y)" (proof (by congr)))
		(theorem F lrlButC ((M N I J H A K P X class)) #"A = P /\ K = X -> (lrlButAt M N I J H A K <-> lrlButAt M N I J H P X)" (proof (by congr)))
		(theorem F lrlFilledC ((N K H P X Q Y class)) #"P = Q /\ X = Y -> (lrlFilledAt N K H P X <-> lrlFilledAt N K H Q Y)" (proof (by congr)))
		(theorem F lrlNewerC ((H K J P X Q Y class)) #"P = Q /\ X = Y -> (lrlNewerAt H K J P X <-> lrlNewerAt H K J Q Y)" (proof (by congr)))
		(theorem F lrlAloneC ((H R P X Q Y class)) #"P = Q /\ X = Y -> (lrlAloneAt H R P X <-> lrlAloneAt H R Q Y)" (proof (by congr)))
		(theorem F lrlDoneC ((N E I J K H P X Q Y class)) #"P = Q /\ X = Y -> (lrlDoneAt N E I J K H P X <-> lrlDoneAt N E I J K H Q Y)" (proof (by congr)))
		(define (give c) (use-all '(p1 x1) '(p x) c))
		(theorem F lrlClearUse ((H A K class) (p x set)) "lrl_clear H A K -> lrlClearAt H A K p x" (give 'lrlClearC))
		(theorem F lrlButUse ((M N I J H class) (p x set)) "lrl_but M N I J H -> lrlButAt M N I J H p x" (give 'lrlButC))
		(theorem F lrlFilledUse ((N K H class) (p x set)) "lrl_filled N K H -> lrlFilledAt N K H p x" (give 'lrlFilledC))
		(theorem F lrlNewerUse ((H K J class) (p x set)) "lrl_newer H K J -> lrlNewerAt H K J p x" (give 'lrlNewerC))
		(theorem F lrlAloneUse ((H R class) (p x set)) "lrl_alone H R -> lrlAloneAt H R p x" (give 'lrlAloneC))
		(theorem F lrlDoneUse ((N E I J K H class) (p x set)) "lrl_done N E I J K H -> lrlDoneAt N E I J K H p x" (give 'lrlDoneC))
		(theorem F lrlButGive ((M N I J H A K class)) #"lrl_but M N I J H /\ (lrl_span I J A K /\ lrl_clear H A K) -> bytes_slice M A K = bytes_slice N A K"
			(let ((nats (λ (n) (snd (fst (fst (snd (up n))))))))
				`(!! opsUseNat a1 ,(fst (nats 0)) (!! opsUseNat k1 ,(snd (nats 1))
					(Lmpd ,(snd (up 2)) (mpbid (Lsyl lrlButC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) (Lsyl lrlButUse ,(fst (up 2)))))))))

		# -- From some holes to others
		(define (each names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))
		(theorem F lrlClearIn ((G H A K class)) #"lrl_in G H /\ lrl_clear H A K -> lrl_clear G A K"
			(each '(p x) `(Lmpd (Lsyl lrlInGive (iand ,(fst 'anl) anr)) (Lsyl lrlClearUse ,(snd 'anl)))))
		(theorem F lrlBehindHole ((A K B P class)) #"((pNat A /\ pNat K) /\ (pNat B /\ pNat P)) /\ (~ paLT B (pAdd A K) /\ ~ paLT P B) -> ~ paLT (pAdd P (pMul u8 u4)) (pAdd A K)"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrlClearNewer ((H K B A N class)) #"(lrl_newer H K B /\ pNat B) /\ (((pNat A /\ pNat N) /\ ~ paLT B (pAdd A N)) /\ lrl_clear H A N) -> lrl_clear K A N"
			(each '(p x) (cases* `(Lmpd anr (Lsyl lrlNewerUse ,(fst (fst 'anl))))
				`(Lmpd anr (Lsyl lrlClearUse ,(snd (snd (fst 'anl)))))
				`(orrd (Lsyl lrlBehindHole (iand (iand ,(fst (fst (snd (fst 'anl)))) (iand ,(snd (fst (fst 'anl))) ,(fst 'anr))) (iand ,(snd (fst (snd (fst 'anl)))) ,(snd 'anr))))))))
		(theorem F lrlSpanLess ((J B S class)) #"((pNat J /\ pNat B) /\ pNat S) /\ (~ paLT J B /\ ~ paLT B S) -> ~ paLT J S" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrlSpanIn ((I J B A K class)) #"((pNat J /\ pNat B) /\ ~ paLT J B) /\ lrl_span I B A K -> lrl_span I J A K"
			`(iand (iand (iand ,(fst (fst (fst 'anr))) ,(fst (fst 'anl))) ,(snd (fst 'anr))) (iand ,(fst (snd 'anr))
				(Lsyl lrlSpanLess (iand (iand ,(fst 'anl) (sylc pAddNat ,(fst (snd (fst 'anr))) ,(snd (snd (fst 'anr))))) (iand ,(snd 'anl) ,(snd (snd 'anr))))))))
		(theorem F lrlButLess ((M N I J K B H class)) #"lrl_but M N I J K /\ (((pNat J /\ pNat B) /\ ~ paLT J B) /\ lrl_newer H K B) -> lrl_but M N I B H"
			(each '(a k) (let* ((given 'anl) (sizes (fst (snd given))) (span (fst 'anr)))
				`(Lsyl lrlButGive (iand ,(fst given) (iand (Lsyl lrlSpanIn (iand ,sizes ,span))
					(Lsyl lrlClearNewer (iand (iand ,(snd (snd given)) ,(snd (fst sizes))) (iand (iand ,(snd (fst span)) ,(snd (snd span))) ,(snd 'anr))))))))))
		(theorem F lrlButGoes ((M N O I J H K class)) #"(lrl_but M N I J H /\ lrl_but N O I J K) /\ lrl_in K H -> lrl_but M O I J H"
			(each '(a k) (let ((given (fst 'anl)))
				(tr `(Lsyl lrlButGive (iand ,(fst given) anr)) `(Lsyl lrlButGive (iand ,(snd given) (iand ,(fst 'anr) (Lsyl lrlClearIn (iand ,(snd 'anl) ,(snd 'anr))))))))))
		(theorem F lrlLessGoes ((L K N class)) #"lrc_less L K /\ lrc_less K N -> lrc_less L N"
			(each '(s x) `(Lsyl lrlLessGive (iand ,(snd 'anl) (Lsyl lrlLessGive (iand ,(fst 'anl) anr))))))
		(theorem F lrlLessSelf ((L class)) "T. -> lrc_less L L" (each '(s x) 'anr))
		(theorem F lrlFilledIn ((N K H G class)) #"lrl_filled N K H /\ lrl_in G H -> lrl_filled N K G"
			(with-dummies (d1) (each '(p x) `(Lmpd (Lsyl lrlInGive (iand ,(snd 'anl) anr)) (Lsyl lrlFilledUse ,(fst 'anl))))))

		(theorem F lrlEmptyHas ((A class) (Q wff)) "A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F pub lrl_fillsNone ((M C L I J class)) "T. -> lrl_fills M C L I J mz M C L"
			(with-dummies (d1) `(iand (iand ,(each '(a k) refl) (iand lrlLessSelf lrlLessSelf)) ,(each '(p x) '(Lsyl lrlEmptyHas anr)))))
		(theorem F pub lrl_fillsLess ((M C L I J K N P R B D E H class))
			(flat #"(lrl_fills M C L I J K N P R /\ (lrc_less D C /\ lrc_less E L)) /\ (((pNat J /\ pNat B) /\ ~ paLT J B) /\ (lrl_newer H K B /\ lrl_in H K)) ->
				lrl_fills M D E I B H N P R")
			(let* ((fills (fst 'anl)) (less (snd 'anl)) (had (snd (fst fills))) (holes (snd 'anr)))
				`(iand (iand (Lsyl lrlButLess (iand ,(fst (fst fills)) (iand ,(fst 'anr) ,(fst holes))))
						(iand (Lsyl lrlLessGoes (iand ,(fst less) ,(fst had))) (Lsyl lrlLessGoes (iand ,(snd less) ,(snd had)))))
					(Lsyl lrlFilledIn (iand ,(snd fills) ,(snd holes))))))

		# -- Filling
		(theorem F lrlHoleWord ((N O I J K P X class)) #"(lrl_but N O I J K /\ (lrl_span I J (pAdd P (pMul u8 u4)) u8 /\ lrl_clear K (pAdd P (pMul u8 u4)) u8)) /\ blv_word N P u4 X -> blv_word O P u4 X"
			'(mpbid (Lsyl lrcLoadAs (Lsyl lrlButGive anl)) anr))
		(theorem F lrlHoleDoneHas ((N E I J K O R P class) (x set)) #"(lrl_but N O I J K /\ lrc_less E R) /\ lrlHoleDone N E I J K P x -> lrlHoleHas O R P x"
			(open 'anr (list '(s) (ex '(s) `(iand (Lsyl lrlLessGive (iand ,(snd (fst (up 1))) ,(fst (fst 'anr))))
				(Lsyl lrlHoleWord (iand (iand ,(fst (fst (up 1))) ,(snd 'anr)) ,(snd (fst 'anr)))))))))
		(theorem F lrlFilledDone((N E I J K H O R class)) #"((lrl_but N O I J K /\ lrc_less E R) /\ lrl_filled O R K) /\ lrl_done N E I J K H -> lrl_filled O R H"
			(let ((given (λ (n) (fst (up n)))))
				(with-dummies (d1) (each '(p x) (cases* `(Lmpd anr (Lsyl lrlDoneUse ,(snd 'anl)))
					`(Lmpd anr (Lsyl lrlFilledUse ,(snd (given 2))))
					`(Lsyl lrlHoleDoneHas (iand ,(fst (given 2)) anr)))))))
		(theorem F pub lrl_fillsDone ((M C L I J H N D E K O P R class))
			(flat #"((lrl_but M N I J H /\ (lrc_less C D /\ lrc_less L E)) /\ (lrl_in K H /\ lrl_done N E I J K H)) /\ lrl_fills N D E I J K O P R ->
				lrl_fills M C L I J H O P R")
			(let* ((change (fst 'anl)) (less (snd change)) (holes (snd 'anl)) (had (snd (fst 'anr))) (but (fst (fst 'anr))))
				`(iand (iand (Lsyl lrlButGoes (iand (iand ,(fst change) ,but) ,(fst holes)))
						(iand (Lsyl lrlLessGoes (iand ,(fst less) ,(fst had))) (Lsyl lrlLessGoes (iand ,(snd less) ,(snd had)))))
					(Lsyl lrlFilledDone (iand (iand (iand ,but ,(snd had)) ,(snd 'anr)) ,(snd holes))))))

		# -- Ops
		(theorem F lrlSelfFits ((E class)) "pNat E -> ~ paLT E E" (proof (by lia)))
		(define F ((over-classes '(O Q P D E T S C B L K)) F (list 'lrl_opMoved '(N G I J A H)
			(flat #"(((lrl_moves O Q P D E T S /\ (lrc_less C B /\ lrc_less L K)) /\ pNat N) /\ ((pNat I /\ pNat J) /\ ((pNat A /\ pNat H) /\ ~ paLT E A))) /\
				blv_lispOp O C L N (lrl_at P T I J) G (lrl_at P T A H) -> blv_lispOp Q B K N (lrl_at D S I J) G (lrl_at D S A H)"))))
		(theorem F pub lrl_opFilled((M C L I J H N D K class) (n f p t e b set))
			(flat #"((lrl_fills M C L I J H N D K /\ pNat n) /\ ((lrl_span I J p e /\ lrl_clear H p e) /\ (pNat t /\ pNat b))) /\
				blv_lispOp M C L n (lrl_at p t mz mz) f (lrl_at p t e b) -> blv_lispOp N D K n (lrl_at p t mz mz) f (lrl_at p t e b)")
			(let* ((given (fst (fst 'anl))) (where (fst (snd 'anl))) (nats (snd (fst (fst where)))) (counts (snd (snd 'anl))))
				`(Lsyl (lrl_opMovedAt xSetS xSetS ,(num-set 0) ,(num-set 0) xSetS xSetS) (iand (iand (iand (iand
						(iand (iand (iand ,(fst nats) (iand ,(fst nats) ,(snd nats))) (Lsyl lrlButGive (iand ,(fst (fst given)) ,where))) (iand ,(fst counts) ,(fst counts)))
						,(snd (fst given))) ,(snd (fst 'anl)))
					(iand (La1i (iani pZeroNat pZeroNat)) (iand (iand ,(snd nats) ,(snd counts)) (Lsyl lrlSelfFits ,(snd nats))))) anr))))
		# word J of the record at P, but for the hole there
		(theorem F lrlWordStarts ((I P J class)) #"((pNat I /\ pNat P) /\ pNat J) /\ ~ paLT P I -> ~ paLT (pAdd P (pMul u8 J)) I" (proof (by lia :cert ((0 1)))))
		(theorem F lrlWordEnds ((E P J class)) #"((pNat E /\ pNat P) /\ pNat J) /\ (~ paLT E (pAdd P u40) /\ paLT J u8) -> ~ paLT E (pAdd (pAdd P (pMul u8 J)) u8)"
			(proof (by lia :cert ((0 1) (1 8)))))
		(theorem F lrlWordUnder ((P J class)) #"(pNat P /\ pNat J) /\ paLT J u4 -> ~ paLT (pAdd P (pMul u8 u4)) (pAdd (pAdd P (pMul u8 J)) u8)" (proof (by lia :cert ((0 8)))))
		(theorem F lrlWordOver ((P J class)) #"(pNat P /\ pNat J) /\ paLT u4 J -> ~ paLT (pAdd P (pMul u8 J)) (pAdd (pAdd P (pMul u8 u4)) u8)" (proof (by lia :cert ((0 8)))))
		(theorem F lrlWordAhead ((P J Q class)) #"((pNat P /\ pNat J) /\ pNat Q) /\ (paLT J u8 /\ ~ paLT Q (pAdd P u40)) -> ~ paLT (pAdd Q (pMul u8 u4)) (pAdd (pAdd P (pMul u8 J)) u8)"
			(proof (by lia :cert ((0 8) (1 1)))))
		(theorem F lrlWordBehind ((P J Q class)) #"((pNat P /\ pNat J) /\ pNat Q) /\ ~ paLT P (pAdd Q u40) -> ~ paLT (pAdd P (pMul u8 J)) (pAdd (pAdd Q (pMul u8 u4)) u8)"
			(proof (by lia :cert ((0 1)))))
		(theorem F lrlApartC ((A K P Q N class)) "Q = P -> (lrl_apart A K (pAdd Q (pMul u8 u4)) N <-> lrl_apart A K (pAdd P (pMul u8 u4)) N)" (proof (by congr)))
		(theorem F lrlClearWord ((H P J class) (hj "pNat J") (hl "paLT J u8") (hn #"paLT J u4 \/ paLT u4 J")) #"lrl_alone H P /\ pNat P -> lrl_clear H (pAdd P (pMul u8 J)) u8"
			(each '(p x) (let ((nats (λ (n) `(iand ,(snd (fst (up n))) (La1i hj)))))
				(cases* `(Lmpd anr (Lsyl lrlAloneUse ,(fst 'anl)))
					`(mpbird (Lsyl lrlApartC anr) ,(cases* '(La1i hn) `(orrd (Lsyl lrlWordUnder (iand ,(nats 2) anr))) `(orld (Lsyl lrlWordOver (iand ,(nats 2) anr)))))
					(cases* (snd 'anr)
						`(orld (Lsyl lrlWordBehind (iand (iand ,(nats 2) ,(fst (at 2 1))) anr)))
						`(orrd (Lsyl lrlWordAhead (iand (iand ,(nats 2) ,(fst (at 2 1))) (iand (La1i hl) anr)))))))))
		(theorem F lrlWordStays ((M N I E H P J X class) (hj "pNat J") (hl "paLT J u8") (hn #"paLT J u4 \/ paLT u4 J"))
			#"lrl_but M N I E H /\ (lrl_span I E P u40 /\ lrl_alone H P) -> blv_word M P J X -> blv_word N P J X"
			(let* ((span (fst 'anr)) (ends (fst (fst span))) (p (fst (snd (fst span)))) (j '(La1i hj)))
				`(Lsyl bi1 (Lsyl lrcLoadAs (Lsyl lrlButGive (iand anl (iand
					(iand (iand ,ends (iand (sylc pAddNat ,p (La1i (ax_mp hj (ax_mp ,(nat 8) pMulNat)))) (La1i ,(nat 8))))
						(iand (Lsyl lrlWordStarts (iand (iand (iand ,(fst ends) ,p) ,j) ,(fst (snd span))))
							(Lsyl lrlWordEnds (iand (iand (iand ,(snd ends) ,p) ,j) (iand ,(snd (snd span)) (La1i hl))))))
					(Lsyl (lrlClearWord hj hl hn) (iand ,(snd 'anr) ,p)))))))))
		(define (stays j) `(lrlWordStays ,(nat j) ,(lt j 8) ,(if (< j 4) `(ax_mp ,(lt j 4) orl) `(ax_mp ,(lt 4 j) orr))))
		(define op "(blv_put (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u2))))) mz n ")
		(theorem F lrlWordOfC ((O P J A B class)) "A = B -> (blv_word O P J A <-> blv_word O P J B)" (proof (by congr)))
		(theorem F lrlConstWords((M N I E H class) (n p s y set))
			(str #"((lrl_but M N I E H /\ (lrl_span I E p u40 /\ lrl_alone H p)) /\ blv_word N p u4 y) /\ lrcWords M p " op "s mz mz mz) mz -> lrcWords N p " op "y mz mz mz) mz")
			(open 'anr (list '(k1 n1 a1 b1 c1 q1 v1)
				(let* ((sets (list (num-set 90) (num-set 0) 'xSetS 'xSetS (num-set 0) (num-set 0))) (tails (λ (hs) (foldr (λ (h t) `(xSetP ,h ,t)) (num-set 0) hs)))
						(plain (λ (hs) (foldr (λ (h t) `(xSetP xSetS ,t)) 'xSetS hs)))
						(eqs (let loop ((hs sets) (p (fst 'anr)))
							(if (null? hs) (list p)
								(let ((both `(xInjD ,(car hs) ,(tails (cdr hs)) xSetS ,(plain (cdr hs)) ,p))) (cons (fst both) (loop (cdr hs) (snd both)))))))
						(is (λ (i) (down (lref eqs i))))
						(ws (snd (snd (up 1)))) (l (fst ws)) (r (snd ws)) (given (fst (up 2))) (w (λ (j p) `(Lmpd ,p (Lsyl ,(stays j) ,(fst given))))))
					`(!! opsUse b2 (La1i xSetS) ,(ex '(k1 n1 a1 b2 c1 q1 v1) `(iand
						(sylc xPairEq ,(is 0) (sylc xPairEq ,(is 1) (sylc xPairEq ,(is 2) (sylc xPairEq ,(sym 'anr)(sylc xPairEq ,(is 4) (sylc xPairEq ,(is 5) ,(is 6)))))))
						(iand
							(iand (iand ,(w 0 (fst (fst l))) ,(w 1 (snd (fst l)))) (iand ,(w 2 (fst (snd l))) ,(w 3 (snd (snd l)))))
							(iand (iand (mpbird (Lsyl lrlWordOfC anr) ,(snd given)) ,(w 5 (snd (fst r)))) (iand ,(w 6 (fst (snd r))) ,(w 7 (snd (snd r)))))))))))))
		(theorem F lrlConstC ((A B class)) "A = B -> ll_const A = ll_const B" (proof (by congr)))
		(theorem F lrlSlotOfC ((S A B L class)) "A = B -> (pr S A e. L <-> pr S B e. L)" (proof (by congr)))
		(theorem F lrlConstOp ((O C L U V class) (n x set) (bound c s set)) (str #"pr s x e. L /\ blv_record O U " op "s mz mz mz) mz V -> blv_lispOp O C L n U (ll_const x) V")
			`(!! opsUse c (La1i xSetS) (Lsyl (!! lrlPutConst c s) (iand (Lsyl lrlConstC ,(sym 'anr)) (iand (mpbird (Lsyl lrlSlotOfC anr) ,(fst 'anl)) ,(snd 'anl))))))
		(theorem F lrlFilledHas((N K H class) (p x set)) #"lrl_filled N K H /\ pr p x e. H -> lrlHoleHas N K p x" '(Lmpd anr (Lsyl lrlFilledUse anl)))
		(theorem F pub lrl_constFilled ((M C L I J H N D K class) (n p t s x v set))
			(str #"((lrl_fills M C L I J H N D K /\ (lrl_span I J p u40 /\ lrl_alone H p)) /\ pr p x e. H) /\ blv_record M (blv_at p t) " op "s mz mz mz) mz v -> blv_lispOp N D K n (blv_at p t) (ll_const x) v")
			(let ((given (fst 'anl)) (words '(Lsyl lrcRecordOf anr)))
				(open `(Lsyl lrlFilledHas (iand ,(snd (fst given)) ,(snd 'anl))) (list '(y)
					`(Lsyl (!! lrlConstOp c y) (iand ,(fst 'anr) (Lsyl lrcRecordPut (iand
						(Lsyl lrlConstWords (iand (iand ,(down `(iand ,(fst (fst (fst given))) ,(snd given))) ,(snd 'anr)) ,(down (fst words)))) ,(down (snd words))))))))))
))
