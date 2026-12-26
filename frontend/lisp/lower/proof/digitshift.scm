# The numbers behind the loops of shifts over digits
(define-library (frontend lisp lower proof digitshift)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof bitdigits) F) frontend/lisp/lower/proof/bitdigits:)
		(prefix (only (frontend lisp lower proof digitsof) F) frontend/lisp/lower/proof/digitsof:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitshift"))
		(import-unit F frontend/lisp/lower/proof/digitsof:F)
		(import-unit F frontend/lisp/lower/proof/bitdigits:F)
		(define nat0 `(La1i ,(bkM-nat 0)))
		(define weight '(La1i lzWeightNat))
		(define base '(La1i lzBaseNat))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (sym p) `(opsSym ,p))
		(define (times a b) `(sylc pMulNat ,a ,b))
		(define (plus a b) `(sylc pAddNat ,a ,b))
		(define (value digits) `(Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat ,digits)))

		(theorem F ldsC ((D N M X Z class)) #"N = M /\ X = Z -> (lz_digits D N X <-> lz_digits D M Z)" (proof (by congr)))
		(define (recount n x digits) `(mpbid (Lsyl ldsC (iand ,n ,x)) ,digits))
		(theorem F ldsAbove ((Y U Q J T class))
			#"((pNat Y /\ pNat U) /\ (pNat Q /\ pNat J)) /\ pNat T -> pAdd (pAdd Y (pMul U (lz_weight Q))) (pMul T (lz_weight (pAdd Q J))) = pAdd Y (pMul (pAdd U (pMul T (lz_weight J))) (lz_weight Q))"
			(let ((y (pth 'anl 'anl 'anl)) (u (pth 'anl 'anl 'anr)))
				(tr
					`(Lsyl Taddeq2 ,(tr `(Lsyl Tmuleq2 ,(tr `(Lsyl lzWeightAdd ,(pth 'anl 'anr)) `(Dmulcom ,weight ,weight))) (sym `(Dmulass anr ,weight ,weight))))
					`(Daddass ,y ,(times u weight) ,(times (times 'anr weight) weight))
					`(Lsyl Taddeq2 ,(sym `(Daddmul ,u ,(times 'anr weight) ,weight))))))
		(theorem F ldsKept ((D G N X T class)) #"lz_digits D N X /\ (lz_digitsBut D G N /\ lz_digitAt G N T) -> lz_digits G (ms N) (pAdd X (pMul T (lz_weight N)))"
			(let ((n (pth 'anr 'anr 'anl 'anl)))
				`(Lsyl lz_digitsMore (iand (Lsyl lz_digitsKeep (iand (Lsyl lz_digitsButSame (iand ,(pth 'anr 'anl) (iand ,n (Lsyl ordIrrefl ,n)))) anl)) ,(pth 'anr 'anr)))))
		(theorem F ldsKeptAbove ((D G Q J Y U T class))
			(str #"((pNat Y /\ pNat U) /\ (pNat Q /\ pNat J)) /\ (lz_digits D (pAdd Q J) (pAdd Y (pMul U (lz_weight Q))) /\ (lz_digitsBut D G (pAdd Q J) /\ lz_digitAt G (pAdd Q J) T)) -> "
				"lz_digits G (ms (pAdd Q J)) (pAdd Y (pMul (pAdd U (pMul T (lz_weight J))) (lz_weight Q)))")
			(recount refl `(Lsyl ldsAbove (iand anl ,(pth 'anr 'anr 'anr 'anl 'anr 'anl))) '(Lsyl ldsKept anr)))
		(theorem F ldsNone ((A class)) #"pNat A -> pMul A (lz_weight mz) = A" '(mEqTrd (La1i (ax_mp lzWeightNone Tmuleq2)) (Dmul12 Lid)))

		# -- To the left

		(define (left-body u x)
			(str "((lz_digits D (pAdd Q J) (pAdd Y (pMul " u #" (lz_weight Q))) /\ lz_digits E J " x #") /\ (pNat " u #" /\ pAdd " u " (pMul C (lz_weight J)) = pAdd (pMul " x " K) I))"))
		(define left-nats #"((pNat Q /\ pNat K) /\ (pNat I /\ pNat Y)) /\ (pNat J /\ pNat C)")
		(define left-text (str "(" left-nats #") /\ E. u E. x " (left-body "u" "x")))
		(def F lz_shiftedUp ((D E Q K I Y J C class) (dummy u x set)) wff left-text)
		(theorem F ldsUpE ((D E Q K I Y J C class) (bound u x set)) (str "lz_shiftedUp D E Q K I Y J C -> " left-text) 'Lid)
		(theorem F ldsUpI ((D E Q K I Y J C class) (bound u x set)) (str left-text " -> lz_shiftedUp D E Q K I Y J C") 'Lid)
		(theorem F ldsUpC ((D E Q K I Y J C U X class) (u x set)) (str #"u = U /\ x = X -> (" (left-body "u" "x") " <-> " (left-body "U" "X") ")") (proof (by congr)))
		(theorem F ldsUpIn ((D E Q K I Y J C U X class) (bound u x set)) (str "(" left-nats #") /\ " (left-body "U" "X") " -> lz_shiftedUp D E Q K I Y J C")
			`(!! opsUseNat u ,(pth 'anr 'anr 'anl) (!! opsUseNat x (Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat ,(pth 'anl 'anr 'anl 'anr)))
				(Lsyl (!! ldsUpI u x) (iand ,(fst (up 2)) ,(ex '(u x) `(mpbird (Lsyl ldsUpC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) ,(snd (up 2)))))))))
		(theorem F pub lz_shiftedUpNone ((D E Q K I Y class)) #"(pNat K /\ pNat I) /\ lz_digits D Q Y -> lz_shiftedUp D E Q K I Y mz I"
			(let ((q '(Lsyl anl (Lsyl lz_digitsNat anr))) (k (pth 'anl 'anl)) (i (pth 'anl 'anr)) (y (value 'anr)))
				(named `(Lsyl ldsUpIn (iand (iand (iand (iand ,q ,k) (iand ,i ,y)) (iand ,nat0 ,i))
					(iand (iand ,(recount (sym `(Dadd02 ,q)) (sym (tr `(Lsyl Taddeq2 (Dmul01 ,weight)) `(Dadd02 ,y))) 'anr) (La1i lz_digitsNone))
						(iand ,nat0 (sylc pAddEq ,(sym `(Dmul01 ,k)) (Lsyl ldsNone ,i)))))))))
		(define left-next
			(str #"(lz_shiftedUp D E Q K I Y J C /\ (lz_digitsBut D G (pAdd Q J) /\ lz_digitAt G (pAdd Q J) T)) /\ "
				#"(lz_digitAt E J A /\ (pNat R /\ pAdd (pMul A K) C = pAdd T (pMul R lz_base)))"))
		(theorem F ldsUpNext ((D G E Q K I Y J C T A R class) (bound u x u1 x1 set)) (str left-next " -> lz_shiftedUp G E Q K I Y (ms J) R")
			(uses '(u x) `(Lsyl anr (Lsyl (!! ldsUpE u x) ,(pth 'anl 'anl)))
				(let*
					((given (λ path (apply pth (cons 'anl path)))) (here (λ path (apply pth (cons 'anr path)))) (nats `(Lsyl anl (Lsyl (!! ldsUpE u x) ,(given 'anl 'anl))))
						(q (pth nats 'anl 'anl 'anl)) (k (pth nats 'anl 'anl 'anr)) (i (pth nats 'anl 'anr 'anl)) (y (pth nats 'anl 'anr 'anr)) (j (pth nats 'anr 'anl)) (c (pth nats 'anr 'anr))
						(put (given 'anl 'anr)) (t (pth put 'anr 'anl 'anr 'anl)) (read (given 'anr 'anl)) (a (pth read 'anl 'anr 'anl)) (r (given 'anr 'anr 'anl))
						(digits-x (here 'anl 'anr)) (u (here 'anr 'anl)) (next `(Lsyl lzWeightNext ,j)))
					`(Lsyl (!! ldsUpIn u1 x1) (iand (iand ,(pth nats 'anl) (iand (Lsyl pSuccNat ,j) ,r))
						(iand (iand ,(recount (sym `(DaddS2 ,q ,j)) refl `(Lsyl ldsKeptAbove (iand (iand (iand ,y ,u) (iand ,q ,j)) (iand ,(here 'anl 'anl) ,put)))) (Lsyl lz_digitsMore (iand ,digits-x ,read)))
							(iand ,(plus u (times t weight))
								(mEqTrd (Lsyl Taddeq2 (Lsyl Tmuleq2 ,next))
									(Lsyl lz_leftRound (iand (iand (iand (iand (iand ,base ,weight) (iand ,k ,u)) (iand (iand ,c ,(value digits-x)) (iand ,i ,a))) (iand ,t ,r))
										(iand ,(here 'anr 'anr) ,(given 'anr 'anr 'anr))))))))))))
		(theorem F pub lz_shiftedUpNext ((D G E Q K I Y J C T A R class)) (str left-next " -> lz_shiftedUp G E Q K I Y (ms J) R") (named '(!! ldsUpNext q1 q2 q3 q4)))
		(define left-end #"(lz_shiftedUp D E Q K I Y N C /\ lz_digits E N X) /\ (lz_digitsBut D G (pAdd Q N) /\ lz_digitAt G (pAdd Q N) C) -> lz_digits G (ms (pAdd Q N)) (pAdd Y (pMul (pAdd (pMul X K) I) (lz_weight Q)))")
		(theorem F ldsUpEnd ((D G E Q K I Y N C X class) (bound u x set)) left-end
			(uses '(u x) `(Lsyl anr (Lsyl (!! ldsUpE u x) ,(pth 'anl 'anl)))
				(let*
					((given (λ path (apply pth (cons 'anl path)))) (here (λ path (apply pth (cons 'anr path)))) (nats `(Lsyl anl (Lsyl (!! ldsUpE u x) ,(given 'anl 'anl))))
						(same `(Lsyl lz_digitsOnce (iand ,(here 'anl 'anr) ,(given 'anl 'anr)))))
					(recount refl `(Lsyl Taddeq2 (Lsyl Tmuleq1 ,(tr (here 'anr 'anr) `(Lsyl Taddeq1 (Lsyl Tmuleq1 ,same)))))
						`(Lsyl ldsKeptAbove (iand (iand (iand ,(pth nats 'anl 'anr 'anr) ,(here 'anr 'anl)) (iand ,(pth nats 'anl 'anl 'anl) ,(pth nats 'anr 'anl))) (iand ,(here 'anl 'anl) ,(given 'anr))))))))
		(theorem F pub lz_shiftedUpEnd ((D G E Q K I Y N C X class)) left-end (named '(!! ldsUpEnd q1 q2)))

		# -- To the right

		(define (right-body s v)
			(str "((lz_digits D J " s #" /\ lz_digits E (ms (pAdd Q J)) (pAdd Z (pMul " v #" (lz_weight Q)))) /\ (pNat " v #" /\ " v " = pAdd (pMul (pAdd " s " (pMul C (lz_weight J))) K) R))"))
		(define right-nats #"((pNat Q /\ pNat K) /\ (pNat Z /\ pNat R)) /\ (pNat J /\ pNat C)")
		(define right-text (str "(" right-nats #") /\ E. s E. v " (right-body "s" "v")))
		(def F lz_shiftedDown ((D E Q K Z R J C class) (dummy s v set)) wff right-text)
		(theorem F ldsDownE ((D E Q K Z R J C class) (bound s v set)) (str "lz_shiftedDown D E Q K Z R J C -> " right-text) 'Lid)
		(theorem F ldsDownI ((D E Q K Z R J C class) (bound s v set)) (str right-text " -> lz_shiftedDown D E Q K Z R J C") 'Lid)
		(theorem F ldsDownC ((D E Q K Z R J C S V class) (s v set)) (str #"s = S /\ v = V -> (" (right-body "s" "v") " <-> " (right-body "S" "V") ")") (proof (by congr)))
		(theorem F ldsDownIn ((D E Q K Z R J C S V class) (bound s v set)) (str "(" right-nats #") /\ " (right-body "S" "V") " -> lz_shiftedDown D E Q K Z R J C")
			`(!! opsUseNat s (Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat ,(pth 'anr 'anl 'anl))) (!! opsUseNat v ,(pth 'anl 'anr 'anr 'anl)
				(Lsyl (!! ldsDownI s v) (iand ,(fst (up 2)) ,(ex '(s v) `(mpbird (Lsyl ldsDownC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) ,(snd (up 2)))))))))
		(define right-first #"((pNat K /\ pNat R) /\ pNat C) /\ ((lz_digits E Q Z /\ lz_digitAt E Q A) /\ A = pAdd (pMul C K) R) -> lz_shiftedDown D E Q K Z R mz C")
		(theorem F pub lz_shiftedDownFirst ((D E Q K Z R C A class)) right-first
			(let*
				((k (pth 'anl 'anl 'anl)) (r (pth 'anl 'anl 'anr)) (c (pth 'anl 'anr)) (digits (pth 'anr 'anl 'anl)) (read (pth 'anr 'anl 'anr)) (q (pth read 'anl 'anl)) (a (pth read 'anl 'anr 'anl)))
				(named `(Lsyl ldsDownIn (iand (iand (iand (iand ,q ,k) (iand ,(value digits) ,r)) (iand ,nat0 ,c))
					(iand (iand (La1i lz_digitsNone) ,(recount (sym `(Lsyl Tsuceq (Dadd02 ,q))) refl `(Lsyl lz_digitsMore (iand ,digits ,read))))
						(iand ,a ,(tr (pth 'anr 'anr) `(Lsyl Taddeq1 (Lsyl Tmuleq1 ,(sym (tr `(Dadd01 ,(times c weight)) `(Lsyl ldsNone ,c)))))))))))))
		(define right-next
			(str #"(lz_shiftedDown D E Q K Z R J C /\ (lz_digitsBut D G J /\ lz_digitAt G J T)) /\ ((lz_digitAt E (ms (pAdd Q J)) A /\ ((pNat O /\ pNat U) /\ (pNat H /\ lz_base = pMul O K))) /\ "
				#"(A = pAdd (pMul H K) U /\ T = pAdd (pMul U O) C))"))
		(theorem F ldsDownNext ((D G E Q K Z R J C T A O U H class) (bound s v s1 v1 set)) (str right-next " -> lz_shiftedDown G E Q K Z R (ms J) H")
			(uses '(s v) `(Lsyl anr (Lsyl (!! ldsDownE s v) ,(pth 'anl 'anl)))
				(let*
					((given (λ path (apply pth (cons 'anl path)))) (here (λ path (apply pth (cons 'anr path)))) (nats `(Lsyl anl (Lsyl (!! ldsDownE s v) ,(given 'anl 'anl))))
						(q (pth nats 'anl 'anl 'anl)) (k (pth nats 'anl 'anl 'anr)) (z (pth nats 'anl 'anr 'anl)) (r (pth nats 'anl 'anr 'anr)) (j (pth nats 'anr 'anl)) (c (pth nats 'anr 'anr))
						(put (given 'anl 'anr)) (read (given 'anr 'anl 'anl)) (a (pth read 'anl 'anr 'anl)) (o (given 'anr 'anl 'anr 'anl 'anl)) (u (given 'anr 'anl 'anr 'anl 'anr)) (h (given 'anr 'anl 'anr 'anr 'anl))
						(digits-s (here 'anl 'anl)) (v (here 'anr 'anl)) (next `(Lsyl lzWeightNext ,j)) (place (sym `(DaddS2 ,q ,j))) (above `(iand (iand (iand ,z ,v) (iand ,q (Lsyl pSuccNat ,j))) ,a)))
					`(Lsyl (!! ldsDownIn s1 v1) (iand (iand ,(pth nats 'anl) (iand (Lsyl pSuccNat ,j) ,h))
						(iand (iand (Lsyl ldsKept (iand ,digits-s ,put))
								,(recount `(Lsyl Tsuceq ,place) (tr `(Lsyl Taddeq2 (Lsyl Tmuleq2 (Lsyl lzWeightC ,place))) `(Lsyl ldsAbove ,above)) `(Lsyl lz_digitsMore (iand ,(here 'anl 'anr) ,read))))
							(iand ,(plus v (times a weight))
								,(tr `(Lsyl Taddeq2 (Lsyl Tmuleq2 ,next))
									`(Lsyl lz_rightRound (iand (iand (iand (iand (iand ,weight ,k) (iand ,o ,(value digits-s))) (iand (iand ,c ,r) (iand ,h ,u))) ,(given 'anr 'anl 'anr 'anr 'anr))
										(iand ,(here 'anr 'anr) ,(given 'anr 'anr))))
									`(Lsyl Taddeq1 (Lsyl Tmuleq1 (Lsyl Taddeq2 (Lsyl Tmuleq2 ,(sym next)))))))))))))
		(theorem F pub lz_shiftedDownNext ((D G E Q K Z R J C T A O U H class)) (str right-next " -> lz_shiftedDown G E Q K Z R (ms J) H") (named '(!! ldsDownNext q1 q2 q3 q4)))
		(define right-end #"(lz_shiftedDown D E Q K Z R J C /\ lz_digits E (ms (pAdd Q J)) X) /\ (lz_digitsBut D G J /\ lz_digitAt G J C) -> E. w (lz_digits G (ms J) w /\ X = pAdd Z (pMul (pAdd (pMul w K) R) (lz_weight Q)))")
		(theorem F ldsDownLastC ((G J X Z K R Q V class) (w set)) #"w = V -> ((lz_digits G (ms J) w /\ X = pAdd Z (pMul (pAdd (pMul w K) R) (lz_weight Q))) <-> (lz_digits G (ms J) V /\ X = pAdd Z (pMul (pAdd (pMul V K) R) (lz_weight Q))))"
			(proof (by congr)))
		(theorem F ldsDownLast ((G J X Z K R Q V class) (bound v w set)) #"lz_digits G (ms J) V /\ X = pAdd Z (pMul (pAdd (pMul V K) R) (lz_weight Q)) -> E. w (lz_digits G (ms J) w /\ X = pAdd Z (pMul (pAdd (pMul w K) R) (lz_weight Q)))"
			`(!! opsUseNat v ,(value 'anl) ,(put-as 'w 'xSetS `(mpbird (Lsyl ldsDownLastC (mEqTrd anr ,(snd (at 2 1)))) ,(up 2)))))
		(theorem F ldsDownEnd ((D G E Q K Z R J C X class) (bound s v u w set)) right-end
			(uses '(s v) `(Lsyl anr (Lsyl (!! ldsDownE s v) ,(pth 'anl 'anl)))
				(let ((given (λ path (apply pth (cons 'anl path)))) (here (λ path (apply pth (cons 'anr path)))))
					`(Lsyl (!! ldsDownLast u w) (iand (Lsyl ldsKept (iand ,(here 'anl 'anl) ,(given 'anr)))
						,(tr `(Lsyl lz_digitsOnce (iand ,(given 'anl 'anr) ,(here 'anl 'anr))) `(Lsyl Taddeq2 (Lsyl Tmuleq1 ,(here 'anr 'anr)))))))))
		(theorem F pub lz_shiftedDownEnd ((D G E Q K Z R J C X class) (bound w set)) right-end (named '(!! ldsDownEnd q1 q2 q3 w)))
))
