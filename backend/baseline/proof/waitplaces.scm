# The places of the ELF that mean a block, each as 2 times where it is and its kind: a place means 1 block, and a tally has no more places than there are
(define-library (backend baseline proof waitplaces)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr sym)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof waits) F) backend/baseline/proof/waits:)
		(prefix (only (backend baseline proof zones) F) backend/baseline/proof/zones:)
		(prefix (only (backend baseline proof placeparts) F) backend/baseline/proof/placeparts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/waitplaces"))
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/waits:F)
		(import-unit F backend/baseline/proof/zones:F)
		(import-unit F backend/baseline/proof/placeparts:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define S 'xSetS)
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (from k . steps) (apply pth (cons (up k) steps)))
		(define max32 "u100000000")

		# --A number of a place and its kind
		(define kind (λ (f) (str "(" f #" = mz \/ " f " = u1)")))
		(define (number f p) (str "(pAdd " f " (pMul u2 " p "))"))
		(theorem F bcn_noKind ((P class)) (str "pNat P -> " (number "mz" "P") " = pMul u2 P") (proof (by lia)))
		(theorem F bcn_twoOnes ((P Q class)) (str #"(pNat P /\ pNat Q) /\ " (number "u1" "P") " = " (number "u1" "Q") " -> pMul u2 Q = pMul u2 P") (proof (by lia :cert ((0 -1)))))
		(theorem F bcn_numberOne ((F G P Q class))
			(str #"((pNat P /\ pNat Q) /\ (" (kind "F") #" /\ " (kind "G") #")) /\ " (number "F" "P") " = " (number "G" "Q") #" -> P = Q /\ F = G")
			# in ((GIVEN /\ F) /\ G)
			(let* ((nats (from 2 'anl 'anl)) (turned `(iand ,(snd nats) ,(fst nats))) (f `(Lsyl Taddeq1 ,(on 'anl 'anr))) (g '(Lsyl Taddeq1 anr)) (is (tr (sym f) (from 2 'anr) g))
					(p0 `(Lsyl bcn_noKind ,(fst nats))) (q0 `(Lsyl bcn_noKind ,(snd nats))) (kinds (tr (on 'anl 'anr) '(opsSym anr))))
				`(Lmpd ,(on 'anl 'anr 'anl) (eord
					(exp (Lmpd ,(from 1 'anl 'anr 'anr) (eord
						(exp (iand (Lsyl blt_halfOne (iand ,nats ,(tr (sym q0) (sym is) p0))) ,kinds))
						(exp (Lsyl blt_notOdd (iand ,turned ,(tr (sym p0) is)))))))
					(exp (Lmpd ,(from 1 'anl 'anr 'anr) (eord
						(exp (Lsyl blt_notOdd (iand ,nats ,(tr (sym q0) (sym is)))))
						(exp (iand (Lsyl blt_halfOne (iand ,nats (Lsyl bcn_twoOnes (iand ,nats ,is)))) ,kinds)))))))))

		# --1 place means 1 address
		(theorem F bcn_fourOne ((V P X Y class)) #"blt_four V P X /\ blt_four V P Y -> X = Y"
			(let* ((ob (λ (side . path) (apply on (append side (cons 'anr path))))) (one (λ path `(Lsyl blo_oneOb (iand ,(apply ob (cons '(anl anr) path)) ,(apply ob (cons '(anr) path)))))))
				(named `(Lmpd anl ,(elim '(a b c d) `(exp (Lmpd ,(on 'anl 'anr) ,(elim '(a1 b1 c1 d1) `(exp
					,(tr (on 'anl 'anr 'anl 'anl) (congr 'congr_blo_four (one 'anl 'anl) (one 'anl 'anr) (one 'anr 'anl) (one 'anr 'anr)) (sym (on 'anr 'anl 'anl))))))))))))
		(define (reaches w x) (str "(F = mz /\\ " w " = " x #" \/ F = u1 /\ (pAdd " w " Q = " x #" \/ pAdd " w " Q = pAdd " x " " max32 "))"))
		(theorem F bcn_wrapNot ((X Y class)) (str #"(pNat X /\ pNat Y) /\ paLT X " max32 " -> ~ X = pAdd Y " max32) (proof (by lia :cert (lt ((0 1))))))
		(theorem F bcn_wrapOne ((X Y class)) (str #"(pNat X /\ pNat Y) /\ pAdd X " max32 " = pAdd Y " max32 " -> X = Y") (proof (by lia :cert ((0 1)))))
		(theorem F bcn_reachOne ((F Q W X Y class))
			(str #"((pNat X /\ pNat Y) /\ (paLT X " max32 #" /\ paLT Y " max32 #")) /\ (" (reaches "W" "X") #" /\ " (reaches "W" "Y") ") -> X = Y")
			# in ((GIVEN /\ which kind) /\ which kind)
			(let* ((nats (from 4 'anl 'anl)) (turned `(iand ,(snd nats) ,(fst nats))) (low (λ (side) (from 4 'anl 'anr side))) (is (tr (sym (on 'anl 'anr)) 'anr))
					(zero-one (λ (z o) `(sylc absurd (La1i ,(ne 0 1)) ,(tr (sym z) o)))))
				`(Lmpd ,(on 'anr 'anl) (eord
					(exp (Lmpd ,(on 'anl 'anr 'anr) (eord
						(exp ,(tr (sym (on 'anl 'anr 'anr)) (on 'anr 'anr)))
						(exp ,(zero-one (on 'anl 'anr 'anl) (on 'anr 'anl))))))
					(exp (Lmpd ,(on 'anl 'anr 'anr) (eord
						(exp ,(zero-one (on 'anr 'anl) (on 'anl 'anr 'anl)))
						(exp (Lmpd ,(on 'anl 'anr 'anr) (eord
							(exp (Lmpd ,(on 'anl 'anr 'anr) (eord
								(exp ,is)
								(exp (sylc absurd (Lsyl bcn_wrapNot (iand ,nats ,(low 'anl))) ,is)))))
							(exp (Lmpd ,(on 'anl 'anr 'anr) (eord
								(exp (sylc absurd (Lsyl bcn_wrapNot (iand ,turned ,(low 'anr))) ,(sym is)))
								(exp (Lsyl bcn_wrapOne (iand ,nats ,is))))))))))))))))
		(theorem F bcn_addressLow ((Ls B X class) (bound m n set)) (str #"blt_address Ls B X -> pNat X /\ paLT X " max32) (named `(iand blt_addressNat (!! eex m (!! eex n ,(on 'anl 'anr 'anr))))))
		(theorem F bcn_addressOf ((Ls B X Y class)) "X = Y -> (blt_address Ls B X <-> blt_address Ls B Y)" (proof (by congr)))
		(theorem F bcn_bothOf ((Ls L M X Y class)) #"X = Y -> (blt_address Ls L X /\ blt_address Ls M X <-> blt_address Ls L Y /\ blt_address Ls M Y)" (proof (by congr)))
		(theorem F bcn_reachC ((F Q W X Z class)) (str "W = Z -> (" (reaches "W" "X") " <-> " (reaches "Z" "X") ")") (proof (by congr)))
		(theorem F bcn_meansOne ((V Ls Z P L M F class) (bound x set))
			#"blt_means V Ls Z P L F /\ blt_means V Ls Z P M F -> E. x (blt_address Ls L x /\ blt_address Ls M x)"
			(let* ((one (on 'anl 'anr)) (two 'anr) (low (λ (side) `(Lsyl bcn_addressLow ,(pth side 'anl 'anl)))))
				(named `(Lmpd anl (!! opsElim x2 (!! opsElim w2 (exp (Lmpd ,(on 'anl 'anr) (!! opsElim x1 (!! opsElim w1 (exp (!! xPut x xSetS (mpbird (Lsyl bcn_bothOf anr) (Lsyl (iand ,(pth one 'anl 'anl)
					(mpbird (Lsyl bcn_addressOf (Lsyl bcn_reachOne (iand (iand (iand ,(fst (low one)) ,(fst (low two))) (iand ,(snd (low one)) ,(snd (low two))))
							(iand ,(pth one 'anr) (mpbird (Lsyl bcn_reachC (Lsyl bcn_fourOne (iand ,(pth one 'anl 'anr) ,(pth two 'anl 'anr)))) ,(pth two 'anr))))))
						,(pth two 'anl 'anl))) anl))))))))))))))
		(theorem F bcn_meansKind ((V Ls Z P B F class) (bound x w set)) (str #"blt_means V Ls Z P B F -> " (kind "F")) (named '(!! eex x (!! eex w (Lmpd anr (eord (exp (orld anrl)) (exp (orrd anrl))))))))
		(theorem F bcn_meansFour ((V Ls Z P B F class) (bound x w set)) #"blt_means V Ls Z P B F -> E. w blt_four V P w" (named `(!! eex x (!! eximi w ,(on 'anl 'anr)))))
))
