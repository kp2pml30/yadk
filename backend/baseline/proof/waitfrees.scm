# A block that starts pays for each of its tallies from what the price of all that waits falls by
(define-library (backend baseline proof waitfrees)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr sym)
		(backend object proof tac)
		(prefix (only (backend baseline proof waitpays) F) backend/baseline/proof/waitpays:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/waitfrees"))
		(import-unit F backend/baseline/proof/waitpays:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define (from k . steps) (apply pth (cons (up k) steps)))
		(define (with x e body) `(Lmpd ,e (!! opsElim ,x (exp ,body))))

		# --What has started with the block F
		(theorem F bcn_blockC ((F G T Z Y class) (bound o set)) #"Z = Y -> (E. o (blt_starts F o /\ Z = pr o (pr G T)) <-> E. o (blt_starts F o /\ Y = pr o (pr G T)))" (proof (by congr)))
		(theorem F bcn_blockOut((F G T class) (m l set) (hP "xSet (pr G T)")) #"blt_starts F l /\ bly_has (blt_block F G T) m -> m = l"
			(named (with 'w1 'anr (with 'o1 '(Lsyl (!! sx_abE z v (!! bcn_blockC o1)) anr)
				(tr (fst `(xInjD ,S ,S ,S hP ,(on 'anr 'anr))) `(Lsyl bly_startsOne (iand ,(on 'anr 'anl) ,(from 2 'anl))))))))
		(theorem F bcn_startsC ((F A B class)) "A = B -> (blt_starts F A <-> blt_starts F B)" (proof (by congr)))
		(theorem F bcn_blockIn((F G T class) (m l set) (hP "xSet (pr G T)")) #"blt_starts F l /\ m = l -> bly_has (blt_block F G T) m"
			(named `(!! xPut w1 hP (sylc (!! sx_abI z v (!! bcn_blockC o1)) (La1i (xSetP ,S ,S)) (!! xPut o1 ,S (iand
				(mpbird (Lsyl bcn_startsC anr) ,(from 2 'anl)) (sylc xPairEq ,(tr (from 2 'anr) (sym 'anr)) ,(from 1 'anr))))))))
		(theorem F bcn_blockAdds ((F G T class) (u l set) (hP "xSet (pr G T)")) "blt_starts F l -> bcn_adds u l (blm_and u (blt_block F G T))"
			(named `(!! iald m (ibid
				(exp (Lmpd (Lsyl bly_hasBoth anr) (eord (exp (orld anr)) (exp (orrd (Lsyl (bcn_blockOut hP) (iand ,(from 1 'anl) anr)))))))
				(exp (Lmpd anr (eord (exp (Lsyl bly_hasLeft anr)) (exp (Lsyl bly_hasRight (Lsyl (bcn_blockIn hP) (iand ,(from 1 'anl) anr)))))))))))
		(theorem F bcn_blockSet ((F G T class) (o set) (hP "xSet (pr G T)")) "blt_starts F o -> xSet (blt_block F G T)"
			(named `(!! opsUse y (La1i (xSetP ,S hP)) (!! opsUse u (La1i (! hullExists y y u)) (Lsyl (!! bsSep s j) (!! iald j (exp
				,(with 'p '(Lsyl (!! bly_blockAt p) anr)
					`(Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElL
						,(tr (on 'anl 'anl 'anl 'anr) `(sylc xPairEq (Lsyl bly_startsOne (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anr 'anl))) ,same) (sym '(Lsyl anr anr)))
						(Lsyl sx_elOf (Lsyl (bi2i mMember) ,(on 'anl 'anl 'anr 'anr))))))))))))))

		# --What it pays
		(define waits "bcn_waits K V Ls Z Nb")
		(define (lower w) (str "E. h ((pNat h /\\ pr " w " h e. " waits #") /\ ~ paLT f (pAdd q h))"))
		(theorem F bcn_addsC ((U L W X class)) "W = X -> (bcn_adds U L W <-> bcn_adds U L X)" (proof (by congr)))
		(theorem F bcn_lowerC ((K V Ls Z Nb W X class) (f q set) (bound h set)) (str "W = X -> (" (lower "W") " <-> " (lower "X") ")") '(:steps (by congr)))
		(theorem F pub bcn_waitsFrees ((K V Ls Z Nb F G T class) (l set) (bound q p n u f h set) (hP "xSet (pr G T)"))
			(str #"((pNat K /\ pNat (x_len V)) /\ (bcn_alone Ls Nb /\ (pNat l /\ paLT l Nb))) /\ blt_starts F l -> "
				#"E. q ((pNat q /\ A. p A. n (blr_tally V Ls Z l p n -> ~ paLT q (pMul K n))) /\ A. u A. f ((~ bly_has u l /\ pr u f e. " waits ") -> " (lower "(blm_and u (blt_block F G T))") "))")
			(let ((size (λ steps `(sylc pMulNat ,(apply on (append steps '(anl anl anl anl))) ,(apply on (append steps '(anr anl)))))) (put `(mEqTrd anr ,(at 2 1))))
				(named (with 'e1 `(Lsyl (!! bcn_total e1) (sylc pMulNat (La1i ,(bkM-nat 2)) ,(on 'anl 'anl 'anr)))
					`(!! opsUse q1 (Lsyl abl_natSet ,(size)) (!! xPut q ,S (iand
						(iand (mpbird (Lsyl bNatCong ,put) (Lsyl ,(size) ,(up 2)))
							(!! iald p (!! iald n (exp (Lsyl bcn_covered (iand (iand (iand ,(from 3 'anl 'anl 'anl) ,(from 3 'anr)) (Lsyl ,put anl)) anr))))))
						(!! iald u (!! iald f (exp (!! opsUse w1 (Lsyl bly_andSets (iand (La1i ,S) (Lsyl (bcn_blockSet hP) ,(from 3 'anl 'anr))))
							(mpbid (Lsyl (!! bcn_lowerC h) anr) (Lsyl (!! bcn_taken h) (iand
								(iand ,(from 4 'anl 'anl) (iand ,(from 4 'anr) (Lsyl ,put ,(up 2))))
								(iand (iand (mpbird (Lsyl bcn_addsC anr) (Lsyl (bcn_blockAdds hP) ,(from 4 'anl 'anr))) ,(from 1 'anr 'anl)) ,(from 1 'anr 'anr))))))))))))))))
))
