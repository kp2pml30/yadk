# What the blocks that haven't started may still cost: K for each place that means one of them. A block that starts pays from it for all that waits for it
(define-library (backend baseline proof waitpays)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx text terms) eqs)
		(only (bootstrap sx lib context) tr sym)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof items) wits)
		(prefix (only (backend baseline proof waitprices) F) backend/baseline/proof/waitprices:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/waitpays"))
		(import-unit F backend/baseline/proof/waitprices:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define (from k . steps) (apply pth (cons (up k) steps)))
		(define double "(pMul u2 (x_len V))")

		(define waits "bcn_waits K V Ls Z Nb")
		(define (price u f) (str "E. n (bcn_count (bcn_opens V Ls Z Nb " u ") " double #" n /\ " f " = pMul K n)"))
		(def F bcn_waits ((K V Ls Z Nb class) (dummy u f n set)) class (str "relationClass u f (" (price "u" "f") ")"))
		(theorem F bcn_priceC ((K V Ls Z Nb class) (u f v g set) (bound n set)) (str #"u = v /\ f = g -> (" (price "u" "f") " <-> " (price "v" "g") ")") '(:steps (by congr)))
		(theorem F bcn_priceAt ((K V Ls Z Nb class) (u f set) (bound n set)) (str "pr u f e. " waits " <-> " (price "u" "f"))
			(named `(bitr (bicom xEdge) (!! relationAt u1 f1 @ exp @ Lsyl (!! bcn_priceC n) (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(define sized #"(pNat K /\ pNat (x_len V))")
		# what the value of an E. is, put under its name by way of a 2nd one
		(define put `(mEqTrd anr ,(at 2 1)))
		(define (whole p)`(sylc pMulNat (La1i ,(bkM-nat 2)) ,(snd p)))

		# --Each set of blocks has 1 price
		(theorem F pub bcn_waitsTotal ((K V Ls Z Nb class) (u set) (bound f set)) (str sized #" -> E. f (pNat f /\ pr u f e. " waits ")")
			(let ((nat-f `(sylc pMulNat ,(on 'anl 'anl) ,(on 'anr 'anl))))
				(named `(Lmpd (Lsyl (!! bcn_total n1) ,(whole 'Lid)) (!! opsElim n1 (exp (!! opsUse f1 (Lsyl abl_natSet ,nat-f) (!! xPut f ,S
					(iand (mpbird (Lsyl bNatCong ,put) (Lsyl ,nat-f ,(up 2))) (Lsyl (bi2i (!! bcn_priceAt n1)) (Lsyl (!! iex n1) (iand ,(from 2 'anr 'anr) ,put))))))))))))
		(theorem F pub bcn_waitsOnce ((K V Ls Z Nb class) (u f g set)) (str sized #" /\ (pr u f e. " waits #" /\ pr u g e. " waits ") -> f = g")
			(named `(Lmpd (Lsyl (bi1i (!! bcn_priceAt n1)) anrl) (!! opsElim n1 (exp (Lmpd (Lsyl (bi1i (!! bcn_priceAt n2)) ,(on 'anl 'anr 'anr)) (!! opsElim n2 (exp
				,(tr (on 'anl 'anr 'anr) `(Lsyl Tmuleq2 (Lsyl anr (Lsyl bcn_only (iand ,(whole (from 2 'anl)) (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl)))))) (sym (on 'anr 'anr)))))))))))

		# --Products
		(define nats #"((pNat K /\ pNat A) /\ pNat C)")
		(theorem F bcn_overBy ((A C I class)) #"((pNat A /\ pNat C) /\ pNat I) /\ pAdd (ms A) I = ms C -> C = pAdd A I" (proof (by lia :cert ((0 -1)))))
		(theorem F bcn_sumOver ((A I class)) #"pNat A /\ pNat I -> ~ paLT (pAdd A I) A" (proof (by lia)))
		(theorem F bcn_moreTimes ((K A C class) (bound i set)) (str nats #" /\ ~ paLT C A -> ~ paLT (pMul K C) (pMul K A)")
			(let* ((k (from 1 'anl 'anl 'anl)) (a (from 1 'anl 'anl 'anr)) (c (from 1 'anl 'anr)) (i '(Lsyl indNatCv anrl)))
				`(Lmpd (Lsyl bcn_under (iand (iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anr)) anr)) (!! opsElim i (exp
					(mpbird (noteqd ,(congr 'congr_paLT (tr `(Lsyl Tmuleq2 (Lsyl bcn_overBy (iand (iand (iand ,a ,c) ,i) anrr))) `(Dmuladd ,k ,a ,i)) same))
						(Lsyl bcn_sumOver (iand (sylc pMulNat ,k ,a) (sylc pMulNat ,k ,i)))))))))

		# --Block l starts
		(define blocks #"(bcn_alone Ls Nb /\ (pNat l /\ paLT l Nb))")
		(define covers (str "A. p A. n (blr_tally V Ls Z l p n -> ~ paLT q (pMul K n))"))
		(define (takes u w f h) (str "(((bcn_adds " u " l " w #" /\ ~ bly_has " u #" l) /\ pr " u " " f " e. " waits ") -> E. " h " ((pNat " h #" /\ pr " w " " h " e. " waits #") /\ ~ paLT " f " (pAdd q " h ")))"))
		(define (paid q) (str #"((pNat q /\ " covers #") /\ A. u A. w A. f " (takes "u" "w" "f" "h") ")"))
		(theorem F bcn_covered ((K V Ls Z class) (l q e p n set))
			(str "((" sized #" /\ (pNat e /\ bcn_count (bcn_places V Ls Z l) " double #" e)) /\ q = pMul K e) /\ blr_tally V Ls Z l p n -> ~ paLT q (pMul K n)")
			(let* ((g (λ steps (apply on (append '(anl anl) steps)))) (under `(Lsyl bcn_tallyUnder (iand (iand ,(g 'anl 'anr) anr) ,(g 'anr 'anr)))))
				(named `(mpbird (noteqd ,(congr 'congr_paLT (on 'anl 'anr) same)) (Lsyl bcn_moreTimes (iand (iand (iand ,(g 'anl 'anl) ,(fst under)) ,(g 'anr 'anl)) ,(snd under)))))))
		(theorem F bcn_timesTurn ((X Y class)) #"pNat X /\ pNat Y -> pAdd X Y = pAdd Y X" (proof (by lia)))
		(theorem F bcn_taken ((K V Ls Z Nb class) (l q e u w f set) (bound h set))
			(str "((" sized #" /\ " blocks #") /\ ((pNat e /\ bcn_count (bcn_places V Ls Z l) " double #" e) /\ q = pMul K e)) /\ ((bcn_adds u l w /\ ~ bly_has u l) /\ pr u f e. " waits
				#") -> E. h ((pNat h /\ pr w h e. " waits #") /\ ~ paLT f (pAdd q h))")
			# in ((GIVEN /\ the price of u) /\ that of w) /\ h
			(let* ((k (λ (d) (from d 'anl 'anl 'anl 'anl))) (len (λ (d) `(Lsyl ,(whole 'Lid) ,(from d 'anl 'anl 'anl)))) (nat-h `(sylc pMulNat ,(k 2) ,(on 'anr 'anl)))
					(two `(Lsyl bcn_two (iand
						(iand (Lsyl (!! bcn_startsParts i1 m1) (iand ,(from 4 'anl 'anl 'anr) (iand ,(from 4 'anr 'anl 'anr) ,(from 4 'anr 'anl 'anl)))) ,(len 4))
						(iand ,(from 2 'anr 'anr) (iand ,(from 4 'anl 'anr 'anl 'anr) ,(from 3 'anr 'anl))))))
					(a (from 2 'anr 'anl)) (e (from 4 'anl 'anr 'anl 'anl)) (c (pth two 'anl 'anr)))
				(named `(Lmpd (Lsyl (bi1i (!! bcn_priceAt n1)) ,(on 'anr 'anr)) (!! opsElim n1 (exp (Lmpd (Lsyl (!! bcn_total n2) ,(len 1)) (!! opsElim n2 (exp
					(!! opsUse h1 (Lsyl abl_natSet ,nat-h) (!! xPut h ,S (iand
						(iand (mpbird (Lsyl bNatCong ,put) (Lsyl ,nat-h ,(up 2))) (Lsyl (bi2i (!! bcn_priceAt n2)) (Lsyl (!! iex n2) (iand ,(from 2 'anr 'anr) ,put))))
						(mpbird (noteqd ,(congr 'congr_paLT (from 3 'anr 'anr) (tr `(sylc pAddEq ,(from 4 'anl 'anr 'anr) ,put)
								`(Lsyl bcn_timesTurn (iand (sylc pMulNat ,(k 4) ,e) (sylc pMulNat ,(k 4) ,a))) (sym `(Dmuladd ,(k 4) ,a ,e)))))
							(Lsyl bcn_moreTimes (iand (iand (iand ,(k 4) (sylc pAddNat ,a ,e)) ,c) ,(snd two))))))))))))))))
		(theorem F pub bcn_waitsStart ((K V Ls Z Nb class) (l set) (bound q p n u w f h set)) (str sized #" /\ " blocks " -> E. q " (paid "q"))
			(named `(Lmpd (Lsyl (!! bcn_total e1) ,(whole (on 'anl))) (!! opsElim e1 (exp (!! opsUse q1 (Lsyl abl_natSet (sylc pMulNat ,(on 'anl 'anl 'anl) ,(on 'anr 'anl))) (!! xPut q ,S (iand
				(iand (mpbird (Lsyl bNatCong ,put) (sylc pMulNat ,(from 2 'anl 'anl 'anl) ,(from 2 'anr 'anl)))
					(!! iald p (!! iald n (exp (Lsyl bcn_covered (iand (iand (iand ,(from 3 'anl 'anl) ,(from 3 'anr)) (Lsyl ,put anl)) anr))))))
				(!! iald u (!! iald w (!! iald f (exp (Lsyl (!! bcn_taken h) (iand (iand ,(from 3 'anl) (iand ,(from 3 'anr) (Lsyl ,put anl))) anr))))))))))))))

		# --All of them cost no more than twice the length of the ELF
		(theorem F pub bcn_waitsMost ((K V Ls Z Nb class) (u f set)) (str sized #" /\ pr u f e. " waits " -> ~ paLT (pMul K " double ") f")
			(named `(Lmpd (Lsyl (bi1i (!! bcn_priceAt n1)) anr) (!! opsElim n1 (exp
				(mpbird (noteqd ,(congr 'congr_paLT same (on 'anr 'anr))) (Lsyl bcn_moreTimes
					(iand (iand (iand ,(on 'anl 'anl 'anl) (Lsyl bcn_countNat (iand ,(whole (on 'anl 'anl)) ,(on 'anr 'anl)))) ,(whole (on 'anl 'anl)))
						(Lsyl (!! bcn_most n1) (iand ,(whole (on 'anl 'anl)) ,(on 'anr 'anl)))))))))))
))
