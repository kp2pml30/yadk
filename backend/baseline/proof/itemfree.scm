# The words of the item stay where a way writes octets: they are apart from `pos` and from the 16 octets behind those that are written already
#
#   (behind-text Q)                  the items of a way that emits and then reads the word at the base Q; behind `here` and those of the word
#   (text-proofs STATE Q FIELD)      their proofs in a row, where that word is FIELD, with those of `item-proofs`
(define-library (backend baseline proof itemfree)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof regions) region-less)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof chains) has)
		(only (backend baseline proof rowchains) item-word item-proofs)
		(prefix (only (backend baseline proof rowchains) F) backend/baseline/proof/rowchains:))
	(export F behind-text text-proofs)
	(begin
		(define F (unit "backend/baseline/proof/itemfree"))
		(import-unit F backend/baseline/proof/rowchains:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define here "(pAdd Q K)")
		(define (beside x y) (str "((pNat " x #" /\ pNat " y #") /\ (pNat " here #" /\ pNat (pAdd " here #" u8))) /\ (~ paLT " here " " y #" \/ ~ paLT " x " (pAdd " here " u8))"))
		(define given #"(bls_order A B C O S /\ blm_far (blr_behind A S) T) /\ blt_at M T Q K X")
		(theorem F blr_freeC ((X Y Q K class) (x y set)) (str #"x = X /\ y = Y -> ((" (beside "x" "y") ") <-> (" (beside "X" "Y") "))") (proof (by congr)))
		# the word and 1 region of what is written, from X to Y
		(define (beside-region region x-set y-set)
			(let ((far `(Lsyl blm_farLeft (iand (Lsyl blm_farLess (iand ,(on 'anl 'anr) (Lsyl blm_lessSpan ,(on 'anr 'anr 'anl 'anr)))) ,(region-less (on 'anl 'anl) region '(("blocks" "args") ("places" End)))))) (eqs '(iand anlr anr)))
				`(!! opsUse x (La1i ,x-set) (!! opsUse y (La1i ,y-set) (mpbid (Lsyl blr_freeC ,eqs)
					(Lsyl (!! blr_farSpanAt x y blm_addSet blm_addSet) (iand (Lsyl ,far anll) (mpbird (Lsyl blr_pairC ,eqs) (La1i (blm_spanHas ,x-set ,y-set))))))))))
		(theorem F blr_freePos1 ((M A B C O S T Q K X class) (bound x y set)) (str given " -> " (beside "(pAdd A blf_pos)" "(pAdd A blf_out_end)"))
			(beside-region '(("pos" "out-end")) 'blm_addSet 'blm_addSet))
		(theorem F blr_freeOut1 ((M A B C O S T Q K X class) (bound x y set) (hO "xSet O")) (str given " -> " (beside "O" "(pAdd A S)"))
			(beside-region '((O End)) 'hO 'blm_addSet))

		(theorem F pub blr_freePos ((M A B C O S T Q K X class)) (str given " -> blm_apart (pAdd A blf_pos) (pAdd A blf_out_end) (pAdd " here " mz) (pAdd " here " u8)")
			(named '(Lmpd (Lsyl anr (!! blr_freePos1 x y)) (eord (exp (orrd (Lsyl bll_placeFrom (iand (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl (!! blr_freePos1 x y) anl)))) anr)))) (exp (orld anr))))))
		(theorem F blr_freeOver ((O I H class)) #"((pNat O /\ pNat I) /\ pNat H) /\ ~ paLT O (pAdd H u8) -> ~ paLT (pAdd (pAdd O I) mz) (pAdd H u8)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_freeUnder ((O I R E H class))
			#"(((pNat O /\ pNat I) /\ (pNat R /\ pNat E)) /\ pNat H) /\ (~ paLT E (pAdd (pAdd (pAdd O I) R) u10) /\ ~ paLT H E) -> ~ paLT (pAdd H mz) (pAdd (pAdd O I) u10)"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub blr_freeOut ((M A B C O S T Q K X I R class) (hO "xSet O"))
			(str "(" given #") /\ (pNat I /\ bls_room A O S I R) -> blm_apart (pAdd (pAdd O I) mz) (pAdd (pAdd O I) u10) (pAdd " here " mz) (pAdd " here " u8)")
			(let* ((all '(Lsyl (!! blr_freeOut1 x y hO) anl)) (nats (pth all 'anl)) (up (λ (p) `(Lsyl ,p anl))) (nO (pth nats 'anl 'anl)) (nH (pth nats 'anr 'anl)) (nI (on 'anr 'anl)))
				(named `(Lmpd ,(snd all) (eord
					(exp (orrd (Lsyl blr_freeUnder (iand (iand (iand (iand ,(up nO) ,(up nI)) (iand ,(up (on 'anr 'anr 'anl)) ,(up (pth nats 'anl 'anr)))) ,(up nH)) (iand ,(up (on 'anr 'anr 'anr)) anr)))))
					(exp (orld (Lsyl blr_freeOver (iand (iand (iand ,(up nO) ,(up nI)) ,(up nH)) anr)))))))))

		(define (behind-text q) `((apart A "pos" "out-end" ,q 0 8) (apart O 0 16 ,q 0 8)))
		(define (text-proofs st q field)
			(let* ((core (λ (k) (core-of (has st 'core) k))) (word `(iand (iand ,(core 'order) ,(pth (has st 'item) 'anl 'anr)) ,(item-word st field))))
				(append (item-proofs st q field)
					(list (cons `(apart A "pos" "out-end" ,q) `(Lsyl blr_freePos ,word)) (cons `(apart O 0 16 ,q) `(Lsyl (blr_freeOut hO) (iand ,word (iand ,(core 'nat-i) ,(core 'room)))))))))
))
