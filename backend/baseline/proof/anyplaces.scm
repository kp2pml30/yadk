# The word of a place, for a name of any width: it is of this block, or of one in front, where the only width is 0
(define-library (backend baseline proof anyplaces)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) tr)
		(prefix (only (backend baseline proof operands) F) backend/baseline/proof/operands:)
		(prefix (only (backend baseline proof letrows) F) backend/baseline/proof/letrows:))
	(export F old-place)
	(begin
		(define F (unit "backend/baseline/proof/anyplaces"))
		(import-unit F backend/baseline/proof/operands:F)
		(import-unit F backend/baseline/proof/letrows:F)
		(define (strs xs) (foldr string-append "" xs))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(theorem F blr_oldNot ((H G class)) #"(pNat H /\ pNat G) /\ paLT H G -> ~ H = G" (proof (by lia :cert (lt ((0 1))))))
		(theorem F blr_oldBelow ((H G N class)) #"((pNat H /\ pNat G) /\ pNat N) /\ (paLT H G /\ paLT G N) -> paLT H N" (proof (by lia :cert ((0 1) (1 1)))))
		(define (loads y x) (strs (list "mem_raw_loadRel M (blk_name A (natv " y ")) u8 " x)))
		(define (own-place y t) (strs (list "((pNat " t #" /\ paLT " t #" u100) /\ " (loads y (strs (list "(pAdd " t " (pAdd (pMul u100 W) (pMul u10000 G)))"))) ")")))
		# the place of Y is one of the block H in front, and K are its kind and width
		(define (old-place y k h) (strs (list "(((pNat " k #" /\ paLT " k #" u10000) /\ (pNat " h #" /\ paLT " h #" G)) /\ " (loads y (strs (list "(pAdd " k " (pMul u10000 " h "))"))) ")")))
		# Rebind the generation and word after opening blr_isOut: its witnesses must be fresh for the conclusion of blr_anyWord.
		(theorem F blr_oldPlaceC ((M A G Y K H class) (g r set))
			(strs (list #"g = H /\ r = K -> (" (old-place "Y" "r" "g") " <-> " (old-place "Y" "K" "H") ")")) (proof (by congr)))
		(theorem F blr_oldPlaceIn ((M A G Y class) (k h set) (bound g r set))
			(strs (list (old-place "Y" "k" "h") " -> E. g E. r " (old-place "Y" "r" "g")))
			'(!! xPut g xSetS (!! xPut r xSetS (mpbird (Lsyl blr_oldPlaceC (iand anlr anr)) anll))))
		(theorem F pub blr_anyWord ((M A G U D Y W class) (bound t g r set) (hW "xSet W"))
			(strs (list #"((bls_places M A G U D /\ (sx_isNat Y /\ bls_isName (natv Y))) /\ blr_single D) /\ pr (natv Y) W e. D -> (E. t ((pNat W /\ paLT W u100) /\ "
				(own-place "Y" "t") #")) \/ (W = mz /\ E. g E. r " (old-place "Y" "r" "g") ")"))
			# the context is ((what `bls_is` says) /\ (((the word of the place) /\ the premises) /\ its width is W)) /\ 1 of the 2 cases
			(let* ((out (on 'anl 'anl)) (nums (pth out 'anl 'anl)) (nats (fst nums)) (word (snd (fst out))) (load (on 'anl 'anr 'anl 'anl 'anl 'anl)) (eq (on 'anl 'anr 'anr)))
				(define own
					(let* ((in (λ (p) `(Lsyl ,p anl))) (kind 'anr) (nT (pth kind 'anl 'anl 'anl)) (nW (pth kind 'anl 'anl 'anr)) (less (pth kind 'anl 'anr)) (sum (snd kind)) (w-is (in eq)))
						`(Lmpd (Lsyl (!! blr_kindOut t) ,(on 'anr 'anr)) (!! eximd t (exp
							(iand (iand (mpbid (Lsyl bNatCong ,w-is) ,nW) (mpbid (Lsyl word_ltCongL ,w-is) (Lsyl blr_widthBound (iand (iand (iand ,nT ,nW) ,sum) ,(in (snd nums))))))
								(iand (iand ,nT ,less)
									(mpbid ,(congr 'congr_mem_raw_loadRel same same same
											(tr (in word) `(sylc pAddEq ,sum ,same) `(Lsyl blr_wideSplit (iand (iand ,nT ,nW) ,(in (fst nats))))
												`(sylc pAddEq ,same (sylc pAddEq (sylc pMulEq ,same ,w-is) (sylc pMulEq ,same ,(on 'anl 'anr 'anl))))))
										,(in load)))))))))
				(define old
					`(iand ,(tr `(opsSym ,eq) (on 'anr 'anr 'anr))
						(Lsyl (!! blr_oldPlaceIn g r) (iand (iand (iand ,(snd nats) ,(snd nums)) (iand ,(fst nats) ,(on 'anr 'anl)))
							(mpbid ,(congr 'congr_mem_raw_loadRel same same same word) ,load)))))
				(named `(Lmpd (Lmpd ,(on 'anl 'anl 'anr) (Lsyl (!! blr_placeAt n x v w) (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anl 'anr 'anl))))
					(Lcom12 (!! eex x (!! eex v (!! eex w (exp
						(Lmpd (Lmpd (iand ,(on 'anl 'anr 'anr) ,(on 'anr 'anr)) (Lsyl (Lsyl (!! blr_singlePair i j k sxd_natvSet xSetS hW) ,(on 'anl 'anr)) anr))
							(exp (Lmpd (Lsyl (!! blr_isOut g1 r1) ,(on 'anl 'anl 'anr 'anl)) (Lcom12 (!! eex g1 (!! eex r1 (exp
								(Lmpd ,(on 'anl 'anr) (eord
									(exp (orld ,own)) (exp (orrd ,old))))))))))))))))))))
))
