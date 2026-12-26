# A queue in the entries from N on, without a head: how it grows at both ends and moves, for `free`, which builds the ring anew
(define-library (backend baseline proof slots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend baseline proof kepts) F) backend/baseline/proof/kepts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/slots"))
		(import-unit F backend/baseline/proof/kepts:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define set '(La1i ws_setSet))
		(define sets '(La1i (iani ws_setSet ws_setSet)))
		(define (end-set c) `(sylc sx_Cons_set (sylc sx_slot_set ,set ,set) (Lsyl sx_indSet ,c)))
		(define (cons-t x l) `(sylc sx_isList_Cons ,x ,l))
		(define (first-of eq) (tr '(opsSym (La1i sx_arg1Node)) `(Lsyl sxx_arg1Eq ,eq) '(La1i sx_arg1Node)))
		(define (rest-of eq) (tr '(opsSym (La1i sx_arg2Node)) `(Lsyl sxx_arg2Eq ,eq) '(La1i sx_arg2Node)))
		(define (slot-t d y) `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,d ,y)))
		(define (up1 p) `(Lsyl ,p anl))
		(define (nat-len p) `(Lsyl blg_lenNat ,p))

		(define (at m j d y) (str "(mem_raw_loadRel " m " (bls_entry A " j ") u8 (bls_word " d " " y #") /\ (pNat (natv " y #") /\ paLT (natv " y ") blc_names))"))
		(define (split q d y b c) (str "((sx_isList sxt_Slot " b #" /\ sx_isList sxt_Slot " c #") /\ " q " = list_append " b " (sx_Cons (sx_slot " d " " y ") " c "))"))
		(define (len q) (str "(natv (list_len " q "))"))
		(def F blr_slots ((M A N Q class) (dummy d y b c set)) wff (str "A. d A. y A. b A. c (" (split "Q" "d" "y" "b" "c") " -> " (at "M" (str "(pAdd N " (len "b") ")") "d" "y") ")"))
		# what the L entries from N on have in M, those from P on have in W
		(def F blr_copied ((M W A N P L class) (dummy j x set)) wff
			#"A. j A. x ((pNat j /\ paLT j L) /\ mem_raw_loadRel M (bls_entry A (pAdd N j)) u8 x -> mem_raw_loadRel W (bls_entry A (pAdd P j)) u8 x)")
		(define F (congr-lemmas F '((blr_slots 4 #t))))

		(theorem F blr_slotsAt ((M A N Q D Y B C class)) (str #"(blr_slots M A N Q /\ (ws_isSet D /\ ws_isSet Y)) /\ " (split "Q" "D" "Y" "B" "C") " -> " (at "M" (str "(pAdd N " (len "B") ")") "D" "Y"))
			(let* ((e (λ (k i) (let loop ((i i)) (if (= i k) 'anr `(Lsyl ,(loop (+ i 1)) anl))))) (d (e 4 1)) (y (e 4 2)) (b (e 4 3)) (c (e 4 4)) (g (up 4)) (s (pth g 'anr)))
				(named `(!! opsUse d ,(on 'anl 'anr 'anl) (!! opsUse y (Lsyl ,(on 'anl 'anr 'anr) anl) (!! opsUse b (Lsyl sx_indSet ,(pth (up 2) 'anr 'anl 'anl)) (!! opsUse c (Lsyl sx_indSet ,(pth (up 3) 'anr 'anl 'anr))
					(mpbid (Lsyl bls_slotC (iand (sylc pAddEq ,same (Lsyl natvEq (Lsyl list_lenEq ,b))) (iand ,d ,y)))
						(Lmpd (iand (iand (mpbird (Lsyl sx_indCong ,b) ,(pth s 'anl 'anl)) (mpbird (Lsyl sx_indCong ,c) ,(pth s 'anl 'anr)))
								,(tr (snd s) `(opsSym (sylc list_appendEq ,b (sylc sx_Cons_eq (sylc sx_slot_eq ,d ,y) ,c)))))
							(Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl (!! eal y) (Lsyl (!! eal d) ,(pth g 'anl 'anl))))))))))))))
		(define (all4 body) (named `(!! iald d (!! iald y (!! iald b (!! iald c (exp ,body)))))))
		(define (of p b c eq) `(Lsyl blr_slotsAt (iand (iand ,p ,sets) (iand (iand ,b ,c) ,eq))))
		(theorem F blr_slotsNone ((M A N class)) "T. -> blr_slots M A N sx_Nil"
			(all4 `(sylc absurd (La1i (ax_mp (iani ws_setSet ws_setSet) abl_slotNil)) (Lsyl abl_slotI anr))))

		# --Another slot, at the end or in front
		(theorem F blr_slotsEnd ((M A N Q D Y class))
			(str #"((sx_isNat D /\ sx_isNat Y) /\ sx_isList sxt_Slot Q) /\ (blr_slots M A N Q /\ " (at "M" (str "(pAdd N " (len "Q") ")") "D" "Y") ") -> blr_slots M A N (list_append Q (sx_Cons (sx_slot D Y) sx_Nil))")
			(let* ((g (on 'anl)) (types (on 'anl 'anl)))
				(named `(!! iald d (!! iald y (!! iald b (!! iald c (exp
					(Lmpd (Lmpd anr (Lsyl (!! eal c) (Lsyl (!! eal y) (Lsyl (!! eal d) (Lsyl (!! eal b) (sylc blg_endsAll ,(slot-t (pth types 'anl 'anl) (pth types 'anl 'anr)) ,(snd types)))))))
						(eord
							(exp (mpbird (Lsyl bls_slotC (iand (sylc pAddEq ,same (Lsyl natvEq (Lsyl list_lenEq (Lsyl anl anr)))) (iand ,(first-of '(Lsyl anr anr)) ,(rest-of '(Lsyl anr anr)))))
								,(up1 (on 'anl 'anr 'anr))))
							(exp (Lmpd (Lsyl (bi1i (!! blg_tailIs e)) ,(on 'anr 'anl)) (!! opsElim e (exp
								,(of (up1 (up1 (on 'anl 'anr 'anl))) (up1 (up1 (on 'anr 'anl 'anl))) (on 'anr 'anl) (on 'anr 'anr))))))))))))))))
		(theorem F blr_frontHere ((N E class)) #"pNat N /\ E = mz -> pAdd N E = N" (proof (by lia :cert ((0 1)))))
		(theorem F blr_frontNext ((N E L class)) #"(pNat N /\ pNat L) /\ E = ms L -> pAdd N E = pAdd (ms N) L" (proof (by lia :cert ((0 1)))))
		(theorem F blr_slotsFront ((M A N R D Y class))
			(str #"((sx_isNat D /\ sx_isNat Y) /\ (sx_isList sxt_Slot R /\ pNat N)) /\ (" (at "M" "N" "D" "Y") #" /\ blr_slots M A (ms N) R) -> blr_slots M A N (sx_Cons (sx_slot D Y) R)")
			(let* ((nat-n (on 'anl 'anl 'anl 'anr 'anr)) (c (on 'anl 'anr 'anl 'anr)) (eq (on 'anl 'anr 'anr)) (app (λ (p) `(sylc list_appendEq ,p ,same)))
					(none (tr eq (app 'anr) (mp* 'blg_catNil nil-t (end-set c)))))
				(all4 `(Lmpd (Lsyl (!! abl_listCase a f) ,(on 'anr 'anl 'anl)) (eord
					(exp (mpbird (Lsyl bls_slotC (iand (Lsyl blr_frontHere (iand ,nat-n ,(tr '(Lsyl natvEq (Lsyl list_lenEq anr)) '(La1i blg_lenNone))))
							(iand ,(sym (first-of (first-of none))) ,(sym (rest-of (first-of none)))))) ,(on 'anl 'anl 'anr 'anl)))
					(!! opsElim a (!! opsElim f (exp
						,(let* ((both (on 'anr 'anl)) (some (tr eq (app '(Lsyl anr anr)) (mp* 'blg_catCons (cons-t (fst both) (snd both)) (end-set c)))))
							`(mpbird (Lsyl bls_slotC (iand (Lsyl blr_frontNext (iand (iand ,nat-n ,(nat-len (snd both))) ,(tr '(Lsyl natvEq (Lsyl list_lenEq (Lsyl anr anr))) `(Lsyl blg_lenCons ,both)))) (iand ,same ,same)))
								,(of (on 'anl 'anl 'anr 'anr) (snd both) c (rest-of some))))))))))))

		# --The same slots elsewhere
		(theorem F blr_beforeEnd ((B C Q class)) #"(pNat B /\ pNat C) /\ Q = pAdd B (ms C) -> paLT B Q" (proof (by lia :cert ((0 -1)))))
		(theorem F blr_lenSplit ((Q D Y B C class)) (str #"(sx_isList sxt_Slot Q /\ (ws_isSet D /\ ws_isSet Y)) /\ " (split "Q" "D" "Y" "B" "C") " -> " (len "Q") " = pAdd " (len "B") " (ms " (len "C") ")")
			(let* ((b (on 'anr 'anl 'anl)) (c (on 'anr 'anl 'anr)) (eq (on 'anr 'anr))
					(slot `(Lmpd (mpbid (Lsyl blg_listC ,eq) ,(on 'anl 'anl)) (Lmpd ,b (Lsyl blg_slotIn (sylc sx_Cons_set (sylc sx_slot_set ,(on 'anl 'anr 'anl) ,(on 'anl 'anr 'anr)) (Lsyl sx_indSet ,c)))))))
				(tr `(Lsyl blg_lenC ,eq) `(Lmpd ,b (Lsyl blg_lenCat ,(cons-t slot c))) `(sylc pAddEq ,same (Lsyl blg_lenCons (iand ,slot ,c))))))
		(theorem F blr_copiedAt ((M W A N P L X J class) (hX "xSet X")) (str #"blr_copied M W A N P L /\ (pNat J /\ paLT J L) -> mem_raw_loadRel M (bls_entry A (pAdd N J)) u8 X -> mem_raw_loadRel W (bls_entry A (pAdd P J)) u8 X")
			(let* ((j (on 'anl 'anr 'anr)) (load (λ (m) (congr 'congr_mem_raw_loadRel same (congr 'congr_bls_entry same `(sylc pAddEq ,same (Lsyl ,j anl))) same '(Lsyl anr anl)))))
				(named `(!! opsUseNat j ,(on 'anr 'anl) (!! opsUse x (La1i hX) (exp (mpbid ,(load "W")
					(Lmpd (iand (iand (mpbird (Lsyl bNatCong (Lsyl ,j anl)) ,(on 'anl 'anl 'anl 'anr 'anl)) (mpbird ,(congr 'congr_paLT `(Lsyl ,j anl) same) ,(on 'anl 'anl 'anl 'anr 'anr))) (mpbird ,(load "M") anr))
						(Lsyl (!! eal x) (Lsyl (!! eal j) ,(on 'anl 'anl 'anl 'anl)))))))))))
		(theorem F blr_slotsCopied ((M W A N P Q class)) (str #"sx_isList sxt_Slot Q /\ (blr_copied M W A N P " (len "Q") #" /\ blr_slots M A N Q) -> blr_slots W A P Q")
			(let* ((b (nat-len (on 'anr 'anl 'anl))) (c (nat-len (on 'anr 'anl 'anr))) (old (of (on 'anl 'anr 'anr) (on 'anr 'anl 'anl) (on 'anr 'anl 'anr) (on 'anr 'anr)))
					(before `(Lsyl blr_beforeEnd (iand (iand ,b ,c) (Lsyl blr_lenSplit (iand (iand ,(on 'anl 'anl) ,sets) anr))))))
				(all4 `(iand (Lmpd ,(fst old) (Lsyl (blr_copiedAt blm_addSet) (iand ,(on 'anl 'anr 'anl) (iand ,b ,before)))) ,(snd old)))))
		# with the head 0 they are the ring
		(theorem F blr_noneBefore ((N class)) "pNat N -> pAdd mz N = N" (proof (by lia)))
		(theorem F blr_slotsRing ((M A Q class)) "blr_slots M A mz Q -> bls_ring M A mz Q"
			(let ((b (nat-len (on 'anr 'anl 'anl 'anl))) (lists (on 'anr 'anl)))
				(named `(!! iald d (!! iald y (!! iald b (!! iald c (!! iald j (exp
					(mpbird (Lsyl bls_slotC (iand ,(tr `(opsSym (Lsyl blg_home (iand ,b ,(on 'anr 'anr)))) `(opsSym (Lsyl blr_noneBefore ,b))) (iand ,same ,same)))
						,(of 'anl (pth lists 'anl 'anl) (pth lists 'anl 'anr) (snd lists))))))))))))
))
