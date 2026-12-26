# The ring of the compiler is the queue of select.scm: taking the first register and appending it again is 1 store and a step of the head
(define-library (backend baseline proof ring)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend object proof eval) equation)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof queue) F) backend/amd64-baseline/proof/queue:)
		(prefix (only (bootstrap sx-compiler decode nat lcase) F) bootstrap/sx-compiler/decode/nat/lcase:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/ring"))
		(import-unit F backend/baseline/proof/steps:F)
		(import-unit F backend/amd64-baseline/proof/queue:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/lcase:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define k11 (number-text 11))
		(define k12 (number-text 12))

		(define (slots m) `(sx_isList (sxt_Slot) ,m))
		(define goals
			`((blg_catNil (S) (,(slots '(sx_Nil)) (ws_isSet S)) (list_append (sx_Nil) S))
				(blg_catCons (X R S) (,(slots '(sx_Cons X R)) (ws_isSet S)) (list_append (sx_Cons X R) S))))
		(generate F (λ (env mutation) (map (λ (r) (equation env r)) goals)))
		(define nil-t '(La1i sx_isList_Nil))

		# --Lists
		(theorem F blg_lenCons ((X L class)) #"X e. sxt_Slot /\ sx_isList sxt_Slot L -> natv (list_len (sx_Cons X L)) = ms (natv (list_len L))"
			(tr `(Lsyl natvEq ,(mps 'sxa_lenC '(Lsyl sx_elSet anl) '(Lsyl sx_indSet anr) '(sylc sx_isListSized (La1i sxt_SlotSized) (sylc sx_isList_Cons anl anr))))
				'(Lsyl sxa_incV (sylc list_lenTy anr (La1i sxt_SlotSized)))))
		(theorem F blg_lenNat ((L class)) #"sx_isList sxt_Slot L -> pNat (natv (list_len L))" '(Lsyl natvNat (sylc list_lenTy Lid (La1i sxt_SlotSized))))
		(theorem F blg_lenNone () #"natv (list_len sx_Nil) = mz" '(Teqtr (ax_mp (ax_mp (ax_mp sx_isList_Nil (ax_mp sxt_SlotSized sx_isListSized)) sxa_lenN) natvEq) natv_Z))
		(theorem F blg_posUp ((N class)) #"pNat N -> paLT mz (ms N)" (proof (by lia)))
		(theorem F blg_bothUp ((M N class)) #"(pNat M /\ pNat N) /\ paLT M N -> paLT (ms M) (ms N)" (proof (by lia :cert ((0 1)))))
		# where R and S behind it are split, the 2nd part begins with S, or the split is one of R
		(def F local blg_tail ((R B S class) (dummy e set)) wff #"E. e (sx_isList sxt_Slot e /\ R = list_append B (sx_Cons S e))")
		(theorem F blg_tailIs ((R B S class) (bound e set)) #"blg_tail R B S <-> E. e (sx_isList sxt_Slot e /\ R = list_append B (sx_Cons S e))" 'biid)
		(def F local blg_ends ((R S class) (dummy b d y c set)) wff
			(str #"A. b A. d A. y A. c (((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ list_append R (sx_Cons S sx_Nil) = list_append b (sx_Cons (sx_slot d y) c)) -> "
				#"(b = R /\ sx_slot d y = S) \/ (blg_tail R b (sx_slot d y) /\ paLT (natv (list_len b)) (natv (list_len R))))"))
		(theorem F blg_endsCg ((M N S class)) #"M = N -> (blg_ends M S <-> blg_ends N S)" '(:steps (by congr)))
		(define slot-set '(sylc sx_slot_set (La1i ws_setSet) (La1i ws_setSet)))
		(define (end-set c) `(sylc sx_Cons_set ,slot-set (Lsyl sx_indSet ,c)))
		(define (app-l p) `(sylc list_appendEq ,p ,same))
		(define (cons-r p) `(sylc sx_Cons_eq ,same ,p))
		(define (cons-t x l) `(sylc sx_isList_Cons ,x ,l))
		(define (none-of c) (mp* 'blg_catNil nil-t (end-set c)))
		(define (some-of x f c) (mp* 'blg_catCons (cons-t x f) (end-set c)))
		(define (first-of eq) (tr '(opsSym (La1i sx_arg1Node)) `(Lsyl sxx_arg1Eq ,eq) '(La1i sx_arg1Node)))
		(define (rest-of eq) (tr '(opsSym (La1i sx_arg2Node)) `(Lsyl sxx_arg2Eq ,eq) '(La1i sx_arg2Node)))
		(define (cases-of p a b none some)
			`(Lmpd (Lsyl (!! abl_listCase ,a ,b) ,p) (eord (exp ,none) (!! opsElim ,a (!! opsElim ,b (exp ,some))))))
		(define (last-set s) `(sylc sx_Cons_set (Lsyl sx_elSet ,s) (La1i sx_Nil_set)))
		(define (all4 body) `(!! iald b (!! iald d (!! iald y (!! iald c (exp ,body))))))
		(define (z . steps) (apply on (cons 'anl steps)))
		(define (x-in . steps) `(Lsyl sx_elOf ,(apply on (append steps '(anl anl anl anr)))))
		(define (l-in . steps) (apply on (append steps '(anl anl anr))))
		# P with K more facts
		(define (under k p) (if (= k 0) p `(Lsyl ,(under (- k 1) p) anl)))
		(theorem F blg_endsAll ((R S class) (bound e set)) #"S e. sxt_Slot -> sx_isList sxt_Slot R -> blg_ends R S"
			(named (by-list 'blg_endsCg
				(all4 (let((eq (tr (sym (mp* 'blg_catNil nil-t (last-set 'anl))) (on 'anr 'anr))))
					(cases-of (on 'anr 'anl 'anl) 'a 'f
						`(orld (iand anr ,(sym (first-of (tr (under 1 eq) (app-l 'anr) (none-of (on 'anl 'anr 'anl 'anr)))))))
						`(sylc absurd (Lsyl abl_slotNil (iand (La1i ws_setSet) (La1i ws_setSet)))
							(Lsyl abl_slotI (iand (iand ,(on 'anr 'anl 'anr) ,(on 'anl 'anr 'anl 'anr))
								,(rest-of (tr (under 1 eq) (app-l (on 'anr 'anr)) (some-of (on 'anr 'anl 'anl) (on 'anr 'anl 'anr) (on 'anl 'anr 'anl 'anr))))))))))
				(all4 (let*((eq (tr (sym (mp* 'blg_catCons (cons-t (x-in) (l-in)) (last-set (on 'anl 'anl 'anl 'anl)))) (on 'anr 'anr))))
					(cases-of (on 'anr 'anl 'anl) 'a 'f
						(let ((eq2 (tr (under 1 eq) (app-l 'anr) (none-of (z 'anr 'anl 'anr)))))
							`(orrd (iand
								(Lsyl (bi2i (!! blg_tailIs e)) (!! abl_put e (La1i ws_setSet) (iand (mpbird (Lsyl sx_indCong anr) ,(l-in 'anl 'anl))
									,(sym (tr (app-l '(Lsyl anr anl)) (mp* 'blg_catNil nil-t `(sylc sx_Cons_set ,slot-set (La1i ws_setSet)))
										`(sylc sx_Cons_eq ,(under 1 (sym (first-of eq2))) anr))))))
								(mpbird ,(congr 'congr_paLT (tr '(Lsyl natvEq (Lsyl list_lenEq anr)) '(La1i blg_lenNone)) `(Lsyl blg_lenCons (iand ,(x-in 'anl) ,(l-in 'anl))))
									(Lsyl blg_posUp (Lsyl blg_lenNat ,(l-in 'anl)))))))
						(let* ((a-in (on 'anr 'anl 'anl)) (f-in (on 'anr 'anl 'anr)) (eq2 (tr (under 1 eq) (app-l (on 'anr 'anr)) (some-of a-in f-in (z 'anr 'anl 'anr)))) (same-x (first-of eq2))
								(b-is (tr (on 'anr 'anr) (sym `(sylc sx_Cons_eq ,same-x ,same)))))
							`(Lmpd (Lmpd (iand (iand ,f-in ,(z 'anr 'anl 'anr)) ,(rest-of eq2)) (Lsyl (!! eal c) (Lsyl (!! eal y) (Lsyl (!! eal d) (Lsyl (!! eal f) (Lsyl (!! sx_abE v w blg_endsCg) (Lsyl sx_elOf ,(z 'anl 'anr))))))))
								(eord
									(exp (orld (iand ,(tr (under 1 b-is) (cons-r (on 'anr 'anl))) ,(on 'anr 'anr))))
									(exp (orrd (iand
										(Lmpd (Lsyl (bi1i (!! blg_tailIs e)) ,(on 'anr 'anl)) (!! opsElim e (exp (Lsyl (Lsyl (bi2i (!! blg_tailIs e)) (!! iex e)) (iand ,(on 'anr 'anl)
											,(tr `(sylc sx_Cons_eq ,(under 2 same-x) ,(on 'anr 'anr))
												(sym (tr (app-l (z 'anl 'anr 'anr)) (some-of (under 2 a-in) (under 2 f-in) (on 'anr 'anl))))))))))
										(mpbird ,(congr 'congr_paLT (tr `(Lsyl natvEq (Lsyl list_lenEq ,(z 'anr 'anr))) `(Lsyl blg_lenCons (iand ,(under 1 a-in) ,(under 1 f-in))))
												`(Lsyl blg_lenCons (iand ,(x-in 'anl 'anl) ,(l-in 'anl 'anl))))
											(Lsyl blg_bothUp (iand (iand (Lsyl blg_lenNat ,(under 1 f-in)) (Lsyl blg_lenNat ,(l-in 'anl 'anl))) ,(on 'anr 'anr))))))))))))))))

		# --The ring
		# I behind the head H of the ring is its entry J; the head goes from H to K
		(def F bls_turn ((H I J class)) wff (str "((pNat J /\\ paLT J " k12 ") /\\ (J = pAdd H I \\/ pAdd J " k12 " = pAdd H I)) /\\ paLT I " k12))
		(def F bls_step ((H K class)) wff (str "(K = ms H /\\ paLT K " k12 ") \\/ (K = mz /\\ ms H = " k12 ")"))
		(def F bls_entry ((A J class)) class "pAdd (pAdd A blf_ring) (pMul u8 J)")
		(def F bls_word ((D X class)) class "pAdd (pMul u1000 (natv D)) (natv X)")
		(define (is-name y) (str "(pNat (natv " y #") /\ paLT (natv " y ") blc_names)"))
		(define (slot-text m j d y) (str "(mem_raw_loadRel " m " (bls_entry A " j ") u8 (bls_word " d " " y #") /\ " (is-name y) ")"))
		(def F bls_ring ((M A H Q class) (dummy d y b c j set)) wff
			(str #"A. d A. y A. b A. c A. j ((((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ Q = list_append b (sx_Cons (sx_slot d y) c)) /\ bls_turn H (natv (list_len b)) j) -> "
				(slot-text "M" "j" "d" "y") ")"))
		# from M to W only the octets of S change; the entry H gets V, and no other one is in S
		(def F bls_moved ((S M W A H V class) (dummy j set)) wff
			(str #"(mem_raw_loadRel W (bls_entry A H) u8 V /\ blm_same S M W) /\ A. j (((pNat j /\ paLT j " k12 ") /\\ ~ j = H) -> pNat (bls_entry A j) /\\ blm_clear (bls_entry A j) S)"))
		(define F (congr-lemmas F '((bls_ring 4 #t) (bls_turn 3 #t) (bls_entry 2 #f) (bls_word 2 #f))))
		# of the entry AT its word goes on by STEP
		(define (behind at step) `(iand (Lmpd (Lsyl anl ,at) ,step) (Lsyl anr ,at)))
		(theorem F bls_slotC ((M A J D Y I C X class)) (str #"(J = I /\ (D = C /\ Y = X)) -> (" (slot-text "M" "J" "D" "Y") " <-> " (slot-text "M" "I" "C" "X") ")") (proof (by congr)))

		(define nums (str #"(((pNat H /\ pNat I) /\ (pNat J /\ pNat K)) /\ (paLT I " k11 #" /\ paLT J " k12 ")) /\\ "))
		(define ends (str #"((pNat H /\ (pNat J /\ pNat K)) /\ paLT J " k12 ") /\\ "))
		(define near "J = pAdd K I")
		(define far (str "pAdd J " k12 " = pAdd K I"))
		(define far11 (str "pAdd J " k12 " = pAdd K " k11))
		(define round (str #"(K = mz /\ ms H = " k12 ")"))
		(define to-near #"J = pAdd H (ms I) /\ ~ J = H")
		(define to-far (str "pAdd J " k12 #" = pAdd H (ms I) /\ ~ J = H"))
		(theorem F blg_up1 ((H I J K class)) (str nums #"(K = ms H /\ " near ") -> " to-near) (proof (by lia :cert (((1 1) (0 1)) (gt ((0 -1) (1 -1)))))))
		(theorem F blg_up2 ((H I J K class)) (str nums #"(K = ms H /\ " far ") -> " to-far) (proof (by lia :cert (((1 1) (0 1)) (lt ((1 1) (0 1) (2 1)))))))
		(theorem F blg_up3 ((H I J K class)) (str nums "(" round #" /\ " near ") -> " to-far) (proof (by lia :cert (((2 1) (1 -1) (0 1)) (lt ((2 1) (0 1) (3 1) (1 -1)))))))
		(theorem F blg_no4 ((H I J K class)) (str nums round " -> ~ " far) (proof (by lia :cert (gt ((0 1) (2 1))))))
		(theorem F blg_no1 ((H J K class)) (str ends "K = ms H -> ~ J = pAdd K " k11) (proof (by lia :cert (lt ((1 1) (0 -1))))))
		(theorem F blg_last2 ((H J K class)) (str ends #"(K = ms H /\ " far11 ") -> J = H") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blg_last3 ((H J K class)) (str ends "(" round #" /\ J = pAdd K " k11 ") -> J = H") (proof (by lia :cert ((1 -1) (2 1) (0 1)))))
		(theorem F blg_no4last ((H J K class)) (str ends round " -> ~ " far11) (proof (by lia :cert (gt ((0 1))))))
		# the cases of the step and of the turn; those that cannot be are refused by a lemma
		(define next '(Lsyl anl (Lsyl anr anl)))
		(define back '(Lsyl anr anl))
		(define (by-step step at a b c d)
			`(Lmpd ,step (eord
				(exp (Lmpd ,(under 1 at) (eord (exp ,a) (exp ,b))))
				(exp (Lmpd ,(under 1 at) (eord (exp ,c) (exp ,d)))))))
		(theorem F blg_upLt ((I class)) (str #"pNat I /\ paLT I " k11 " -> paLT (ms I) " k12) (proof (by lia :cert ((0 1)))))
		(theorem F blg_up ((H I J K class)) (str #"(((pNat H /\ pNat K) /\ bls_step H K) /\ (pNat I /\ paLT I " k11 #")) /\ bls_turn K I J -> bls_turn H (ms I) J /\ ~ J = H")
			(let* ((j-ok (on 'anl 'anl 'anr 'anl 'anl))
					(all `(iand (iand (iand ,(on 'anl 'anl 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anl 'anr 'anl)) (iand (Lsyl anl ,j-ok) ,(on 'anl 'anl 'anl 'anl 'anl 'anr)))
						(iand ,(on 'anl 'anl 'anl 'anr 'anr) (Lsyl anr ,j-ok))))
					(use (λ (lemma case side) (let ((p `(Lsyl ,lemma (iand ,all (iand ,case anr))))) `(iand (iand (iand ,j-ok (,side (Lsyl anl ,p))) (Lsyl blg_upLt ,(on 'anl 'anl 'anl 'anr))) (Lsyl anr ,p))))))
				(by-step (on 'anl 'anl 'anr) (on 'anr 'anl 'anr) (use 'blg_up1 next 'orld) (use 'blg_up2 next 'orrd) (use 'blg_up3 back 'orrd)
					`(sylc absurd (Lsyl blg_no4 (iand ,all ,back)) anr))))
		(theorem F blg_last ((H J K class)) (str #"((pNat H /\ pNat K) /\ bls_step H K) /\ bls_turn K " k11 " J -> J = H")
			(let* ((j-ok (on 'anl 'anl 'anr 'anl 'anl))
					(all `(iand (iand ,(on 'anl 'anl 'anl 'anl 'anl) (iand (Lsyl anl ,j-ok) ,(on 'anl 'anl 'anl 'anl 'anr))) (Lsyl anr ,j-ok)))
					(no (λ (lemma case) `(sylc absurd (Lsyl ,lemma (iand ,all ,case)) anr))))
				(by-step (on 'anl 'anr) (on 'anr 'anl 'anr) (no 'blg_no1 next) `(Lsyl blg_last2 (iand ,all (iand ,next anr))) `(Lsyl blg_last3 (iand ,all (iand ,back anr))) (no 'blg_no4last back))))

		(theorem F blg_natSet ((A class) (bound a set)) "pNat A -> xSet A" '(!! eximi a anr))
		(theorem F pub bls_ringAt ((M A H Q D Y B C J class))
			(str #"(bls_ring M A H Q /\ (ws_isSet D /\ ws_isSet Y)) /\ (((sx_isList sxt_Slot B /\ sx_isList sxt_Slot C) /\ Q = list_append B (sx_Cons (sx_slot D Y) C)) /\ bls_turn H (natv (list_len B)) J) -> "
				(slot-text "M" "J" "D" "Y"))
			(named (let* ((d (at 5 1)) (y (at 5 2)) (b (at 5 3)) (c (at 5 4)) (j (at 5 5)) (g (up 5)) (split (pth g 'anr 'anl)))
				`(!! opsUse d ,(on 'anl 'anr 'anl) (!! opsUse y ,(on 'anl 'anl 'anr 'anr) (!! opsUse b (Lsyl sx_indSet ,(pth (up 2) 'anr 'anl 'anl 'anl)) (!! opsUse c (Lsyl sx_indSet ,(pth (up 3) 'anr 'anl 'anl 'anr))
					(!! opsUse j (Lsyl blg_natSet,(pth (up 4) 'anr 'anr 'anl 'anl 'anl))
						(mpbid (Lsyl bls_slotC (iand ,j (iand ,d ,y)))
							(Lmpd (iand (iand (iand (mpbird (Lsyl sx_indCong ,b) ,(pth split 'anl 'anl)) (mpbird (Lsyl sx_indCong ,c) ,(pth split 'anl 'anr)))
									,(tr (snd split) `(opsSym (sylc list_appendEq ,b (sylc sx_Cons_eq (sylc sx_slot_eq ,d ,y) ,c)))))
								(mpbird ,(congr 'congr_bls_turn same `(Lsyl natvEq (Lsyl list_lenEq ,b)) j) ,(pth g 'anr 'anr)))
								(Lsyl (!! eal j) (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl (!! eal y) (Lsyl (!! eal d) ,(pth g 'anl 'anl))))))))))))))))

		# --The first one goes to the end, with a new name: `bl_take`
		(theorem F pub bls_ringTurn ((S M W A H K R D X Y class))
			(str #"((sx_isList sxt_Slot R /\ (sx_isNat D /\ (sx_isNat X /\ sx_isNat Y))) /\ natv (list_len R) = " k11 ") /\\ "
				#"(((pNat H /\ pNat K) /\ bls_step H K) /\ (bls_ring M A H (sx_Cons (sx_slot D Y) R) /\ (bls_moved S M W A H (bls_word D X) /\ " (is-name "X") "))) -> "
				"bls_ring W A K (list_append R (sx_Cons (sx_slot D X) sx_Nil))")
			(named (let* ((slot (λ (n) `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,(on 'anl 'anl 'anr 'anl) ,(apply on (append '(anl anl anr anr) (list n)))))))
					(r-in (on 'anl 'anl 'anl)) (lists (on 'anr 'anl 'anl)) (step (on 'anl 'anr 'anl)) (turn (on 'anr 'anr))
					(split `(Lmpd (iand ,lists ,(on 'anr 'anl 'anr)) (Lsyl (!! eal c) (Lsyl (!! eal y) (Lsyl (!! eal d) (Lsyl (!! eal b) ,(under 1 `(sylc blg_endsAll ,(slot 'anl) ,r-in)))))))))
				`(!! iald d (!! iald y (!! iald b (!! iald c (!! iald j (exp (Lmpd ,split (eord
					(exp ,(let ((is-h `(Lsyl blg_last (iand ,(under 1 step) (mpbid ,(congr 'congr_bls_turn same (tr '(Lsyl natvEq (Lsyl list_lenEq (Lsyl anl anr))) (on 'anl 'anl 'anl 'anr)) same) ,(under 1 turn))))))
						`(mpbird (Lsyl bls_slotC (iand ,is-h (iand ,(first-of (on 'anr 'anr)) ,(rest-of (on 'anr 'anr))))) (iand ,(on 'anl 'anl 'anr 'anr 'anr 'anl 'anl 'anl) ,(on 'anl 'anl 'anr 'anr 'anr 'anr)))))
					(exp (Lmpd (Lsyl (bi1i (!! blg_tailIs e)) ,(on 'anr 'anl)) (!! opsElim e (exp ,(let* ((b-in (under 2 (on 'anr 'anl 'anl 'anl))) (y-slot (under 3 (slot 'anr))) (up `(Lsyl blg_up (iand (iand ,(under 2 step)
									(iand (Lsyl blg_lenNat ,b-in) (mpbid ,(congr 'congr_paLT same (under 3 (on 'anl 'anr))) ,(on 'anl 'anr 'anr)))) ,(under 2 turn)))))
						(behind `(Lsyl bls_ringAt (iand (iand ,(under 3 (on 'anr 'anr 'anl)) (La1i (iani ws_setSet ws_setSet)))
								(iand (iand (iand ,(cons-t y-slot b-in) ,(on 'anr 'anl)) ,(tr (cons-r (on 'anr 'anr)) (sym (mp* 'blg_catCons (cons-t y-slot b-in) (end-set (on 'anr 'anl))))))
									(mpbird ,(congr 'congr_bls_turn same `(Lsyl blg_lenCons (iand ,y-slot ,b-in)) same) (Lsyl anl ,up)))))
							`(Lsyl (blm_sameLoad blm_addSet blm_addSet) (iand ,(under 3 (on 'anr 'anr 'anr 'anl 'anl 'anr))
								(Lmpd (iand ,(under 2 (on 'anr 'anr 'anl 'anl)) (Lsyl anr ,up)) (Lsyl (!! eal j) ,(under 3 (on 'anr 'anr 'anr 'anl 'anr)))))))))))))))))))))))

		# --At a fork the ring is saved from its head on, and the 2nd arm has it back with the head 0
		(def F bls_sees ((W M P Q class) (dummy x set)) wff "A. x (mem_raw_loadRel W P u8 x -> mem_raw_loadRel M Q u8 x)")
		(theorem F bls_seesAt ((W M P Q X class) (hX "xSet X")) "bls_sees W M P Q -> mem_raw_loadRel W P u8 X -> mem_raw_loadRel M Q u8 X"
			(let ((load (congr 'congr_mem_raw_loadRel same same same (on 'anl 'anr))))
				(named `(!! opsUse x (La1i hX) (exp (mpbid ,load (Lmpd (mpbird ,load anr) (Lsyl (!! eal x) ,(on 'anl 'anl)))))))))
		(def F bls_back ((W M A H class) (dummy i j set)) wff
			(str #"A. i ((pNat i /\ paLT i " k12 #") -> E. j (bls_turn H i j /\ bls_sees W M (bls_entry A j) (bls_entry A i)))"))
		(theorem F blg_home1 ((I J class)) #"pNat I /\ J = pAdd mz I -> I = J" (proof (by lia :cert ((0 -1)))))
		(theorem F blg_home2 ((I J class)) (str #"((pNat I /\ pNat J) /\ paLT I " k12 ") -> ~ pAdd J " k12 " = pAdd mz I") (proof (by lia :cert (gt ((0 1))))))
		(theorem F blg_home ((I J class)) #"pNat I /\ bls_turn mz I J -> I = J"
			`(Lmpd ,(on 'anr 'anl 'anr) (eord
				(exp (Lsyl blg_home1 (iand ,(on 'anl 'anl) anr)))
				(exp (sylc absurd (Lsyl blg_home2 (iand (iand ,(on 'anl 'anl) ,(on 'anl 'anr 'anl 'anl 'anl)) ,(on 'anl 'anr 'anr))) anr)))))
		(theorem F pub bls_ringBack ((W M A H Q class)) #"bls_ring W A H Q /\ bls_back W M A H -> bls_ring M A mz Q"
			(named (let* ((lists (on 'anr 'anl 'anl)) (turn (on 'anr 'anr)) (home `(Lsyl blg_home (iand (Lsyl blg_lenNat (Lsyl anl ,lists)) ,turn))))
				`(!! iald d (!! iald y (!! iald b (!! iald c (!! iald j (exp
					(Lmpd (Lmpd ,(on 'anr 'anr 'anl 'anl) (Lsyl (!! eal j) ,(on 'anl 'anr))) (!! opsElim k (exp
						,(behind `(Lsyl bls_ringAt (iand (iand ,(on 'anl 'anl 'anl) (La1i (iani ws_setSet ws_setSet)))
								(iand ,(on 'anl 'anr 'anl) (mpbird ,(congr 'congr_bls_turn same `(Lsyl ,home anl) same) ,(on 'anr 'anl)))))
							`(Lsyl (bls_seesAt blm_addSet) ,(on 'anr 'anr)))))))))))))))

		(def F bls_queue ((M A Q class) (dummy h set)) wff
			(str #"E. h ((pNat h /\ paLT h " k12 #") /\ (mem_raw_loadRel M (pAdd A blf_head) u8 h /\ bls_ring M A h Q))"))
		(theorem F bls_queueIs ((M A Q class) (bound h set))
			(str #"bls_queue M A Q <-> E. h ((pNat h /\ paLT h " k12 #") /\ (mem_raw_loadRel M (pAdd A blf_head) u8 h /\ bls_ring M A h Q))") 'biid)
		(theorem F bls_queueZero ((M A Q class) (bound h set)) #"mem_raw_loadRel M (pAdd A blf_head) u8 mz /\ bls_ring M A mz Q -> bls_queue M A Q"
			`(Lsyl (bi2i (!! bls_queueIs h)) (!! abl_put h (Lsyl (!! blg_natSet h) (La1i pZeroNat)) (iand
				(iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat)) (mpbird ,(congr 'congr_paLT 'anr same) (La1i ,(bkM-lt 0 12))))
				(iand (mpbird ,(congr 'congr_mem_raw_loadRel same same same 'anr) ,(on 'anl 'anl)) (mpbird ,(congr 'congr_bls_ring same same 'anr same) ,(on 'anl 'anr)))))))
		(def F bls_given ((W M A class) (dummy h set)) wff "A. h (mem_raw_loadRel W (pAdd A blf_head) u8 h -> bls_back W M A h)")
		(theorem F pub bls_queueBack ((W M A Q class)) #"bls_queue W A Q /\ (mem_raw_loadRel M (pAdd A blf_head) u8 mz /\ bls_given W M A) -> bls_queue M A Q"
			(named `(Lmpd (Lsyl (bi1i (!! bls_queueIs h)) anl) (!! opsElim h (exp (Lsyl (!! bls_queueZero h) (iand ,(on 'anl 'anr 'anl)
				(Lsyl bls_ringBack (iand ,(on 'anr 'anr 'anr) (Lmpd ,(on 'anr 'anr 'anl) (Lsyl (!! eal h) ,(on 'anl 'anr 'anr))))))))))))
))
