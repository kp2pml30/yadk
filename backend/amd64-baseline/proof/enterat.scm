# Where a block has its parameters: the first in the registers of `bl_order`, the others in their cells
(define-library (backend amd64-baseline proof enterat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(backend amd64-baseline proof tac)
		(prefix (only (backend amd64-baseline proof params) F) backend/amd64-baseline/proof/params:)
		(prefix (only (backend amd64-baseline proof argzip) F) backend/amd64-baseline/proof/argzip:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/enterat"))
		(import-unit F backend/amd64-baseline/proof/params:F)
		(import-unit F backend/amd64-baseline/proof/argzip:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define (set-of p) `(Lsyl sx_indSet ,p))

		# -- The positions of a map

		(def F abl_pos ((M J class) (dummy t set)) wff "E. t pr J t e. M")
		(theorem F abl_posIs ((M J class) (bound t set)) "abl_pos M J <-> E. t pr J t e. M" 'biid)
		(theorem F abl_posOf ((M N I J class)) #"M = N /\ I = J -> (abl_pos M I <-> abl_pos N J)" '(:steps (by congr)))
		(theorem F abl_posNone ((M J class) (Q wff)) #"M = mz /\ abl_pos M J -> Q"
			'(Lmpd (Lsyl (bi1i (!! abl_posIs t)) anr) (!! opsElim t (exp (Lsyl xNone (iand (Lsyl anl anl) anr))))))
		(theorem F abl_posHead ((V M class)) "xSet V -> abl_pos (sxd_cons V M) mz"
			`(!! opsUse t Lid (Lsyl (bi2i (!! abl_posIs t)) (Lsyl (!! iex t) (mpbird (Lsyl (!! abj_consAt j) (La1i (iani (xSetN pZeroNat) xSetS))) (orld (iand ,same anr)))))))
		(theorem F abl_posNext ((V M J class)) #"pNat J /\ abl_pos M J -> abl_pos (sxd_cons V M) (ms J)"
			`(Lmpd (Lsyl (bi1i (!! abl_posIs t)) anr) (!! opsElim t (exp (!! opsUse m (Lsyl abl_natSet (Lsyl anl anl)) (Lsyl (bi2i (!! abl_posIs t)) (Lsyl (!! iex t)
				(mpbird (Lsyl (!! abj_consAt m) (iand (Lsyl abl_natSet (Lsyl pSuccNat (Lsyl anl (Lsyl anl anl)))) (La1i xSetS)))
					(orrd (Lsyl (!! iex m) (iand (Lsyl Tsuceq (opsSym anr)) (mpbird (Lsyl abj_posCg anr) (Lsyl anr anl)))))))))))))
		(theorem F abl_posInv ((V M J class) (bound i set)) #"xSet J /\ abl_pos (sxd_cons V M) J -> J = mz \/ E. i (J = ms i /\ abl_pos M i)"
			`(Lmpd (Lsyl (bi1i (!! abl_posIs t)) anr) (!! opsElim t (exp (Lmpd (mpbid (Lsyl (!! abj_consAt i) (iand (Lsyl anl anl) (La1i xSetS))) anr)
				(eord (exp (orld (Lsyl anl anr))) (exp (orrd (Lsyl (!! eximi i (iand anl (Lsyl (bi2i (!! abl_posIs t)) (Lsyl (!! iex t) anr)))) anr)))))))))
		(theorem F abl_posBack ((V M I class)) #"pNat I /\ abl_pos (sxd_cons V M) (ms I) -> abl_pos M I"
			`(Lmpd (Lsyl (!! abl_posInv j) (iand (Lsyl abl_natSet (Lsyl pSuccNat anl)) anr)) (eord
				(exp (sylc absurd (Lsyl pPeano1 (Lsyl anl anl)) anr))
				(!! opsElim j (exp ,(let ((nat-j '(Lsyl (!! abp_msNat j n m) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) (Lsyl pSuccNat (Lsyl anl anl))))))
					`(mpbird (Lsyl abl_posOf (iand ,same (mpbid (sylc pPeano2 (Lsyl anl anl) ,nat-j) (Lsyl anl anr)))) (Lsyl anr anr))))))))

		# -- The place P of the name N, from the types T at the name K and the registers D on; the others are as in E

		(define (here t k d n p j a)
			(s "((pNat " j " /\\ sx_isNat " a ") /\\ natv " n " = pAdd (natv " k ") " j ") /\\ ((abl_pos (sxd_ty " t ") " j " /\\ pr " j " (natv " a ") e. sxd_nats " d ") /\\ " p " = sx_pReg " a ")"))
		(define (sum n k j) (s "pNat " j " /\\ natv " n " = pAdd (natv " k ") " j))
		(define (none-at t k d n j) (s (sum n k j) " -> abl_pos (sxd_ty " t ") " j " -> ~ abl_pos (sxd_nats " d ") " j))
		(def F local abl_noSeat ((T K D N class) (dummy j set)) wff (s "A. j (" (none-at "T" "K" "D" "N" "j") ")"))
		(theorem F abl_noSeatIs ((T K D N class) (bound j set)) (s "abl_noSeat T K D N <-> A. j (" (none-at "T" "K" "D" "N" "j") ")") 'biid)
		(define (none t k d n) (s "abl_noSeat " t " " k " " d " " n))
		(define seat (s "E. j E. a (" (here "T" "K" "D" "N" "P" "j" "a") #") \/ (P = bl_place E N /\ " (none "T" "K" "D" "N") ")"))
		(def F local abl_seat ((T K D E N P class) (dummy j a set)) wff seat)
		(theorem F abl_seatIs ((T K D E N P class) (bound j a set)) (s "abl_seat T K D E N P <-> " seat) 'biid)
		(theorem F abl_seatOf ((T K D E N P Q class)) "P = Q -> (abl_seat T K D E N P <-> abl_seat T K D E N Q)" '(:steps (by congr)))
		(theorem F abl_hereCg ((T K D N P I J A B class)) (s #"I = J /\ A = B -> ((" (here "T" "K" "D" "N" "P" "I" "A") ") <-> (" (here "T" "K" "D" "N" "P" "J" "B") "))") '(:steps (by congr)))
		(theorem F abl_noSeatCg ((T K D N I J class)) (s "I = J -> ((" (none-at "T" "K" "D" "N" "I") ") <-> (" (none-at "T" "K" "D" "N" "J") "))") '(:steps (by congr)))
		(theorem F abl_noSeatAt ((T K D N I class)) (s (none "T" "K" "D" "N") " -> " (none-at "T" "K" "D" "N" "I"))
			'(exp (Lmpd anr (!! opsUse j (Lsyl abl_natSet (Lsyl anl anr)) (mpbid (Lsyl abl_noSeatCg anr) (Lsyl (!! eal j) (Lsyl (bi1i (!! abl_noSeatIs j)) (Lsyl anl anl))))))))
		(theorem F abl_seatHere ((T K D E N P J A class)) (s (here "T" "K" "D" "N" "P" "J" "A") " -> abl_seat T K D E N P")
			`(!! opsUse j (Lsyl abl_natSet ,(pth 'anl 'anl 'anl)) (!! opsUse a ,(set-of (pth '(Lsyl anl anl) 'anl 'anr))
				(Lsyl (bi2i (!! abl_seatIs j a)) (orld (Lsyl (!! iex j) (Lsyl (!! iex a) (mpbird (Lsyl abl_hereCg (iand anlr anr)) ,(up 2)))))))))
		(theorem F abl_seatElse ((T K D E N P class)) (s #"P = bl_place E N /\ " (none "T" "K" "D" "N") " -> abl_seat T K D E N P") '(Lsyl (bi2i (!! abl_seatIs j a)) orr))

		# the type X and the register D at K, before the types R and the registers S
		(define typed #"(((sx_isBTy X /\ sx_isList sxt_BTy R) /\ (sx_isNat D /\ sx_isList sxt_Nat S)) /\ ((sx_isNat K /\ sx_isNat N) /\ sx_isPlaces E))")
		(define nD (pth 'anl 'anl 'anr 'anl))
		(define nK (pth 'anl 'anr 'anl 'anl))
		(define nN (pth 'anl 'anr 'anl 'anr))
		(define tE (pth 'anl 'anr 'anr))
		# each of them, and the equations of the 2 lists, by the proof T that they are typed
		(define (ty-eq t) `(Lsyl (sylc sxd_tyCons (Lsyl anl (Lsyl anl anl)) (Lsyl sx_isList__BTyMem (Lsyl anr (Lsyl anl anl)))) ,t))
		(define (nats-eq t) `(Lsyl (sylc sxd_natsCons (Lsyl anl (Lsyl anr anl)) (Lsyl anr (Lsyl anr anl))) ,t))
		(define all-types "(sx_Cons X R)")
		(define all-regs "(sx_Cons D S)")
		(define new "(bl_place (bl_put E K (sx_pReg D)) N)")
		(theorem F abl_seatFirst ((X R D S K N E class)) (s typed " /\\ N = K -> abl_seat " all-types " K " all-regs " E N " new)
			`(Lsyl abl_seatHere (iand
				(iand (iand (La1i pZeroNat) ,nD) ,(tr '(Lsyl natvEq anr) (sym `(Lsyl pAdd0 (Lsyl natvNat ,nK)))))
				(iand (iand (mpbird (Lsyl abl_posOf (iand ,(ty-eq 'anl) ,same)) (La1i (ax_mp sxd_trSet abl_posHead))) (Lsyl abj_natsHead ,(pth 'anl 'anl 'anr)))
					,(tr `(sylc bl_placeEq ,same anr) (mp* 'abl_atName tE nK `(Lsyl sx_isPlace_pReg ,nD)))))))
		(theorem F abl_seatIn ((X R D S K N E P J A class))
			(s typed " /\\ (" (here "R" "(nat_inc K)" "S" "N" "P" "J" "A") ") -> abl_seat " all-types " K " all-regs " E N P")
			(let ((nat-j (pth 'anr 'anl 'anl 'anl)))
				`(Lsyl abl_seatHere (iand
					(iand (iand (Lsyl pSuccNat ,nat-j) ,(pth 'anr 'anl 'anl 'anr))
						,(tr (pth 'anr 'anl 'anr) `(sylc pAddEq (Lsyl sxa_incV ,nK) ,same) (sym `(Lsyl abj_shift (iand (Lsyl natvNat ,nK) ,nat-j)))))
					(iand (iand (mpbird (Lsyl abl_posOf (iand ,(ty-eq 'anl) ,same)) (Lsyl abl_posNext (iand ,nat-j ,(pth 'anr 'anr 'anl 'anl))))
							(Lsyl abj_natsNext (iand (iand ,(pth 'anl 'anl 'anr) (iand ,nat-j (La1i sxd_natvSet))) ,(pth 'anr 'anr 'anl 'anr))))
						,(pth 'anr 'anr 'anr))))))
		(theorem F abl_seatOut ((X R D S K N E class))
			(s "(" typed " /\\ ~ N = K) /\\ " (none "R" "(nat_inc K)" "S" "N") " -> " (none all-types "K" all-regs "N"))
			`(Lsyl (bi2i (!! abl_noSeatIs j)) (!! ialda j (exp (Lmpd (Lsyl (!! abl_posInv i) (iand (La1i xSetS) (mpbid (Lsyl abl_posOf (iand ,(ty-eq (up 4)) ,same)) anr)))
				,(let* ((typed (up 5)) (nK `(Lsyl (Lsyl anl (Lsyl anl anr)) ,typed)) (sum (pth (up 2) 'anr)))
					`(eord
						(exp (sylc absurd (Lsyl anr ,(up 4)) (sxn_syl3 natvInj (Lsyl (Lsyl anr (Lsyl anl anr)) ,typed) ,nK (Lsyl abj_atHere (iand ,nK (iand (Lsyl anr ,sum) anr))))))
						(!! opsElim i (exp ,(let* ((i-nat `(Lsyl (!! abp_msNat i n m) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) (Lsyl anl ,sum))))
								(next `(Lsyl abj_atNext (iand (iand ,nK ,i-nat) (iand (Lsyl anr ,sum) (Lsyl anl anr))))))
							`(mtd (Lmpd (Lsyl anr anr) (Lmpd (iand ,i-nat ,(fst next)) (Lsyl abl_noSeatAt (Lsyl anr ,(up 3)))))
								(exp (Lsyl abl_posBack (iand (Lsyl ,i-nat anl) (mpbid (Lsyl abl_posOf (iand ,(nats-eq (up 6)) (Lsyl anl (Lsyl anr anl)))) anr)))))))))))))))
		(theorem F abl_seatNext ((X R D S K N E P class))
			(s typed " /\\ abl_seat R (nat_inc K) S (bl_put E K (sx_pReg D)) N P -> abl_seat " all-types " K " all-regs " E N P")
			(let ((g (λ (p) `(Lsyl ,p ,(up 3)))))
				`(Lmpd (Lsyl (bi1i (!! abl_seatIs j a)) anr) (eord
					(!! opsElim j (!! opsElim a (exp (Lsyl abl_seatIn (iand ,(up 2) anr)))))
					(exp (casesda
						(mpbird (Lsyl abl_seatOf ,(pth 'anl 'anr 'anl)) (Lsyl abl_seatFirst (iand ,(up 3) anr)))
						(Lsyl abl_seatElse (iand
							,(tr (pth 'anl 'anr 'anl) (mp* 'abl_atNameNe (g '(Lsyl anr anr)) (g '(Lsyl anl (Lsyl anl anr))) (g '(Lsyl anr (Lsyl anl anr))) `(Lsyl sx_isPlace_pReg ,(g '(Lsyl anl (Lsyl anr anl)))) 'anr))
							(Lsyl abl_seatOut (iand (iand ,(up 3) anr) ,(pth 'anl 'anr 'anr)))))))))))

		# -- All types

		(def F local abl_seatOn ((T K D E Q N class)) wff "abl_seat T K D E N (bl_place (sx_arg1 (bl_params T K D E Q)) N)")
		(theorem F abl_seatOnIs ((T K D E Q N class)) "abl_seatOn T K D E Q N <-> abl_seat T K D E N (bl_place (sx_arg1 (bl_params T K D E Q)) N)" 'biid)
		(theorem F abl_seatOnCg ((T K D S E Q N class)) "D = S -> (abl_seatOn T K D E Q N <-> abl_seatOn T K S E Q N)" '(:steps (by congr)))
		(define (starts k d e q) (s "(sx_isNat " k " /\\ sx_isList sxt_Nat " d ") /\\ (sx_isPlaces " e " /\\ sx_isList sxt_Slot " q ")"))
		(define (on t k d e q) (s (starts k d e q) " -> abl_seatOn " t " " k " " d " " e " " q " N"))
		(define ons (s "A. k A. d A. e A. q (" (on "T" "k" "d" "e" "q") ")"))
		(def F local abl_seatsOn ((T N class) (dummy k d e q set)) wff ons)
		(theorem F abl_seatsIs ((T N class) (bound k d e q set)) (s "abl_seatsOn T N <-> " ons) 'biid)
		(theorem F abl_seatsCg ((T S N class)) "T = S -> (abl_seatsOn T N <-> abl_seatsOn S N)" '(:steps (by congr)))
		(theorem F abl_onCg ((T N K D E Q K2 D2 E2 Q2 class)) (s #"((K = K2 /\ D = D2) /\ E = E2) /\ Q = Q2 -> ((" (on "T" "K" "D" "E" "Q") ") <-> (" (on "T" "K2" "D2" "E2" "Q2") "))") '(:steps (by congr)))
		(theorem F abl_seatsAt ((T N K D E Q class)) (s "abl_seatsOn T N /\\ (" (starts "K" "D" "E" "Q") ") -> abl_seatOn T K D E Q N")
			`(Lmpd anr (!! opsUse k ,(set-of (pth 'anr 'anl 'anl)) (!! opsUse d ,(set-of (pth 'anl 'anr 'anl 'anr)) (!! opsUse e ,(set-of (pth (up 2) 'anr 'anr 'anl)) (!! opsUse q ,(set-of (pth (up 3) 'anr 'anr 'anr))
				(mpbid (Lsyl abl_onCg (iand (iand (iand ,(at 4 1) ,(at 4 2)) ,(at 4 3)) ,(at 4 4)))
					(Lsyl (!! eal q) (Lsyl (!! eal e) (Lsyl (!! eal d) (Lsyl (!! eal k) (Lsyl (bi1i (!! abl_seatsIs k d e q)) ,(pth (up 4) 'anl)))))))))))))
		(define (place-of eq) `(sylc bl_placeEq ,(tr `(Lsyl sxx_arg1Eq ,eq) '(La1i sx_arg1Node)) ,same))
		(define sets (list (set-of (pth 'anl 'anl)) (set-of (pth 'anl 'anr)) (set-of (pth 'anr 'anl)) (set-of (pth 'anr 'anr))))
		(theorem F abl_onNil ((K D E Q N class)) (s (starts "K" "D" "E" "Q") " -> abl_seatOn sx_Nil K D E Q N")
			`(Lsyl (bi2i abl_seatOnIs) (Lsyl abl_seatElse (iand ,(place-of (apply mp* `(abl_paramsNil (La1i sx_isList_Nil) ,@sets)))
				(Lsyl (bi2i (!! abl_noSeatIs j)) (!! iald j (a1d (exp (Lsyl abl_posNone (iand (La1i sxd_tyNil) anr))))))))))
		(theorem F abl_onNone ((X R K E Q N class)) (s "sx_isList sxt_BTy " all-types " /\\ (" (starts "K" "sx_Nil" "E" "Q") ") -> abl_seatOn " all-types " K sx_Nil E Q N")
			`(Lsyl (bi2i abl_seatOnIs) (Lsyl abl_seatElse (iand
				,(place-of (mp* 'abl_paramsNone 'anl (set-of (pth 'anr 'anl 'anl)) (set-of (pth 'anr 'anr 'anl)) (set-of (pth 'anr 'anr 'anr))))
				(Lsyl (bi2i (!! abl_noSeatIs j)) (!! iald j (a1d (a1d (La1i (ax_mp (Lsyl abl_posNone (iand (La1i sxd_natsNil) Lid)) inot))))))))))
		(theorem F abl_onSome ((X R D S K E Q N class))
			(s "((" typed " /\\ sx_isList sxt_Slot Q) /\\ abl_seatsOn R N) -> abl_seatOn " all-types " K " all-regs " E Q N")
			(let* ((g (λ (p) `(Lsyl ,p ,(up 2)))) (X (g (pth 'anl 'anl 'anl))) (R (g (pth 'anl 'anl 'anr))) (D (g (pth 'anl 'anr 'anl))) (S (g (pth 'anl 'anr 'anr))) (K (g (pth 'anr 'anl 'anl))) (E (g (pth 'anr 'anr))) (Q (pth 'anl 'anr))
					(slot `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,D ,K))) (last-t `(sylc sx_isList_Cons ,slot (La1i sx_isList_Nil))))
				`(Lsyl (bi2i abl_seatOnIs) (mpbird
					(Lsyl abl_seatOf (sylc bl_placeEq (Lsyl sxx_arg1Eq ,(mp* 'abl_paramsSome `(sylc sx_isList_Cons (Lsyl sx_isBTy_el ,X) ,R) (set-of K) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,D) ,S) (set-of E) (set-of Q))) ,same))
					(Lsyl abl_seatNext (iand ,(up 2) (Lsyl (bi1i abl_seatOnIs) (Lsyl abl_seatsAt (iand anr
						(iand (iand (Lsyl nat_incTy ,K) ,S) (iand ,(mp* 'bl_putTy E K `(Lsyl sx_isPlace_pReg ,D)) ,(mp* 'list_appendTy Q last-t '(La1i sxt_SlotSized)))))))))))))
		(theorem F abl_seatsAll ((T N class)) "sx_isNat N -> sx_isList sxt_BTy T -> abl_seatsOn T N"
			(let ((all (λ (p) `(Lsyl (bi2i (!! abl_seatsIs k d e q)) (!! iald k (!! iald d (!! iald e (!! iald q (exp ,p)))))))))
				(by-list 'abl_seatsCg (all '(Lsyl abl_onNil anr))
					(all `(Lmpd (Lsyl (!! abl_listCase a b) ,(pth 'anr 'anl 'anr)) (eord
						(exp (mpbird (Lsyl abl_seatOnCg anr) (Lsyl abl_onNone (iand (sylc sx_isList_Cons (Lsyl sx_elOf ,(at 5 1)) ,(at 5 2))
							(iand (iand ,(pth 'anl 'anr 'anl 'anl) (La1i sx_isList_Nil)) ,(pth 'anl 'anr 'anr))))))
						(!! opsElim a (!! opsElim b (exp (mpbird (Lsyl abl_seatOnCg (Lsyl anr anr)) (Lsyl abl_onSome (iand (iand
							(iand (iand (iand (Lsyl sx_isBTy_elE (Lsyl sx_elOf ,(at 5 1))) ,(at 5 2)) (iand (Lsyl sx_isNat_elE ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)))
								(iand (iand ,(pth 'anl 'anr 'anl 'anl) ,(up 5)) ,(pth 'anl 'anr 'anr 'anl)))
							,(pth 'anl 'anr 'anr 'anr)) ,(ih 'abl_seatsCg 5)))))))))))))
		(theorem F pub abl_enterAt ((S N class) (bound j a set))
			(s #"sx_isList sxt_BTy S /\ sx_isNat N -> E. j E. a (" (here "S" "(sx_B1 sx_Z)" "bl_order" "N" "(bl_place (sx_arg1 (bl_enter S)) N)" "j" "a")
				#") \/ (bl_place (sx_arg1 (bl_enter S)) N = sx_pCell /\ A. j (" (none-at "S" "(sx_B1 sx_Z)" "bl_order" "N" "j") "))")
			`(Lmpd (Lsyl (bi1i (!! abl_seatIs j a)) (Lsyl (bi1i abl_seatOnIs) (Lsyl abl_seatsAt (iand (sylc abl_seatsAll anr anl)
					(La1i (iani (iani ,(sxb-isnat 1) bl_orderTy) (iani sx_isPlaces_noPlace sx_isList_Nil)))))))
				(eord (exp (orld anr)) (exp (orrd (iand ,(tr '(Lsyl anl anr) '(Lsyl abl_pqaNo (Lsyl anr anl))) (Lsyl (bi1i (!! abl_noSeatIs j)) (Lsyl anr anr))))))))
))
