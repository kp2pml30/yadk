# `next` with an empty stack: it counts the record, which the input has room for, and in rank 2 a record that starts a body sets the ops that may come
(define-library (backend baseline proof recordreads)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem le)
		(only (backend baseline proof common) words-text field offset)
		(only (backend baseline proof ways) needs way-steps)
		(only (backend baseline proof recordways) next-ways)
		(backend baseline proof recordruns)
		(prefix (only (backend object proof leword) F) backend/object/proof/leword:)
		(prefix (only (backend baseline proof recordways) F) backend/baseline/proof/recordways:)
		(prefix (only (backend baseline proof recordstaged) F) backend/baseline/proof/recordstaged:))
	(export F read-steps)
	(begin
		(define F (unit "backend/baseline/proof/recordreads"))
		(import-unit F backend/object/proof/leword:F)
		(import-unit F backend/baseline/proof/recordways:F)
		(import-unit F backend/baseline/proof/recordstaged:F)
		(define str string-append)
		(define t number-text)
		(define round (expt 2 64))
		(define stack (field "stack"))
		(define (word f x) (str "mem_raw_loadRel M (pAdd A blf_" f ") u8 " x))
		(define (load-eq q x) (congr 'congr_mem_raw_loadRel same q same x))
		(define (g d p) (if (= d 0) p `(Lsyl ,p ,(up d))))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))

		# --Where the record lies nothing of the arena is
		(define before "(blm_span (pAdd A blf_stop) (pAdd A blf_stack))")
		(theorem F blr_readApart ((X Y V W T class) (bound u v set) (hX "xSet X") (hY "xSet Y")) #"blm_far (blm_span X Y) T /\ blm_under V W T -> blm_apart X Y V W"
			(let* ((in (at 1 1)) (from `(Lsyl (!! blr_farSpanAt u v hX hY) (iand (Lsyl (Lsyl blm_farSym anl) anl) ,(fst in)))) (nats (fst from)) (own (pth in 'anr 'anl 'anl)) (up1 (λ (p) `(Lsyl ,p anl))))
				(named `(Lmpd anr (!! opsElim u (!! opsElim v (exp (Lmpd ,(snd from) (eord
					(exp (orld (Lsyl blm_farOver (iand (iand (iand ,(up1 (pth nats 'anr 'anl)) ,(up1 (snd own))) ,(up1 (pth nats 'anl 'anr))) (iand anr ,(up1 (pth in 'anr 'anr 'anr)))))))
					(exp (orrd (Lsyl blm_farOver (iand (iand (iand ,(up1 (fst own)) ,(up1 (pth nats 'anr 'anr))) ,(up1 (pth nats 'anl 'anl))) (iand ,(up1 (pth in 'anr 'anr 'anl)) anr))))))))))))))
		(define (beside q) (str "blm_apart (pAdd A mz) (pAdd A " (t stack) ") (pAdd " q " mz) (pAdd " q " u8)"))
		(theorem F blr_readBesideC ((A Q Y class)) (str "Q = Y -> (" (beside "Q") " <-> " (beside "Y") ")") (proof (by congr)))
		(theorem F blr_readBesideD ((A X Y V class)) (let ((from (λ (x) (str "blm_apart (pAdd A mz) (pAdd A " (t stack) ") " x " V")))) (str "X = Y -> (" (from "X") " <-> " (from "Y") ")")) (proof (by congr)))
		(theorem F blr_readBeside ((M A Ro Q K X class)) (str "blm_far " before #" Ro /\ blt_at M Ro Q K X -> " (beside "(pAdd Q K)"))
			`(mpbid (Lsyl blr_readBesideD (Lsyl blm_zero ,(on 'anr 'anr 'anl 'anl))) (Lsyl (blr_readApart blm_addSet blm_addSet) (iand anl ,(on 'anr 'anr 'anl 'anr)))))
		(theorem F blr_readBesideAt ((M A Ro Q X class)) (str "pNat Q /\\ (blm_far " before #" Ro /\ blt_at M Ro Q mz X) -> " (beside "Q"))
			'(mpbird (Lsyl blr_readBesideC (Lsyl blm_zero anl)) (Lsyl blr_readBeside anr)))
		(theorem F blr_readWordOf ((M Q class) (bound x set)) "mem_raw_readable M Q u8 -> E. x mem_raw_loadRel M Q u8 x"
			'(Lmpd obl_wordOf (!! eximd x (exp (iand (iand (orrd (La1i mEqId)) anl) (iand (Lsyl blm_bits64 anrl) anrr))))))

		# --The numbers of the walk: the count, that goes round, and how many words there is room for
		(theorem F blr_readRem ((T M R class)) #"paRem T M R -> paLT R M /\ paQuo T M R" 'Lid)
		(theorem F blr_readQuo ((T M R class) (bound q set)) #"paQuo T M R -> E. q (finiteNat q /\ pAdd (pMul q M) R = T)" (named 'Lid))
		(define pow-nat `(mpbird (Lsyl bNatCong (La1i blm_pow64)) ,(n round)))
		(define pow-more `(mpbird ,(congr 'congr_paLT same '(La1i blm_pow64)) (La1i ,(bkM-lt 0 round))))
		(define F (lemma F 'blr_readNext "pNat J -> pNat (pAdd J u1)" #false))
		(theorem F blr_readCount ((C class) (bound r set)) #"yb_bits u40 C -> E. r (paRem (pAdd C u1) (pow2 u40) r /\ yb_bits u40 r)"
			(named `(Lmpd (Lmpd (Lsyl blr_readNext (Lsyl anl blr_bitsNat)) (sylc word_remTotal ,pow-nat ,pow-more))
				(!! eximd r (exp (iand anrr (iand (Lsyl anl anl) (iand (Lsyl indNatCv anrl) (Lsyl anl (Lsyl blr_readRem anrr))))))))))
		(theorem F blr_readEighth ((T class) (bound r q set)) #"pNat T -> E. r E. q (((pNat q /\ pNat r) /\ paLT r u8) /\ pAdd (pMul q u8) r = T)"
			(named `(Lmpd (Lmpd Lid (sylc word_remTotal ,(n 8) (La1i ,(bkM-lt 0 8)))) (!! eximd r (exp (Lmpd (Lsyl (!! blr_readQuo q) (Lsyl anr (Lsyl blr_readRem anrr))) (!! eximd q (exp
				(iand (iand (iand (Lsyl indNatCv anrl) (Lsyl (Lsyl indNatCv anrl) anl)) (Lsyl (Lsyl anl (Lsyl blr_readRem anrr)) anl)) ,(on 'anr 'anr))))))))))
		(define (room z) (str "~ paLT " z " (pAdd (pAdd Q u40) (pMul u8 E))"))
		(define F (lemma F 'blr_readOver (str #"((pNat Z /\ pNat Q) /\ pNat E) /\ " (room "Z") " -> ~ paLT Z Q /\\ ~ Q = Z") '(((0 1)) (lt ((0 1))))))
		(define F (lemma F 'blr_readHead (str #"(((pNat Z /\ pNat Q) /\ pNat E) /\ pNat D) /\ (" (room "Z") #" /\ pAdd D Q = Z) -> ~ paLT D u40") '((0 -1) (1 1))))
		(define F (lemma F 'blr_readShr #"((((pNat J /\ pNat K) /\ paLT K u8) /\ pAdd (pMul J u8) K = U) /\ (pNat U /\ paLT U u10000000000000000)) -> pAdd (pMul u8 J) K = U /\ paLT J u10000000000000000" '(((0 1)) ((0 1) (2 1)))))
		(define F (lemma F 'blr_readNone (str #"((((pNat Z /\ pNat Q) /\ pNat E) /\ (pNat D /\ pNat U)) /\ ((pNat J /\ pNat K) /\ paLT K u8)) /\ (((" (room "Z") #" /\ pAdd D Q = Z) /\ (pAdd U u40 = D /\ pAdd (pMul J u8) K = U)) /\ paLT J E) -> paLT mz mz") #false))
		(define (below-by x y v) (str "pAdd " v " " y " = " x #" /\ (yb_bits u40 " x #" /\ yb_bits u40 " v ")"))
		(define sums (str "((" (below-by "Zs" "Q" "d") #") /\ ~ paLT d u40) /\ ((" (below-by "d" "u40" "f") #") /\ (cgr_shr u8 f z /\ ~ paLT z E))"))
		(theorem F blr_readSums ((Zs Q E class) (bound d f z r set)) (str #"(yb_bits u40 Zs /\ (pNat Q /\ pNat E)) /\ " (room "Zs") " -> E. d E. f E. z (" sums ")")
			(let* ((nz (on 'anl 'anl 'anr 'anl)) (nq (on 'anl 'anr 'anl)) (ne (on 'anl 'anr 'anr)) (nats `(iand (iand ,nz ,nq) ,ne)) (left (at 1 1))
					(less `(Lsyl blr_opBelow (iand (iand ,(fst left) ,(g 1 nq)) (iand ,(g 1 (on 'anl 'anl)) ,(snd left))))) (many `(Lsyl blr_readHead (iand (iand ,(g 1 nats) ,(fst left)) (iand ,(g 1 'anr) ,(snd left)))))
					(left2 (at 2 2)) (less2 `(Lsyl blr_opBelow (iand (iand ,(fst left2) ,(n 64)) (iand ,(g 1 (pth less 'anr 'anr)) ,(snd left2))))) (part (at 3 3))
					(bits-f (g 1 (pth less2 'anr 'anr))) (shr `(Lsyl blr_readShr (iand ,part (Lsyl blr_bitsNat ,bits-f)))))
				(named `(Lmpd (Lsyl (!! blr_opLeft d) (iand (iand ,nz ,nq) (Lsyl anl (Lsyl blr_readOver (iand ,nats anr))))) (!! eximd d (exp
					(Lmpd (Lsyl (!! blr_opLeft f) (iand (iand ,(fst left) ,(n 64)) ,many)) (!! eximd f (exp
						(Lmpd (Lsyl (!! blr_readEighth r z) ,(fst left2)) (!! opsElim r (!! eximd z (exp (iand (iand ,(g 2 less) ,(g 2 many)) (iand ,(g 1 less2) (iand
							(Lsyl blm_shr (iand (iand ,(pth part 'anl 'anl 'anl) (iand ,(pth part 'anl 'anl 'anr) ,(pth part 'anl 'anr))) ,shr))
							(Lmpd (La1i (ax_mp ,(bkM-nat 0) ordIrrefl)) (con3d (exp (Lsyl blr_readNone (iand
								(iand (iand ,(g 4 nats) (iand ,(g 3 (fst left)) ,(g 2 (fst left2)))) ,(g 1 (fst part)))
								(iand (iand (iand ,(g 4 'anr) ,(g 3 (snd left))) (iand ,(g 2 (snd left2)) ,(g 1 (snd part)))) anr))))))))))))))))))))))

		# --The ops that it leaves
		(define set-text
			(str "E. r (" (word "rank" "r") #" /\ (((r = u2 /\ I = blc_any_block) /\ (L = blc_up /\ K = Tb1 (Tb1 (Tb0 (Tb1 u2))))) \/ (((r = u2 /\ blr_bodyOp I) /\ (L = blc_op_program /\ K = Tb0 (Tb1 u4))) \/ "
				#"(~ (r = u2 /\ (I = blc_any_block \/ blr_bodyOp I)) /\ (" (word "lowest" "L") #" /\ " (word "ops" "K") ")))))"))
		(theorem F blr_readOpsOut ((M A I L K class) (bound r set)) (str "blr_opsSet M A I L K -> " set-text) 'Lid)
		(theorem F blr_readBodyOut ((I class)) (str "blr_bodyOp I -> ~ paLT I " (t 83) #" /\ ~ paLT " (t 85) " I") 'Lid)
		(theorem F blr_readBodyIs ((I class)) (str "~ paLT I " (t 83) #" /\ ~ paLT " (t 85) " I -> blr_bodyOp I") 'Lid)
		(define F (lemma F 'blr_readBodyNot (str #"pNat I /\ ~ paLT I " (t 83) " -> ~ I = " (t 37)) '(gt ((0 1)))))
		(define F (lemma F 'blr_readSelfSum (str "pNat I -> pAdd (pMul mz " (t round) ") I = I") #false))
		(theorem F blr_readRemC ((X Y D class)) "X = Y -> (paRem X (pow2 u40) D <-> paRem Y (pow2 u40) D)" (proof (by congr)))
		(theorem F blr_readRemSelf ((I class)) "yb_bits u40 I -> paRem I (pow2 u40) I"
			`(mpbird ,(congr 'congr_paRem same '(La1i blm_pow64) same) (Lsyl blm_rem (iand (iand (iand ,(n 0) (Lsyl anl blr_bitsNat)) (Lsyl anr blr_bitsNat)) (Lsyl blr_readSelfSum (Lsyl anl blr_bitsNat))))))
		(define (wrapped d) (str "paRem (pAdd " d " " (t 83) #") (pow2 u40) I /\ (yb_bits u40 I /\ yb_bits u40 " d ")"))
		# an op that starts no body is more than 2 behind the first that does, also round
		(theorem F blr_readOther ((I class) (bound d set)) (str #"yb_bits u40 I /\ ~ blr_bodyOp I -> E. d ((" (wrapped "d") #") /\ paLT u2 d)")
			(let* ((nat (λ (k) (g k '(Lsyl (Lsyl anl blr_bitsNat) anl)))) (bits (λ (k) (g k 'anl))) (far `(Lsyl dne (Lmpd ,(g 1 'anr) (con3d (exp (Lsyl blr_readBodyIs (iand ,(at 2 1) anr)))))))
					(less `(Lsyl blr_opBelow (iand (iand anrl ,(n 83)) (iand ,(bits 2) anrr)))))
				(named `(casesd
					(exp (Lmpd (Lsyl (!! blr_opRound d) (iand (iand ,(bits 1) (La1i (iani ,(bkM-nat 83) ,(bkM-lt 83 100)))) anr)) (!! eximd d (exp (iand anrr
						(Lsyl blr_opRound83 (iand (iand ,(on 'anr 'anl 'anl) ,(nat 2)) (iand ,(at 2 1) ,(on 'anr 'anl 'anr)))))))))
					(exp (Lmpd (Lsyl (!! blr_opLeft d) (iand (iand ,(nat 1) ,(n 83)) anr)) (!! eximd d (exp (iand
						(iand (mpbird (Lsyl blr_readRemC anrr) (Lsyl blr_readRemSelf ,(bits 2))) ,(snd less))
						(Lsyl blr_opFar83 (iand (iand anrl ,(nat 2)) (iand ,(g 1 far) anrr))))))))))))

		# --All 4 ways
		(define (way-of name) (find (λ (w) (equal? (car w) name)) next-ways))
		(define (steps-of w) (apply way-steps w))
		(define read-steps (fold max 0 (map steps-of next-ways)))
		(define (plus k) (str "(pAdd " (t k) " N)"))
		(define (less-name k) (string->symbol (str "blr_readLess" (number->string k))))
		(define F (fold (λ (F k) (lemma F (less-name k) (str "pNat N -> pNat " (plus read-steps) #" /\ ~ paLT " (plus read-steps) " " (plus k)) #false)) F
			(fold (λ (ks w) (let ((k (steps-of w))) (if (memv k ks) ks (cons k ks)))) '() next-ways)))
		(define (ok block m args steps) (str "blp_ok P L R bln_" block " " m " " (words-text args) " b " steps))
		(define (arg i) (ok "next_record_235" "M" (list "A" "Q" "E" i) "N"))
		(theorem F blr_readArgC ((P L R M A Q E I J N class) (b set)) (str "I = J -> (" (arg "I") " <-> " (arg "J") ")") (proof (by congr)))
		(define (span a b) (str "(blm_span (pAdd A blf_" a ") (pAdd A blf_" b "))"))
		(define counting (span "records" "rank"))
		(define opening (span "lowest" "final"))
		(define (in-span a b v w) `(Lsyl blm_lessSpan (blm_underIn ,(bkM-nat (field a)) ,(bkM-nat (field b)) ,(bkM-nat (field v)) ,(bkM-nat (field w)) ,(le (field v) (field a)) ,(le (field b) (field w)))))
		(theorem F blr_readCounts ((A class)) (str "pNat A -> blm_less " counting " (blr_drawing A)") `(Lsyl blm_lessLeft ,(in-span "records" "rank" "next" "rank")))
		(theorem F blr_readOpens ((A class)) (str "pNat A -> blm_less (blm_and " counting " " opening ") (blr_drawing A)")
			`(Lsyl blm_lessAnd (iand blr_readCounts (Lsyl blm_lessRight ,(in-span "lowest" "final" "lowest" "final")))))
		(define post #"(blm_same (blr_drawing A) M m /\ (mem_raw_loadRel m (pAdd A blf_lowest) u8 Lw /\ mem_raw_loadRel m (pAdd A blf_ops) u8 Ko))")
		(define F (add-theorem F 'blr_recordRead
			`((P L R N M Ro A Q I E Wn Wa Wb Wc Wd Wv Zs Lw Ko class) (b set) (Gi wff) (bound m r u c d f z y x s set) (hM "xSet M") (hA "xSet A")
				(gR "Gi -> blm_ready P L M A N") (gW ,(str "Gi -> " rec)) (gQ ,(str "Gi -> blm_far " before " Ro")) (gT ,(str "Gi -> " (word "top" "(pAdd A blf_stack)")))
				(gX ,(str "Gi -> " (word "next" "Q"))) (gZ ,(str "Gi -> " (word "stop" "Zs"))) (gE ,(str "Gi -> " (room "Zs"))) (gS "Gi -> blr_opsSet M A I Lw Ko")
				(gO ,(str "Gi -> A. m (" post " -> " (ok "next_record_235" "m" '("A" "Q" "E" "I") "N") ")")))
			(str "Gi -> " (ok "next" "M" '("A") (plus read-steps)))
			# at depth D: 1 the rank and the ops, 2 the count, 3 the next one, 4 the sums
			(let* ((nat-a (pth 'gR 'anr 'anl 'anl 'anl)) (nat-e `(Lsyl (Lsyl anl blr_bitsNat) ,(bits-in 'gW "e"))) (bits-z '(Lsyl blm_loadBits gZ)) (nat-q (fst 'gW)) (bits-i (bits-in 'gW "op")) (nat-i `(Lsyl (Lsyl anl blr_bitsNat) ,bits-i))
					(over `(Lsyl blr_readOver (iand (iand (iand (Lsyl (Lsyl anl blr_bitsNat) ,bits-z) ,nat-q) ,nat-e) gE)))
					(common (λ (d)
						(let* ((sums (at d 4)) (first (fst sums)) (second (snd sums)) (shr (pth second 'anr 'anl)))
							(append (word-items 16 'P2 (in-rec (g d 'gW) "e")) (list
								(cons '(base Q) (g d (place-of 'gW))) (cons `(apart A 0 ,stack Q) (g d `(Lsyl blr_readBesideAt (iand ,nat-q (iand gQ ,(in-rec 'gW "op"))))))
								(cons `(apart A 0 ,stack P2) (g d `(Lsyl blr_readBeside (iand gQ ,(in-rec 'gW "e")))))
								(cons '(load A "top") (g d 'gT)) (cons '(load A "next") (g d 'gX)) (cons '(load A "stop") (g d `(mpbird ,(load-eq `(Lsyl blm_zero ,nat-a) same) gZ))) (cons '(fact (eq (at Q 0) Zs)) (g d (snd over)))
								(cons '(load A "records") (at d 2)) (cons '(word Cn) (snd (at d 3))) (cons '(fact (add C 1)) (at d 3))
								(cons '(word Df) (pth first 'anl 'anr 'anr)) (cons '(fact (sub Zs (at Q 0))) (fst first)) (cons '(fact (ltu Df 64)) (snd first))
								(cons '(word Bf) (pth second 'anl 'anr 'anr)) (cons '(fact (sub Df 64)) (fst second)) (cons '(word Zf) `(Lsyl blr_shrBits ,shr)) (cons '(fact (shr 3 Bf)) shr) (cons '(fact (ltu Zf E)) (pth second 'anr 'anr)))))))
					# the way NAME at depth D with KEYED: the op is ARG by IS, unless IS is #false; SET has what Lw and Ko are, or they stay by LOADS
					(go (λ (name d is set loads keyed)
						(let* ((w (way-of name)) (e (+ d 1)) (same-m (if set (fst (at e e)) (at e e))) (less (if set 'blr_readOpens 'blr_readCounts))
								(stays (λ (f p) `(Lmpd ,(g 1 p) (Lsyl (!! blt_loadStays x blm_addSet) (iand ,same-m (iand (sylc pAddNat ,(g e nat-a) ,(n (field f)))
									(Lsyl (blm_clearOver ,(bkM-nat (field f)) ,(bkM-nat (field "rank")) ,(le (field "rank") (field f))) ,(g e nat-a))))))))
								(new (λ (side p) `(mpbird ,(load-eq same (g 1 (pth set side))) ,(pth (at e e) 'anr side))))
								(ends `(iand (Lsyl blm_sameLess (iand (Lsyl ,less ,(g e nat-a)) ,same-m)) ,(if set `(iand ,(new 'anl #false) ,(new 'anr #false)) `(iand ,(stays "lowest" (fst loads)) ,(stays "ops" (snd loads))))))
								(goal `(Lmpd ,ends (Lsyl (!! eal m) ,(g e 'gO)))) (load-op (g d (snd (first-of 'gW)))))
							(raised-by `(Lsyl ,(less-name (steps-of w)) ,(g d (pth 'gR 'anl 'anr))) '(hA)
								`(Lsyl (!! ,(string->symbol (str name "_in")) m hM) (iand ,(g d 'gR) (iand (!! iald m (exp ,(if is `(mpbid (Lsyl blr_readArgC ,(g 1 is)) ,goal) goal)))
									,(needs (caddr w) (append keyed (cons (cons '(load Q) (if is `(mpbid ,(load-eq same is) ,load-op) load-op)) (common d)))))))))))
					(rank (λ (d) (fst (at d 1)))) (two (λ (d is) (cons '(load A "rank") `(mpbid ,(load-eq same is) ,(rank d)))))
					(program (let ((p (at 5 5))) (go "blw_readProgram" 5 (pth p 'anl 'anr) (snd p) #false (list (two 5 (pth p 'anl 'anl))))))
					(opens
						(let* ((p (at 6 5)) (body `(Lsyl blr_readBodyOut ,(pth p 'anl 'anr))) (left (at 6 6)) (less `(Lsyl blr_opBelow (iand (iand ,(fst left) ,(n 83)) (iand ,(g 6 bits-i) ,(snd left))))))
							`(Lmpd (Lsyl (!! blr_opLeft y) (iand (iand ,(g 5 nat-i) ,(n 83)) (Lsyl anl (Lsyl blr_readBodyOut ,(pth (at 5 5) 'anl 'anr))))) (!! opsElim y (exp
								,(go "blw_readOpens" 6 #false (snd p) #false (list (two 6 (pth p 'anl 'anl)) (cons '(word Dg) (pth less 'anr 'anr)) (cons '(fact (sub I 83)) less)
									(cons '(fact (eq I 37)) `(Lsyl blr_readBodyNot (iand ,(g 6 nat-i) ,(fst body))))
									(cons '(fact (ltu 2 Dg)) `(Lsyl blr_opNear83 (iand (iand ,(fst left) ,(g 6 nat-i)) (iand ,(snd body) ,(snd left))))))))))))
					(other
						(let* ((not-start (λ (d or) `(Lmpd ,(fst (at d 5)) (con3d (exp (iand ,(at (+ d 1) 6) (,or anr))))))) (made (at 7 7)))
							`(Lmpd (Lsyl (!! blr_readOther y) (iand ,(g 6 bits-i) ,(not-start 6 'orrd))) (!! opsElim y (exp
								,(go "blw_readOther" 7 #false #false (snd (at 7 5)) (list (two 7 (at 7 6)) (cons '(word Dg) (pth made 'anl 'anr 'anr)) (cons '(fact (sub I 83)) (fst made))
									(cons '(fact (eq I 37)) (not-start 7 'orld)) (cons '(fact (ltu 2 Dg)) (snd made)))))))))
					(low (go "blw_readLow" 6 #false #false (snd (at 6 5)) (list (cons '(load A "rank") (rank 6)) (cons '(fact (eq Rk 2)) (at 6 6)))))
					(readable `(Lsyl (!! blr_readWordOf u) ,(snd `(Lsyl (blm_place ,(bkM-nat (field "records")) ,(bkM-add (field "records") 8) ,(le (+ (field "records") 8) (offset "blc_size_arena"))) (iand ,(g 1 (pth 'gR 'anr)) ,same))))))
				(named `(Lmpd (Lsyl (!! blr_readOpsOut r) gS) (!! opsElim r (exp (Lmpd ,readable (!! opsElim u (exp (Lmpd (Lsyl (!! blr_readCount c) (Lsyl blm_loadBits ,(at 2 2))) (!! opsElim c (exp
					(Lmpd (Lsyl (!! blr_readSums d f z s) (iand (iand ,(g 3 bits-z) (iand ,(g 3 nat-q) ,(g 3 nat-e))) ,(g 3 'gE))) ,(elim '(d f z)
						`(exp (Lmpd ,(snd (at 4 1)) (eord (exp ,program) (eord (exp ,opens) (exp (casesd (exp ,other) (exp ,low))))))))))))))))))))))
))
