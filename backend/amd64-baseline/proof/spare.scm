# The queue of the registers after a system call and at the start of a block: the registers without names, then the others
(define-library (backend amd64-baseline proof spare)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (mm0 env) env-names)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (backend amd64-baseline proof evicts) F) backend/amd64-baseline/proof/evicts:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/spare"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F backend/amd64-baseline/proof/evicts:F)

		(define (nats m) `(sx_isList (sxt_Nat) ,m))
		(define (slots m) `(sx_isList (sxt_Slot) ,m))
		(define goals
			`((abl_keptNil () (,(slots '(sx_Nil))) (bl_kept (sx_Nil)))
				(abl_keptCons (X R) (,(slots '(sx_Cons X R))) (bl_kept (sx_Cons X R)))
				(abl_spareNil (Q) (,(nats '(sx_Nil)) (ws_isSet Q)) (bl_spare (sx_Nil) Q))
				(abl_spareCons (D R Q) (,(nats '(sx_Cons D R)) (ws_isSet Q)) (bl_spare (sx_Cons D R) Q))
				(abl_hasCons (X R D) (,(nats '(sx_Cons X R)) (ws_isSet D)) (bl_has (sx_Cons X R) D))))
		(generate F (λ (env mutation)
			(map (λ (r) (let ((t (apply equation (append (list env r) (if (eq? (car r) 'abl_hasCons) '(nat_eq) '(bl_has)))))) (if (memq (car r) '(abl_spareNil abl_spareCons)) (cons 'pub (cdr t)) t))) goals)))

		(define refl '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define z-set '(La1i ws_setSet))

		# What `bl_kept` keeps
		(theorem F abl_keptLess ((X H S wff)) #"(X -> H) -> (S /\ ~ H <-> (X \/ S) /\ ~ H)"
			'(ibid (exp (iand (orrd (Lsyl anl anr)) (Lsyl anr anr)))
				(exp (iand (Lmpd (Lsyl anl anr) (eord (exp (sylc absurd (Lsyl (Lsyl anr anr) anl) (Lmpd anr (Lsyl anl anl)))) idd)) (Lsyl anr anr)))))
		(theorem F abl_keptMore ((X H S wff)) #"(X -> ~ H) -> (X \/ S /\ ~ H <-> (X \/ S) /\ ~ H)"
			'(ibid (eord (exp (iand (orld anr) (Lmpd anr anl))) (exp (iand (orrd (Lsyl anl anr)) (Lsyl anr anr))))
				(exp (Lmpd (Lsyl anl anr) (eord (exp (orld anr)) (exp (orrd (iand anr (Lsyl (Lsyl anr anr) anl)))))))))
		(theorem F abl_keptCg ((M N A Y class))
			#"M = N -> ((abl_slotAt (bl_kept M) A Y <-> abl_slotAt M A Y /\ ~ bl_has bl_lost A = sx_True) <-> (abl_slotAt (bl_kept N) A Y <-> abl_slotAt N A Y /\ ~ bl_has bl_lost A = sx_True))"
			'(:steps (by congr)))
		(define kept-nil '(La1i (ax_mp sx_isList_Nil abl_keptNil)))
		(define kept-t '(Lsyl bl_keptTy))
		(theorem F pub abl_keptSlot ((Q A Y class))
			#"ws_isSet A /\ ws_isSet Y -> sx_isList sxt_Slot Q -> (abl_slotAt (bl_kept Q) A Y <-> abl_slotAt Q A Y /\ ~ bl_has bl_lost A = sx_True)"
			(let* ((x '(Lsyl (Lsyl sx_elOf anr) (Lsyl anl (Lsyl anl anl)))) (l '(Lsyl anr (Lsyl anl anl))) (sets '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(open (tr `(Lsyl abl_keptCons (sylc sx_isList_Cons ,x ,l))))
					(same (λ (p) `(bitrd (Lsyl abl_slotCg ,p) ,p)))
					(cons-is `(aneq1d (Lsyl bicom (Lsyl abl_slotCons (iand (iand ,x ,l) ,sets)))))
					(first '(sylc bl_hasEq (La1i mEqId) (Lsyl abl_slotReg anr))))
				(by-list 'abl_keptCg
					`(ibid (exp (sylc absurd (Lsyl abl_slotNil anl) (mpbid (Lsyl abl_slotCg ,kept-nil) anr)))
						(exp (sylc absurd (Lsyl abl_slotNil anl) (Lsyl anl anr))))
					`(casesd
						(exp (bitrd (Lsyl abl_slotCg ,(tr open '(Lsyl ws_ifT anr))) (bitrd (Lsyl ,(ih 'abl_keptCg 3) anl)
							(bitrd (Lsyl abl_keptLess (exp ,(tr (sym first) '(Lsyl anr anl)))) ,cons-is))))
						(exp (bitrd (Lsyl abl_slotCg ,(tr open '(Lsyl ws_ifF anr)))
							(bitrd (Lsyl abl_slotCons (iand (iand ,x (Lsyl bl_keptTy ,l)) ,sets)) (bitrd (oreq2d (Lsyl ,(ih 'abl_keptCg 3) anl))
								(bitrd (Lsyl abl_keptMore (exp (mpbid (noteqd (Lsyl Teqeq1 ,first)) (Lsyl anr anl)))) ,cons-is)))))))))
		(theorem F abl_keptOut ((Q D class)) #"(sx_isList sxt_Slot Q /\ ws_isSet D) /\ bl_has bl_lost D = sx_True -> abl_out (bl_kept Q) D"
			`(!! abl_outI z (mtd (Lsyl notnot1 anr) (exp (Lsyl anr (mpbid (sylc abl_keptSlot (iand ,(pth 'anl 'anl 'anr) ,z-set) ,(pth 'anl 'anl 'anl)) anr))))))
		(theorem F abl_keptOutOf ((Q D class)) #"(sx_isList sxt_Slot Q /\ ws_isSet D) /\ abl_out Q D -> abl_out (bl_kept Q) D"
			`(!! abl_outI z (mtd (Lsyl abl_outAt (iand anr ,z-set)) (exp (Lsyl anl (mpbid (sylc abl_keptSlot (iand ,(pth 'anl 'anl 'anr) ,z-set) ,(pth 'anl 'anl 'anl)) anr))))))
		(theorem F abl_keepsCg ((M N class)) #"M = N -> ((abl_queue M -> abl_queue (bl_kept M)) <-> (abl_queue N -> abl_queue (bl_kept N)))" '(:steps (by congr)))
		(theorem F abl_keptQueue ((Q class)) #"sx_isList sxt_Slot Q -> abl_queue Q -> abl_queue (bl_kept Q)"
			(let* ((x '(Lsyl (Lsyl sx_elOf anr) (Lsyl anl (Lsyl anl (Lsyl anl anl))))) (l '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(q `(mpbid (Lsyl abl_queueCons (iand ,x ,l)) (Lsyl anr anl))) (rest `(Lmpd ,(snd q) (Lsyl (Lsyl ,(ih 'abl_keepsCg 3) anl) anl)))
					(open `(Lsyl abl_keptCons (sylc sx_isList_Cons ,x ,l))))
				`(ax_mp tru ,(by-list 'abl_keepsCg
					`(a1d (mpbird (Lsyl abl_queueCg ,kept-nil) (La1i abl_queueNil)))
					`(exp (casesd
						(exp (mpbird (Lsyl abl_queueCg ,(tr open '(Lsyl ws_ifT anr))) ,rest))
						(exp (mpbird (Lsyl abl_queueCg ,(tr open '(Lsyl ws_ifF anr)))
							(mpbird (Lsyl abl_queueCons (iand ,x (Lsyl bl_keptTy ,l)))
								(iand (iand ,(pth q 'anl 'anl) (Lsyl abl_keptOutOf (iand (iand ,l (Lsyl anl (Lsyl abl_slotSets ,x))) ,(pth q 'anl 'anr)))) ,rest))))))))))

		# Registers without names before a queue
		(theorem F abl_spareCatCg ((S T Q K class))
			#"S = T -> (bl_spare S (list_append Q K) = list_append (bl_spare S Q) K <-> bl_spare T (list_append Q K) = list_append (bl_spare T Q) K)" '(:steps (by congr)))
		(define (el p) `(Lsyl sx_isNat_el (Lsyl sx_isNat_elE ,p)))
		(define spare-slot '(Lsyl sx_isSlot_el (sylc sx_isSlot_slot (Lsyl sx_isNat_elE (Lsyl sx_elOf (Lsyl anr (Lsyl anl anl)))) (La1i sx_isNat_Z))))
		(theorem F pub abl_spareCat ((S Q K class))
			#"sx_isList sxt_Slot Q /\ sx_isList sxt_Slot K -> sx_isList sxt_Nat S -> bl_spare S (list_append Q K) = list_append (bl_spare S Q) K"
			(let* ((sum (λ (g) (mp* 'list_appendTy (pth g 'anl) (pth g 'anr) '(La1i sxt_SlotSized)))) (set (λ (p) `(Lsyl sx_indSet ,p)))
					(full `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at 3 1)) ,(at 3 2))) (g (up 3)))
				(by-list 'abl_spareCatCg
					(tr `(sylc abl_spareNil ,nil-t ,(set (sum 'Lid))) `(sylc list_appendEq (opsSym (sylc abl_spareNil ,nil-t ,(set 'anl))) ,refl))
					(tr `(sylc abl_spareCons ,full ,(set (sum g))) `(sylc sx_Cons_eq ,refl ,(ih 'abl_spareCatCg 3))
						`(opsSym ,(tr `(sylc list_appendEq (sylc abl_spareCons ,full ,(set (pth g 'anl))) ,refl)
							(mp* 'abl_catCons `(sylc sx_isList_Cons ,spare-slot ,(mp* 'bl_spareTy (at 3 2) (pth g 'anl))) (set (pth g 'anr)))))))))
		(theorem F abl_spareSplit ((S Q class)) #"sx_isList sxt_Nat S /\ sx_isList sxt_Slot Q -> bl_spare S Q = list_append (bl_spare S sx_Nil) Q"
			(tr `(sylc bl_spareEq ,refl (opsSym (sylc abl_catNil ,nil-t (Lsyl sx_indSet anr)))) `(Lmpd anl (Lsyl abl_spareCat (iand ,nil-t anr)))))
		(theorem F abl_spareSlot ((S Q A Y class))
			#"(sx_isList sxt_Nat S /\ sx_isList sxt_Slot Q) /\ (ws_isSet A /\ ws_isSet Y) -> (abl_slotAt (bl_spare S Q) A Y <-> abl_slotAt (bl_spare S sx_Nil) A Y \/ abl_slotAt Q A Y)"
			`(bitrd (Lsyl abl_slotCg (Lsyl abl_spareSplit anl)) (Lmpd (sylc bl_spareTy (Lsyl anl anl) ,nil-t) (Lsyl abl_slotCat (iand (Lsyl anr anl) anr)))))
		(theorem F pub abl_spareIn ((S Q A Y class))
			#"(sx_isList sxt_Nat S /\ sx_isList sxt_Slot Q) /\ (ws_isSet A /\ ws_isSet Y) -> abl_slotAt Q A Y -> abl_slotAt (bl_spare S Q) A Y"
			'(exp (mpbird (Lsyl abl_spareSlot anl) (orrd anr))))
		# the registers that are not in Q
		(def F local abl_free ((Q class) (dummy d set)) class #"{d | abl_out Q d}")
		(theorem F abl_outCg ((Q A B class)) #"A = B -> (abl_out Q A <-> abl_out Q B)" '(:steps (by congr)))
		(theorem F abl_freeOf ((Q D class)) #"D e. abl_free Q -> abl_out Q D" '(!! sx_abE d v abl_outCg))
		(theorem F abl_freeI ((Q D class)) #"ws_isSet D -> abl_out Q D -> D e. abl_free Q" '(!! sx_abI d v abl_outCg))
		(theorem F abl_spareQCg ((S T Q class))
			#"S = T -> ((sx_isList (abl_free Q) S /\ abl_queue (bl_spare S sx_Nil) -> abl_queue (bl_spare S Q)) <-> (sx_isList (abl_free Q) T /\ abl_queue (bl_spare T sx_Nil) -> abl_queue (bl_spare T Q)))"
			'(:steps (by congr)))
		(define free-reg '(sylc sxx_setEq (La1i (ax_mp sx_arg1Node Teqcom)) (La1i ws_setSet)))
		(theorem F abl_spareQueue ((S Q class))
			#"sx_isList sxt_Slot Q /\ abl_queue Q -> sx_isList sxt_Nat S -> sx_isList (abl_free Q) S /\ abl_queue (bl_spare S sx_Nil) -> abl_queue (bl_spare S Q)"
			(let* ((x-in '(Lsyl (Lsyl sx_elOf anr) (Lsyl anl (Lsyl anl anl)))) (l '(Lsyl anr (Lsyl anl anl))) (full `(sylc sx_isList_Cons ,x-in ,l)) (slot `(Lsyl ,spare-slot anl))
					(q-list (pth (up 4) 'anl)) (rest-t (λ (q) `(sylc bl_spareTy ,l ,q)))
					(free '(Lsyl abl_listCons (Lsyl anl anr)))
					(q `(mpbid (Lsyl abl_queueCons (iand ,slot ,(rest-t nil-t))) (mpbid (Lsyl abl_queueCg (sylc abl_spareCons ,full (La1i sx_Nil_set))) (Lsyl anr anr)))))
				(by-list 'abl_spareQCg
					`(a1d (mpbird (Lsyl abl_queueCg (sylc abl_spareNil ,nil-t (Lsyl sx_indSet anl))) anr))
					`(exp (mpbird (Lsyl abl_queueCg (sylc abl_spareCons ,full (Lsyl sx_indSet ,q-list)))
						(mpbird (Lsyl abl_queueCons (iand ,slot ,(rest-t q-list))) (iand
							(iand ,(pth q 'anl 'anl) (!! abl_outI z (mpbird (noteqd (Lsyl abl_spareSlot (iand (iand ,l ,q-list) (iand ,free-reg ,z-set))))
								(sylc obq_norI (Lsyl abl_outAt (iand ,(pth q 'anl 'anr) ,z-set))
									(Lsyl abl_outAt (iand (mpbird (La1i (ax_mp sx_arg1Node abl_outCg)) (Lsyl abl_freeOf ,(fst free))) ,z-set))))))
							(Lmpd (iand ,(snd free) ,(snd q)) (Lsyl ,(ih 'abl_spareQCg 3) anl)))))))))

		# The registers at the start of a block, each once: none is in the rest of the list
		(theorem F abl_hasNoCg ((S T D class))
			#"S = T -> ((bl_has S D = sx_False -> abl_out (bl_spare S sx_Nil) D) <-> (bl_has T D = sx_False -> abl_out (bl_spare T sx_Nil) D))" '(:steps (by congr)))
		(theorem F abl_hasNo ((S D class)) #"sx_isNat D -> sx_isList sxt_Nat S -> bl_has S D = sx_False -> abl_out (bl_spare S sx_Nil) D"
			(let* ((x '(Lsyl (Lsyl sx_elOf anr) (Lsyl anl (Lsyl anl anl)))) (l '(Lsyl anr (Lsyl anl anl))) (full `(sylc sx_isList_Cons ,x ,l)) (d (up 4)) (sets `(iand (Lsyl sx_indSet ,d) ,z-set))
					(is (tr `(opsSym (sylc abl_hasCons ,full (Lsyl sx_indSet ,d))) 'anr))
					(no `(mtd (La1i obq_neFT) (exp ,(tr `(opsSym (Lsyl ,is anl)) '(Lsyl ws_ifT anr)))))
					(ne `(mtd ,no (exp (mpbird (Lsyl (sylc sxa_eqV (Lsyl sx_isNat_elE ,x) ,d) anl) ,(tr '(opsSym (La1i sx_arg1Node)) '(Lsyl abl_slotReg anr)))))))
				(by-list 'abl_hasNoCg
					`(a1d (!! abl_outI z (mpbird (noteqd (La1i (ax_mp (ax_mp sx_Nil_set (ax_mp sx_isList_Nil abl_spareNil)) abl_slotCg))) (Lsyl abl_slotNil (iand sx_indSet ,z-set)))))
					`(exp (!! abl_outI z (mpbird (noteqd (bitrd (Lsyl abl_slotCg (sylc abl_spareCons ,full (La1i sx_Nil_set)))
							(Lsyl abl_slotCons (iand (iand (Lsyl ,spare-slot anl) (sylc bl_spareTy ,l ,nil-t)) ,sets))))
						(sylc obq_norI ,ne (Lsyl abl_outAt (iand (Lmpd ,(tr `(opsSym (Lsyl ws_ifF ,no)) is) (Lsyl ,(ih 'abl_hasNoCg 3) anl)) ,z-set)))))))))
		(theorem F abl_homeOfReg ((D X class)) #"abl_home D -> abl_home (sx_arg1 (sx_slot D X))" '(bi2i (ax_mp sx_arg1Node abl_homeOf)))
		(theorem F abl_spareOnce ((D S class))
			#"((sx_isNat D /\ sx_isList sxt_Nat S) /\ (abl_home D /\ bl_has S D = sx_False)) /\ abl_queue (bl_spare S sx_Nil) -> abl_queue (bl_spare (sx_Cons D S) sx_Nil)"
			(let ((d (pth 'anl 'anl 'anl)) (s (pth 'anl 'anl 'anr)))
				`(mpbird (Lsyl abl_queueCg (sylc abl_spareCons (sylc sx_isList_Cons (Lsyl sx_isNat_el ,d) ,s) (La1i sx_Nil_set)))
					(mpbird (Lsyl abl_queueCons (iand (Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,d (La1i sx_isNat_Z))) (sylc bl_spareTy ,s ,nil-t)))
						(iand (iand (Lsyl abl_homeOfReg ,(pth 'anl 'anr 'anl)) (mpbird (La1i (ax_mp sx_arg1Node abl_outCg)) (Lmpd ,(pth 'anl 'anr 'anr) (sylc abl_hasNo ,d ,s)))) anr)))))

		# `bl_order` and `bl_lost`
		(define (num n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (num (quotient n 2)))))
		(define (nums ns) (foldr (λ (n l) (list 'sx_Cons (num n) l)) '(sx_Nil) ns))
		(define lost '(6 7 2 8 9 10 11))
		(define order (append '(3 5 13 14 15) lost))
		(define (name s n) (string->symbol (string-append s (number->string n))))
		(define (options env)
			(let* ((names (map symbol->string (caddr (env-names env))))
					(ends? (λ (s p) (let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s (- n m) n) p)))))
					(pick (λ (p) (map string->symbol (filter (λ (s) (ends? s p)) names)))))
				(list
					(cons 'intros
						(append '(sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el sx_isList_Nil sx_isList_Cons ws_prSet)
							(filter (λ (n) (equal? (substring (symbol->string n) 0 3) "sx_")) (pick "_set")) (pick "__rc_set") (pick "__rc_stepSet")))
					(cons 'rules (append '(ws_fstPr ws_sndPr) (pick "__rc_app")))
					(cons 'congs (append '(sx_indCong rec_appEqA) (pick "__rcEq")))
					'(ctors ws_pr))))
		(define (tails l) (if (null? l) '() (cons l (tails (cdr l)))))
		(generate F
			(λ (env mutation)
				(map (λ (d) (cons 'local (cdr d)))
					(sx-eval-goals env 'ablo
						(append
							(map (λ (n) `(,(name "abl_lost" n) (bl_has (bl_lost) ,(num n)) (sx_True))) lost)
							(map (λ (l) `(,(name "abl_once" (car l)) (bl_has ,(nums (cdr l)) ,(num (car l))) (sx_False))) (tails order)))
						(options env)))))
		(define (home n)
			(let ((ne (λ (k) `(ax_mp tru (mtbird (Lsyl Teqeq1 ,(sxb-natv n)) (La1i ,(bkM-ne n k)))))))
				`(iani (iani ,(sxb-isnat n) (ax_mp tru (mpbird (Lsyl word_ltCongL ,(sxb-natv n)) (La1i ,(lt n 16))))) (iani (iani ,(ne 0) ,(ne 1)) (iani ,(ne 4) ,(ne 12))))))
		(define (list-t ns) (foldr (λ (n l) `(ax_mp ,l (ax_mp (ax_mp ,(sxb-isnat n) sx_isNat_el) sx_isList_Cons))) 'sx_isList_Nil ns))
		(define (once ns)
			(foldr (λ (l p) `(ax_mp (iani (iani (iani ,(sxb-isnat (car l)) ,(list-t (cdr l))) (iani ,(home (car l)) ,(name "abl_once" (car l)))) ,p) abl_spareOnce))
				'(ax_mp abl_queueNil (bi2i (ax_mp (ax_mp sx_Nil_set (ax_mp sx_isList_Nil abl_spareNil)) abl_queueCg))) (tails ns)))
		(theorem F pub abl_orderQueue () #"abl_queue (bl_spare bl_order sx_Nil)" (once order))
		(theorem F abl_lostQueue () #"abl_queue (bl_spare bl_lost sx_Nil)" (once lost))
		(theorem F pub abl_freeQueue ((Q class)) #"sx_isList sxt_Slot Q /\ abl_queue Q -> abl_queue (bl_spare bl_lost (bl_kept Q))"
			(let ((set (λ (n) `(La1i (ax_mp ,(sxb-isnat n) sx_indSet)))))
				`(Lmpd (iand ,(foldr (λ (n l) `(sylc sx_isList_Cons (sylc abl_freeI ,(set n) (Lsyl abl_keptOut (iand (iand anl ,(set n)) (La1i ,(name "abl_lost" n))))) ,l)) nil-t lost) (La1i abl_lostQueue))
					(Lmpd (La1i bl_lostTy) (Lsyl abl_spareQueue (iand (Lsyl bl_keptTy anl) (sylc abl_keptQueue anl anr)))))))
))
