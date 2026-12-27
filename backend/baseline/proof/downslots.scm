# The ops of rank 1 on the slots and the octets of an object: their items compute the address under the name 0, as the lowered term does
(define-library (backend baseline proof downslots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(only (bootstrap sx lib context) tr)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof made) from same sym with text)
		(only (backend baseline proof terms) str V)
		(only (backend baseline proof downready) low shows)
		(only (backend baseline proof downlets) z nat node x-set word-set let-node let-binders let-text let-parts next-by result-is upx up-of)
		(prefix (only (backend baseline proof downlets) F) backend/baseline/proof/downlets:)
		(prefix (only (backend object proof get) F) backend/object/proof/get:))
	(export F do-binders do-text do-parts by-do)
	(begin
		(define F (unit "backend/baseline/proof/downslots"))
		(import-unit F backend/baseline/proof/downlets:F)
		(import-unit F backend/object/proof/get:F)

		# --A do with the op OP of rank 1, as `let-text` has the lets
		(define (do-binders sets) `((Bs Rr En N S D V class) (k u e r t g j f h ,@sets set) (bound t1 z1 p1 v1 c1 set) (hN "xSet N")))
		(define (do-text op put more)
			(str #"(((blq_objects Bs Rr /\ blq_ready N S D V k u e) /\ blq_shown Rr En N S D V r t g j) /\ sx_isOTerm (sx_oDo " op #" t)) /\ (" more ") -> "
				(shows "(pr k u)" (str "(pr (blt_with (blt_put " put ") f h) r)") (str "(pr (ol_term (sx_oDo " op " t) e) g)") "j")))
		(define (do-parts d)
			(let ((g (λ steps (apply from (cons d (cons 'anl steps))))))
				(list (g 'anl 'anl 'anl) (g 'anl 'anl 'anr) (g 'anl 'anr) (g 'anr))))
		(define (part l i) (list-ref l i))
		(define (told l) (pth (part l 1) 'anr 'anl))

		# --The items one after another: a step is (NAME-SET FIELDS OP-SET W-SET ITEM), without a name for an op that gives nothing, where ITEM proves what the item is
		# from what is ready in front of it. All but the last one bind 0. END is what the rest of the body shows, with the term of set REST-SET, and what is known
		# there has Y-SET. This gives the proof that they show it, with the sets of the term and of the items
		(define (run steps k-set ready y-set rest-set end)
			(lets ((step (car steps)) (name-set (list-ref step 0)) (fields (apply pS (list-ref step 1))) (op-set (list-ref step 2)) (w-set (list-ref step 3)) (item ((list-ref step 4) ready))
					(more (if (null? (cdr steps)) (list (end ready k-set) rest-set V)
						(run (cdr steps) `(abp_setSet ,k-set (xSetP ,nat ,w-set)) `(Lsyl blq_readyZero ,ready) y-set rest-set end)))
					(proof (car more)) (term (cadr more)) (items (caddr more)))
				(list
					(if name-set
						`(Lsyl (blu_showsLet ,y-set ,fields ,z ,z ,items ,term ,V ,name-set ,op-set ,V ,k-set ,w-set) (iand ,proof ,item))
						`(Lsyl (blu_showsDo ,y-set ,fields ,z ,z ,items ,term ,V ,op-set ,V ,k-set) (iand ,proof ,item)))
					(if name-set (let-node name-set op-set term) (node 'sx_bDo_set op-set term))
					`(xSetP (xSetP ,fields (xSetP ,z ,z)) ,items))))

		# --Values and names of the items
		(define up 'blm_addSet)
		(define (sx-set n) `(ax_mp ,(sxb-isnat n) sx_indSet))
		(define (sx-is n) `(iand (La1i ,(sxb-isnat n)) ,(sxb-natv n)))
		(define zero-set 'sx_Z_set)
		(define zero-is '(Lsyl blq_zeroIs (La1i tru)))
		(define word-is '(Lsyl blq_wordIs (La1i tru)))
		(define word-width (num 64))
		(define eight-size `(orrd ,same))
		(theorem F blq_letWidthC ((K F M O A B class)) "A = B -> (blt_let K F M O A <-> blt_let K F M O B)" (proof (by congr)))
		(theorem F blq_zeroWord ((K class)) "T. -> pr mz u40 e. yb_set K (natv sx_Z) u40"
			`(Lsyl (bi2i (obl_setAt ,z ,word-width)) (orld (iand (La1i (ax_mp natv_Z Teqcom)) ,same))))
		(theorem F blq_eightsLia ((S class)) #"pNat S -> pAdd (pMul u8 S) u10 = pAdd u10 (pMul u8 S)" (proof (by lia)))
		(theorem F blq_eightsC ((A B class)) "A = B -> pAdd (pMul u8 A) u10 = pAdd (pMul u8 B) u10" (proof (by congr)))
		(define eights "(nat_dbl (nat_dbl (nat_dbl (ol_x c))))")
		(define eights-set (node 'nat_dblSet (node 'nat_dblSet (node 'nat_dblSet x-set))))
		(theorem F blq_numNat ((C S class)) #"sx_isNat C /\ natv C = S -> pNat S" '(mpbid (Lsyl obl_natC anr) (Lsyl natvNat anl)))
		(theorem F blq_eightsIs ((c set) (S class)) (str #"sx_isNat c /\ natv c = S -> sx_isNat " eights #" /\ natv " eights " = pAdd u10 (pMul u8 S)")
			`(iand (Lsyl nat_dblTy (Lsyl nat_dblTy (Lsyl nat_dblTy (Lsyl ol_xTy anl)))) ,(tr '(Lsyl obl_eights anl) '(Lsyl blq_eightsC anr) '(Lsyl blq_eightsLia blq_numNat))))
		(theorem F blq_slotLia ((S class)) (str #"pNat S /\ paLT S u10000000000 -> paLT S " (text (- (expt 2 61) 2))) (proof (by lia)))
		(theorem F blq_otherC ((Y C Z class) (c set)) #"c = Z -> ((pr C c e. Y /\ ~ c = pr u2 mz) <-> (pr C Z e. Y /\ ~ Z = pr u2 mz))" (proof (by congr)))
		(theorem F blq_otherIs ((Y C P S class) (bound c set) (hP "xSet P") (hS "xSet S")) #"pr C (pr P S) e. Y /\ ~ (P = u2 /\ S = mz) -> E. c (pr C c e. Y /\ ~ c = pr u2 mz)"
			(let ((eqs `(xInjD hP hS ,(num 2) ,z anr)))
				`(!! xPut c (xSetP hP hS) (mpbird (Lsyl blq_otherC anr) (iand anll (mtd anlr (exp (iand ,(fst eqs) ,(snd eqs)))))))))
		# the 64 bits that a name has in the widths behind what the lowering did
		(define (long-at ready name long) `(Lsyl (!! blq_keepsAt y2 w2 ,nat ,word-width) (iand ,(pth ready 'anl 'anl) (iand ,(snd name) ,long))))

		# the items of 64 bits that bind 0
		(define (word-step op fields op-set item) (list zero-set (cons (num op) (cons word-width fields)) op-set word-width item))
		(define (const-step value-set k-set k-is) (word-step 1 (list z z z z value-set) (node 'sx_bConst_set word-set k-set)
			(λ (ready) `(Lsyl (blq_itemConst ,zero-set ,word-set ,k-set) (iand ,zero-is (iand ,word-is (iand ,k-is (La1i blq_wordWide))))))))
		(define (sub-step a long) (word-step 4 (list z up z z z) (node 'sx_bSub_set word-set x-set zero-set)
			(λ (ready) `(Lsyl (blq_itemSub ,zero-set ,x-set ,zero-set ,word-set) (iand ,zero-is (iand ,(upx a) (iand ,zero-is (iand ,word-is ,(long-at ready a long)))))))))
		(define (add-step a long b-field b-set b-is) (word-step 3 (list z up b-field z z) (node 'sx_bAdd_set word-set x-set b-set)
			(λ (ready) `(Lsyl (blq_itemAdd ,zero-set ,x-set ,b-set ,word-set) (iand ,zero-is (iand ,(upx a) (iand ,b-is (iand ,word-is ,(long-at ready a long)))))))))
		(define shl-step (word-step 9 (list z z z z (num 3)) (node 'sx_bShl_set word-set (sx-set 3) zero-set)
			(λ (ready) `(Lsyl (blq_itemShl ,zero-set ,zero-set ,word-set ,(sx-set 3)) (iand ,zero-is (iand ,zero-is (iand ,word-is (iand ,(sx-is 3) (Lsyl blq_zeroWord (La1i tru))))))))))
		# a place is what has the address: its field, its set and what it is; a size has these and that it is one
		(define at-zero (list z zero-set zero-is))
		(define (at-name a) (list up x-set (upx a)))
		(define eight (list (num 8) (sx-set 8) (sx-is 8) eight-size))
		(define (load-step l place size w-set w-is)
			(list x-set (list (num 13) (car size) up (car place) z z z) (node 'sx_bLoad_set (cadr place) (cadr size)) w-set
				(λ (ready) `(mpbid (Lsyl blq_letWidthC ,w-is) (Lsyl (blq_itemLoad ,x-set ,(cadr place) ,(cadr size))
					(iand ,(up-of l) (iand ,(caddr place) (iand ,(caddr size) ,(list-ref size 3)))))))))
		(define (store-step place size value)
			(list #false (list (num 14) (car size) z (car place) up z z) (node 'sx_bStore_set (cadr place) (cadr size) x-set) z
				(λ (ready) `(Lsyl (blq_itemStore ,(cadr place) ,x-set ,(cadr size)) (iand ,(caddr place) (iand ,(upx value) (iand ,(caddr size) ,(list-ref size 3))))))))
		# where a slot is: its number is known, C-IS, or it's in the name B
		(define (slot-known a a-long c-is end) (list (const-step up eights-set `(Lsyl blq_eightsIs ,c-is)) (sub-step a a-long) end))
		(define (slot-later a a-long b b-long end) (list (const-step (num 2) (sx-set 2) (sx-is 2)) (add-step b b-long z zero-set zero-is) shl-step (sub-step a a-long) end))

		# --The row: by the lift NAME from the condition and the steps
		(define bounds '(t1 z1 p1 v1))
		(define (finish term-eq l let-eq name fields own condition y-set rest-set steps end)
			(let ((made (run steps V (part l 1) y-set rest-set end)))
				`(mpbird (Lsyl blq_termC (mEqTrd (sylc ,term-eq ,(part l 3) ,(fst (told l))) ,let-eq))
					(Lsyl (!! ,name ,@bounds ,@fields ,V ,V ,V ,V ,V (xSetP ,(cadr made) ,V) ,V ,@own) (iand (iand ,(part l 0) ,condition) ,(car made))))))
		(define (by-let l let-eq name fields own condition op-set w-set p-set result known steps)
			(finish 'obq_termLet l let-eq name fields own condition `(abp_setSet ,V (xSetP ,nat (xSetP ,p-set ,z)))
				(node 'ol_termSet V (node 'sx_Cons_set (node 'sx_kBind_set V (node 'ol_resultSet op-set)) V)) steps
				(λ (ready k-set) (next-by l ready k-set w-set p-set z (result-is `(La1i ,result) `(La1i ,known))))))
		(define (by-do l do-eq name fields own condition steps)
			(finish 'obq_termDo l do-eq name fields own condition V (node 'ol_termSet V V) steps
				(λ (ready k-set) `(Lsyl (blq_shownAt ,k-set ,V) (iand ,(part l 2) ,ready)))))
		(define (new l) `(Lsyl blq_isNew ,(snd (part l 4))))
		(define (row-name p) `(Lsyl blq_isRow ,(snd p)))
		(define (rows-know l b p-set mem) `(Lsyl (!! blq_knowsAt y2 w2 ,nat (xSetP ,p-set ,V)) (iand ,(pth (part l 1) 'anl 'anr) (iand ,(snd b) ,mem))))
		(define (told-of l b p-set mem) `(Lsyl (!! blq_toldAt t2 x2 ,p-set ,V) (iand (iand ,(told l) ,b) ,mem)))

		# --The object A, its slot or octet B, both of 64 bits, and what is known of B; a value to store, D, comes in front
		(define both-low (str "(" (low "a") #" /\ " (low "b") ")"))
		(define slot-text (str both-low #" /\ (blq_long D a /\ blq_long D b)"))
		(define octet-text (str both-low #" /\ (blq_long D a /\ (sx_isNat m /\ blt_isSize (natv m)))"))
		(define in-known #"(pr (natv b) (pr u2 s) e. V /\ paLT s u10000000000)")
		(define in-other #"(pr (natv b) (pr p s) e. V /\ ~ p = u2)")
		(define at-start "pr (natv b) (pr u2 mz) e. V")
		(define elsewhere #"(pr (natv b) (pr p s) e. V /\ ~ (p = u2 /\ s = mz))")
		(define (both base known) (str "(" base #") /\ " known))
		(define (storing more) (str (low "d") #" /\ (" more ")"))
		# the facts at the depth D of a row whose own ones are at the path IN of what else holds
		(define (facts d in)
			(let ((g (λ steps (apply from (cons d (cons 'anr (append in steps)))))))
				(list (g 'anl 'anl 'anl) (g 'anl 'anl 'anr) (g 'anl 'anr 'anl) (g 'anl 'anr 'anr) (g 'anr))))
		(define fact-a car)
		(define fact-b cadr)
		(define fact-long caddr)
		(define (fact-more fs) (list-ref fs 3))
		(define (fact-known fs) (list-ref fs 4))
		(define value-is (from 0 'anr 'anl))
		(define (value-at d) (from d 'anr 'anl))
		(define (size-of fs) (list nat V `(iand ,(fst (fact-more fs)) ,same) (snd (fact-more fs))))

		# with the SX of the number of the slot as c1: BUILD gets the parts, the facts, that c1 is it, that the lowering knows it, and that the rows do
		(define (with-number parts in build)
			(let* ((l (parts 1)) (fs (facts 1 in)) (before (facts 0 in)) (number (fst 'anr)) (nat-of `(Lsyl blq_numNat ,number)))
				(named (with 'c1 `(Lsyl (!! blq_isNum c1) ,(told-of (parts 0) (fact-b before) (num 2) (fst (fact-known before))))
					(build l fs number (snd 'anr) `(iand ,(rows-know l (fact-b fs) (num 2) (fst (fact-known fs))) (iand ,nat-of (Lsyl blq_slotLia (iand ,nat-of ,(snd (fact-known fs)))))))))))
		(define (known-as-other l fs) `(Lsyl (!! iex p) (Lsyl (!! iex s) (iand ,(rows-know l (fact-b fs) V (fst (fact-known fs))) ,(snd (fact-known fs))))))
		(define (not-number l fs) `(Lsyl (!! blq_notNum c1) (iand ,(told-of l (fact-b fs) V (fst (fact-known fs))) ,(snd (fact-known fs)))))
		(define (names-of-row fs) (list (row-name (fact-a fs)) (row-name (fact-b fs))))
		(define (rest3 l fs last) `(iand ,(row-name (fact-a fs)) (iand ,(row-name (fact-b fs)) ,last)))

		(define get-put "blc_op_get mz (natv x) (natv a) (natv b) mz mz")
		(define get-fields `(,z ,nat ,nat ,nat ,z ,z))
		(define (by-get l eq name own condition steps) (by-let l `(mEqTrd (La1i obq_letGet) ,eq) name get-fields own condition (node 'sx_oGet_set V V) word-width (num 1) 'blq_resultGet 'blq_anyAt steps))
		(define (slot-load l) (load-step l at-zero eight word-width `(La1i ,(bkM-mul 8 8))))
		(define F (add-theorem F 'blq_letGetSlot (let-binders '(a b s)) (let-text "(sx_oGet a b)" get-put "u40" "u1" "mz" (both slot-text in-known))
			(with-number let-parts '() (λ (l fs number known slot)
				(by-get l `(Lsyl obq_slotKnown ,known) 'blq_liftGetSlot `(,V) `(iand ,(new l) ,(rest3 l fs slot)) (slot-known (fact-a fs) (fact-long fs) number (slot-load l)))))))
		(define F (add-theorem F 'blq_letGet (let-binders '(a b p s)) (let-text "(sx_oGet a b)" get-put "u40" "u1" "mz" (both slot-text in-other))
			(let ((l (let-parts 0)) (fs (facts 0 '())))
				(named (by-get l `(Lsyl obq_slot ,(not-number l fs)) 'blq_liftGet '() `(iand ,(new l) ,(rest3 l fs (known-as-other l fs)))
					(slot-later (fact-a fs) (fact-long fs) (fact-b fs) (fact-more fs) (slot-load l)))))))

		(define set-put "blc_op_set mz mz (natv a) (natv b) (natv d) mz")
		(define set-fields `(,z ,z ,nat ,nat ,nat ,z))
		(define F (add-theorem F 'blq_doSetSlot (do-binders '(a b d s)) (do-text "(sx_oSet a b d)" set-put (storing (both slot-text in-known)))
			(with-number do-parts '(anr) (λ (l fs number known slot)
				(by-do l `(mEqTrd (La1i obq_doSetSlot) (Lsyl obq_slotKnown ,known)) 'blq_liftSetSlot set-fields `(,V) (rest3 l fs `(iand ,(row-name (value-at 1)) ,slot))
					(slot-known (fact-a fs) (fact-long fs) number (store-step at-zero eight (value-at 1))))))))
		(define F (add-theorem F 'blq_doSet (do-binders '(a b d p s)) (do-text "(sx_oSet a b d)" set-put (storing (both slot-text in-other)))
			(let ((l (do-parts 0)) (fs (facts 0 '(anr))))
				(named (by-do l `(mEqTrd (La1i obq_doSetSlot) (Lsyl obq_slot ,(not-number l fs))) 'blq_liftSet set-fields '() (rest3 l fs `(iand ,(row-name value-is) ,(known-as-other l fs)))
					(slot-later (fact-a fs) (fact-long fs) (fact-b fs) (fact-more fs) (store-step at-zero eight value-is)))))))

		# --The octets: at the start of the object, or behind it
		(define (is-start l fs) `(Lsyl (!! blq_isZero c1) (Lsyl (!! blq_toldAt t2 x2 ,(num 2) ,z) (iand (iand ,(told l) ,(fact-b fs)) ,(fact-known fs)))))
		(define (rows-know-zero l fs) `(Lsyl (!! blq_knowsAt y2 w2 ,nat (xSetP ,(num 2) ,z)) (iand ,(pth (part l 1) 'anl 'anr) (iand ,(snd (fact-b fs)) ,(fact-known fs)))))
		(define (not-start l fs) `(Lsyl (!! blq_notZero c1) (iand ,(told-of l (fact-b fs) V (fst (fact-known fs))) ,(snd (fact-known fs)))))
		(define (known-elsewhere l fs) `(Lsyl (!! blq_otherIs z1 ,V ,V) (iand ,(rows-know l (fact-b fs) V (fst (fact-known fs))) ,(snd (fact-known fs)))))
		(define (octet-step fs) (add-step (fact-a fs) (fact-long fs) up x-set (upx (fact-b fs))))

		(define load-put "blc_op_get_octets (natv m) (natv x) (natv a) (natv b) mz mz")
		(define (add-load F name lift known eq knows steps sets)
			(add-theorem F name (let-binders `(a b m w ,@sets)) (let-text "(sx_oLoad m a b)" load-put "w" "mz" "mz" (str "w = pMul u8 (natv m) /\\ (" (both octet-text known) ")"))
				(let ((l (let-parts 0)) (fs (facts 0 '(anr))))
					(named (by-let l (eq l fs) lift `(,nat ,nat ,nat ,nat ,z ,z) '() `(iand ,(new l) (iand ,(snd (fact-more fs)) ,(rest3 l fs (knows l fs))))
						(node 'sx_oLoad_set V V V) V z 'blq_resultLoad 'blq_otherAt (steps l fs (sym (from 0 'anr 'anl))))))))
		(define F (add-load F 'blq_letLoadStart 'blq_liftLoadStart at-start (λ (l fs) `(Lsyl obq_letLoad0 ,(is-start l fs))) rows-know-zero
			(λ (l fs w-is) (list (load-step l (at-name (fact-a fs)) (size-of fs) V w-is))) '()))
		(define F (add-load F 'blq_letLoad 'blq_liftLoad elsewhere (λ (l fs) `(Lsyl obq_letLoad ,(not-start l fs))) known-elsewhere
			(λ (l fs w-is) (list (octet-step fs) (load-step l at-zero (size-of fs) V w-is))) '(p s)))

		(define put-put "blc_op_put_octets (natv m) mz (natv a) (natv b) (natv d) mz")
		(define (add-put F name lift known eq knows steps sets)
			(add-theorem F name (do-binders `(a b d m ,@sets)) (do-text "(sx_oStore m a b d)" put-put (storing (both octet-text known)))
				(let ((l (do-parts 0)) (fs (facts 0 '(anr))))
					(named (by-do l (eq l fs) lift `(,nat ,z ,nat ,nat ,nat ,z) '()
						`(iand ,(snd (fact-more fs)) (iand ,(row-name (fact-a fs)) (iand ,(row-name value-is) (iand ,(row-name (fact-b fs)) ,(knows l fs))))) (steps fs))))))
		(define F (add-put F 'blq_doStoreStart 'blq_liftPutStart at-start (λ (l fs) `(Lsyl obq_doStore0 ,(is-start l fs))) rows-know-zero
			(λ (fs) (list (store-step (at-name (fact-a fs)) (size-of fs) value-is))) '()))
		(define F (add-put F 'blq_doStore 'blq_liftPut elsewhere (λ (l fs) `(Lsyl obq_doStore ,(not-start l fs))) known-elsewhere
			(λ (fs) (list (octet-step fs) (store-step at-zero (size-of fs) value-is))) '(p s)))
	))
