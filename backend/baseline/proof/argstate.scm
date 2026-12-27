# The state between 2 blocks of `arguments`, for its loops: `blr_inArgs .. X M` says that in the memory M the text X is to come, of the ELF V, with I octets written.
# V, I and all that waits for a block are bound in it, so the parameters of a loop are only those of the block
#
# (add-arg-run F NAME CLASSES HYPS BLOCK ARGS TEXT TO PRE MOST USED NATS EQUAL CHAIN) goes from BLOCK with ARGS and the text TEXT on to TO, that is (BLOCK ARGS TEXT):
# NATS prove from PRE that the ARGS are numbers, EQUAL as in links.scm. In the state of CHAIN are the parts as in rowchains.scm, and `item`, `sum`, `glob`, `then`
#   (args-any CONTRACT PRE NEXT)          `via-any` from here
#   (finish-args STATE)                   on to TO
#   (args-item STATE)                     that the item is at Pi, and (args-word STATE WORD) a `blt_at` of it from the start of `arguments`, here
(define-library (backend baseline proof argstate)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset arena-size)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof regions) region-far-word)
		(only (backend baseline proof going) change-text rest-text)
		(only (backend baseline proof links) args-text add-linked name-at set-all lifted has pool)
		(only (backend baseline proof chains) order-of less)
		(only (backend baseline proof anychains) settled via-any)
		(prefix (only (backend baseline proof rowchains) F) backend/baseline/proof/rowchains:)
		(prefix (only (backend baseline proof leftnames) F) backend/baseline/proof/leftnames:))
	(export F arg-classes arg-hyps in-args state-text add-arg-run args-any finish-args args-item args-word)
	(begin
		(define F (unit "backend/baseline/proof/argstate"))
		(import-unit F backend/baseline/proof/rowchains:F)
		(import-unit F backend/baseline/proof/leftnames:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define own (field "arguments-frame"))
		(define frames-end (field "args"))
		(define most-octets (offset "blc_most-octets"))
		(define (add-def F name binders text) (put F 'decls (cons (list 'def name 'local (def-text name binders 'wff text) #false) (get F 'decls '()))))

		# --The state
		(define arg-classes '(J Vf Mo A B C O S G Io H U D E Ls T W Z F Rg Qu Ad Nb Qe Wa))
		(define (state-text x v m k i q)
			(str "(((bls_core J " v " " m " A B C O S G " i " " q " H U D E " x " Ls T /\\ bls_more W " m " A B C O Z F Rg Qu mz) /\\ (" (rest-text v m i k) " /\\ mem_raw_loadRel " m " (pAdd A "
				(number-text own) ") u8 Wa)) /\\ (pAdd " i " " q " = pAdd E Qe /\\ " (change-text "(bls_writes A C S)" "Mo" "Io" m i) "))"))
		(define class-text (foldr (λ (c r) (str " " (symbol->string c) r)) "" arg-classes))
		(define (in-args x m) (str "blr_inArgs" class-text " " x " " m))
		(define vars '(v k i q))
		(define some-text (str "E. v E. k E. i E. q " (state-text "X" "v" "M" "k" "i" "q")))
		(define F (add-def F 'blr_inArgs `((,@arg-classes X M class) (dummy ,@vars set)) some-text))
		(define F (add-theorem F 'blr_inArgsOut `((,@arg-classes X M class) (bound ,@vars set)) (str (in-args "X" "M") " -> " some-text) (named 'Lid)))
		(define F (add-theorem F 'blr_inArgsText `((,@arg-classes X Y M class)) (str "X = Y -> (" (in-args "X" "M") " <-> " (in-args "Y" "M") ")") '(:steps (by congr))))
		(define F
			(add-theorem F 'blr_inArgsC `((,@arg-classes X M Va Vb Ka Kb Ia Ib Qa Qb class))
				(str #"((Va = Vb /\ Ka = Kb) /\ Ia = Ib) /\ Qa = Qb -> (" (state-text "X" "Va" "M" "Ka" "Ia" "Qa") " <-> " (state-text "X" "Vb" "M" "Kb" "Ib" "Qb") ")") '(:steps (by congr))))
		(define F
			(add-theorem F 'blr_inArgsIn `((,@arg-classes X M Vv Kk I Q class) (bound ,@vars set) (hV "xSet Vv") (hK "xSet Kk"))
				(str (state-text "X" "Vv" "M" "Kk" "I" "Q") #" /\ (pNat I /\ pNat Q) -> " (in-args "X" "M"))
				(named `(!! skqPut v (La1i hV) (!! skqPut k (La1i hK) (!! skqPut i (Lsyl blr_natSet ,(on 'anl 'anl 'anr 'anl)) (!! skqPut q (Lsyl blr_natSet ,(on 'anl 'anl 'anl 'anr 'anr))
					(mpbird (Lsyl blr_inArgsC (iand (iand (iand ,(on 'anl 'anl 'anl 'anr) ,(on 'anl 'anl 'anr)) ,(on 'anl 'anr)) anr)) ,(on 'anl 'anl 'anl 'anl 'anl)))))))))

		# --Where the run goes on
		(define then-classes '(X P L R Y Rs N))
		(define then-text (str "A. m (" (in-args "X" "m") " -> blp_ok P L R Y m Rs b N)"))
		(define (then x y rs) (str "blr_onArgs" class-text " " x " P L R " y " " rs " N b"))
		(define F (add-def F 'blr_onArgs `((,@arg-classes ,@then-classes class) (b set) (dummy m set)) then-text))
		(define F (add-theorem F 'blr_onArgsAll `((,@arg-classes ,@then-classes class) (b set) (bound m set)) (str (then "X" "Y" "Rs") " -> " then-text) (named 'Lid)))
		(define F (add-theorem F 'blr_onArgsIs `((,@arg-classes ,@then-classes class) (b set) (bound m set)) (str then-text " -> " (then "X" "Y" "Rs")) (named 'Lid)))
		(define F
			(add-theorem F 'blr_onArgsAt `((,@arg-classes ,@then-classes class) (b set) (bound m set)) (str (then "X" "Y" "Rs") " -> " (in-args "X" "m") " -> blp_ok P L R Y m Rs b N")
				(named '(Lsyl (!! eal m) (!! blr_onArgsAll m)))))

		# --The room
		(theorem F blr_textEnd ((I L E class)) #"(pNat I /\ pNat L) /\ pAdd (pAdd I mz) L = E -> pNat E /\ ~ paLT E I" (proof (by lia :cert (#false ((0 1))))))
		(theorem F blr_toEnd ((V M O I H E X Ls T class)) #"blo_to V M O I H E X Ls T -> pNat E /\ ~ paLT E I"
			`(Lsyl blr_textEnd (iand (iand ,(on 'anl 'anr 'anr) (Lsyl natvNat (sylc list_lenTy ,(on 'anr 'anr 'anl) (La1i abs_byteSized)))) ,(on 'anr 'anr 'anr 'anr))))
		(theorem F blr_leftSum ((I J E Q class)) #"(((pNat I /\ pNat J) /\ pNat E) /\ pNat Q) /\ pAdd I J = E -> pNat (pAdd J Q) /\ pAdd I (pAdd J Q) = pAdd E Q" (proof (by lia :cert (#false ((0 1))))))
		(theorem F blr_leftRoom ((I E Q class) (bound j q set)) #"((pNat I /\ pNat E) /\ pNat Q) /\ ~ paLT E I -> E. q (pNat q /\ pAdd I q = pAdd E Q)"
			(let* ((is `(Lsyl blr_leftSum (iand (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) (Lsyl indNatCv ,(on 'anr 'anl))) ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anl 'anr)) ,(on 'anr 'anr)))) (up `(Lsyl ,is anl)))
				(named `(Lmpd (Lsyl (!! blt_gap j) (iand ,(on 'anl 'anl) anr)) (!! opsElim j (exp
					(!! skqPut q (Lsyl blr_natSet (Lsyl anl ,is)) (iand (mpbird (Lsyl bNatCong anr) (Lsyl anl ,up)) (mEqTrd (Lsyl Taddeq2 anr) (Lsyl anr ,up))))))))))

		# --The start
		(define run-classes (append arg-classes '(X V M K I Q P L R N Pi Ti Fi En Wi)))
		(define arg-hyps '((hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z") (hV "xSet V") (hK "xSet K")))
		(define item-text #"((mem_raw_loadRel Mo (pAdd A blf_item) u8 Pi /\ blm_far (blr_behind A S) Ti) /\ blt_work Mo Ti Pi Fi En Wi)")
		(define glob-text #"((pNat Qe /\ ~ paLT Qe blc_most_octets) /\ (pNat Io /\ blr_labels U Ls Nb))")
		(define (bln block) (str "bln_" (mm0-name block)))
		(define (given x to)
			(str #"(blm_ready P L M A N /\ " (state-text x "V" "M" "K" "I" "Q") #") /\ (" item-text #" /\ (" glob-text #" /\ " (then (caddr to) (bln (car to)) (args-text (cadr to))) "))"))
		(define proof-keys '(core nat-q nat-n same nat-0 ahead area layout has pre more nat-r item sum glob then rest labels past nat-start old-room old-i))
		(define start
			(let* ((ready (on 'anl 'anl 'anl)) (st (λ path (apply on (append '(anl anl anr) path)))) (item (on 'anl 'anr 'anl)) (glob (on 'anl 'anr 'anr 'anl)) (core (st 'anl 'anl 'anl)) (now (λ (k) (core-of core k)))
					(end `(Lsyl blr_toEnd ,(now 'to))) (sum (st 'anr 'anl))
					(room `(Lsyl blr_rowRoom (iand (iand (iand (iand (iand ,(now 'nat-i) ,(fst (now 'room))) (iand ,(fst end) ,(pth glob 'anl 'anl))) ,sum) ,(snd end)) ,(pth glob 'anl 'anr)))))
				(list (cons 'mem 'hM) (cons 'own own) (cons 'room most-octets) (cons 'next 0) (cons 'proofs proof-keys) (cons 'size arena-size) (cons 'field field)
					(cons 'words (list (cons "arguments-frame" (st 'anl 'anr 'anr)))) (cons 'core `(Lsyl bls_coreCut (iand (iand ,core (sylc pAddNat ,(n most-octets) (La1i pZeroNat))) ,room)))
					(cons 'nat-q '(La1i pZeroNat)) (cons 'nat-n (pth ready 'anl 'anr)) (cons 'same #false) (cons 'ahead #false) (cons 'nat-0 (now 'nat-i)) (cons 'area (snd ready))
					(cons 'layout (pth ready 'anl 'anl 'anl)) (cons 'has (pth ready 'anl 'anl 'anr)) (cons 'more (st 'anl 'anl 'anr)) (cons 'nat-r #false) (cons 'left 0) (cons 'pre 'anr)
					(cons 'item item) (cons 'sum sum) (cons 'glob glob) (cons 'then (on 'anl 'anr 'anr 'anr)) (cons 'old-room (now 'room)) (cons 'old-i (now 'nat-i))
					(cons 'row #true) (cons 'rest (st 'anl 'anr 'anl)) (cons 'labels (pth glob 'anr 'anr)) (cons 'past (st 'anr 'anr)) (cons 'nat-start (pth glob 'anr 'anl)) (cons 'hv 'hV) (cons 'hk 'hK))))
		(define (add-arg-run F name more hyps block args text to pre most used nats equal chain)
			(add-linked F name `((,@run-classes ,@more class) (b set) (bound ,@(take pool used) set) ,@arg-hyps ,@hyps)
				(str (given text to) #" /\ (" pre ") -> blp_ok P L R " (bln block) " M " (args-text args) " b (pAdd " (number-text most) " N)")
				most used nats equal (on 'anl 'anl 'anl 'anl 'anr) start chain))

		# --Steps
		# a call sees the frames as a row does, up to the end of all
		(define (args-any contract pre next)
			(λ (st)
				(let ((step (has st 'same)))
					((via-any contract pre (λ (st) (next (set-all st 'own own))))
						(set-all st 'own frames-end 'same (and step `(Lsyl blm_sameLess (iand (Lsyl ,(less 'bls_turnsMore own frames-end) ,(order-of st)) ,step))))))))
		(define (widened st)
			(let ((step (has st 'same)))
				(if step (set-all st 'same `(Lsyl blm_sameLess (iand (Lsyl ,(less 'bls_turnsMore own frames-end) ,(order-of st)) ,step))) st)))
		(define (names st) (map (λ (i) (name-at st i)) '(3 4 5 6)))
		# all changes from the start of `arguments` up to here
		(define (since st) `(Lsyl blm_sameLess (iand (Lsyl blr_writesTurned ,(order-of st)) ,(pth (cdr (settled (widened st) (names st))) 'anl 'anl))))
		(define (args-item st)
			(let ((ord (order-of st)))
				`(Lmpd ,(pth (has st 'item) 'anl 'anl) (Lsyl (!! blr_wordStays ,(name-at st 2) blm_addSet) (iand ,(since st) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,ord) ,(n (field "item"))))
					,(region-far-word ord "item" `(Lsyl blr_itemFar ,ord) '(("item" "current")))))))))
		(define (args-word st word) `(Lsyl (!! blr_itemStays ,(name-at st 2)) (iand (iand (iand ,(order-of st) ,(since st)) ,(pth (has st 'item) 'anl 'anr)) ,word)))

		# --The end
		(define (finish-args st)
			(let* ((x (name-at st 0)) (now (λ (k) (core-of (has st 'core) k))) (end `(Lsyl blr_toEnd ,(now 'to))) (left `(Lsyl (!! blr_leftRoom ,(name-at st 1) ,x) (iand (iand (iand ,(now 'nat-i) ,(fst end)) ,(pth (has st 'glob) 'anl 'anl)) ,(snd end))))
					(in (set-all (lifted (widened st)) 'next (+ (has st 'next) 2))) (now (λ (k) (core-of (has in 'core) k))) (ord (order-of in)) (nat-e `(Lsyl anl (Lsyl blr_toEnd ,(now 'to)))) (nat-qe (pth (has in 'glob) 'anl 'anl)) (sum (has in 'sum))
					(room `(iand ,(on 'anr 'anl) (Lsyl blr_rowEnd (iand (iand (iand (iand (iand ,(has in 'old-i) ,(fst (has in 'old-room))) (iand ,(now 'nat-i) ,(on 'anr 'anl))) (iand ,(now 'nat-o) (Lsyl bls_natEnd ,ord)))
						(mEqTrd ,sum (opsSym ,(on 'anr 'anr)))) ,(snd (has in 'old-room))))))
					(core `(iand ,(now 'ground) (iand (iand ,(now 'to) ,(now 'pos)) (iand ,room (iand ,(now 'places-type) ,(now 'places)))))) (done (settled in (map (λ (i) (name-at in i)) '(0 1 2 3))))
					(word (cdr (or (assoc "arguments-frame" (has in 'words)) (error "argstate: the frame is lost" (has st 'next)))))
					(state `(iand (iand (iand ,core ,(has in 'more)) (iand ,(car done) ,word)) (iand ,(on 'anr 'anr) ,(cdr done)))) (bound-names (map (λ (i) (name-at in i)) '(0 1 2 3))))
				(list `(Lmpd ,left (!! opsElim ,x (exp (Lmpd (Lsyl (!! blr_inArgsIn ,@bound-names ,(has in 'hv) ,(has in 'hk)) (iand ,state (iand ,(now 'nat-i) ,(on 'anr 'anl))))
						(Lsyl (!! blr_onArgsAt ,(has st 'here)) ,(has in 'then))))))
					'() (+ (has st 'next) 8))))
))
