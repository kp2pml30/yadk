# Rows of rank 0 by chains.scm: from what `blr_row` gives to the state behind the row, and the words of the item at work on the way
#
# (add-run F NAME CLASSES HYPS BLOCK ITEM TO LEFT PRE MOST USED GROWS CHAIN) is the row with its item opened, which is at Pi: ITEM has the texts of the 7 words, TO
# those of the state, the widths and the place behind it. LEFT is the number of changes, MOST that of the steps, and GROWS proves from the proof of the core that the
# place is a number and not before I
#   (item-at STATE)                       that the item is at Pi, (item-word STATE FIELD) its word as `blt_at`
#   (item-items Q FIELD V)                the items of a way for that word, at Q, where the way has the item at Pi; (item-proofs STATE Q FIELD) proves them
#   (finish-row SETS REGS)                on to `next`: SETS prove that what TO has are sets, (REGS STATE) what `blr_state` says besides of the registers behind the row
# A row may also call by `via-any` of anychains.scm, and `relabel` has to follow each step that puts a place
# (add-row F NAME CLASSES HYPS BLOCK ITEM TO LEFT PRE MOST BOUND HEAD INNER) is `blr_row` from it: HEAD proves that the 7 words are sets, and (INNER CONTEXT PRE
# LABELLED) the goal, where CONTEXT has all that is given but for PRE and `blr_labelled`
(define-library (backend baseline proof rowchains)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset arena-size)
		(only (backend baseline proof relate) core-of writes)
		(only (backend baseline proof regions) region-far region-less region-far-word)
		(only (backend baseline proof logs) logged)
		(only (backend baseline proof turns) idle)
		(only (backend baseline proof links) args-text add-linked name-at)
		(only (backend baseline proof anychains) settled)
		(only (backend baseline proof chains) has pool)
		(prefix (only (backend baseline proof turncalls) F) backend/baseline/proof/turncalls:)
		(prefix (only (backend baseline proof rests) F) backend/baseline/proof/rests:)
		(prefix (only (backend baseline proof pushes) F) backend/baseline/proof/pushes:))
	(export F add-run add-row set-hyps item-at item-word item-items item-proofs finish-row)
	(begin
		(define F (unit "backend/baseline/proof/rowchains"))
		(import-unit F backend/baseline/proof/turncalls:F)
		(import-unit F backend/baseline/proof/rests:F)
		(import-unit F backend/baseline/proof/pushes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define most-octets (offset "blc_most-octets"))
		(define order "bls_order A B C O S")

		# --The room of the row
		(theorem F blr_rowRoom ((I Q In Qn class)) #"((((pNat I /\ pNat Q) /\ (pNat In /\ pNat Qn)) /\ pAdd I Q = pAdd In Qn) /\ ~ paLT In I) /\ ~ paLT Qn blc_most_octets -> ~ paLT Q (pAdd blc_most_octets mz)"
			(proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F blr_rowEnd ((I Q In Qn O E class))
			#"((((pNat I /\ pNat Q) /\ (pNat In /\ pNat Qn)) /\ (pNat O /\ pNat E)) /\ pAdd I Q = pAdd In Qn) /\ ~ paLT E (pAdd (pAdd (pAdd O I) Q) u10) -> ~ paLT E (pAdd (pAdd (pAdd O In) Qn) u10)"
			(proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F blr_turnsBelow ((A B C O S class)) (str order " -> blm_less (bls_turns A C O S blf_args) (blt_writes A B C S)") '(Lsyl blm_lessLeft bls_turnsWrites))

		# --What a call that may write labels leaves
		(define blocks '(("arena" B)))
		(theorem F blr_writesTurned ((A B C O S class)) (str order " -> blm_less (blm_and (blm_span (pAdd A blc_size_arena) B) (bls_writes A C S)) (blt_writes A B C S)")
			`(Lsyl blm_lessAnd (iand (Lsyl blm_lessRight ,(region-less 'Lid blocks blocks)) (Lsyl blm_lessLeft ,(region-less 'Lid writes writes)))))
		(theorem F blr_itemFar ((A B C O S class)) (str order " -> blm_far (blt_writes A B C S) (blm_span (pAdd A blf_item) (pAdd A blf_current))")
			(let ((words '(("item" "current")))) `(Lsyl blm_farAnd (iand ,(region-far 'Lid writes words) ,(region-far 'Lid blocks words)))))
		(theorem F blr_moreAny ((A B C O S W M N Z F Rg Qu Hw class) (hZ "xSet Z"))
			(str "(" order #" /\ blm_same (blm_and (blm_span (pAdd A blc_size_arena) B) (bls_emits A O S blf_args)) M N) /\ bls_more W M A B C O Z F Rg Qu Hw -> bls_more W N A B C O Z F Rg Qu Hw")
			(let* ((ord (on 'anl 'anl)) (far (λ (t old) `(iand ,ord (iand (Lsyl blm_farAnd (iand ,(region-far ord blocks t) (Lsyl ,old ,ord))) ,(on 'anl 'anr))))) (kept (far idle 'bls_emitsFar)))
				`(iand (iand (Lsyl bls_queueKeep (iand ,kept ,(on 'anr 'anl 'anl))) (Lsyl bls_waitsKeep (iand ,kept ,(on 'anr 'anl 'anr))))
					(Lsyl (bll_withinStays hZ) (iand ,(far logged 'bls_farLogged) anrr)))))

		# --The words of the item
		(theorem F blr_atArea ((M T Q K X class)) "blt_at M T Q K X -> blm_area M (pAdd Q K) u8" `(iand (iand (iand ,(on 'anr 'anl 'anl) ,(n 8)) ,(on 'anr 'anr)) (Lsyl anlr anl)))
		(theorem F blr_atLow ((X class)) #"pNat X /\ ~ paLT u800000000000 (pAdd X u8) -> pNat X /\ paLT X u1000000000000" (proof (by lia :cert (#false ((0 1))))))
		(theorem F blr_atSumIs ((M T Q K X class)) "blt_at M T Q K X -> cgr_sum Q K (pAdd Q K)" `(iand ,same (Lsyl obl_bits48 (Lsyl blr_atLow (iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anr))))))
		(theorem F blr_itemStays ((M N A B C O S T Q K X class) (bound x set))
			(str "((" order #" /\ blm_same (blt_writes A B C S) M N) /\ blm_far (blr_behind A S) T) /\ blt_at M T Q K X -> blt_at N T Q K X")
			(let ((ord (on 'anl 'anl 'anl)))
				`(iand (Lmpd ,(on 'anr 'anl) (Lsyl (!! blt_loadStays x blm_addSet) (iand (Lsyl blm_sameLess (iand (Lsyl blr_writesBehind ,ord) ,(on 'anl 'anl 'anr)))
					(iand ,(on 'anr 'anr 'anl 'anl) (Lsyl blm_farClear (iand ,(on 'anl 'anr) ,(on 'anr 'anr 'anl))))))) ,(on 'anr 'anr))))
		(define fields '("op" "n" "a" "b" "c" "d" "v"))
		(define places '((anl anl anl) (anl anl anr) (anl anr anl) (anl anr anr) (anr anl anl) (anr anl anr) (anr anr)))
		(define (words-text item)
			(let ((w (λ (i) (str "blt_at M Ti Pi blf_work_" (list-ref fields i) " " (list-ref item i)))))
				(str "((" (w 0) #" /\ " (w 1) #") /\ (" (w 2) #" /\ " (w 3) #")) /\ ((" (w 4) #" /\ " (w 5) #") /\ " (w 6) ")")))
		(define (put-text item) (str "(blt_put" (foldr (λ (x r) (str " " x r)) "" item) ")"))
		(define (old-order st) (core-of (pth (has st 'was) 'anl 'anl 'anl) 'order))
		# all that the row has written up to here, as `blm_same`, or #false
		(define (since st)
			(define (less lemma p) `(Lsyl blm_sameLess (iand (Lsyl ,lemma ,(old-order st)) ,p)))
			(cond ((has st 'past) (less 'blr_writesTurned (pth (cdr (settled st (map (λ (i) (name-at st i)) '(3 4 5 6)))) 'anl 'anl)))
				((has st 'same) => (λ (p) (less 'blr_turnsBelow p))) (else #false)))
		(define (item-at st)
			(let ((load (pth (has st 'item) 'anl 'anl)) (ord (old-order st)) (step (since st)))
				(if (not step) load
					`(Lmpd ,load (Lsyl (!! blr_wordStays ,(name-at st 2) blm_addSet) (iand ,step (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,ord) ,(n (field "item"))))
						,(region-far-word ord "item" `(Lsyl blr_itemFar ,ord) '(("item" "current"))))))))))
		(define (item-word st name)
			(let ((word (apply pth (cons (has st 'item) (cons 'anr (cdr (assoc name (zip cons fields places))))))) (step (since st)))
				(if (not step) word
					`(Lsyl (!! blr_itemStays ,(name-at st 2)) (iand (iand (iand ,(old-order st) ,step) ,(pth (has st 'item) 'anl 'anr)) ,word)))))
		(define (at-word name) (field (str "work_" name)))
		(define (item-items q name v)
			(let ((k (at-word name))) `((base ,q 8) (fact (add Pi ,k) (at ,q 0) ,(str "cgr_sum Pi " (number-text k) " " (symbol->string q))) (load ,q 0 ,v))))
		(define (item-proofs st q name)
			(let ((word (item-word st name))) (list (cons `(base ,q) `(Lsyl blr_atArea ,word)) (cons `(fact (add Pi ,(at-word name))) `(Lsyl blr_atSumIs ,word)) (cons `(load ,q 0) (fst word)))))

		# --The start
		(define classes '(J V Vf M A B C O S G I Q H Sr D W Z F Ls Ad Nb K Kw Qn Rn P L R N))
		(define (changes k) (if (= k 0) "Rn" (str "(ms " (changes (- k 1)) ")")))
		(define (all-text r) (str "blr_all J V Vf M A B C O S G I Q H Sr D W Z F " r " mz Ls Ad Nb K"))
		(define (then-text to) (str "blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw " (car to) " " (cadr to) " " (caddr to) " Qn Rn bln_next P L R N b"))
		(define (given item to left)
			(str "((blm_ready P L M A N /\\ " (all-text (changes left)) #") /\ (((mem_raw_loadRel M (pAdd A blf_item) u8 Pi /\ blm_far (blr_behind A S) Ti) /\ (" (words-text item) #")) /\ (((pAdd I Q = pAdd "
				(caddr to) #" Qn /\ (pNat Qn /\ ~ paLT Qn blc_most_octets)) /\ pNat Rn) /\ " (then-text to) ")))"))
		(define proof-keys '(core nat-q nat-n same nat-0 ahead area layout has pre more nat-r item was sums then rest labels past nat-start))
		(define was (on 'anl 'anl 'anr))
		(define old-core (pth was 'anl 'anl 'anl))
		(define (start left grows)
			(let* ((ready (on 'anl 'anl 'anl)) (sums (on 'anl 'anr 'anr 'anl 'anl)) (grown (grows old-core)) (nat-i (core-of old-core 'nat-i))
					(room `(Lsyl blr_rowRoom (iand (iand (iand (iand (iand ,nat-i ,(fst (core-of old-core 'room))) (iand ,(fst grown) ,(pth sums 'anr 'anl))) ,(fst sums)) ,(snd grown)) ,(pth sums 'anr 'anr)))))
				(list (cons 'mem 'hM) (cons 'own (field "args")) (cons 'room most-octets) (cons 'next 0) (cons 'proofs proof-keys) (cons 'size arena-size) (cons 'field field) (cons 'words '())
					(cons 'core `(Lsyl bls_coreCut (iand (iand ,old-core (sylc pAddNat ,(n most-octets) (La1i pZeroNat))) ,room))) (cons 'nat-q '(La1i pZeroNat)) (cons 'nat-n (pth ready 'anl 'anr))
					(cons 'same #false) (cons 'ahead #false) (cons 'nat-0 nat-i) (cons 'area (snd ready)) (cons 'layout (pth ready 'anl 'anl 'anl)) (cons 'has (pth ready 'anl 'anl 'anr))
					(cons 'more (pth was 'anl 'anl 'anr)) (cons 'nat-r (on 'anl 'anr 'anr 'anl 'anr)) (cons 'left left) (cons 'pre 'anr)
					(cons 'item (on 'anl 'anr 'anl)) (cons 'was was) (cons 'sums sums) (cons 'then (on 'anl 'anr 'anr 'anr))
					(cons 'row #true) (cons 'rest (snd was)) (cons 'labels (pth was 'anl 'anr 'anr)) (cons 'past #false) (cons 'nat-start nat-i) (cons 'hv 'hV) (cons 'hk 'hK))))
		(define set-hyps '((hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z") (hV "xSet V") (hK "xSet K") (hI "xSet I") (hQ "xSet Qn") (hR "xSet Rn") (hN "xSet N")))
		(define (run-binders more used hyps) `((,@classes Pi Ti ,@more class) (b set) (bound ,@(take pool used) set) ,@set-hyps ,@hyps))
		(define (add-run F name more hyps block item to left pre most used grows chain)
			(add-linked F name (run-binders more used hyps)
				(str (given item to left) #" /\ (" pre ") -> blp_ok P L R bln_" (mm0-name block) " M " (args-text '("A")) " b (pAdd " (number-text most) " N)")
				most used (list `(Lsyl bls_natA ,(core-of old-core 'order))) '(#false) (on 'anl 'anl 'anl 'anl 'anr) (start left grows) chain))

		# --The end
		(define (finish-row sets regs)
			(λ (st)
				(let* ((now (λ (k) (core-of (has st 'core) k))) (old (pth (has st 'was) 'anl 'anl 'anl)) (ord (core-of old 'order)) (sums (has st 'sums)) (nat-i (core-of old 'nat-i)) (done (settled st (map (λ (i) (name-at st i)) '(3 4 5 6))))
						(room `(iand ,(pth sums 'anr 'anl) (Lsyl blr_rowEnd (iand (iand (iand (iand (iand ,nat-i ,(fst (core-of old 'room))) (iand ,(now 'nat-i) ,(pth sums 'anr 'anl)))
							(iand ,(core-of old 'nat-o) (Lsyl bls_natEnd ,ord))) ,(fst sums)) ,(snd (core-of old 'room))))))
						(core `(iand ,(now 'ground) (iand (iand ,(now 'to) ,(now 'pos)) (iand ,room (iand ,(now 'places-type) ,(now 'places)))))))
					(if (not (= (has st 'left) 0)) (error "rowchains: changes left" (has st 'left)))
					(list `(Lmpd (iand (iand (iand (iand (iand ,core ,(has st 'more)) ,(regs st)) ,(car done)) (La1i (ax_mp tru blr_dueNone)))
								(iand (Lsyl blm_sameLess (iand (Lsyl blr_writesTurned ,ord) ,(pth (cdr done) 'anl 'anl))) ,(snd (cdr done))))
							(Lsyl (!! blr_thenAt ,(has st 'here) ,@(map (λ (i) (name-at st i)) (iota 0 1 9)) ,(has st 'hv) ,(has st 'hk) ,(num 0) ,@sets hQ hR hN) ,(has st 'then)))
						'() (+ (has st 'next) 9)))))

		# --The row
		(theorem F blr_itemOut ((M A S Fi E X class) (bound p t set)) (str #"blr_item M A S Fi E X -> E. p E. t ((mem_raw_loadRel M (pAdd A blf_item) u8 p /\ blm_far (blr_behind A S) t) /\ blt_head M t p Fi E)")
			(named '(!! eximi p (!! eximi t (iand anl (Lsyl anl anr))))))
		(define F (fold (λ (F k) (add-theorem F (string->symbol (str "blr_count" (number->string k))) '((Rn class)) (str "pNat Rn -> pAdd " (number-text k) " Rn = " (changes k)) '(:steps (by lia)))) F (iota 0 1 4)))
		(define (add-row F name more hyps block item to left pre most bound-names head inner)
			(let* ((x (λ steps (apply on (append '(anl anr anl) steps)))) (rg (x 'anr 'anr))
					(all `(mpbid (Lsyl blr_allC (mEqTrd ,(fst rg) (Lsyl ,(string->symbol (str "blr_count" (number->string left))) ,(snd rg)))) ,(x 'anl 'anr)))
					(context `(iand (iand ,(x 'anl 'anl 'anl) ,all) (iand (iand ,(on 'anr 'anl) ,(snd `(Lsyl (blr_headWords ,@head) ,(on 'anr 'anr))))
						(iand (iand ,(x 'anr 'anl) ,(snd rg)) ,(on 'anl 'anr 'anr))))))
				(add-theorem F (string->symbol name) `((,@classes Rg E X ,@more class) (b set) (bound p t ,@bound-names set) ,@set-hyps ,@hyps)
					(str "(" pre ") -> blr_row J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw " (put-text item) " E X " (car to) " " (cadr to) " " (caddr to) " Qn Rn " (number-text most) " " (number-text left)
						" bln_" (mm0-name block) " P L R N b")
					`(exp (Lmpd (Lsyl (!! blr_itemOut p t) ,(on 'anr 'anl 'anl 'anl 'anr 'anl)) (!! opsElim p (!! opsElim t (exp ,(inner context (on 'anl 'anl) (x 'anl 'anl 'anr 'anr))))))))))
))
