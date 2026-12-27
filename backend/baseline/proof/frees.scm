# The contract of `free`: `bl_spills` writes the values of the registers that system calls take to their cells, and these registers come first in the queue then
(define-library (backend baseline proof frees)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) sym)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field)
		(only (backend baseline proof ways) way-steps)
		(backend baseline proof regions)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof logs) logged)
		(only (backend baseline proof turns) turns-far)
		(only (backend baseline proof links) name-at link set-all)
		(only (backend baseline proof freeways) free-start free-turn free-end)
		(only (backend baseline proof freeloop) lap-all lap-room)
		(only (backend baseline proof freeback) back-all)
		(backend baseline proof chains)
		(prefix (only (backend baseline proof freeloop) F) backend/baseline/proof/freeloop:)
		(prefix (only (backend baseline proof freeback) F) backend/baseline/proof/freeback:))
	(export F free-contract free-few)
	(begin
		(define F (unit "backend/baseline/proof/frees"))
		(import-unit F backend/baseline/proof/freeloop:F)
		(import-unit F backend/baseline/proof/freeback:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define sets '(hA hB hC hO hG))
		(define frame (field "free-frame"))

		# --The condition
		(define base (str #"((sx_isList sxt_Slot Qu /\ abl_queue Qu) /\ natv (list_len Qu) = " (number-text 12) #") /\ (blr_homes U /\ (ws_isSet X /\ blr_fixed J A))"))
		(define (part-of st . path) (apply pth (cons (has st 'pre) path)))
		(define (queue-of st) (part-of st 'anl 'anl))
		(define (twelve st) (part-of st 'anl 'anr))
		(define (fixed-at st) `(iand (Lsyl anl ,(has st 'core)) ,(part-of st 'anr 'anr 'anr)))
		(define (kept-list st) `(Lsyl bl_keptTy (Lsyl anl ,(queue-of st))))
		(define (kept-five st) `(Lsyl (!! blg_keptFive ,(name-at st 0) ,(name-at st 1) ,(name-at st 2)) (iand ,(queue-of st) ,(twelve st))))
		(define (fits st) `(mpbird (noteqd ,(congr 'congr_paLT same (kept-five st))) (Lsyl ordIrrefl ,(n 5))))

		# --The 1st loop, behind which nothing is left of the room and the changes
		(define (room-none st core)
			`(mpbid ,(apply congr (cons 'congr_bls_core (map (λ (i) (if (= i 10) (sym `(Lsyl blr_noneBefore ,(has st 'nat-q))) same)) (iota 0 1 18)))) ,core))
		(define behind-laps (on 'anr 'anl))
		(define (via-each next)
			(link lap-all 51
				(λ (st) (λ (in)
					(let ((stays (pth behind-laps 'anr 'anl)) (core (room-none in (pth behind-laps 'anl 'anl))))
						(set-all (taken (behind st in (name-at st 0) frame core stays `(Lsyl blm_sameLess (iand (Lsyl ,(less 'bls_turnsMore frame frame) ,(core-of core 'order)) ,stays)) stays
								(λ (ord args-region) (turns-far ord "free-frame" args-region)) (pth behind-laps 'anr 'anr)) 3)
							'more (pth behind-laps 'anl 'anr) 'room 0 'left 0))))
				(λ (st ready rest)
					`(Lsyl (!! blr_freeWhole ,@(bound st 51) ,(has st 'mem) ,@sets hZ) (iand
						(iand (iand (iand (iand (iand ,ready ,(word-at st "free-frame")) (iand (iand ,(has st 'nat-q) ,(has st 'nat-r)) ,(core-of (has st 'core) 'nat-i)))
								(iand ,(queue-of st) ,(twelve st))) ,(part-of st 'anr 'anr 'anl))
							(iand ,(part-of st 'anr 'anl) (iand ,(has st 'core) ,(has st 'more))))
						(!! blr_lappedI ,(name-at st 0) ,(name-at st 1) ,rest))))
				next))

		# --The 2nd loop, which leaves `more` as it was before it
		(define ring '(("ring" "spare")))
		(define (via-back next)
			(link back-all 15
				(λ (st) (λ (in)
					(let ((step `(Lsyl blm_sameLess (iand ,(region-less (order-of in) ring (idle-to frame)) ,(on 'anr 'anl)))))
						(taken (behind st in (name-at st 0) frame `(Lsyl (bls_idled ,@sets (iani ,(bkM-nat frame) ,(le frame (field "args")))) (iand ,(has in 'core) ,step)) (on 'anr 'anl)
							`(Lsyl blm_sameLess (iand (Lsyl ,(less 'bls_idleTurns frame frame) ,(order-of in)) ,step)) step (λ (ord args-region) (region-far ord (idle-to frame) args-region)) #false) 3))))
				(λ (st ready rest)
					`(Lsyl (!! blr_backLoop ,@(bound st 14) ,(has st 'mem) hA) (iand
						(iand ,ready (Lsyl (!! blr_orderedIs ,(name-at st 0) ,(name-at st 1)) ,(fixed-at st)))
						(Lsyl (!! blr_backEndIs ,(name-at st 0)) (!! iald ,(name-at st 0) (exp ,rest))))))
				next))

		# --What `bls_more` says behind both, where the memory that the 2nd loop started with has the slots that stay
		(define wide '(("head" "spare")))
		(define held '(("held" "order")))
		(define (queue-behind in)
			(λ (post)
				(let* ((ord (order-of in)) (x (λ (i) (name-at in (+ i 3))))
						(step `(Lsyl blm_sameThen (iand (Lsyl blm_sameLess (iand ,(region-less ord ring wide) ,(has in 'ringed))) (Lsyl blm_sameLess (iand ,(region-less ord '(("head" "ring")) wide) ,(post 0)))))))
					`(iand (iand
							(Lsyl (!! blr_backQueue ,(x 0) ,(x 1) ,(x 2) ,(x 3)) (iand (iand (iand ,(has in 'fixed) (iand ,(kept-list in) ,(kept-five in))) (iand ,(has in 'slots) (Lsyl bls_natA ,ord)))
								(iand ,(has in 'backed) (iand ,(post 0) ,(post 1)))))
							(Lsyl (!! blr_waitsStay ,(x 0) ,(x 1) ,(x 2)) (iand (iand ,ord (iand ,(region-far ord wide held) ,step)) ,(pth (has in 'more) 'anl 'anr))))
						(Lsyl (bll_withinStays hZ) (iand (iand ,ord (iand ,(region-far ord wide logged) ,step)) ,(pth (has in 'more) 'anr)))))))

		# --free
		(define free-most (+ (apply way-steps free-start) (+ lap-all (+ (apply way-steps free-turn) (+ back-all (apply way-steps free-end))))))
		(define free-used 52)
		(define free-contract (list 'blr_frees "free" lap-room free-most free-used 7))
		(define free-to '("(bl_evicts U Qu)" "D" "(bl_spare bl_lost (bl_kept Qu))"))
		(define (count-of st) `(Lsyl blr_atSmall (iand (Lsyl blg_lenNat ,(kept-list st)) ,(fits st))))
		(define (slots-after st)
			`(Lsyl (!! blr_spareStays ,(name-at st 0) ,(name-at st 1)) (iand (iand (iand ,(order-of st) (Lsyl blm_sameLess (iand (Lsyl ,(less 'blr_emitsQuiet frame frame) ,(order-of st)) (Lsyl anr ,(framed-by st (has st 'before) 'anr)))))
				(iand ,(kept-list st) ,(fits st))) ,(has st 'slots))))
		(define F
			(add-turn F "blr_frees" '(Qu) "free" '("A") lap-room "(bl_spills U Qu X)" "Qu" free-to 7 '("A") base free-most free-used '() '(#false)
				(via-way free-start (λ (st) '())
					(via-each (known 'slots (λ (st) (on 'anr 'anr)) (known 'before (λ (st) (has st 'core))
						(passing (list twelve #false #false)
							(via-way free-turn (λ (st) (list (cons '(below C 4096) (count-of st))))
								(known 'slots slots-after (known 'fixed fixed-at
									(via-back (known 'ringed (λ (st) (on 'anr 'anl)) (known 'backed (λ (st) (on 'anr 'anr))
										(via-store free-end (λ (st) '()) queue-behind
											(finish (list #false))))))))))))))))

		# the same theorem without the names that its proof binds, for rows
		(define free-few (cons 'blr_freesFew (append (take (cdr free-contract) 3) '(0 7))))
		(define F
			(add-theorem F 'blr_freesFew (filter (λ (b) (not (eq? (car b) 'bound))) (turn-binders '(Qu) 0)) (turn-text "free" '("A") lap-room "(bl_spills U Qu X)" "Qu" free-to 7 free-most '("A") base)
				`(!! blr_frees ,@(take pool free-used) hM hA hB hC hO hG hZ)))
))
