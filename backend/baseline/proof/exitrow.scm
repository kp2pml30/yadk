# The row of `exit`: `move` brings the status to rdi, then the call of Linux
(define-library (backend baseline proof exitrow)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-lt)
		(only (bootstrap sx lib context) sym)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) ok-goal)
		(only (backend baseline proof ways) way way-go way-steps)
		(only (backend baseline proof links) name-at)
		(only (backend baseline proof chains) via-way via-emission passing returned has)
		(only (backend baseline proof anychains) via-any)
		(only (backend baseline proof labelled) move-any)
		(only (backend baseline proof rowchains) item-at item-items item-proofs)
		(only (backend baseline proof spell) lit-text)
		(only (backend baseline proof endtexts) exit-word)
		(only (backend baseline proof lastchains) add-last-run finish-last)
		(prefix (only (backend baseline proof lastchains) F) backend/baseline/proof/lastchains:)
		(prefix (only (backend baseline proof labelled) F) backend/baseline/proof/labelled:)
		(prefix (only (backend baseline proof endtexts) F) backend/baseline/proof/endtexts:))
	(export F exit-steps exit-text)
	(begin
		(define F (unit "backend/baseline/proof/exitrow"))
		(import-unit F backend/baseline/proof/lastchains:F)
		(import-unit F backend/baseline/proof/labelled:F)
		(import-unit F backend/baseline/proof/endtexts:F)
		(define str string-append)

		# --The ways
		(define names (number-text 4096))
		(define exit-in
			(list "blw_exitIn" "sink-exit" (append '((load A "item" Pi)) (append (item-items 'Qb "b" 'X) `((below X 4096) (fact (ltu X 4096) yes ,(str "paLT X " names))))) '((at A 0)) '()
				'(span A "head-frame" "args") '((load A "move-frame" (word "sink-exit+26"))) (ok-goal "move" (list "A" (number-text 7) "X"))))
		(define exit-out
			(list "blw_exitOut" "sink-exit+26" '((here 16)) '((at A 0)) '() '(out 16) `((low 0 7 ,(number-text exit-word) #false) (load A "pos" (at O 7))) (ok-goal "ended" '("A"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list exit-in exit-out)))
		(define F (apply way-go (cons F exit-out)))

		# A register holding the exit status belongs to the register queue.
		(theorem F blr_exitHomed ((S Y class) (bound a b c set)) #"abl_regsOk S /\ sx_isNat Y -> blr_homed (sx_arg1 S) Y"
			(let* ((parts '(Lsyl (Lsyl (bi1i abl_regsParts) anl) anl)) (nat 'anlr) (set '(La1i ws_setSet))
					(slot `(Lsyl abl_homesAt (iand ,(pth parts 'anr 'anl) (iand (iand ,set ,nat) anr))))
					(queue `(iand ,(pth parts 'anr 'anr) (iand ,set (Lsyl sx_indSet ,nat)))))
				`(!! iald a (exp (Lmpd (Lsyl (bi1i (!! abl_slotIs b c)) ,slot) (!! opsElim b (!! opsElim c
					(exp (Lsyl anl (Lsyl anl (Lsyl abl_queueAt (iand (Lsyl ,queue anl) anr))))))))))))

		# --The row
		(define seven (lit-text 7))
		(define is7 `(La1i ,(sxb-isnat 7)))
		(define num7 `(iand ,is7 (mpbird (Lsyl word_ltCongL ,(sxb-natv 7)) (La1i ,(bkM-lt 7 16)))))
		(define exit-text (str "(bl_mov (sx_arg1 Sr) " seven " Cx (bl_low sx_Z (sx_iQuad " (lit-text 60) ") (ab_raw (sx_Cons " (lit-text 15) " (sx_Cons " (lit-text 5) " sx_Nil)) sx_Nil)))"))
		(define exit-steps (+ (apply way-steps exit-in) (+ (list-ref move-any 3) (apply way-steps exit-out))))
		(define (named st) `(iand ,(has st 'pre) (Lsyl (!! blr_exitHomed ,(name-at st 0) ,(name-at st 1) ,(name-at st 2)) (iand ,(pth (has st 'was) 'anl 'anr 'anl 'anl) ,(fst (has st 'pre))))))
		(define F
			(add-last-run F "blr_exitRun" '(Cx Ni Ai Ci Di Vi) '() "sink-exit" '("blc_op_exit" "Ni" "Ai" "(natv Cx)" "Ci" "Di" "Vi") "blt_isName Cx" exit-text exit-steps 53
				(via-way exit-in
					(λ (st) (append (item-proofs st 'Qb "b")
						(list (cons '(load A "item") (item-at st)) (cons '(below X) (snd (has st 'pre))) (cons '(fact (ltu X 4096)) (snd (snd (has st 'pre)))))))
					(passing (list #false (λ (st) (sym (sxb-natv 7))) #false)
						(via-any move-any (λ (st) `(iand ,(named st) ,num7))
							(returned exit-out
								(via-emission exit-out (λ (st) '()) (λ (st) (λ (to post) `(Lsyl (!! blo_doExit ,(name-at st 8)) (iand ,to ,(post 1))))) finish-last)))))))
))
