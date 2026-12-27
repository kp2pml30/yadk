# The ways of `enter`, none of which writes: the room that it wants for any item, whether the item opens a body, and where it goes on
#
# The item is at Pi and has the op Op and E words. The text is at O and has I octets, and the next change goes to Ch
(define-library (backend baseline proof enterways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof recordchecks) wrapped below-by nat-bits)
		(prefix (only (backend baseline proof sums) F) backend/baseline/proof/sums:)
		(prefix (only (backend baseline proof spell) F) backend/baseline/proof/spell:))
	(export F room-ways opens-ways goes-ways steps-in word-octets word-changes least-octets least-changes pushes stack-end)
	(begin
		(define F (unit "backend/baseline/proof/enterways"))
		(import-unit F backend/baseline/proof/sums:F)
		(import-unit F backend/baseline/proof/spell:F)
		(define str string-append)
		(define up (offset "blc_up"))
		(define address (expt 2 48))
		(define least-octets 172)
		(define word-octets 34)
		(define change-size (offset "blc_size_change"))
		(define least-changes (* 11 change-size))
		(define word-changes change-size)
		(define pushes (* 25 (offset "blc_size_work")))
		(define stack-end (+ (field "stack") 8192))
		(define (still-way name block items params through goal) (list name block items params through '(still) '() goal))
		(define (nots x y) (str "~ paLT " x " " y))
		(define (needs-of v k n) (str "(pAdd " (number-text k) " (pAdd " v " (pMul " (number-text n) " E)))"))

		# the word at OFFS behind the item, at P, is V
		(define (word-at offs p v) `((fact (add (at Pi 0) ,offs) (at ,p 0) ,(str "cgr_sum Pi " (number-text offs) (str " " (symbol->string p)))) (base ,p 8) (load ,p 0 ,v)))

		# --Room
		(define room
			`((base Pi 8) ,@(word-at 16 'Pe 'E) (below O ,address) (below I ,address) (below Oe ,address) (below Ch ,address) (below Oc ,address) (below E ,address)
				(load A "item" (at Pi 0)) (load Pi 0 Op) (load A "pos" (lin 0 (1 O) (1 I))) (load A "out" O)
				(fact (sub (lin 0 (1 O) (1 I)) O) I ,(str #"pAdd I O = pAdd O I /\ " (nat-bits "(pAdd O I)" "I")))
				(load A "longest" ,(offset "blc_most")) (fact (ltu I ,(offset "blc_most")) yes "paLT I blc_most")
				(load A "out-end" Oe) (fact (ltu Oe (lin ,least-octets (1 O) (1 I) (,word-octets E))) no
					,(nots "Oe" (str "(pAdd " (number-text least-octets) " (pAdd O (pAdd I (pMul " (number-text word-octets) " E))))")))
				(load A "change" Ch) (load A "changes-end" Oc) (fact (ltu Oc (lin ,least-changes (1 Ch) (,word-changes E))) no ,(nots "Oc" (needs-of "Ch" least-changes word-changes)))
				(load A "final" ,up)))
		(define (room-way name more) (still-way name "enter" (append room more) '((at A 0)) '() (ok-goal "enter+122" '("A" "Op"))))
		(define less (str "paLT Op " (number-text up)))
		(define room-ways
			(list (room-way "blw_enterLow" `((fact (ltu Op ,up) yes ,less)))
				(room-way "blw_enterHigh"
					`((fact (ltu Op ,up) no ,(str "~ " less)) (below T ,address) (load A "top" T)
						(fact (ltu (at A ,stack-end) (lin ,pushes (1 T))) no ,(nots (str "(pAdd A " (number-text stack-end) ")") (str "(pAdd " (number-text pushes) " T)")))))))

		# --Whether the op opens a body
		(define (isnt k) `(fact (eq Op ,k) no ,(str "~ Op = " (number-text k))))
		(define (opens-way name items op opens?)
			(let ((bit (if opens? "u1" "mz")) (op-text (if (number? op) (number-text op) "Op")))
				(still-way name "enter+122" items `((at A 0) ,op) '("enter+114" "enter+109")
					(cons (str "blp_ok P L R bln_enter_104 m (sxd_from1 (sxd_cons (pr (yb_bv u1) " bit ") (cgr_w A (cgr_w " op-text " mz)))) b N")
						`(blp_ok P L R (bln_enter_104) m (sxd_from1 (sxd_cons (pr (yb_bv (u1)) (,(string->symbol bit))) (cgr_w A (cgr_w ,(string->symbol op-text) (mz))))) b N)))))
		(define start 80)
		(define program 83)
		(define no-start `((word Op) (word Dg) ,(isnt 0) ,(isnt up) ,(isnt start)))
		(define opens-ways
			# a way needs something that is given
			(append (map (λ (k) (opens-way (str "blw_enterOpens" (number->string k)) `((load A "final" ,up)) k #true)) (list 0 up start))
				(list
					(opens-way "blw_enterProgram" `(,@no-start (fact (sub Op ,program) Dg ,(below-by "Op" (number-text program) "Dg")) (fact (ltu 2 Dg) no "~ paLT u2 Dg")) 'Op #true)
					(opens-way "blw_enterOther" `(,@no-start (fact (sub Op ,program) Dg ,(wrapped "Op" (number-text program) "Dg") wrap) (fact (ltu 2 Dg) yes "paLT u2 Dg")) 'Op #false))))

		# --Where it goes on: without a body the item opens one, or is the 2nd arm of the last branch; in a body a comparison that waits is written first, but for a branch on it
		(define branch (offset "blc_op-branch"))
		(define waits '((word Op) (load A "body" 1) (load A "held" Hd) (fact (eq Hd 0) no "~ Hd = mz")))
		(define is-low `(fact (ltu Op ,up) yes ,less))
		(define (goes-way name items opens op through goal) (still-way name "enter+104" items `((1 ,opens) (at A 0) ,op) through goal))
		(define to-go (ok-goal "go" '("A")))
		(define to-flush (ok-goal "flush" '("A")))
		(define on-branch `((base Pi 8) (load A "item" (at Pi 0)) ,@(word-at 32 'Pb 'Xb)))
		(define goes-ways
			(list
				(goes-way "blw_enterBody" '((word Op) (load A "body" 0)) 1 'Op '() to-go)
				(goes-way "blw_enterArm" '((word Op) (load A "body" 0) (load A "open" Zo) (load A "opens" Zb) (fact (eq Zo Zb) no "~ Zo = Zb")) 0 'Op '() (ok-goal "second-arm" '("A")))
				(goes-way "blw_enterCalm" '((word Op) (load A "body" 1) (load A "held" 0)) 0 'Op '("enter+87") to-go)
				(goes-way "blw_enterKeeps" `(,@waits (fact (ltu Op ,up) no ,(str "~ " less))) 0 'Op '("enter+87") to-go)
				(goes-way "blw_enterFuses" `((load A "body" 1) (load A "held" Hd) (fact (eq Hd 0) no "~ Hd = mz") ,@on-branch (load A "held-x" Xb) (fact (eq Xb Xb) yes)) 0 branch
					'("enter+93" "enter+87") to-go)
				(goes-way "blw_enterFlushes" `(,@waits ,is-low ,(isnt branch)) 0 'Op '("enter+93") to-flush)
				(goes-way "blw_enterParts" `((load A "body" 1) (load A "held" Hd) (fact (eq Hd 0) no "~ Hd = mz") ,@on-branch (load A "held-x" Xh) (fact (eq Xb Xh) no "~ Xb = Xh")) 0 branch
					'("enter+93") to-flush)))
		(define (steps-in ways) (map (λ (w) (cons (car w) (apply way-steps w))) ways))
		(define F (fold (λ (F w) (apply way (cons F w))) F (append room-ways (append opens-ways goes-ways))))
))
