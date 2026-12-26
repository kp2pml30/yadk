# The ways of `fetch` and `move`: by the kind of the place of the name Y, whose words are at Q
(define-library (backend baseline proof operandways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) cells saved leads-goal ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(prefix (only (backend baseline proof spell) F) backend/baseline/proof/spell:))
	(export F fetch-reg fetch-cell fetch-const fetch-other fetch-label fetch-label-high fetch-label-back fetch-back move-reg move-cell move-const move-label move-other move-back place-items other-items cell-low cell-nats)
	(begin
		(define F (unit "backend/baseline/proof/operandways"))
		(import-unit F backend/baseline/proof/spell:F)
		(define str string-append)

		# the words of a place of this block, of the kind T, and those of another one, with the value V
		(define (place-items t v)
			`((below J 256) (below G ,(expt 2 40)) (below Y 4096) (name Y Q) (load Q 0 (lin ,t (256 J) (65536 G))) (load Q 8 ,v) (load A "gen" G) (fact (eq G G) yes)))
		(define other-items
			`((below K 65536) (below H ,(expt 2 48)) (below Y 4096) (name Y Q) (load Q 0 (lin 0 (1 K) (65536 H))) (load Q 8 V) (load A "gen" G) (fact (eq H G) no "~ H = G")))
		(define register '((below U 2) (below V 8)))
		(define reg-value '(lin 0 (8 U) (1 V)))
		(define reg-text "(pAdd (pMul u8 U) V)")
		(define (frame name) (list 'load 'A (str name "-frame") 'W))
		(define (within name) `(span A "head-frame" ,(str name "-frame")))

		# `REX.W OP /r` between the register 8 U + V and the cell of Y
		(define (nest . xs) (foldr (λ (x r) (if r (str "(pAdd " x " (pMul u100 " r "))") x)) #false xs))
		(define (cell-low op) (nest "(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) (pMul u4 U))" (number-text op) "(pAdd u4 (pMul u8 V))" (number-text 37) (str "(pAdd " (number-text cells) " (pMul u8 Y))")))
		(define (cell-sum op) (sum-text (+ (+ (* cells (expt 2 32)) (* 37 (expt 2 24))) (+ 72 (+ (* 256 op) (* 4 65536)))) '(4 U) (list (* 8 65536) 'V) (list (expt 2 35) 'Y)))
		(define cell-nats '(U V Y))
		(theorem F blw_getText ((U V Y class)) (str #"pNat U /\ (pNat V /\ pNat Y) -> " (cell-sum #x8B) " = " (cell-low #x8B)) (proof (by lia)))
		(define rr-text (str "(blo_rr " (number-text #x8B) " U V S T)"))
		(theorem F blw_moveText ((U V S T class))
			(str #"pNat U /\ (pNat V /\ (pNat S /\ pNat T)) -> " (sum-text (+ 72 (+ (* 256 #x8B) (* 192 65536))) '(4 U) (list (* 8 65536) 'V) '(1 S) '(65536 T)) " = " rr-text) (proof (by lia)))

		# --fetch: the register of Y, or R = 8 U + V with the word of Y
		(define same-block '("fetch+107"))
		(define to-end '("fetch+107" "fetch+30"))
		(define fetch-reg
			(list "blw_fetchReg" "fetch" (append (cons '(below Rv 16) (place-items 1 'V)) (list (frame "fetch"))) '((at A 0) Y Rv) same-block (within "fetch") '() (leads-goal '("A" "V"))))
		(define (from-cell name items)
			(list name "fetch" (append register (append (map (λ (i) (if (equal? i '(load Q 8 V)) '(load Q 8 X) i)) items) (list '(here 16) (frame "fetch"))))
				`((at A 0) Y ,reg-value) to-end '(out 16)
				`((low 0 8 ,(cell-low #x8B) blw_getText ,cell-nats) (load A "pos" (at O 8))) (leads-goal (list "A" reg-text))))
		(define fetch-cell (from-cell "blw_fetchCell" (place-items 0 'V)))
		(define fetch-other (from-cell "blw_fetchOther" other-items))
		(define fetch-const
			(list "blw_fetchConst" "fetch" (append (cons '(below Rv 16) (place-items 2 'V)) (list (frame "fetch"))) '((at A 0) Y Rv) same-block (within "fetch")
				`((load A "emit-constant-frame" (word "fetch+64")) (load A ,(saved "emit-constant" 1) Rv) (load A "fetch-frame" W)) (ok-goal "emit-constant" '("A" "Rv" "V"))))
		# the opcode, behind a prefix from the register 8 on, and then `emit-label` writes the address of the block Bl
		(define label-low "(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) V) (pMul u100 mz))")
		(define label-prefix "(pAdd (Tb1 u20) (pMul u100 mz))")
		(theorem F blw_labelText ((V class)) (str "pNat V -> " (sum-text 184 '(1 V)) " = " label-low) (proof (by lia)))
		(theorem F blw_prefixText () (str (number-text 65) " = " label-prefix) (proof (by lia)))
		(define (to-label name r low? ends k)
			(list name "fetch" (append (cons '(below V 8) (place-items 3 'Bl)) (list '(here 16) (frame "fetch") (if low? '(fact (ltu V 8) yes "paLT V u8") `(fact (ltu ,r 8) no ,(str "~ paLT " (sum-text 8 '(1 V)) " u8")))))
				`((at A 0) Y ,r) '("fetch+107" "fetch+96") '(out 16 (A "head-frame" "fetch-frame"))
				(append ends `((load A "emit-label-frame" (word "fetch+87")) (load A ,(saved "emit-label" 1) ,r) (load A "pos" (at O ,k)))) (ok-goal "emit-label" '("A" "Bl" "mz"))))
		(define fetch-label (to-label "blw_fetchLabel" 'V #true `((low 0 1 ,label-low blw_labelText (V))) 1))
		(define fetch-label-high (to-label "blw_fetchLabelHigh" '(lin 8 (1 V)) #false `((low 0 1 ,label-prefix blw_prefixText ()) (low 1 1 ,label-low blw_labelText (V))) 2))
		(define fetch-label-back
			(list "blw_fetchLabelBack" "fetch+87" (list `(load A ,(saved "emit-label" 1) Rv) (frame "fetch")) '((at A 0)) '("fetch+30") (within "fetch") '() (leads-goal '("A" "Rv"))))
		(define fetch-back
			(list "blw_fetchBack" "fetch+64" (list `(load A ,(saved "emit-constant" 1) Rv) (frame "fetch")) '((at A 0)) '("fetch+30") (within "fetch") '() (leads-goal '("A" "Rv"))))

		# --move: Y to the register R
		(define move-reg
			(list "blw_moveReg" "move" (append register (append '((below S 2) (below T 8)) (append (place-items 1 '(lin 0 (8 S) (1 T))) (list '(here 16) (frame "move")))))
				`((at A 0) ,reg-value Y) '("move+60" "move+20") '(out 16) `((low 0 3 ,rr-text blw_moveText (U V S T)) (load A "pos" (at O 3))) (leads-goal '("A"))))
		(define (by-fetch name items)
			(list name "move" (append (cons '(below Rv 16) items) (list (frame "move"))) '((at A 0) Rv Y) '("move+60") (within "move")
				'((load A "fetch-frame" (word "move+55")) (load A "move-frame" W)) (ok-goal "fetch" '("A" "Y" "Rv"))))
		(define move-cell (by-fetch "blw_moveCell" (place-items 0 'V)))
		(define move-const (by-fetch "blw_moveConst" (place-items 2 'V)))
		(define move-label (by-fetch "blw_moveLabel" (place-items 3 'V)))
		(define move-other (by-fetch "blw_moveOther" other-items))
		(define move-back (list "blw_moveBack" "move+55" (list '(word Z) (frame "move")) '((at A 0) Z) '("move+20") (within "move") '() (leads-goal '("A"))))

		(define F (fold (λ (F w) (apply way (cons F w))) F
			(list fetch-reg fetch-cell fetch-other fetch-const fetch-label fetch-label-high fetch-label-back fetch-back move-reg move-cell move-const move-label move-other move-back)))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list fetch-label-back fetch-back move-back)))
))
