# The ways of `evict`, `take` and `given`: U and V are the digits of the register, Y the name that is in the ring with it, X that which gets it
(define-library (backend baseline proof turnways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) cells field saved leads-goal ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(only (backend baseline proof operandways) place-items other-items cell-low cell-nats)
		(prefix (only (backend baseline proof aluways) F) backend/baseline/proof/aluways:))
	(export F evict-away evict-own evict-cell evict-const evict-label evict-other evict-back take-first take-back given-next given-last given-back)
	(begin
		(define F (unit "backend/baseline/proof/turnways"))
		(import-unit F backend/baseline/proof/aluways:F)
		(define str string-append)
		(define register '((below U 2) (below V 8)))
		(define reg-value '(lin 0 (8 U) (1 V)))
		(define reg-text "(pAdd (pMul u8 U) V)")
		(define (entry-value name) (list 'lin 0 '(32768 U) '(4096 V) (list 1 name)))
		(define (entry-text name) (sum-text 0 '(32768 U) '(4096 V) (list 1 name)))
		(define (frame name) (list 'load 'A (str name "-frame") 'W))
		(define (within name) `(span A "head-frame" ,(str name "-frame")))

		# --evict
		(define store-sum (sum-text (+ (+ (* cells (expt 2 32)) (* 37 (expt 2 24))) (+ 72 (+ (* 256 #x89) (* 4 65536)))) '(4 U) (list (* 8 65536) 'V) (list (expt 2 35) 'Y)))
		(theorem F blw_putText ((U V Y class)) (str #"pNat U /\ (pNat V /\ pNat Y) -> " store-sum " = " (cell-low #x89)) (proof (by lia)))
		(define wide "(pAdd mz (pMul u100 J))")
		(define wide-reg "(pAdd u1 (pMul u100 J))")
		(define evict-away
			(list "blw_evictAway" "evict" (append register (append (place-items 1 reg-value)
					`((fact (eq ,reg-value ,reg-value) yes) (fact (sub (lin 1 (256 J)) 1) (lin 0 (256 J)) ,(str "(pAdd " wide " u1 = " wide-reg #" /\ (yb_bits u40 " wide-reg #" /\ yb_bits u40 " wide "))")) (here 16))))
				`((at A 0) ,(entry-value 'Y)) '("evict+75") '(out 16 (A "head-frame" "evict-frame"))
				`((low 0 8 ,(cell-low #x89) blw_putText ,cell-nats) (load A "assign-frame" (word "evict+70")) (load A "pos" (at O 8)))
				(ok-goal "assign" '("A" "Q" "(pAdd (pMul u100 J) (pMul u10000 G))" "mz"))))
		(define (quiet name items) (list name "evict" (append register (append items (list (frame "evict")))) `((at A 0) ,(entry-value 'Y)) '("evict+75" "evict+21") (within "evict") '() (leads-goal '("A"))))
		(define evict-own (quiet "blw_evictOwn" (append '((below S 2) (below T 8)) (append (place-items 1 '(lin 0 (8 S) (1 T))) `((fact (eq (lin 0 (8 S) (1 T)) ,reg-value) no ,(str "~ (pAdd (pMul u8 S) T) = " reg-text)))))))
		(define evict-cell (quiet "blw_evictCell" (place-items 0 'X)))
		(define evict-const (quiet "blw_evictConst" (place-items 2 'X)))
		(define evict-label (quiet "blw_evictLabel" (place-items 3 'X)))
		(define evict-other (quiet "blw_evictOther" (map (λ (i) (if (equal? i '(load Q 8 V)) '(load Q 8 X) i)) other-items)))
		(define evict-back (list "blw_evictBack" "evict+70" (list (frame "evict")) '((at A 0)) '("evict+21") (within "evict") '() (leads-goal '("A"))))

		# --take: the entry Hd of the ring is at Qr
		(define (entry-items hd old)
			`(,@hd (base Qr 8) (fact (add (at A ,(field "ring")) (lin 0 (8 Hd))) (at Qr 0) "cgr_sum (pAdd A blf_ring) (pAdd mz (pMul u8 Hd)) Qr") (load A "head" Hd) (load Qr 0 ,(entry-value old))))
		(define head-item '((below Hd 12)))
		(define take-first
			(list "blw_take" "take" (append (append register '((below Y 4096))) (entry-items head-item 'Y)) '((at A 0)) '() (within "take")
				`((load A "evict-frame" (word "take+13")) (load A ,(saved "evict" 1) ,(entry-value 'Y))) (ok-goal "evict" (list "A" (entry-text 'Y)))))
		(define take-back
			(list "blw_takeBack" "take+13" (append (append register '((below Y 4096))) (list (list 'load 'A (saved "evict" 1) (entry-value 'Y)) (frame "take"))) '((at A 0)) '() (within "take") '()
				(leads-goal (list "A" reg-text))))

		# --given: the entry gets the name X, of Tn bits, whose place is at Q; the next one is the first, behind the last one the entry 0
		(define (given-way name last? head)
			(list name "given" (append register (append '((below X 4096) (below Y 4096) (below Tn 256) (below G 1099511627776)) (append (entry-items head-item 'Y)
					`((name X Q) (load A "gen" G) (fact (eq Hd 11) ,@(if last? (list 'yes (str "Hd = " (number-text 11))) (list 'no (str "~ Hd = " (number-text 11)))))
						(apart A 0 "ring" Qr 0 8) (apart A "spare" ,(field "known") Qr 0 8)))))
				'((at A 0) X Tn) '("given+41") '(spans (A "head" "ring") (Qr 0 8) (A "head-frame" "given-frame"))
				`((load A "assign-frame" (word "given+36")) (load A "head" ,head) (load Qr 0 ,(entry-value 'X)))
				(ok-goal "assign" (list "A" "Q" (sum-text 1 '(256 Tn) '(65536 G)) reg-text))))
		(define given-next (given-way "blw_given" #false '(lin 1 (1 Hd))))
		(define given-last (given-way "blw_givenLast" #true 0))
		(define given-back (list "blw_givenBack" "given+36" (list (frame "given")) '((at A 0)) '() (within "given") '() (leads-goal '("A"))))

		(define F (fold (λ (F w) (apply way (cons F w))) F
			(list evict-away evict-own evict-cell evict-const evict-label evict-other evict-back take-first take-back given-next given-last given-back)))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list evict-back take-back given-back)))
))
