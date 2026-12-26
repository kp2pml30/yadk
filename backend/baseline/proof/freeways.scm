# The ways of `free`: I counts the entries, the 1st loop is at the entry J of the ring, and C is where the next register that stays goes to in `spare`
(define-library (backend baseline proof freeways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field saved leads-goal ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(prefix (only (backend baseline proof aluways) F) backend/baseline/proof/aluways:))
	(export F lost-registers kept-registers free-start free-plain free-round free-lost free-kept free-again free-turn free-order free-spare free-end)
	(begin
		(define F (unit "backend/baseline/proof/freeways"))
		(import-unit F backend/baseline/proof/aluways:F)
		(define str string-append)
		(define lost-registers '(2 6 7 8 9 10 11))
		(define kept-registers '(3 5 13 14 15))
		(define round (expt 2 64))
		(define frame '(load A "free-frame" W))
		(define within '(span A "head-frame" "free-frame"))
		(define ring (list 'at 'A (field "ring")))
		(define ring-text (str "(pAdd A " (number-text (field "ring")) ")"))
		(define k12 (number-text 12))
		(define (up v) (sum-text 1 (list 1 v)))
		# the entry V of the 12 words at NAME is at Q
		(define (entry name v q) (list 'fact (list 'add (list 'at 'A (field name)) (list 'lin 0 (list 8 v))) (list 'at q 0)
			(str "cgr_sum (pAdd A blf_" name ") (pAdd mz (pMul u8 " (symbol->string v) ")) " (symbol->string q))))
		(define (less v k) (list 'fact (list 'ltu v k) 'yes (str "paLT " (symbol->string v) " " (number-text k))))

		# --To the loop, and from its counter to the entry
		(define free-start (list "blw_free" "free" (list frame) '((at A 0)) '() within '() (ok-goal "each" (list "mz" (number-text 7) "A"))))
		(define sum '(lin 0 (1 Hd) (1 I)))
		(define (entry-way name facts j)
			(list name "each" (append '((below Hd 12) (below I 12) (below C 4096)) (append facts (list (less 'I 12) '(load A "head" Hd)))) '(I C (at A 0)) '() '(still) '()
				(ok-goal "free+48" (list j "A" "I" "C" ring-text))))
		(define free-plain (entry-way "blw_freePlain" (list (list 'fact (list 'ltu sum 12) 'yes (str "paLT (pAdd Hd I) " k12))) "(pAdd Hd I)"))
		(define free-round (entry-way "blw_freeRound" (list '(below J 12) (list 'fact (list 'ltu sum 12) 'no (str "~ paLT (pAdd Hd I) " k12))
			(list 'fact (list 'sub sum 12) 'J (str "(pAdd J " k12 #" = pAdd Hd I /\ (yb_bits u40 (pAdd Hd I) /\ yb_bits u40 J))"))) "J"))

		# --An entry with the register D and the name Y
		(define (entry-value d) (list 'lin (* 4096 d) '(1 Y)))
		(define (entry-text d) (sum-text (* 4096 d) '(1 Y)))
		# D - 6 goes round for the registers before 6
		(define (tested d)
			(if (< d 6)
				(let ((r (- (+ round d) 6)))
					(list (list 'fact (list 'sub d 6) r (str "(paRem (pAdd " (number-text r) " " (number-text 6) ") (pow2 u40) " (number-text d) #" /\ (yb_bits u40 " (number-text d) #" /\ yb_bits u40 " (number-text r) "))") 'wrap)))
				'()))
		(define (entry-items d) (append (append '((below J 12) (below I 4096) (below C 4096) (below Y 4096)) (tested d)) (list '(base Qr 8) (entry "ring" 'J 'Qr) (list 'load 'Qr 0 (entry-value d)))))
		(define entry-params (list 'J '(at A 0) 'I 'C ring))
		(define (named s d) (str s (number->string d)))
		(define (free-lost d)
			(list (named "blw_freeLost" d) "free+48" (entry-items d) entry-params '("free+43") within
				(list '(load A "evict-frame" (word "free+22")) (list 'load 'A (saved "evict" 1) 'I) (list 'load 'A (saved "evict" 2) 'C)) (ok-goal "evict" (list "A" (entry-text d)))))
		(define (free-kept d)
			(list (named "blw_freeKept" d) "free+48" (append (entry-items d) (list '(base Qs 8) (entry "spare" 'C 'Qs))) entry-params '("free+43") '(spans (Qs 0 8))
				(list (list 'load 'Qs 0 (entry-value d))) (ok-goal "each" (list (up 'I) (up 'C) "A"))))
		(define free-again
			(list "blw_freeAgain" "free+22" (list '(below I 4096) '(below C 4096) (list 'load 'A (saved "evict" 1) 'I) (list 'load 'A (saved "evict" 2) 'C)) '((at A 0)) '() within '()
				(ok-goal "each" (list (up 'I) "C" "A"))))

		# --The ring in its new order
		(define free-turn (list "blw_freeTurn" "each" '((below C 4096)) '(12 C (at A 0)) '() within '() (ok-goal "back" '("mz" "A"))))
		(define (back-way name items value)
			(list name "back" (append '((below I 12)) (append items (list (less 'I 12) '(base Qr 8) (entry "ring" 'I 'Qr) '(base Qs 8)))) '(I (at A 0)) '("free+67") '(span Qr 0 8)
				(list (list 'load 'Qr 0 value)) (ok-goal "back" (list (up 'I) "A"))))
		(define free-order
			(back-way "blw_freeOrder" (list '(below D 16) (less 'I 7) (list 'fact (list 'add (list 'at 'A (field "order")) '(lin 40 (8 I))) '(at Qs 0) (str "cgr_sum (pAdd A blf_order) (pAdd " (number-text 40) " (pMul u8 I)) Qs"))
				'(load Qs 0 D)) '(lin 0 (4096 D))))
		(define free-spare
			(back-way "blw_freeSpare" (list (list 'fact '(ltu I 7) 'no (str "~ paLT I " (number-text 7))) (entry "spare" 'I 'Qs) '(load Qs 0 Va)) 'Va))
		(define free-end (list "blw_freeEnd" "back" (list frame) '(12 (at A 0)) '() '(span A "head" "ring") '((load A "head" 0)) (leads-goal '("A"))))

		(define F (fold (λ (F w) (apply way (cons F w))) F
			(append (list free-start free-plain free-round free-again free-turn free-order free-spare free-end) (append (map free-lost lost-registers) (map free-kept kept-registers)))))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list free-again)))
))
