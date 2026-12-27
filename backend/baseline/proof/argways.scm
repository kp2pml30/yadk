# The ways of the loops of `arguments` over the names of an item, which is at Pi: I is the number of the name X, a cell from 12 on
(define-library (backend baseline proof argways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) cells field saved leads-goal ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(only (backend baseline proof operandways) place-items other-items)
		(prefix (only (backend baseline proof operandways) F) backend/baseline/proof/operandways:)
		(prefix (only (backend baseline proof sums) F) backend/baseline/proof/sums:))
	(export F front-items list-items read-way within own-frame less up cell-text ways-of kinds
		out-reads out-low out-moves out-stays-cell out-stays-other out-ne out-back out-end clears clear-ends arg-first
		loads-reads loads-fetch loads-reg loads-back loads-end bring-reads bring-moves bring-ne bring-stays-cell bring-stays-other bring-end)
	(begin
		(define F (unit "backend/baseline/proof/argways"))
		(import-unit F backend/baseline/proof/operandways:F)
		(import-unit F backend/baseline/proof/sums:F)
		(define str string-append)
		(define own-frame '(load A "arguments-frame" W))
		(define within '(span A "head-frame" "arguments-frame"))
		(define (up v) (sum-text 1 (list 1 v)))
		(define next-one '(lin 1 (1 I)))
		(define (value v) (if (number? v) (number-text v) (symbol->string v)))
		(define (less yes? v k) (list 'fact (list 'ltu v k) (if yes? 'yes 'no) (str (if yes? "paLT " "~ paLT ") (value v) " " (value k))))
		(define (words xs) (foldr (λ (x r) (str x (if r (str #" /\ " r) ""))) #false xs))
		(define (ways-of F xs) (fold (λ (F w) (apply way (cons F w))) F xs))

		# --The word of the name I: 1 of those in front, or the word Kk of the list
		(define (item-word q name v)
			(let ((k (field (str "work_" name)))) (list (list 'base q 8) (list 'fact (list 'add 'Pi k) (list 'at q 0) (str "cgr_sum Pi " (number-text k) " " (symbol->string q))) (list 'load q 0 v))))
		(define item-here '(load A "item" Pi))
		(define front (item-word 'Qf "front" 'Fr))
		(define shift (item-word 'Qs "shift" 'Sh))
		(define item (append '((below I 4096) (below X 4096) (load A "item" Pi)) front))
		(define front-items
			(append item (list (less #true 'I 'Fr) '(word Gv) (list 'fact (list 'add 'Pi (field "work_fronts")) 'Gv (str "cgr_sum Pi " (number-text (field "work_fronts")) " Gv")) '(base Qi 8)
				'(fact (add Gv (lin 0 (8 I))) (at Qi 0) "cgr_sum Gv (pAdd mz (pMul u8 I)) Qi") '(load Qi 0 X))))
		(define list-items
			(append item (append (item-word 'Ql "list" 'Li) (append shift (list (less #false 'I 'Fr) '(below Kk 4096) (list 'fact '(sub I Fr) 'Kk #"pAdd Kk Fr = I /\ (yb_bits u40 I /\ yb_bits u40 Kk)") '(base Qi 8)
				'(fact (add Li (lin 0 (8 Kk))) (at Qi 0) "cgr_sum Li (pAdd mz (pMul u8 Kk)) Qi") '(load Qi 0 Wl) '(fact (add Wl Sh) X "cgr_sum Wl Sh X"))))))
		# from the head of the loop BLOCK, where MORE says that there is a name more, to the block TO with X
		(define (read-way name block front? more params to args)
			(list name block (append more (if front? front-items list-items)) params '() within '() (ok-goal to args)))
		(define (both name block more params to args)
			(list (read-way (str name "Front") block #true more params to args) (read-way (str name "List") block #false more params to args)))
		(define of-item (cons '(below En 4096) (item-word 'Qe "e" 'En)))
		(define in-item (append of-item (list (less #true 'I 'En))))
		(define at-end (append (list '(below I 4096) item-here) (append of-item (list (less #false 'I 'En)))))

		# --Whether X is in the cell I + 1 already, by the kind of its place
		(define kinds '(1 2 3))
		(define same-name '(fact (eq X (lin 1 (1 I))) yes "X = pAdd u1 I"))
		(define other-name '(fact (eq X (lin 1 (1 I))) no "~ X = pAdd u1 I"))
		(define (of-x items) (map (λ (i) (cond ((equal? i '(below Y 4096)) '(below X 4096)) ((equal? i '(name Y Q)) '(name X Q)) (else i))) items))
		(define (placed k) (append '((below I 4096)) (of-x (if k (place-items k 'V) other-items))))

		# --To the cells of the 2nd bank
		(define arg-first (list "blw_args" "arguments" (list own-frame) '((at A 0)) '() within '() (ok-goal "out" '("mz" "A"))))
		(define out-reads (both "blw_out" "out" in-item '(I (at A 0)) "arguments+112" '("X" "A" "I")))
		# the flag that X is a name has 1 bit, which no goal has: so these go through the check, for a name in front and for one of the list
		(define checks
			(list (cons "Front" (list (less #true 'I 'Fr))) (cons "List" (append shift (list (less #false 'I 'Fr) (less #false 'X 'Sh))))))
		(define (out-by name items through ends goal)
			(map (λ (check)
					(list (str name (car check)) "arguments+112" (append (filter (λ (i) (not (member i items))) item) (append items (cons (less #true 'X 4096) (cdr check))))
						'(X (at A 0) I) (cons "arguments+101" through) within ends goal))
				checks))
		(define to-next (ok-goal "out" (list (up 'I) "A")))
		(define out-low (out-by "blw_outLow" (list (less #true 'I 12)) '("arguments+30") '() to-next))
		(define far (less #false 'I 12))
		(define (out-stays name k) (out-by name (append (placed k) (list far same-name)) '("arguments+92" "arguments+77" "arguments+30") '() to-next))
		(define out-stays-cell (out-stays "blw_outStaysCell" 0))
		(define out-stays-other (out-stays "blw_outStaysOther" #false))
		(define (out-goes name items through)
			(out-by name items through (list (list 'load 'A "fetch-frame" '(word "arguments+68")) (list 'load 'A (saved "fetch" 1) 'I)) (ok-goal "fetch" '("A" "X" "mz"))))
		(define out-moves (foldr append '() (map (λ (k) (out-goes (str "blw_outMoves" (number->string k)) (append (placed k) (list far same-name)) '("arguments+92" "arguments+77"))) kinds)))
		(define out-ne (out-goes "blw_outNe" (list far other-name) '("arguments+77")))
		# `REX.W OP /r` of the register 8 U + V and the cell Y, the sum C + K I
		(define (nest . xs) (foldr (λ (x r) (if r (str "(pAdd " x " (pMul u100 " r "))") x)) #false xs))
		(define (cell-text op u v y) (nest (str "(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) (pMul u4 " u "))") (number-text op) (str "(pAdd u4 (pMul u8 " v "))") (number-text 37) (str "(pAdd " (number-text cells) " (pMul u8 " y "))")))
		(define base-sum (+ (* cells (expt 2 32)) (+ (* 37 (expt 2 24)) (+ 72 (* 4 65536)))))
		(define (cell-sum op c . terms) (apply sum-text (cons (+ (+ base-sum (* 256 op)) (* c (expt 2 35))) (append terms (list (list (expt 2 35) 'I))))))
		(define (bank c) (str "(pAdd " (number-text c) " I)"))
		(theorem F blw_outText ((U V I class)) (str #"pNat U /\ (pNat V /\ pNat I) -> " (cell-sum #x89 4097 '(4 U) (list (* 8 65536) 'V)) " = " (cell-text #x89 "U" "V" (bank 4097))) (proof (by lia)))
		(define out-back
			(list "blw_outBack" "arguments+68" (list '(below U 2) '(below V 8) '(below I 4096) (list 'load 'A (saved "fetch" 1) 'I) '(here 16)) '((at A 0) (lin 0 (8 U) (1 V))) '("arguments+30") '(out 16)
				`((low 0 8 ,(cell-text #x89 "U" "V" (bank 4097)) blw_outText (U V I)) (load A "pos" (at O 8))) to-next))
		(define out-end (list "blw_outEnd" "out" at-end '(I (at A 0)) '() within '() (ok-goal "clear-reads" '("mz" "A"))))

		# --The counts of the reads, and the number of the names for registers
		(define clears (list "blw_clear" "clear-reads" (list '(below I 16) (less #true 'I 16) '(base Qc 8) (list 'fact '(add (at A 9136) (lin 0 (8 I))) '(at Qc 0) "cgr_sum (pAdd A blf_reads) (pAdd mz (pMul u8 I)) Qc"))
			'(I (at A 0)) '() '(span Qc 0 8) '((load Qc 0 0)) (ok-goal "clear-reads" (list (up 'I) "A"))))
		(define (clear-end name fact few)
			(list name "clear-reads" (cons item-here (append of-item (list fact))) '(16 (at A 0)) '("arguments+779") within '() (ok-goal "gather" (list "mz" "mz" "A" few))))
		(define clear-ends (list (clear-end "blw_clearFew" (less #true 'En 12) "En") (clear-end "blw_clearMany" (less #false 'En 12) (number-text 12))))

		# --The names for registers that are in none
		(define few '(below Fw 13))
		(define of-few (list few (less #true 'I 'Fw)))
		(define loads-reads (both "blw_loads" "loads" of-few '(I (at A 0) Fw) "arguments+457" '("X" "A" "Fw" "I")))
		(define loads-params '(X (at A 0) Fw I))
		(define order (list '(below Rd 16) '(base Qo 8) (list 'fact '(add (at A 8632) (lin 0 (8 I))) '(at Qo 0) "cgr_sum (pAdd A blf_order) (pAdd mz (pMul u8 I)) Qo") '(load Qo 0 Rd)))
		(define (loads-fetch-of name k)
			(list name "arguments+457" (append (placed k) (cons few order)) loads-params '("arguments+450") within
				(list '(load A "fetch-frame" (word "arguments+437")) (list 'load 'A (saved "fetch" 1) 'Fw) (list 'load 'A (saved "fetch" 2) 'I)) (ok-goal "fetch" '("A" "X" "Rd"))))
		(define loads-fetch (cons (loads-fetch-of "blw_loadsOther" #false) (map (λ (k) (loads-fetch-of (str "blw_loads" (number->string k)) k)) '(0 2 3))))
		(define loads-next (ok-goal "loads" (list (up 'I) "A" "Fw")))
		(define loads-reg (list "blw_loadsReg" "arguments+457" (append (placed 1) (list few)) loads-params '("arguments+450" "arguments+431") within '() loads-next))
		(define loads-back
			(list "blw_loadsBack" "arguments+437" (list '(below I 4096) few '(word Rv) (list 'load 'A (saved "fetch" 1) 'Fw) (list 'load 'A (saved "fetch" 2) 'I)) '((at A 0) Rv) '("arguments+431") within '() loads-next))
		(define loads-end (list "blw_loadsEnd" "loads" (list '(below I 13) few (less #false 'I 'Fw)) '(I (at A 0) Fw) '() within '() (ok-goal "bring" (list (number-text 12) "A"))))

		# --From the 2nd bank to the cells
		(define bring-reads (both "blw_bring" "bring" in-item '(I (at A 0)) "arguments+578" '("X" "A" "I")))
		(define bring-params '(X (at A 0) I))
		(define bring-next (ok-goal "bring" (list (up 'I) "A")))
		(define (bring-text op c) (cell-text op "mz" "mz" (bank c)))
		(theorem F blw_bringGet ((I class)) (str "pNat I -> " (cell-sum #x8B 4097) " = " (bring-text #x8B 4097)) (proof (by lia)))
		(theorem F blw_bringPut ((I class)) (str "pNat I -> " (cell-sum #x89 1) " = " (bring-text #x89 1)) (proof (by lia)))
		(define bring-ends `((low 0 8 ,(bring-text #x8B 4097) blw_bringGet (I)) (low 8 8 ,(bring-text #x89 1) blw_bringPut (I)) (load A "pos" (at O 16))))
		(define (bring-by name items through) (list name "arguments+578" (append items '((here 24))) bring-params (append through '("arguments+555" "arguments+501")) '(out 24) bring-ends bring-next))
		(define bring-ne (bring-by "blw_bringNe" (list '(below I 4096) '(below X 4096) other-name) '()))
		(define bring-moves (map (λ (k) (bring-by (str "blw_bringMoves" (number->string k)) (append (placed k) (list same-name)) '("arguments+570"))) kinds))
		(define (bring-stays name k)
			(list name "arguments+578" (append (placed k) (list same-name)) bring-params '("arguments+570" "arguments+555" "arguments+501") within '() bring-next))
		(define bring-stays-cell (bring-stays "blw_bringStaysCell" 0))
		(define bring-stays-other (bring-stays "blw_bringStaysOther" #false))
		(define bring-end (list "blw_bringEnd" "bring" (cons own-frame at-end) '(I (at A 0)) '() within '() (leads-goal '("A"))))

		(define F (ways-of F (append out-reads (append out-low (append out-stays-cell (append out-stays-other (append out-moves (append out-ne (list arg-first out-back out-end clears)))))))))
		(define F (ways-of F (append clear-ends (append loads-reads (append loads-fetch (list loads-reg loads-back loads-end))))))
		(define F (ways-of F (append bring-reads (append bring-moves (list bring-ne bring-stays-cell bring-stays-other bring-end)))))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list out-back loads-back)))
))
