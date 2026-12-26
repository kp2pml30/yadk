# The loop `clear-names` of `compile` and what follows up to `fill-order`: no name has a place, each number is its own, and the types and the head of the ring
(define-library (backend baseline proof clearnames)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps needs below-word)
		(prefix (only (backend baseline proof clearblocks) F) backend/baseline/proof/clearblocks:))
	(export F name-steps name-exit-steps)
	(begin
		(define F (unit "backend/baseline/proof/clearnames"))
		(import-unit F backend/baseline/proof/clearblocks:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (up1 p) `(Lsyl ,p anl))
		(define arena (offset "blc_size_arena"))
		(define names (offset "blc_names"))
		(define names-text (number-text names))
		(define more (* 2 names))
		(define any (offset "blc_any-type"))
		# the registers of the parameters, 4 bits each
		(define regs 205162659442003)

		# --The tables that a lap writes, each (NAME OFFSET SIZE BASE), in the order of the addresses
		(define tables (list (list "numbers" (field "numbers") 8 'Qn) (list "places" (field "places") 16 'Qp) (list "known" (field "known") 16 'Qk)))
		(define (cell t i) (str "(pAdd (pAdd A " (number-text (cadr t)) ") (pMul " (number-text (caddr t)) " " i "))"))
		(define (cell-key t) (list 'fact (list 'add (list 'at 'A (cadr t)) (list 'lin 0 (list (caddr t) 'Iv)))))
		(define (sum-text t) (str "cgr_sum (pAdd A " (number-text (cadr t)) ") (pAdd mz (pMul " (number-text (caddr t)) " Iv)) " (symbol->string (cadddr t))))
		(define words '((word Tv) (word Ov)))
		(define pairs (list (list (car tables) (cadr tables)) (list (car tables) (caddr tables)) (list (cadr tables) (caddr tables))))
		(define (apart-key p) (list 'apart (cadddr (car p)) 0 8 (cadddr (cadr p)) 0 8))
		(define lap-items
			(append (list (list 'below 'Iv names) (list 'below 'Jv more) (list 'fact (list 'ltu 'Iv names) 'yes (str "paLT Iv " names-text)) '(fact (add Iv 1) Jv "cgr_sum Iv u1 Jv"))
				(append (map (λ (t) (list 'base (cadddr t) 8)) tables)
					(append (map (λ (t) (append (cell-key t) (list (list 'at (cadddr t) 0) (sum-text t)))) tables) (append (map apart-key pairs) words)))))
		(define params '(Iv (at A 0) Tv Ov))
		(define lap-way
			(list "blr_nameLap" "clear-names" lap-items params '() (cons 'spans (map (λ (t) (list (cadddr t) 0 8)) tables)) '((load Qn 0 Iv) (load Qp 0 0) (load Qk 0 0))
				(ok-goal "clear-names" '("Jv" "A" "Tv" "Ov"))))
		(define exit-items (append (list (list 'below 'Iv more) (list 'fact (list 'ltu 'Iv names) 'no (str "~ paLT Iv " names-text))) words))
		(define types (field "types"))
		(define exit-way
			(list "blr_nameExit" "clear-names" exit-items params '() (list 'spans '(A "head" "ring") (list 'A types (+ types 16))) (list (list 'load 'A types any) (list 'load 'A (+ types 8) any) '(load A "head" 0))
				(ok-goal "fill-order" (list "mz" (number-text regs) "A" "Tv" "Ov"))))
		(define name-steps (apply way-steps lap-way))
		(define name-exit-steps (apply way-steps exit-way))
		(define F (apply way (cons F lap-way)))
		(define F (apply way (cons F exit-way)))

		# --The words of the tables among each other, for L and I below the number of names
		(define (called . xs) (string->symbol (apply str xs)))
		(define (span-of from to) (str "(blm_span " from " " to ")"))
		(define (stored t i) (span-of (str "(pAdd " (cell t i) " mz)") (str "(pAdd " (cell t i) " u8)")))
		(define (both-of xs) (foldr (λ (x r) (if r (str "(blm_and " x " " r ")") x)) #false xs))
		(define (stores i) (both-of (map (λ (t) (stored t i)) tables)))
		(define (is-name i) (str "(pNat " i #" /\ paLT " i " " names-text ")"))
		(define two (str #"(pNat A /\ " (is-name "L") #") /\ " (is-name "I")))
		# the words that stay: that of each table, and the 2nd one of a known name
		(define (first-word t) (list (car t) (λ (l) (cell t l)) (cadr t) (caddr t)))
		(define second-word (let ((t (caddr tables))) (list "second" (λ (l) (str "(pAdd " (cell t l) " u8)")) (+ (cadr t) 8) (caddr t))))
		(define kept-words (append (map first-word tables) (list second-word)))
		(define (add-clear F name given below? word from to certs)
			(let* ((lia (called name "Lia")) (left (if below? (str "~ paLT " from " (pAdd " word " u8)") (str "~ paLT " word " " to))))
				(add-theorem (add-theorem F lia '((A L I class)) (str given " -> " left) `(:steps (by lia :cert ,certs)))
					(called name) '((A L I class)) (str given " -> blm_clear " word " " (span-of from to)) `(Lsyl blk_clear ,(if below? `(orrd ,lia) `(orld ,lia))))))
		(define (clear-name w t . x) (apply called (append (list "blr_clear_" (car w) "_" (car t)) x)))
		(define F
			(fold (λ (F w) (fold (λ (F t)
					(let* ((word ((cadr w) "L")) (from (str "(pAdd " (cell t "I") " mz)")) (to (str "(pAdd " (cell t "I") " u8)")) (size (caddr t)) (add (λ (F x given below? certs) (add-clear F (str (symbol->string (clear-name w t)) x) given below? word from to certs))))
						(cond
							((and (equal? (car w) "second") (equal? (car t) "known"))
								(add (add F "Low" (str "(" two #") /\ paLT L I") #true (list (list 2 size))) "High" (str "(" two #") /\ ~ paLT L I") #false (list (list 2 size))))
							((equal? (car w) (car t)) (add F "" (str "(" two #") /\ paLT L I") #true (list (list 2 size))))
							((< (caddr w) (cadr t)) (add F "" two #true (list (list 0 (cadddr w)))))
							(else (add F "" two #false (list (list 1 size)))))))
				F tables)) F kept-words))
		# a word of the table W is clear of all 3 stores for I, for an earlier name; the 2nd word for each name
		(define (all-clear parts) (foldr (λ (p r) (if r `(Lsyl blh_clearBoth (iand ,p ,r)) p)) #false parts))
		(define F
			(fold (λ (F w)
				(add-theorem F (called "blr_clearOf_" (car w)) '((A L I class)) (str "(" two #") /\ paLT L I -> blm_clear " ((cadr w) "L") " " (stores "I"))
					(all-clear (map (λ (t) (if (equal? (car w) (car t)) (clear-name w t) `(Lsyl ,(clear-name w t) anl))) tables))))
				F (map first-word tables)))
		(theorem F blr_clearOf_second ((A L I class)) (str two " -> blm_clear " ((cadr second-word) "L") " " (stores "I"))
			(all-clear (map (λ (t) (if (equal? (car t) "known") `(casesd (exp ,(clear-name second-word t "Low")) (exp ,(clear-name second-word t "High"))) (clear-name second-word t))) tables)))

		# each store lies in the arena, behind the frames
		(define from-numbers (field "numbers"))
		(define one (str #"pNat A /\ " (is-name "I")))
		(define (offset-text k) (str "(pAdd A " (number-text k) ")"))
		(define F
			(fold (λ (F t)
				(let* ((q (cell t "I")) (in (λ (x) (called "blr_in_" (car t) x))) (add (λ (F x text cert) (add-theorem F (in x) '((A I class)) (str one " -> " text) `(:steps (by lia ,@(if cert (list ':cert cert) '()))))))
						(F (add F "Nat" (str "pNat " q) #false))
						(F (add F "Low" (str "~ paLT " q " A") #false))
						(F (add F "High" (str "~ paLT " (offset-text arena) " (pAdd " q " u8)") (list (list 0 (caddr t)))))
						(F (add F "Ends" (str "(pNat (pAdd " q #" mz) /\ pNat (pAdd " q #" u8)) /\ (pNat " (offset-text from-numbers) #" /\ pNat " (offset-text arena) ")") #false))
						(F (add F "From" (str "~ paLT (pAdd " q " mz) " (offset-text from-numbers)) #false)))
					(add-theorem F (in "Less") '((A I class)) (str one " -> blm_less " (stored t "I") " " (span-of (offset-text from-numbers) (offset-text arena)))
						`(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand ,(in "Ends") (iand ,(in "From") ,(in "High"))))))))
				F tables))
		(define (less-all parts) (foldr (λ (p r) (if r `(Lsyl blm_lessAnd (iand ,p ,r)) p)) #false parts))

		# --What the loop has at I with the memory U
		(define (table-word m f k l x) (str "mem_raw_loadRel " m " (pAdd (pAdd A blf_" f ") (pMul " k " " l ")) u8 " x))
		(define each-named (str #"A. l ((pNat l /\ paLT l N) -> (" (table-word "M" "numbers" "u8" "l" "l") #" /\ (" (table-word "M" "places" "u10" "l" "mz") #" /\ " (table-word "M" "known" "u10" "l" "mz") ")))"))
		(def F blr_unnamed ((M A N class) (dummy l set)) wff each-named)
		(define (second m x) (str "mem_raw_loadRel " m " (pAdd (pAdd (pAdd A blf_known) (pMul u10 l)) u8) u8 " x))
		(define each-second (str #"A. l A. w ((pNat l /\ paLT l blc_names) -> " (second "M" "w") " -> " (second "U" "w") ")"))
		(def F blr_seconds ((M U A class) (dummy l w set)) wff each-second)
		(theorem F blr_unnamedAll ((M A N class) (bound l set)) (str "blr_unnamed M A N -> " each-named) (named 'Lid))
		(theorem F blr_secondsAll ((M U A class) (bound l w set)) (str "blr_seconds M U A -> " each-second) (named 'Lid))
		(define table-span "(blm_span (pAdd A blf_numbers) (pAdd A blc_size_arena))")
		(define (has i m) (str "(blm_same " table-span " M " m #" /\ blr_seconds M " m #" A) /\ blr_unnamed " m " A " i))
		(def F blr_naming ((M A class) (dummy i m set)) class (str "relationClass i m (" (has "i" "m") ")"))
		(define (in i m) (str "pr " i " " m " e. blr_naming M A"))
		(theorem F blr_namingC ((M A I J U V class)) (str #"I = J /\ U = V -> ((" (has "I" "U") ") <-> (" (has "J" "V") "))") (proof (by congr)))
		(theorem F blr_namingIn ((M A I U class) (bound i m set) (hI "xSet I") (hU "xSet U")) (str (has "I" "U") " -> " (in "I" "U"))
			(named `(Lsyl (!! xRelI i m hI hU) (!! xPut i hI (!! xPut m hU (iand (iand anlr anr) (mpbird (Lsyl blr_namingC (iand anlr anr)) anll)))))))
		(theorem F blr_namingOut ((M A I U class) (bound i m set) (hI "xSet I") (hU "xSet U")) (str (in "I" "U") " -> " (has "I" "U"))
			(named `(Lsyl (!! eex i (!! eex m (mpbid (Lsyl blr_namingC anl) anr))) (!! xRelE i m hI hU))))
		(theorem F blr_unnamedNone ((U A class) (bound l set)) "T. -> blr_unnamed U A mz" (named '(!! iald l (exp (sylc absurd (Lsyl blr_cellNever anrl) anrr)))))
		(theorem F blr_secondsNone ((U A class) (bound l w set)) "T. -> blr_seconds U U A" (named '(!! iald l (!! iald w (La1i (a1i Lid))))))
		(theorem F blr_nameUnder ((L I class)) (str #"((pNat L /\ pNat I) /\ paLT L I) /\ paLT I " names-text " -> paLT L " names-text) (proof (by lia :cert ((0 1) (1 1)))))

		# a word of M that W still has, from LOAD, its number NAT and that it is CLEAR of what SAME says
		(define (stays same-p nat clear load) `(Lmpd ,load (Lsyl (!! blr_wordStays x blm_addSet) (iand ,same-p (iand ,nat ,clear)))))
		(define (cell-nat t nat-a name) `(Lsyl ,(called "blr_in_" (car t) "Nat") (iand ,nat-a ,name)))
		(define (parts3 p) (list (fst p) (fst (snd p)) (snd (snd p))))
		(define (all ps) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false ps))
		(theorem F blr_secondNat ((A I class)) (str one " -> pNat " ((cadr second-word) "I")) (proof (by lia)))

		# 1 name more
		(define news (str (table-word "W" "numbers" "u8" "I" "I") #" /\ (" (table-word "W" "places" "u10" "I" "mz") #" /\ " (table-word "W" "known" "u10" "I" "mz") ")"))
		(theorem F blr_namingMore ((M U W A I J class) (bound l w x set))
			(str "((" one #") /\ J = pAdd I u1) /\ ((" (has "I" "U") #") /\ (blm_same " (stores "I") #" U W /\ (" news "))) -> " (has "J" "W"))
			(let* ((g (λ (d . path) (apply on (append (map (λ (_) 'anl) (iota 0 1 d)) path)))) (nat-a (λ (d) (g d 'anl 'anl 'anl))) (name-i (λ (d) (g d 'anl 'anl 'anr))) (j-is (λ (d) (g d 'anl 'anr)))
					(old (λ (d . path) (apply g (append (list d 'anr 'anl) path)))) (same-uw (λ (d) (g d 'anr 'anr 'anl))) (new (λ (d) (g d 'anr 'anr 'anr)))
					# under l and whether it is below I
					(nat-l (on 'anl 'anr 'anl)) (nat-i (fst (name-i 2))) (l-name `(iand ,nat-l (Lsyl blr_nameUnder (iand (iand (iand ,nat-l ,nat-i) anr) ,(snd (name-i 2))))))
					(l-is `(Lsyl blr_cellThis (iand (iand ,nat-l ,nat-i) (iand (mpbid (Lsyl ordLtCongR ,(j-is 2)) ,(on 'anl 'anr 'anr)) anr)))))
				(named `(iand
					(iand
						(Lsyl blm_sameThen (iand ,(old 0 'anl 'anl) (Lsyl blm_sameLess (iand ,(less-all (map (λ (t) `(Lsyl ,(called "blr_in_" (car t) "Less") ,(on 'anl 'anl))) tables)) ,(same-uw 0)))))
						(!! iald l (!! iald w (exp (exp
							,(stays (same-uw 2) `(Lsyl blr_secondNat (iand ,(nat-a 2) ,(on 'anl 'anr))) `(Lsyl blr_clearOf_second (iand (iand ,(nat-a 2) ,(on 'anl 'anr)) ,(name-i 2)))
								`(Lmpd anr (Lmpd ,(on 'anl 'anr) (Lsyl (!! eal w) (Lsyl (!! eal l) (Lsyl (!! blr_secondsAll l w) ,(old 2 'anl 'anr))))))))))))
					(!! iald l (exp (casesd
						(exp (Lmpd (Lmpd (iand ,nat-l anr) (Lsyl (!! eal l) (Lsyl (!! blr_unnamedAll l) ,(old 2 'anr))))
							(exp ,(all (zip (λ (t load)
									(stays (up1 (same-uw 2)) (cell-nat t (up1 (nat-a 2)) (up1 l-name)) (up1 `(Lsyl ,(called "blr_clearOf_" (car t)) (iand (iand (iand ,(nat-a 2) ,l-name) ,(name-i 2)) anr))) load))
								tables (parts3 'anr))))))
						(exp ,(all (zip (λ (t load)
								`(mpbird ,(congr 'congr_mem_raw_loadRel same `(Lsyl Taddeq2 (Lsyl Tmuleq2 ,l-is)) same (if (equal? (car t) "numbers") l-is same)) ,load))
							tables (parts3 (new 2))))))))))))

		# --The memory M in which the loop starts
		(define given #"blm_ready P L M A N /\ (yb_bits u40 Tv /\ yb_bits u40 Ov)")
		(define others "(cgr_w A (cgr_w Tv (cgr_w Ov mz)))")
		(define laps (number-text name-steps))
		(define (of g . path) (pth (apply pth (cons g path))))
		(define (area g) (of g 'anl 'anr))
		(define (nat-of g) (pth (area g) 'anl 'anl 'anl))
		(define (now g same-m nat) `(iand (iand ,(of g 'anl 'anl 'anl) ,nat) (Lsyl (blm_sameArea hA ,(num arena)) (iand ,same-m ,(area g)))))
		(define (keyed-words g) (list (cons '(word Tv) (of g 'anr 'anl)) (cons '(word Ov) (of g 'anr 'anr))))
		(theorem F blr_nextUnder ((I class)) (str #"pNat I /\ paLT I " names-text " -> paLT (pAdd I u1) " (number-text more)) (proof (by lia :cert ((0 1)))))
		(theorem F blr_nameTimes ((K I class)) "pNat K /\\ pNat I -> pNat (pMul K I)" '(sylc pMulNat anl anr))
		(theorem F blr_namingSmall ((A Q class)) (str #"((pNat A /\ pNat Q) /\ ~ paLT u800000000000 " (offset-text arena) #") /\ ~ paLT " (offset-text arena) " (pAdd Q u8) -> paLT Q " (number-text (expt 2 48)))
			(proof (by lia :cert ((0 1) (1 1)))))
		(define F
			(fold (λ (F p)
				(let ((a (car p)) (b (cadr p)))
					(add-theorem F (called "blr_apart_" (car a) "_" (car b)) '((A I class)) (str one " -> ~ paLT (pAdd " (cell b "I") " mz) (pAdd " (cell a "I") " u8)") `(:steps (by lia :cert ((0 ,(caddr a))))))))
				F pairs))

		(theorem F blr_nameLaps ((P L R M A Tv Ov N class) (b set) (bound c d i j m k u l w x set) (hA "xSet A"))
			(str given " -> blr_lap P L R bln_clear_names (blr_naming M A) " others " " names-text " " laps " b")
			(let* ((g 'anl) (name-i (on 'anr 'anl 'anl)) (nat-i (fst name-i)) (j-is (on 'anr 'anl 'anr 'anl)) (nat-k (on 'anr 'anl 'anr 'anr)) (at-i `(iand ,(nat-of g) ,name-i))
					(has-i `(Lsyl (!! blr_namingOut c d xSetS xSetS) ,(on 'anr 'anr 'anl))) (same-m (pth has-i 'anl 'anl)) (lemma (λ (t x) `(Lsyl ,(called "blr_in_" (car t) x) ,at-i)))
					(next `(iand (mpbird (Lsyl bNatCong ,j-is) (Lsyl blr_lapNext ,nat-i)) (mpbird ,(congr 'congr_paLT j-is same) (Lsyl blr_nextUnder ,name-i)))))
				(named `(Lsyl (!! blr_lapIs i j m k) (!! iald i (!! iald j (!! iald m (!! iald k (exp
					(Lsyl (!! blr_nameLap_in u xSetS) (iand ,(now g same-m nat-k) (iand
						(!! iald u (exp (Lmpd
							(Lsyl (!! blr_namingIn c d xSetS xSetS) (Lsyl (!! blr_namingMore l w x) (iand (iand ,(up1 at-i) ,(up1 j-is)) (iand ,(up1 has-i) anr))))
							(Lsyl (!! blr_lapsGoAt u) ,(on 'anl 'anr 'anr 'anr)))))
						,(needs lap-items
							(append (keyed-words g)
								(append (list (cons '(below Iv) name-i) (cons '(below Jv) next) (cons (list 'fact (list 'ltu 'Iv names)) (snd name-i)) (cons '(fact (add Iv 1)) `(iand (opsSym ,j-is) ,(below-word more next))))
									(append
										(map (λ (t) (cons (list 'base (cadddr t)) `(Lsyl (blm_sameArea blm_addSet ,(num 8)) (iand ,same-m (Lsyl blk_part (iand ,(area g) (iand (iand ,(lemma t "Nat") ,(n 8)) (iand ,(lemma t "Low") ,(lemma t "High"))))))))) tables)
										(append
											(map (λ (t) (cons (cell-key t) `(iand (Lsyl Taddeq2 (Lsyl blr_lapZero (Lsyl blr_nameTimes (iand ,(n (caddr t)) ,nat-i))))
													(Lsyl obl_bits48 (iand ,(lemma t "Nat") (Lsyl blr_namingSmall (iand (iand (iand ,(nat-of g) ,(lemma t "Nat")) ,(pth (area g) 'anl 'anr)) ,(lemma t "High")))))))) tables)
											(map (λ (p) (cons (apart-key p) `(orrd (Lsyl ,(called "blr_apart_" (car (car p)) "_" (car (cadr p))) ,at-i)))) pairs))))))))))))))))))

		# --Behind the loop: the words that the exit writes, each (NAME FROM TO), are none of the tables
		(define ends (list (list "head" (field "head") (field "ring")) (list "types" types (+ types 16))))
		(define (end-span e) (span-of (offset-text (cadr e)) (offset-text (caddr e))))
		(define end-spans (both-of (map end-span ends)))
		(define name-l (str #"pNat A /\ " (is-name "L")))
		(define F
			(fold (λ (F w) (fold (λ (F e)
					(let* ((word ((cadr w) "L")) (from (offset-text (cadr e))) (to (offset-text (caddr e))) (name (str "blr_clear_" (car w) "_" (car e))) (lia (called name "Lia")) (below? (< (caddr w) (cadr e))))
						(add-theorem
							(add-theorem F lia '((A L class)) (str name-l " -> " (if below? (str "~ paLT " from " (pAdd " word " u8)") (str "~ paLT " word " " to)))
								`(:steps (by lia ,@(if below? (list ':cert (list (list 0 (cadddr w)))) '()))))
							(called name) '((A L class)) (str name-l " -> blm_clear " word " " (span-of from to)) `(Lsyl blk_clear ,(if below? `(orrd ,lia) `(orld ,lia))))))
				F ends)) F kept-words))
		(define F
			(fold (λ (F w)
				(add-theorem F (called "blr_clearEnds_" (car w)) '((A L class)) (str name-l " -> blm_clear " ((cadr w) "L") " " end-spans)
					(all-clear (map (λ (e) (called "blr_clear_" (car w) "_" (car e))) ends))))
				F kept-words))
		(define changed-span (str "(blm_and " (span-of "(pAdd A blf_head)" "(pAdd A blf_ring)") " " table-span ")"))
		(define (type-word m k) (str "mem_raw_loadRel " m " (pAdd A " (if (equal? k 0) "blf_types" (number-text (+ types k))) ") u8 blc_any_type"))
		(define (head-word m) (str "mem_raw_loadRel " m " (pAdd A blf_head) u8 mz"))
		(def F blr_nameless ((M U A class)) wff (str "((blm_same " changed-span #" M U /\ blr_seconds M U A) /\ blr_unnamed U A blc_names) /\ ((" (type-word "U" 0) #" /\ " (type-word "U" 8) #") /\ " (head-word "U") ")"))
		(define (span-ends from to) (str "((pNat " (offset-text from) #" /\ pNat " (offset-text to) #") /\ (pNat " (offset-text from-numbers) #" /\ pNat " (offset-text arena) #")) /\ (~ paLT " (offset-text from) " " (offset-text from-numbers) #" /\ ~ paLT " (offset-text arena) " " (offset-text to) ")"))
		(theorem F blr_typesEnds ((A class)) (str "pNat A -> " (span-ends types (+ types 16))) (proof (by lia)))
		(theorem F blr_tablesEnds ((A class)) (str "pNat A -> " (span-ends from-numbers arena)) (proof (by lia)))
		(theorem F blr_headEnds ((A class))
			(let ((from (offset-text (field "head"))) (to (offset-text (field "ring")))) (str "pNat A -> ((pNat " from #" /\ pNat " to #") /\ (pNat " from #" /\ pNat " to #")) /\ (~ paLT " from " " from #" /\ ~ paLT " to " " to ")"))
			(proof (by lia)))
		(theorem F blr_tablesLess ((A class)) (str "pNat A -> blm_less " table-span " " changed-span) '(Lsyl blm_lessRight (Lsyl blm_lessSpan (Lsyl blm_underEnds blr_tablesEnds))))
		(theorem F blr_endsLess ((A class)) (str "pNat A -> blm_less " end-spans " " changed-span)
			'(Lsyl blm_lessAnd (iand (Lsyl blm_lessLeft (Lsyl blm_lessSpan (Lsyl blm_underEnds blr_headEnds))) (Lsyl blm_lessRight (Lsyl blm_lessSpan (Lsyl blm_underEnds blr_typesEnds))))))
		(theorem F blr_nameLast ((M U V A class) (bound l w x set))
			(str #"(pNat A /\ (" (has "blc_names" "U") #")) /\ (blm_same " end-spans #" U V /\ (" (type-word "V" 0) #" /\ (" (type-word "V" 8) #" /\ " (head-word "V") "))) -> blr_nameless M V A")
			(let* ((g (λ (d . path) (apply on (append (map (λ (_) 'anl) (iota 0 1 d)) path)))) (nat-a (λ (d) (g d 'anl 'anl))) (old (λ (d . path) (apply g (append (list d 'anl 'anr) path)))) (same-uv (λ (d) (g d 'anr 'anl))))
				(named `(iand
					(iand
						(iand
							(Lsyl blm_sameThen (iand (Lsyl blm_sameLess (iand (Lsyl blr_tablesLess ,(nat-a 0)) ,(old 0 'anl 'anl))) (Lsyl blm_sameLess (iand (Lsyl blr_endsLess ,(nat-a 0)) ,(same-uv 0)))))
							(!! iald l (!! iald w (exp (exp
								,(stays (same-uv 2) `(Lsyl blr_secondNat (iand ,(nat-a 2) ,(on 'anl 'anr))) `(Lsyl blr_clearEnds_second (iand ,(nat-a 2) ,(on 'anl 'anr)))
									`(Lmpd anr (Lmpd ,(on 'anl 'anr) (Lsyl (!! eal w) (Lsyl (!! eal l) (Lsyl (!! blr_secondsAll l w) ,(old 2 'anl 'anr))))))))))))
						(!! iald l (exp (Lmpd (Lmpd anr (Lsyl (!! eal l) (Lsyl (!! blr_unnamedAll l) ,(old 1 'anr))))
							(exp ,(all (zip (λ (t load)
									(stays (same-uv 2) (cell-nat t (nat-a 2) (on 'anl 'anr)) `(Lsyl ,(called "blr_clearEnds_" (car t)) (iand ,(nat-a 2) ,(on 'anl 'anr))) load))
								tables (parts3 'anr))))))))
					(iand (iand ,(on 'anr 'anr 'anl) ,(on 'anr 'anr 'anr 'anl)) ,(on 'anr 'anr 'anr 'anr))))))

		# --The whole loop: the run goes on at `fill-order`, whatever else was in the arena
		(define behind-all (str "A. m (blr_nameless M m A -> blp_ok P L R bln_fill_order m (sxd_from1 (cgr_w mz (cgr_w " (number-text regs) " " others "))) b N)"))
		(define behind "blr_namesClear P L R M A Tv Ov N b")
		(def F blr_namesClear ((P L R M A Tv Ov N class) (b set) (dummy m set)) wff behind-all)
		(theorem F blr_namesClearAll ((P L R M A Tv Ov N class) (b set) (bound m set)) (str behind " -> " behind-all) (named 'Lid))
		(define rest (str "(pAdd " (number-text name-exit-steps) " N)"))
		(theorem F blr_nameEnd ((P L R M A Tv Ov N class) (b set) (bound c d l p u w x set) (hA "xSet A"))
			(str "(" given #") /\ " behind " -> blr_lapsGo P L R bln_clear_names (blr_naming M A) " others " " names-text " " rest " b")
			(let* ((g (on 'anl 'anl)) (has-n `(Lsyl (!! blr_namingOut c d ,(num names) xSetS) anr)))
				(named `(Lsyl (!! blr_lapsGoIs p) (!! iald p (exp
					(Lsyl (!! blr_nameExit_in u xSetS) (iand ,(now g (pth has-n 'anl 'anl) (of g 'anl 'anl 'anr)) (iand
						(!! iald u (exp (Lmpd (Lsyl (!! blr_nameLast l w x) (iand (iand ,(up1 (nat-of g)) ,(up1 has-n)) anr))
							(Lsyl (!! eal u) (Lsyl (!! blr_namesClearAll u) ,(on 'anl 'anl 'anr))))))
						,(needs exit-items
							(append (keyed-words g)
								(list (cons '(below Iv) `(iand ,(n names) (La1i ,(bkM-lt names more)))) (cons (list 'fact (list 'ltu 'Iv names)) `(Lsyl ordIrrefl ,(n names)))))))))))))))
		(theorem F pub blr_clearNames ((P L R M A Tv Ov N class) (b set) (bound c d i j m k u l w x p set) (hM "xSet M") (hA "xSet A"))
			(str "(" given #") /\ " behind " -> blp_ok P L R bln_clear_names M (sxd_from1 (cgr_w mz " others ")) b (pAdd (pMul " laps " blc_names) " rest ")")
			(named `(Lsyl (!! blr_laps c d i j m k w hM) (iand
				(iand (iand (iand ,(n names) (sylc pAddNat ,(n name-exit-steps) ,(on 'anl 'anl 'anl 'anr))) ,(n name-steps))
					(iand (Lsyl (!! blr_nameLaps c d i j m k u l w x hA) anl) (!! blr_nameEnd c d l p u w x hA)))
				(La1i (ax_mp tru (Lsyl (!! blr_namingIn c d ,(num 0) hM) (iand (iand blm_same0 (!! blr_secondsNone l w)) (!! blr_unnamedNone l)))))))))
))
