# The row `add` whole, for 2 operands in registers and a result of less than 64 bits: 1 walk from `sink-add` to `next`, through all that it calls
#
# The item at I is E := F + H, of T bits. The register 8 Dh + Dl is that of the entry Hd of the ring, at Qr, for X, which another block left there.
# F is in 8 Bh + Bl and H in 8 Ch + Cl; the places of E, F, H and X are at Qe, Qf, Qh and Qx, and the output goes on at O
(define-library (backend baseline proof add)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend baseline proof walk) le bits-of)
		(only (backend baseline proof common) field offset pre ok-goal contract)
		(prefix (only (backend baseline proof moves) F) backend/baseline/proof/moves:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/add"))
		(import-unit F backend/baseline/proof/moves:F)
		(define str string-append)
		(define same '(La1i mEqId))
		(define arena (offset "blc_size_arena"))
		(define (n k) (if (number? k) (number-text k) k))
		(define (hyp v) (string->symbol (str "h" (symbol->string v))))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x " /\\ " r ")") x)) #false xs))
		(define (sum c . terms)
			(let ((ts (map (λ (t) (if (= (car t) 1) (cadr t) (str "(pMul " (n (car t)) " " (cadr t) ")"))) terms)))
				(foldr (λ (x r) (if r (str "(pAdd " x " " r ")") x)) #false (if (and (= c 0) (pair? (cdr ts))) ts (cons (n c) ts)))))
		(define (lin c . terms) (cons 'lin (cons c (map (λ (t) (list (car t) (string->symbol (cadr t)))) terms))))
		# numbers below a limit
		(define limits '((Dh 2) (Dl 8) (Bh 2) (Bl 8) (Ch 2) (Cl 8) (X 4096) (Zx 65536) (T 64) (Tm 64) (J 256) (K 64) (Hd 12) (E 4096) (F 4096) (H 4096) (G 1099511627776) (Go 1099511627776)))
		(define bases '((I 48) (O 24) (Qr 8) (Qe 16) (Qf 16) (Qh 16) (Qx 16)))
		(define names '((Qe E) (Qf F) (Qh H) (Qx X)))
		# (BASE OFFSET VALUE TEXT)
		(define (what width gen) (list (list 'lin 1 (list 256 width) (list 65536 gen)) (sum 1 (list 256 (symbol->string width)) (list 65536 (symbol->string gen)))))
		(define (reg h l) (list (list 'lin 0 (list 8 h) (list 1 l)) (sum 0 (list 8 (symbol->string h)) (list 1 (symbol->string l)))))
		(define (plain v) (list v (symbol->string v)))
		(define loads
			(append
				(map (λ (x) (append (list (car x) (cadr x)) (plain (caddr x))))
					(list (list 'I (field "work_n") 'T) (list 'I (field "work_a") 'E) (list 'I (field "work_b") 'F) (list 'I (field "work_c") 'H)
						(list 'A (field "gen") 'G) (list 'A (field "head") 'Hd) (list 'A (field "open") 'Z) (list 'A (field "opens") 'Z)))
				(list
					(list 'A (field "item") '(at I 0) "I") (list 'A (field "pos") '(at O 0) "O")
					(list 'Qr 0 '(lin 0 (32768 Dh) (4096 Dl) (1 X)) (sum 0 '(32768 "Dh") '(4096 "Dl") '(1 "X")))
					(list 'Qx 0 '(lin 0 (1 Zx) (65536 Go)) (sum 0 '(1 "Zx") '(65536 "Go")))
					(append '(Qf 0) (what 'T 'G)) (append '(Qf 8) (reg 'Bh 'Bl)) (append '(Qh 0) (what 'J 'G)) (append '(Qh 8) (reg 'Ch 'Cl)))))
		(define (place-text b c) (if (= c 0) (symbol->string b) (str "(pAdd " (symbol->string b) " " (n c) ")")))
		(define (load-text m l) (str "mem_raw_loadRel " m " " (place-text (car l) (cadr l)) " u8 " (cadddr l)))
		(define aparts
			(append (list (list 'A (field "blocks") arena 'I 0 48) (list 'A 0 arena 'O 0 24) (list 'A 0 (field "ring") 'Qr 0 8) (list 'A (field "spare") arena 'Qr 0 8)
					(list 'I 0 48 'O 0 24) (list 'Qr 0 8 'O 0 24) (list 'Qe 0 16 'O 0 24) (list 'Qh 0 16 'O 0 24) (list 'Qr 0 8 'Qe 0 16))
				(map (λ (q) (list 'A 0 (field "places") (car q) 0 16)) names)))
		(define (span b from to) (str "(pAdd " (symbol->string b) " " (n from) ") (pAdd " (symbol->string b) " " (n to) ")"))
		# the only octets that change, each (BASE FROM TO)
		(define changed (list (list 'A (field "pos") (field "out-end")) (list 'A (field "head") (field "ring")) (list 'A (field "emit-label-frame")(field "args"))
			'(Qr 0 8) '(Qe 0 16) '(O 0 24)))
		(def F local bla_adds ((A O Qr Qe class)) class (foldr (λ (x r) (if r (str "(blm_and " x " " r ")") x)) #false (map (λ (s) (str "(blm_span " (apply span s) ")")) changed)))
		(define (allowed i) (let loop ((i i)) (let ((last? (= i (- (length changed) 1)))) (let go ((k i) (p (if last? '(blm_spanHas blm_addSet blm_addSet) '(blm_andLeft (blm_spanHas blm_addSet blm_addSet)))))
			(if (= k 0) p (go (- k 1) `(blm_andRight ,p)))))))
		# what is given, by key
		(define given
			(append
				(map (λ (l) (cons (car l) (str "(pNat " (symbol->string (car l)) #" /\ paLT " (symbol->string (car l)) " " (n (cadr l)) ")"))) limits)
				(map (λ (b) (cons (car b) (str "blm_area M " (symbol->string (car b)) " " (n (cadr b))))) bases)
				(map (λ (l) (cons (list 'load (car l) (cadr l)) (load-text "M" l))) loads)
				(map (λ (a) (cons a (str "blm_apart " (apply span (take a 3)) " " (apply span (drop a 3))))) aparts)
				(map (λ (q) (cons (list 'name (car q)) (str "cgr_sum (pAdd A blf_places) (pAdd mz (pMul u10 " (symbol->string (cadr q)) ")) " (symbol->string (car q))))) names)
				(list
					(cons 'entry "cgr_sum (pAdd A blf_ring) (pAdd mz (pMul u8 Hd)) Qr") (cons 'less "pAdd Tm u1 = T") (cons 'rest "pAdd K T = u40")
					(cons 'other "~ Go = G") (cons 'turn (str "~ Hd = " (n 11))))))
		(define (of key)
			(let loop ((gs given) (i 0)) (cond ((null? gs) (error "add: not given" key)) ((equal? (car (car gs)) key) (part i (length given) (pre))) (else (loop (cdr gs) (+ i 1))))))
		(define (small l) (let ((p (of (car l))) (k (cadr l)))
			(list (car l) (symbol->string (car l)) (hyp (car l)) `(Lsyl blm_bitsOf (Lsyl blo_smallWord (iand ,p (La1i (iani ,(bkM-nat k) ,(le k (expt 2 64))))))) k p)))
		(define (bits v) (cadddr (small (assq v limits))))

		# --The 3 instructions
		(theorem F bla_rrAdd ((U V S T class)) (str #"(pNat U /\ pNat V) /\ (pNat S /\ pNat T) -> " (sum (+ 72 768 (* 192 65536)) '(4 "U") (list (* 8 65536) "V") '(1 "S") '(65536 "T")) " = blo_rr (Tb1 u1) U V S T")
			(proof (by lia)))
		(def F local bla_code ((M O Dh Dl Bh Bl Ch Cl K class)) wff
			(str "(blm_low M O (Tb1 u1) (blo_rr " (n #x8B) #" Dh Dl Bh Bl) /\ blm_low M (pAdd O (Tb1 u1)) (Tb1 u1) (blo_rr (Tb1 u1) Dh Dl Ch Cl)) /\ "
				"(blm_low M (pAdd O " (n 6) #") u4 (blo_shift u4 Dh Dl K) /\ blm_low M (pAdd O " (n 10) ") u4 (blo_shift (Tb1 u2) Dh Dl K))"))
		(define (nats a b) `(iand ,(fst (of a)) ,(fst (of b))))
		(define ends
			(list (list 'A (field "pos") #false (str "(pAdd O " (n 14) ")")) (list 'A (field "head") #false (sum 1 '(1 "Hd")))
				(list 'Qr 0 #false (sum 0 '(32768 "Dh") '(4096 "Dl") '(1 "E"))) (list 'Qe 0 #false (cadr (what 'T 'G))) (list 'Qe 8 #false (cadr (reg 'Dh 'Dl)))))
		(def F local bla_added ((M A O Qr Qe Dh Dl E T G Hd class)) wff (conj (map (λ (l) (load-text "M" l)) ends)))
		(define F (congr-lemmas F '((bla_code 9 #t) (bla_added 11 #t))))
		(define vars (append (map car bases) (map car limits) '(Z)))
		(define F
			(contract F "bla_add" "sink-add" vars '() (ok-goal "next" '("A")) (conj (map cdr given))
				(list #"blm_same (bla_adds A O Qr Qe) M m /\ (bla_code m O Dh Dl Bh Bl Ch Cl K /\ bla_added m A O Qr Qe Dh Dl E T G Hd)"
					'(and (blm_same (bla_adds A O Qr Qe) M m) (and (bla_code m O Dh Dl Bh Bl Ch Cl K) (bla_added m A O Qr Qe Dh Dl E T G Hd)))
					(λ (ask)
						(define (low c len lemma nat) `(mpbid ,(congr 'congr_blm_low same same same `(Lsyl ,lemma ,((ask 'lift) nat))) ,((ask 'octets) 'O c len)))
						(define (shift lemma) (λ (c) (low c 4 lemma `(iand ,(fst (of 'Dh)) (iand ,(fst (of 'Dl)) ,(fst (of 'K)))))))
						`(iand ,(ask 'same) (iand
							(iand (iand ,(low 0 3 'blo_rrMov `(iand ,(nats 'Dh 'Dl) ,(nats 'Bh 'Bl))) ,(low 3 3 'bla_rrAdd `(iand ,(nats 'Dh 'Dl) ,(nats 'Ch 'Cl))))
								(iand ,((shift 'blo_shift4) 6) ,((shift 'blo_shift5) 10)))
							,(foldr (λ (l r) (let ((p ((ask 'load) (car l) (cadr l)))) (if r `(iand ,p ,r) p))) #false ends)))))
				(list
					(list 'params '((at A 0))) (list 'changes "(bla_adds A O Qr Qe)")
					(list 'through '("sink-add+112" "take" "evict" "evict+75" "evict+21" "take+13" "sink-add+106" "move" "move+60" "move+20" "sink-add+97" "alu" "alu+190" "alu+26"
						"sink-add+88" "narrow" "narrow+7" "sink-add+83" "given" "given+41" "assign" "assign+14" "given+36" "sink-add+78"))
					(list 'bases (map (λ (b) (list (car b) (symbol->string (car b)) (hyp (car b)) (cadr b) (of (car b)))) bases))
					(list 'values (append (map small limits) (list (list 'Z "Z" 'hZ `(Lsyl blm_loadBits ,(of (list 'load 'A (field "open"))))))))
					(list 'loads (map (λ (l) (list (car l) (cadr l) (caddr l) (of (list 'load (car l) (cadr l))))) loads))
					(list 'subs (zip (λ (s i) (append s (list `(La1i ,(allowed i))))) changed (iota 0 1 (length changed))))
					(list 'aparts (map (λ (a) (append a (list (of a)))) aparts))
					(list 'facts
						(append
							(map (λ (q) (list (list 'add (list 'at 'A (field "places")) (list 'lin 0 (list 16 (cadr q)))) (list 'at (car q) 0) (of (list 'name (car q))))) names)
							(map (λ (v) (list (list 'ltu v 4096) 'yes (snd (of v)))) '(E F H))
							(map (λ (v) (list (list 'eq v v) 'yes same)) '(T G Z))
							(list
								(list (list 'add (list 'at 'A (field "ring")) '(lin 0 (8 Hd))) '(at Qr 0) (of 'entry))
								(list '(sub T 1) 'Tm `(iand ,(of 'less) (iand ,(bits 'T) ,(bits 'Tm)))) (list '(ltu Tm 64) 'yes (snd (of 'Tm)))
								(list '(eq Go G) 'no (of 'other)) (list '(eq Hd 11) 'no (of 'turn)) (list '(ltu T 64) 'yes (snd (of 'T)))
								(list '(sub 64 T) 'K `(iand ,(of 'rest) (iand (La1i ,(bits-of 64 64)) ,(bits 'K)))))))
					(list 'octets '((O 0 3) (O 3 3) (O 6 4) (O 10 4))) (list 'keep (map (λ (l) (take l 2)) ends)))))
))
