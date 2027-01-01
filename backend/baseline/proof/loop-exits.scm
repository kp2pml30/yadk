# The octets of `exit`: the move of its operand, and then those of the system call, which are the same in each program
#
#   lc_octets_exit             the octets of the system call
#   lc_starts_exit             they are the first 7 of the word that `sink-exit` stores
#   lc_short_exit, lc_type_exit, lc_same_exit what `lc_ran_added` wants of them
#   lc_code_exit               `lc_exits` in the pieces of the 2 calls
(define-library (backend baseline proof loop-exits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (mm0 env) env-names)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (backend amd64-bootstrap proof sx lits) lit suc)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-emits) literal value-of)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (backend baseline proof loop-codes) F) backend/baseline/proof/loop-codes:))
	(export F syscall octets word)
	(begin
		(define F (unit "backend/baseline/proof/loop-exits"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F backend/baseline/proof/loop-codes:F)
		(define cat string-append)
		(define dec number->string)
		(define (nr n) (cat "#" (dec n)))
		(define (sym . s) (string->symbol (apply cat s)))
		(define (code x) (cat "sx_isList sxt_Ins " x))
		(define E0 "(sx_arg1 R)")
		(define seven (literal 7))

		# --Its octets
		(define numbers '(184 60 0 0 0 15 5))
		(define (list-of ns) (if (null? ns) "sx_Nil" (cat "(sx_Cons " (literal (car ns)) " " (list-of (cdr ns)) ")")))
		(define (list-term ns) (foldr (λ (n l) (list 'sx_Cons (lit n) l)) '(sx_Nil) ns))
		(define octets (list-of numbers))
		(define syscall (cat "(bl_low sx_Z (sx_iQuad " (literal 60) ") (ab_raw " (list-of '(15 5)) " sx_Nil))"))
		(define (number-of ns) (foldr (λ (n r) (+ n (* 256 r))) 0 ns))
		(define word (nr (number-of numbers)))
		(define (ends? s p) (let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s (- n m) n) p))))
		(define (options env)
			(let* ((names (map symbol->string (caddr (env-names env)))) (pick (λ (p) (map string->symbol (filter (λ (s) (ends? s p)) names)))))
				(list
					(cons 'intros
						(append '(sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el sx_isList_Nil sx_isList_Cons ws_prSet)
							(filter (λ (n) (equal? (substring (symbol->string n) 0 3) "sx_")) (pick "_set")) (pick "__rc_set") (pick "__rc_stepSet")))
					(cons 'rules (append '(ws_fstPr ws_sndPr) (pick "__rc_app")))
					(cons 'congs (append '(sx_indCong rec_appEqA) (pick "__rcEq")))
					'(ctors ws_pr))))
		(generate F
			(λ (env mutation)
				(map (λ (d) (cons 'local (cdr d)))
					(sx-eval-goals env 'lcxe
						(list (list 'lc_octets_exit (list 'ab_puts (list 'bl_low '(sx_Z) (list 'sx_iQuad (lit 60)) (list 'ab_raw (list-term '(15 5)) '(sx_Nil))) '(sx_noLabel) '(sx_Nil)) (list-term numbers)))
						(options env)))))

		# The step Tb: the number H is an octet
		(define (byte-steps t h)
			(define H (literal h))
			(define (tag s) (sym t s))
			(list
				(list (tag "v") (cat "natv " H " = " (nr h)) (value-of h)) (list (tag "l") (cat "paLT " (nr h) " #256") (bkM-lt h 256)) (list (tag "c") (cat "natv " H " = " (nr h) " → (paLT (natv " H ") #256 ↔ paLT " (nr h) " #256)") '(by congr))
				(list (tag "k") (cat "paLT (natv " H ") #256") (list 'by 'taut (tag "v") (tag "l") (tag "c"))) (list (tag "b") (cat H " ∈ abs_byte") (list 'ax_mp (tag "k") (list 'ax_mp (sxb-isnat h) 'abs_byteI)))))

		# The octets from the last one on
		(define (tails ns) (if (null? ns) '() (append (tails (cdr ns)) (list ns))))
		(define (start-theorem ns)
			(define n (length ns))
			(define h (car ns)) (define H (literal h))
			(define q (number-of (cdr ns))) (define x (number-of ns))
			(define (starts k v m ns) (cat "rl_starts " (nr k) " " (nr v) " " (nr m) " " (list-of ns)))
			(define last (if (= n 1) 'rl_starts_none (sym "lc_starts_exit_" (dec (- n 1)))))
			(define sum (cat "pAdd (pMul u100 " (nr q) ") "))
			(apply lemma
				(append (list (sym "lc_starts_exit_" (dec n)) 'local '() (starts (+ n 1) x n ns)) (append (byte-steps "a" h)
					(list
						(list 'e (cat (nr x) " = " sum (nr h)) '(by lia)) (list 'f (cat "natv " H " = " (nr h) " → " sum "(natv " H ") = " sum (nr h)) '(by congr)) (list 'g (cat (nr x) " = " sum "(natv " H ")") '(Teqtr e (Teqcom (ax_mp av f))))
						(list 'r (cat "((pNat " (nr n) " ∧ pNat " (nr q) ") ∧ (" H " ∈ abs_byte ∧ " (nr x) " = " sum "(natv " H "))) ∧ " (starts n q (- n 1) (cdr ns)) " → " (starts (+ n 1) x n ns)) (list 'rl_starts_1 (suc n) (suc (- n 1))))
						(list 'ax_mp (list 'iani (list 'iani (list 'iani (bkM-nat n) (bkM-nat q)) '(iani ab g)) last) 'r))))))
		(define (same x) (cat (code x) " ∧ (ws_isSet L ∧ ws_isSet K) → ab_puts " x " L sx_Nil = ab_puts " x " K sx_Nil"))
		(define moved (cat "(bl_mov " E0 " " seven " Y sx_Nil)"))
		(define whole (cat "(bl_mov " E0 " " seven " Y " syscall ")"))
		(define (app x y) (cat "(list_append " x " " y ")"))
		(define F (add-decls F (map start-theorem (tails numbers))))
		(define F
			(add-decls F
				(list
					(lemma 'lc_starts_exit 'local '() (cat "rl_starts u8 " word " #7 " octets) 'lc_starts_exit_7)
					(lemma 'lc_type_exit 'local '() (code syscall)
						(list 'q (cat "sx_iQuad " (literal 60) " ∈ sxt_Ins") (list 'ax_mp (list 'ax_mp (sxb-isnat 60) 'sx_isIns_iQuad) 'sx_isIns_el)) (list 'qi (cat "sx_isIns (sx_iQuad " (literal 60) ")") (list 'ax_mp (sxb-isnat 60) 'sx_isIns_iQuad))
						(list 'r (cat "sx_isList sxt_Nat " (list-of '(15 5))) (foldr (λ (n l) (list 'ax_mp l (list 'ax_mp (list 'ax_mp (sxb-isnat n) 'sx_isNat_el) 'sx_isList_Cons))) 'sx_isList_Nil '(15 5)))
						(list 'rr (code (cat "(ab_raw " (list-of '(15 5)) " sx_Nil)")) '(ax_mp sx_isList_Nil (ax_mp r ab_rawTy)))
						'(ax_mp rr (ax_mp qi (ax_mp sx_isNat_Z bl_lowTy))))
					(apply lemma
						(append (list 'lc_ins_exit 'local '() (cat "sx_isList abs_ins " syscall)) (append (byte-steps "a" 15) (append (byte-steps "b" 5)
							(list (list 'y (cat "sx_isList abs_byte " (list-of '(15 5))) '(ax_mp (ax_mp sx_isList_Nil (ax_mp bb sx_isList_Cons)) (ax_mp ab sx_isList_Cons))) (list 'w (cat "sx_iRaw " (list-of '(15 5)) " ∈ abs_ins") '(ax_mp y abs_insRaw))
								(list 'rr (cat "sx_isList abs_ins (ab_raw " (list-of '(15 5)) " sx_Nil)") '(ax_mp sx_isList_Nil (ax_mp w sx_isList_Cons))) (list 'q (cat "sx_iQuad " (literal 60) " ∈ abs_ins") (list 'ax_mp (sxb-isnat 60) 'abs_insQuad))
								(list 'lo (cat "sx_isNat sx_Z → sx_iQuad " (literal 60) " ∈ abs_ins → sx_isList abs_ins (ab_raw " (list-of '(15 5)) " sx_Nil) → sx_isList abs_ins " syscall) 'abl_lowIns) '(ax_mp rr (ax_mp q (ax_mp sx_isNat_Z lo))))))))
					(lemma 'lc_ins_exits 'local (list '(Q wff) '(R Y class) (list 'pl (cat "Q → sx_isPlaces " E0)) '(yn "Q → sx_isNat Y")) "Q → sx_isList abs_ins (lc_exits R Y)"
						(list 't (cat "sx_isPlaces " E0 " → sx_isNat " seven " → sx_isNat Y → sx_isList abs_ins " syscall " → sx_isList abs_ins (lc_exits R Y)") 'abl_movIns) (list 'n7 (cat "sx_isNat " seven) (sxb-isnat 7)) (list 'ic (cat "sx_isList abs_ins " syscall) 'lc_ins_exit) '(by taut t pl n7 yn ic))
					(lemma 'lc_same_exit 'local '((L K class)) (same syscall) '(lc_same_low (lc_same_raw lc_same_nil)))
					(lemma 'lc_short_exit 'local '() (cat "¬ paLT #16 (natv (list_len (ab_puts " syscall " sx_noLabel sx_Nil)))")
						(list 't (cat "sx_isList sxt_Nat " octets) (foldr (λ (n l) (list 'ax_mp l (list 'ax_mp (list 'ax_mp (sxb-isnat n) 'sx_isNat_el) 'sx_isList_Cons))) 'sx_isList_Nil numbers))
						(list 'f (cat "sx_isList sxt_Nat " octets " → ¬ paLT #16 (natv (list_len " octets "))")
							(cadr (foldr (λ (h r) (list (+ (car r) 1) (list 'ax_mp (cadr r) (list 'lc_few_cons (suc (car r)) (bkM-nat (car r)))))) (list 9 (list 'lc_few_nil (bkM-nat 9))) numbers)))
						(list 'c (cat "ab_puts " syscall " sx_noLabel sx_Nil = " octets " → (paLT #16 (natv (list_len (ab_puts " syscall " sx_noLabel sx_Nil))) ↔ paLT #16 (natv (list_len " octets ")))") '(by congr)) (list 'o (cat "ab_puts " syscall " sx_noLabel sx_Nil = " octets) 'lc_octets_exit) '(by taut t f c o))
					(lemma 'lc_code_exit 'local (list '(Q wff) '(R Y class) (list 'pl (cat "Q → sx_isPlaces " E0)) '(yn "Q → sx_isNat Y")) (cat "Q → lc_exits R Y = " (app (app "sx_Nil" moved) syscall))
						(list 'ty (cat "sx_isPlaces " E0 " → sx_isNat " seven " → sx_isNat Y → " (code "sx_Nil") " → " (code moved)) 'bl_movTy) (list 'n7 (cat "sx_isNat " seven) (sxb-isnat 7)) (list 'nl (code "sx_Nil") 'sx_isList_Nil) (list 'cm (cat "Q → " (code moved)) '(by taut ty n7 nl pl yn))
						(list 'f (cat (code moved) " ∧ ws_isSet " syscall " → " whole " = " (app moved syscall)) '(lc_front_mov lc_front_none)) (list 'fq (cat "Q → " whole " = " (app moved syscall)) '(Lsyl f (iand cm (La1i (ax_mp lc_type_exit sx_indSet)))))
						(list 'a (cat "Q → " (app "sx_Nil" moved) " = " moved) '(Lsyl abs_appNilT (Lsyl sx_indSet cm))) (list 'g (cat "Q → " (app (app "sx_Nil" moved) syscall) " = " (app moved syscall)) '(sylc list_appendEq a (La1i mEqId)))
						(list 'u (cat "lc_exits R Y = " whole) 'mEqId) '(mEqTrd (La1i u) (mEqTrd fq (opsSym g)))))))
		))
