# bootstrap/sx-compiler/src/fe against the old R3.1.3 defs: each SX value, decoded, equals the old def evaluated on the decoded
# arguments (oracle.scm). ya-elab -I work -I . -I elab/tests/sx elab/tests/sx/fe.scm prints each failure and a
# summary

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src fe wasm) (bootstrap sx-compiler src fe tmpl)
	(bootstrap sx-compiler src fe front) (bootstrap sx-compiler src fe walk) (bootstrap sx-compiler src top data) (oracle))

(define wasm "model/wasm/")

# the R3.1.3 closure the frontend reads; the last 5 hold the octet example, its defs copied from branch
# byte-example `affa97f`
(define sources
	(append
		(map (λ (f) (string-append wasm f ".scm")) '("core/syntax" "control/ctrl" "run/host" "validation/validation" "data/data"))
		'("model/yair/word.scm" "model/yair/irDefs.scm" "frontend/wasm/instr/defs.scm" "frontend/wasm/instr/mem.scm"
			"e2e/defs.scm" "frontend/wasm/module/defs.scm" "e2e/dataDefs.scm")
		(map (λ (f) (string-append wasm f ".scm")) '("test/numbers" "test/tests" "example/program"))
		'("frontend/wasm/module/xmemDefs.scm" "elab/tests/sx/data/ex-defs.scm")))

(define (n x) (number->nat x))

(define r-ret '(CCons Ret CNil))
(define r-br `(CCons (Br ,(n 3)) (CCons A64 CNil)))
(define r-bd `(CCons (C64 ,(n 21)) CNil))

(define (seq . xs) (fold (λ (acc x) (list 'SCons x acc)) 'SNil (reverse xs)))
(define (code . is) (fold (λ (acc i) (list 'CCons i acc)) 'CNil (reverse is)))

# every instruction, immediates distinct where they can be
(define instrs
	(list `(C32 ,(n 4294967295)) `(C32 ,(n 6)) `(C64 ,(n 18446744073709551617)) 'A32 'A64 'S32 'S64 'E32 'E64 'Z32 'Z64
		`(Get ,(n 2)) `(Set ,(n 3)) `(Block ,(seq 'I32 'I64) ,r-bd) `(Loop ,(seq 'I64) ,(code 'A32)) `(Block SNil CNil)
		`(Br ,(n 0)) `(Br ,(n 1)) `(Br ,(n 4)) `(BrIf ,(n 0)) `(BrIf ,(n 2)) `(Call ,(n 0)) `(Call ,(n 1)) `(Call ,(n 5))
		'Ret `(Load ,(n 0) ,(n 7)) `(Load ,(n 1) ,(n 18446744073709551619)) `(Store ,(n 0) ,(n 9))
		`(Store ,(n 0) ,(n 18446744073709551616)) 'Size))

(define f-a `(Func ,(seq 'I32 'I64) ,(seq 'I32) ,(seq 'I64 'I64 'I32) ,(code `(Get ,(n 0)) 'Ret) ,(n 3)))
(define f-b `(Func SNil SNil SNil CNil ,(n 0)))
(define m-two `(Module ,(seq f-a f-b) ,(n 2) ,(seq (n 1) (n 2) (n 255))))
# memory of 2^66 octets: the memory size is no 64-bit literal
(define m-huge `(Module ,(seq f-b) ,(n 1125899906842624) SNil))

# the octet example `ex_mod` of work/R3.1.3/ex (branch byte-example)
(define ex-body
	(code `(C32 ,(n 0)) `(C32 ,(n 683)) `(Store ,(n 0) ,(n 0)) `(C32 ,(n 0)) `(Load ,(n 0) ,(n 0)) `(C32 ,(n 171)) 'S32
		`(Load ,(n 0) ,(n 65535)) `(Load ,(n 0) ,(n 1)) `(C32 ,(n 1)) 'S32 `(Load ,(n 0) ,(n 65535))))
(define ex-mod `(Module ,(seq `(Func ,(seq 'I32) ,(seq 'I32) SNil ,ex-body ,(n 2))) ,(n 1) ,(seq (n 0) (n 1))))

# control flow: nested block and loop, br and br_if out of them, a recursive call, a missing callee
(define flow-body
	(code `(Block ,(seq 'I32) ,(code `(Loop SNil ,(code `(Get ,(n 0)) `(BrIf ,(n 1)) `(Br ,(n 0)))) `(C32 ,(n 1)) `(Br ,(n 0))))
		`(Call ,(n 0)) `(Call ,(n 7)) 'E32 'Ret))
(define m-flow
	`(Module ,(seq `(Func ,(seq 'I32) ,(seq 'I32) ,(seq 'I64) ,flow-body ,(n 4)) f-b) ,(n 1) ,(seq (n 9))))
(define m-none `(Module SNil ,(n 1) SNil))
# 2 octets of data, no page: the data does not fit; no data, no page: it does
(define m-unfit `(Module ,(seq f-b) ,(n 0) ,(seq (n 1) (n 2))))
(define m-empty `(Module ,(seq f-b) ,(n 0) SNil))
# function 0 takes an i64
(define m-i64 `(Module ,(seq `(Func ,(seq 'I64 'I32) SNil SNil CNil ,(n 0))) ,(n 0) SNil))

(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))

# (NAME GOT EXPECTED) ...
(define (checks defs)
	(define (old t) (old-eval defs t))
	# SX value V against the old term T
	(define (same name v t) (list (list name (old (to-old v)) (old t))))
	(define (call name f old-name . args) (same name (apply f args) (cons old-name (map to-old args))))
	(append
		# constants
		(append-map
			(λ (c) (same (symbol->string (cadr c)) ((car c)) (cadr c)))
			(list (list ir-n1 'ir_n1) (list ir-n2 'ir_n2) (list ir-n3 'ir_n3) (list ir-n4 'ir_n4) (list ir-n5 'ir_n5)
				(list ir-n6 'ir_n6) (list ir-n7 'ir_n7) (list ir-n8 'ir_n8) (list ir-n9 'ir_n9) (list ir-n10 'ir_n10)
				(list ir-n11 'ir_n11) (list ir-n12 'ir_n12) (list ir-n13 'ir_n13) (list ir-n14 'ir_n14)
				(list fe-i14 'fe_i14) (list fe-i15 'fe_i15) (list fe-i16 'fe_i16) (list fe-i17 'fe_i17) (list fe-i18 'fe_i18)
				(list fe-i19 'fe_i19) (list fe-i20 'fe_i20) (list fe-i21 'fe_i21) (list fe-i22 'fe_i22) (list fe-i23 'fe_i23)
				(list fe-S0 'fe_S0) (list fe-sZf 'fe_sZf) (list fe-sCp 'fe_sCp) (list fe-hOS 'fe_hOS) (list fe-hK 'fe_hK)
				(list fe-hN 'fe_hN) (list fe-hB 'fe_hB) (list fe-hF 'fe_hF) (list fe-hU 'fe_hU) (list fe-hC1 'fe_hC1)
				(list fe-hC2 'fe_hC2) (list fe-hBT 'fe_hBT) (list fe-hM 'fe_hM) (list fe-aEntry 'fe_aEntry)
				(list fe-aZf 'fe_aZf) (list fe-aCp 'fe_aCp) (list fe-aRet 'fe_aRet) (list fe-cInvoke 'fe_cInvoke)
				(list fe-cRet 'fe_cRet) (list fe-tRet 'fe_tRet) (list fe-tBr0 'fe_tBr0) (list fe-tEnd 'fe_tEnd)
				(list fe-tTrap 'fe_tTrap) (list fe-tZf 'fe_tZf) (list fe-tCp 'fe_tCp) (list fe-tHRet 'fe_tHRet)
				(list fe-tInvoke 'fe_tInvoke) (list r34-z0 'r34_z0)))
		# templates with holes, each argument distinct
		(call "fe_brCode" fe-brCode 'fe_brCode (n 3) r-ret)
		(call "fe_tConst" fe-tConst 'fe_tConst (n 5) r-ret)
		(call "fe_tGet" fe-tGet 'fe_tGet (n 5) r-ret)
		(call "fe_tSet" fe-tSet 'fe_tSet (n 5) r-ret)
		(call "fe_tAdd" fe-tAdd 'fe_tAdd r-ret)
		(call "fe_tSub" fe-tSub 'fe_tSub r-ret)
		(call "fe_tEq" fe-tEq 'fe_tEq (n 5) r-ret)
		(call "fe_tEqz" fe-tEqz 'fe_tEqz (n 5) r-ret)
		(call "fe_tBlock" fe-tBlock 'fe_tBlock (n 5) (n 7) r-bd r-ret)
		(call "fe_tBrIf" fe-tBrIf 'fe_tBrIf r-ret r-br)
		(call "fe_tBrUp" fe-tBrUp 'fe_tBrUp r-br)
		# 6 arguments, past `apply`
		(same "fe_tCall" (fe-tCall (n 5) (n 7) (n 9) (n 11) r-bd r-ret)
			(list 'fe_tCall 5 7 9 11 (to-old r-bd) (to-old r-ret)))
		(call "fe_tLoad" fe-tLoad 'fe_tLoad (n 5) (n 7) r-ret)
		(call "fe_tStore" fe-tStore 'fe_tStore (n 5) (n 7) r-ret)
		# helpers
		(append-map
			(λ (v) (append (call "fe_l32" fe-l32 'fe_l32 (n v)) (call "fe_lit" fe-lit 'fe_lit (n v))))
			'(0 1 4294967295 18446744073709551615 18446744073709551616 18446744073709551617))
		(append-map
			(λ (m)
				(append (call "fe_hz" fe-hz 'fe_hz m)
					(append-map (λ (i) (call "fe_tCallOf" fe-tCallOf 'fe_tCallOf m (n i) r-ret)) '(0 1 2))))
			(list m-two m-huge m-none))
		(append-map (λ (m) (append-map (λ (i) (call "fe_hval" fe-hval 'fe_hval m (n i))) '(0 1 2 3 70000)))
			(list `(Module ,(seq f-b) ,(n 1) ,(seq (n 4) (n 0) (n 77))) m-unfit m-empty))
		# dispatch and successors on every instruction, alone and before a rest
		(append-map
			(λ (c)
				(append
					(append-map (λ (m) (call "fe_tmpl" fe-tmpl 'fe_tmpl m c)) (list m-two m-huge))
					(call "r34_s1" r34-s1 'r34_s1 c)
					(call "r34_s2" r34-s2 'r34_s2 c)
					(call "r34_s3" r34-s3 'r34_s3 c)
					(call "r34_s4" r34-s4 'r34_s4 c)
					(call "r34_push" r34-push 'r34_push c `(pair ,r-ret nil))
					(call "r34_blk" r34-blk 'r34_blk m-two c)))
			(cons 'CNil (append (map (λ (i) (code i)) instrs) (map (λ (i) (list 'CCons i r-br)) instrs))))
		# the traversal
		(append-map
			(λ (m)
				(let ((b (r34-blocks m)))
					(cons (list "r34-blocks stops" (car* b) 'Some) (same "r34_blocks" b (list 'r34_blocks (to-old m))))))
			(list ex-mod m-flow m-two m-none m-unfit m-empty m-huge))
		# the data of an invocation
		(append-map (λ (t) (append (call "fg_word" fg-word 'fg_word t (n 3)) (call "fg_word" fg-word 'fg_word t (n 0))))
			'(I32 I64))
		(append-map
			(λ (tn) (call "r34_tab" r34-tab 'r34_tab (n (car tn)) `(wordV ,(n 7)) '(wordV Z) (n (cadr tn))))
			'((0 0) (0 3) (2 3) (3 3) (5 3) (1 0)))
		(call "r34_tab" r34-tab 'r34_tab (n 1) '(codeV (vHelper cz)) '(codeV (vCode CNil)) (n 2))
		(append-map
			(λ (m) (append-map (λ (a) (call "r34_arg" r34-arg 'r34_arg m a)) (list 'SNil (seq (n 5)) (seq (n 5) (n 6)))))
			(list m-two m-i64 m-none m-empty))
		(call "r34_row" r34-row 'r34_row (ir-n3) '(tWord w64) (n 1) `(wordV ,(n 9)) '(wordV Z) (n 2))
		(append-map
			(λ (c) (apply (λ (m a b k) (call "r34_tabs" r34-tabs 'r34_tabs m a b k)) c))
			(list (list ex-mod (seq (n 1)) (n 9) (n 5)) (list m-two 'SNil (n 0) (n 0)) (list m-i64 (seq (n 5) (n 6)) (n 3) (n 1))
				(list m-none (seq (n 4294967295)) (n 18446744073709551615) (n 2))))
		# `r34_mem` through the heap of `r34_data`: handle, `fe_hz M`, `r34_hmax` and the octets' graph
		(append-map
			(λ (m) (same "r34_mem" `(heap cz ,(fe-hz m) ,(r34-hmax) ,(r34-mem m))
				(list 'ir_pair 'cz (list 'ir_pair (list 'fe_hz (to-old m)) (list 'ir_pair 'r34_hmax (list 'r34_mem (to-old m)))))))
			(list ex-mod m-flow m-unfit m-empty m-huge m-two `(Module ,(seq f-b) ,(n 1) ,(seq (n 4) (n 0) (n 77)))))
		# 1 page, 65537 data octets: the data does not fit, no octets
		(let ((m `(Module ,(seq f-b) ,(n 1) ,(fold (λ (acc _) (list 'SCons (n 3) acc)) 'SNil (iota 0 1 65537)))))
			(list (list "r34_mem unfit length" (nat->number (list-len (r34-mem m))) 0)))
		(append-map
			(λ (c) (apply (λ (m a b k) (call "r34_data" r34-data 'r34_data m a b k)) c))
			(list (list ex-mod (seq (n 1)) (n 9) (n 5)) (list m-flow 'SNil (n 2) (n 1)) (list m-unfit (seq (n 1)) (n 1) (n 0))
				(list m-huge (seq (n 1)) (n 1) (n 0))))
		(same "ex_mod" ex-mod 'ex_mod)))

# the first subterms where A and B differ, outermost first
(define (diff a b)
	(if (and (pair? a) (pair? b) (= (length a) (length b)))
		(let loop ((as a) (bs b))
			(cond
				((null? as) #f)
				((equal? (car as) (car bs)) (loop (cdr as) (cdr bs)))
				(else (or (diff (car as) (car bs)) (list (car as) (car bs))))))
		(list a b)))

(define (main sys)
	(lets ((defs (old-defs (sys-fs sys) sources)) (cs (checks defs)))
		(let loop ((cs cs) (failed 0) (count 0))
			(if (null? cs)
				(begin
					(write-stdout sys
						(string-append "sx-fe: " (number->string count 10) " tests, " (number->string failed 10) " failed\n"))
					(if (= failed 0) 0 1))
				(let* ((c (car cs)) (ok (equal? (cadr c) (caddr c))))
					(if (not ok)
						(write-stdout sys
							(let ((d (diff (cadr c) (caddr c))))
								(string-append "FAIL " (car c) ": got " (list->string (render (car d) '())) "\n  expected "
									(list->string (render (cadr d) '())) "\n"))))
					(loop (cdr cs) (if ok failed (+ failed 1)) (+ count 1)))))))
