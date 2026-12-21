# The read-back of `ya-prove sx-prem` (prem.sh): whether the theorem mm0-c judged is the premises of MODULE:
#   ya-elab cmd/driver/prem-check.scm [--decoders] SPEC.mm0 CLAIM.mm0 ROOT MODULE B K [ARG...]
# SPEC's declarations must be CLAIM's and the shipped files' under ROOT ((cmd driver trust)), CLAIM's own the def
# sxp_mod and the theorem sxp_premises; sxp_mod's body, read back as zf1b's syntax (prem.scm's lit-func), must be
# the 1 datum of MODULE, and sxp_premises state the premises for it with B, K and the ARGs. With --decoders CLAIM's
# own are the theorems sxp_decMod, sxp_decArgs, sxp_decB, sxp_decK instead: the decoders take the SX terms of
# MODULE, the ARGs as a Seq, B and K to MODULE read back so, the ARGs' seq_cons list, B and K; then sxp_tyMod,
# sxp_tyArgs, sxp_tyB, sxp_tyK: those SX terms are a Module, a Seq of Nat and Nats. Independent of
# prem.scm and of the proof. Exit status 1 on any mismatch
(import (mm0 env) (cmd driver trust))

(define usage "usage: ya-elab cmd/driver/prem-check.scm [--decoders] SPEC.mm0 CLAIM.mm0 ROOT MODULE B K [ARG...]")

(define (say sys . parts)
	(write-stdout sys (string-append (string-concatenate (map (λ (x) (if (string? x) x (str x))) parts)) "\n")))

(define tags
	'((ws_tC32 . C32) (ws_tC64 . C64) (ws_tA32 . A32) (ws_tA64 . A64) (ws_tS32 . S32) (ws_tS64 . S64) (ws_tE32 . E32)
		(ws_tE64 . E64) (ws_tZ32 . Z32) (ws_tZ64 . Z64) (ws_tGet . Get) (ws_tSet . Set) (ws_tBlock . Block) (ws_tLoop . Loop)
		(ws_tBr . Br) (ws_tBrIf . BrIf) (ws_tCall . Call) (ws_tRet . Ret) (ws_tLoad . Load) (ws_tStore . Store) (ws_tSize . Size)))

(define dec-names '(sxp_decMod sxp_decArgs sxp_decB sxp_decK sxp_tyMod sxp_tyArgs sxp_tyB sxp_tyK))

(define (premises-own? ds)
	(and (= (length ds) 2)
		(let ((m (car ds)) (p (cadr ds)))
			(and (eq? (decl-kind m) 'def) (eq? (decl-name m) 'sxp_mod) (null? (caddr m)) (equal? (cadddr m) '(class ())) (null? (list-ref m 4))
				(eq? (decl-kind p) 'theorem) (eq? (decl-name p) 'sxp_premises)))))

(define (decoders-own? ds)
	(and (equal? (map decl-name ds) dec-names) (all (λ (d) (eq? (decl-kind d) 'theorem)) ds)))

# the SX term of a value datum, as `ya-prove sx` states its inputs
(define (sx-term d)
	(cond
		((eqv? d 0) '(sx_Z))
		((integer? d) (list (if (odd? d) 'sx_B1 'sx_B0) (sx-term (quotient d 2))))
		((symbol? d) (list (string->symbol (string-append "sx_" (symbol->string d)))))
		(else (cons (car (sx-term (car d))) (map sx-term (cdr d))))))
(define (num n) (if (= n 0) '(mz) (list (if (odd? n) 'Tb1 'Tb0) (num (quotient n 2)))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys))
			(decoders (and (pair? args) (equal? (car args) "--decoders")))
			(args (if decoders (cdr args) args)))
		(if (< (length args) 6)
			(begin (write-stderr sys (string-append usage "\n")) 2)
			(call/cc
				(λ (ret)
					(define (fail . parts) (apply say (cons sys (cons "sx-prem check: " parts))) (ret 1))
					(define (numeral s) (let ((n (string->number s 10))) (if (and n (integer? n) (>= n 0)) n (fail "not a numeral: " s))))
					(lets ((spec (list-ref args 0)) (claim (list-ref args 1)) (root (list-ref args 2)) (module (list-ref args 3))
							(b (numeral (list-ref args 4))) (k (numeral (list-ref args 5))) (ins (map numeral (list-tail args 6)))
							(decls (trusted-decls fs spec claim root (if decoders decoders-own? premises-own?)))
							(src (or (read-file-string fs module) (fail "cannot read " module)))
							(data (let ((r (read-ll src))) (if r (force-ll r) (fail module ": not read as data"))))
							(m (if (= (length data) 1) (car data) (fail module ": " (length data) " data, not 1"))))
						(if (string? decls) (fail decls))
						(define (only kind name)
							(let ((ds (filter (λ (d) (and (eq? (decl-kind d) kind) (eq? (decl-name d) name))) decls)))
								(if (= (length ds) 1) (car ds) (fail kind " " name ": " (length ds) " declarations, not 1"))))
						(define (bad what e) (fail "not " what ": " e))
						(define (number e)
							(cond
								((equal? e '(mz)) 0)
								((and (pair? e) (memq (car e) '(Tb0 Tb1)) (= (length e) 2))
									(let ((n (number (cadr e)))) (if (and (eq? (car e) 'Tb0) (= n 0)) (bad "a numeral" e) (+ (* 2 n) (if (eq? (car e) 'Tb1) 1 0)))))
								(else (bad "a numeral" e))))
						# a seq_cons list as SCons/SNil of f's
						(define (sseq e f)
							(cond
								((equal? e '(bytes_empty)) 'SNil)
								((and (pair? e) (eq? (car e) 'seq_cons) (= (length e) 3)) (list 'SCons (f (cadr e)) (sseq (caddr e) f)))
								(else (bad "a sequence" e))))
						(define (vt e) (cond ((equal? e '(mz)) 'I32) ((equal? e '(ms (mz))) 'I64) (else (bad "a value type" e))))
						(define (pair2 e) (if (and (pair? e) (eq? (car e) 'ws_pr) (= (length e) 3)) (cdr e) (bad "a pair" e)))
						(define (code e)
							(cond
								((equal? e '(mz)) 'CNil)
								((and (pair? e) (eq? (car e) 'ws_cons) (= (length e) 3)) (list 'CCons (instr (cadr e)) (code (caddr e))))
								(else (bad "a code" e))))
						(define (instr e)
							(if (not (and (pair? e) (eq? (car e) 'ws_inst) (= (length e) 3) (pair? (cadr e)) (null? (cdr (cadr e))) (assq (car (cadr e)) tags)))
								(bad "an instruction" e))
							(lets ((op (cdr (assq (car (cadr e)) tags))) (i (caddr e)))
								(case op
									((C32 C64 Get Set Br BrIf Call) (list op (number i)))
									((Load Store) (let ((p (pair2 i))) (list op (number (car p)) (number (cadr p)))))
									((Block Loop) (let ((p (pair2 i))) (list op (sseq (car p) vt) (code (cadr p)))))
									(else (if (equal? i '(mz)) op (bad "an immediate" e))))))
						(define (func e)
							(if (not (and (pair? e) (eq? (car e) 'ws_func) (= (length e) 6))) (bad "a function" e))
							(list 'Func (sseq (list-ref e 1) vt) (sseq (list-ref e 2) vt) (sseq (list-ref e 3) vt) (code (list-ref e 4)) (number (list-ref e 5))))
						(define (read-back body)
							(if (and (pair? body) (eq? (car body) 'ws_module) (= (length body) 4))
								(list 'Module (sseq (cadr body) func) (number (caddr body)) (sseq (cadddr body) number))
								(bad "a module" body)))
						(define (seq->list s) (if (eq? s 'SNil) '() (cons (cadr s) (seq->list (caddr s)))))
						(define (closed name)
							(let ((d (only 'theorem name)))
								(if (not (and (null? (caddr d)) (null? (cadddr d)))) (fail name " has binders or hypotheses"))
								(list-ref d 4)))
						(if decoders
							(lets ((dm (closed 'sxp_decMod))
									(want
										(list
											(cons 'sxp_decArgs
												(list 'wceq (list 'sxb_nats (sx-term (foldr (λ (a acc) (list 'SCons a acc)) 'SNil ins)))
													(foldr (λ (a acc) (list 'seq_cons (num a) acc)) '(bytes_empty) ins)))
											(cons 'sxp_decB (list 'wceq (list 'natv (sx-term b)) (num b)))
											(cons 'sxp_decK (list 'wceq (list 'natv (sx-term k)) (num k)))
											(cons 'sxp_tyMod (list 'sx_isc_Module (sx-term m)))
											(cons 'sxp_tyArgs (list 'sx_isc_Seq '(sxt_Nat) (sx-term (foldr (λ (a acc) (list 'SCons a acc)) 'SNil ins))))
											(cons 'sxp_tyB (list 'sx_isNat (sx-term b)))
											(cons 'sxp_tyK (list 'sx_isNat (sx-term k))))))
								(cond
									((not (and (pair? dm) (eq? (car dm) 'wceq) (= (length dm) 3) (equal? (cadr dm) (list 'sxb_mod (sx-term m)))))
										(fail "sxp_decMod is not the decoder on the module of " module ": " dm))
									((not (equal? (read-back (caddr dm)) m)) (fail "sxp_decMod does not decode to the module of " module))
									((find (λ (ne) (not (equal? (closed (car ne)) (cdr ne)))) want)
										=> (λ (ne) (fail (car ne) " does not state the inputs: " (closed (car ne)))))
									(else (say sys "sx-prem check: the decoders on " module ", B " b ", K " k ", arguments " ins) 0)))
							(lets ((p (only 'theorem 'sxp_premises))
									(premises
										(let ((M '(sxp_mod)))
											(list 'wa (list 'wa (list 'ws_valid M) (list 'fg_room M 'B (list 'r34_depth M)))
												(list 'wa (list 'fg_stk (list 'ws_params (list 'fe_fn M '(mz))) 'ARGS) (list 'paLT 'K '(u20)))))))
								# the statement, B K ARGS read back where premises has them
								(define (match e pat)
									(cond
										((eq? pat 'B) (list (cons 'B (number e))))
										((eq? pat 'K) (list (cons 'K (number e))))
										((eq? pat 'ARGS) (list (cons 'ARGS (seq->list (sseq e number)))))
										((and (pair? pat) (pair? e) (eq? (car pat) (car e)) (= (length pat) (length e)))
											(let loop ((es (cdr e)) (ps (cdr pat)) (acc '()))
												(if (null? es) acc (loop (cdr es) (cdr ps) (append acc (match (car es) (car ps)))))))
										((equal? e pat) '())
										(else (bad "the premises" (list-ref p 4)))))
								(cond
									((not (and (null? (caddr p)) (null? (cadddr p)))) (fail "sxp_premises has binders or hypotheses"))
									((not (equal? (read-back (list-ref (only 'def 'sxp_mod) 5)) m)) (fail "sxp_mod is not the module of " module))
									(else
										(let ((got (match (list-ref p 4) premises)))
											(cond
												((not (= (cdr (assq 'B got)) b)) (fail "sxp_premises is for the budget " (cdr (assq 'B got)) ", not " b))
												((not (= (cdr (assq 'K got)) k)) (fail "sxp_premises is for the table exponent " (cdr (assq 'K got)) ", not " k))
												((not (equal? (cdr (assq 'ARGS got)) ins)) (fail "sxp_premises is for the arguments " (cdr (assq 'ARGS got)) ", not " ins))
												(else (say sys "sx-prem check: sxp_premises for " module ", B " b ", K " k ", arguments " ins) 0)))))))))))))
