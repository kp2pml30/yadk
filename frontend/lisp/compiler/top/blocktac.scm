# Walks along blocks of code.scm with system calls, by walktac.scm of the collector and the rules of calls.scm
#
# FACTS has what the ops on the way need, by the name that they set: (X SET SUM) for add, sub, shl, shr and load, (X ANSWER P) for eq and ltu.
# The rest by its own name:
#   (X KEEPS BUF NAMES ON)  a read, write or mmap: KEEPS that the history is in the claim, BUF what the rule asks of the buffer or the size,
#                           NAMES the bound names of the rule. (ON GO) proves what follows, in the context with 2 facts more, or 1 for mmap:
#                           (GO LAYOUT HM FACTS) is the walk from there
#   (exit KEEPS ENDS NAME)  ENDS that the history NAME, with the exit, is in the claim
#   (jump OK)               OK that the run goes on in the next block
#   (store SET REL)         the only store on the way, SET that the memory behind it is a set, REL that it is that of the store
# The code of a branch that isn't taken needs none
(define-library (frontend lisp compiler top blocktac)
	(import (owl toplevel)
		(backend object proof tac)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend object proof simtac) V mps)
		(only (backend baseline proof walk) bits-of)
		(only (backend collector proof walktac) walk enter code-set env-set env-at bv64)
		(only (backend baseline proof code) baseline-code))
	(export walk-calls)
	(begin
		(define calls '((bRead 0 lct_letRead) (bWrite 1 lct_letWrite) (bMmap 2 lct_letMmap)))
		(define (code-of layout hm k facts)
			(define (fact key) (let ((f (assoc key facts))) (if f (cdr f) '(#false #false))))
			(define (op x f)
				(let ((arg (λ (i) (list-ref f i))))
					(case (car f)
						((bConst) (if (< (arg 2) (expt 2 48)) (list 'num x (arg 2)) (list 'const x (num (arg 2)) `(La1i ,(bits-of 64 (arg 2))))))
						((bAdd) (append (list 'add x (arg 2) (arg 3)) (fact x)))
						((bSub) (append (list 'sub x (arg 2) (arg 3)) (fact x)))
						((bEq) (append (list 'eq x (arg 1) (arg 2)) (fact x)))
						((bLtu) (append (list 'ltu x (arg 1) (arg 2)) (fact x)))
						((bLoad) (append (list 'load x (arg 1)) (fact x)))
						(else (error "walk-calls: no such op yet" f)))))
			# the let of X := the call F before the body K, as an end
			(define (call hm x f k)
				(lets ((n (list-ref (assq (car f) calls) 1)) (args (map num (cdr f))) (body (code-set (code-of layout hm k '()))))
					(define (goes env)
						(lets ((given (fact x)) (at (map (λ (a) (env-at env a)) (cdr f))) (buf (list-ref given 1))
								(go (λ (layout hm facts) (walk layout hm (cons (list x bv64 V) env) (code-of layout hm k facts)))))
							`(!! ,(list-ref (assq (car f) calls) 2) ,@(list-ref given 2) ,hm ,(env-set env) ,(num x) ,@args ,body ,@(map car at) ,(car given)
								,@(if (= n 2) (list `(iand ,(cdr (car at)) ,buf)) (list `(iand (iand ,(cdr (car at)) ,(cdr (cadr at))) ,(cdr (caddr at))) buf))
								,((list-ref given 3) go))))
					(list (list 'end (pS (num 5) (num x) (apply pS (append (list (num 4) (num n)) args)) body) goes))))
			# the same of a shift, KIND 6 to the left or 7, by any number of bits
			(define (shift hm x kind lemma k a rest)
				(lets ((op (pS (num 1) (num kind) (num k) (num a))) (body (code-set (code-of layout hm rest '()))))
					(define (goes env)
						(lets ((given (fact x)) (at (env-at env a)))
							(mps `(cgr_let ,hm ,(env-set env) ,(num x) ,op ,body ,bv64 ,(car given))
								`(iand ,layout ,(mps `(,lemma ,(num a) ,(num k) ,(car at) ,(car given) ,(bkM-nat (expt 2 k)) ,(string->symbol (string-append "blm_pow" (number->string k)))) (cdr at) (cadr given)))
								(walk layout hm (cons (list x bv64 (car given)) env) (code-of layout hm rest facts)))))
					(list (list 'end (pS (num 5) (num x) op body) goes))))
			(define (exit hm c)
				(list (list 'end (pS (num 4) (num 3) (num c))
					(λ (env) (lets ((given (fact 'exit)) (at (env-at env c)))
						`(!! lct_exit ,(caddr given) ,hm ,(env-set env) ,(num c) ,(car at) ,(car given) ,(cdr at) ,(cadr given)))))))
			(let go ((hm hm) (k k))
				(case (car k)
					((oLet) (let ((x (cadr k)) (f (cadr (caddr k))) (rest (cadddr k)))
						(cond
							((assq (car f) calls) (call hm x f rest))
							((eq? (car f) 'bShl) (shift hm x 6 'cgr_doesShl (caddr f) (cadddr f) rest))
							((eq? (car f) 'bLshr) (shift hm x 7 'cgr_doesShr (cadr f) (caddr f) rest))
							(else (cons (op x f) (go hm rest))))))
					((oDo) (let ((f (cadr (cadr k))) (given (fact 'store)))
						(if (and (eq? (car f) 'bStore) (= (caddr f) 8)) 0 (error "walk-calls: no store of 8 octets" f))
						(cons (append (list 'store (cadr f) (cadddr f)) given) (go (car given) (caddr k)))))
					((oBranch) (list (list 'branch (cadr k) (car (fact (cadr k))) (go hm (caddr k)) (go hm (cadddr k)))))
					((oJump) (list (list 'jump (caddr k) (car (fact 'jump)) (num (cadr k)))))
					((oExit) (exit hm (cadr k)))
					(else (error "walk-calls: no such end yet" k)))))
		# `cgr_ok` of the block NAME, whose parameters have the sets HS; HAS proves that the program has it
		(define (walk-calls name layout hm hs has facts) (enter layout hm hs has same (code-of layout hm (cadddr (assoc name baseline-code)) facts)))))
