# Walks along blocks of code.scm with system calls, by walktac.scm of the collector and the rules of calls.scm
#
# FACTS has what the ops on the way need, by the name that they set: (X SET SUM) for add, sub, shl, shr and load, (X ANSWER P) for eq and ltu.
# The rest by its own name:
#   (X KEEPS BUF NAMES ON)  a read, write or mmap: KEEPS that the history is in the claim, BUF what the rule asks of the buffer or the size,
#                           NAMES the bound names of the rule. (ON GO) proves what follows, in the context with 2 facts more, or 1 for mmap:
#                           (GO LAYOUT HM FACTS) is the walk from there
#   (exit KEEPS ENDS NAME)  ENDS that the history NAME, with the exit, is in the claim
#   (jump OK)               OK that the run goes on in the next block
# The code of a branch that isn't taken needs none. A memory that changes before a call has to be walked by hand
(define-library (frontend lisp compiler top blocktac)
	(import (owl toplevel)
		(backend object proof tac)
		(only (backend object proof simtac) V)
		(only (backend baseline proof walk) bits-of)
		(only (backend collector proof walktac) walk enter code-set env-set env-at bv64)
		(only (backend baseline proof code) baseline-code))
	(export walk-calls)
	(begin
		(define calls '((bRead 0 lct_letRead) (bWrite 1 lct_letWrite) (bMmap 2 lct_letMmap)))
		(define (code-of hm k facts)
			(define (fact key) (let ((f (assoc key facts))) (if f (cdr f) '(#false #false))))
			(define (op x f)
				(let ((arg (λ (i) (list-ref f i))))
					(case (car f)
						((bConst) (if (< (arg 2) (expt 2 48)) (list 'num x (arg 2)) (list 'const x (num (arg 2)) `(La1i ,(bits-of 64 (arg 2))))))
						((bAdd) (append (list 'add x (arg 2) (arg 3)) (fact x)))
						((bSub) (append (list 'sub x (arg 2) (arg 3)) (fact x)))
						((bShl) (append (list 'shl x (arg 3) (arg 2)) (fact x)))
						((bLshr) (append (list 'shr x (arg 2) (arg 1)) (fact x)))
						((bEq) (append (list 'eq x (arg 1) (arg 2)) (fact x)))
						((bLtu) (append (list 'ltu x (arg 1) (arg 2)) (fact x)))
						((bLoad) (append (list 'load x (arg 1)) (fact x)))
						(else (error "walk-calls: no such op yet" f)))))
			# the let of X := the call F before the body K, as an end
			(define (call x f k)
				(lets ((n (list-ref (assq (car f) calls) 1)) (args (map num (cdr f))) (body (code-set (code-of hm k '()))))
					(define (goes env)
						(lets ((given (fact x)) (at (map (λ (a) (env-at env a)) (cdr f))) (buf (list-ref given 1))
								(go (λ (layout hm facts) (walk layout hm (cons (list x bv64 V) env) (code-of hm k facts)))))
							`(!! ,(list-ref (assq (car f) calls) 2) ,@(list-ref given 2) ,hm ,(env-set env) ,(num x) ,@args ,body ,@(map car at) ,(car given)
								,@(if (= n 2) (list `(iand ,(cdr (car at)) ,buf)) (list `(iand (iand ,(cdr (car at)) ,(cdr (cadr at))) ,(cdr (caddr at))) buf))
								,((list-ref given 3) go))))
					(list (list 'end (pS (num 5) (num x) (apply pS (append (list (num 4) (num n)) args)) body) goes))))
			(define (exit c)
				(list (list 'end (pS (num 4) (num 3) (num c))
					(λ (env) (lets ((given (fact 'exit)) (at (env-at env c)))
						`(!! lct_exit ,(caddr given) ,hm ,(env-set env) ,(num c) ,(car at) ,(car given) ,(cdr at) ,(cadr given)))))))
			(let go ((k k))
				(case (car k)
					((oLet) (let ((f (cadr (caddr k)))) (if (assq (car f) calls) (call (cadr k) f (cadddr k)) (cons (op (cadr k) f) (go (cadddr k))))))
					((oBranch) (list (list 'branch (cadr k) (car (fact (cadr k))) (go (caddr k)) (go (cadddr k)))))
					((oJump) (list (list 'jump (caddr k) (car (fact 'jump)) (num (cadr k)))))
					((oExit) (exit (cadr k)))
					(else (error "walk-calls: no such end yet" k)))))
		# `cgr_ok` of the block NAME, whose parameters have the sets HS; HAS proves that the program has it
		(define (walk-calls name layout hm hs has facts) (enter layout hm hs has same (code-of hm (cadddr (assoc name baseline-code)) facts)))))
