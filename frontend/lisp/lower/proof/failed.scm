# The block `io-failed`, and a constant that a block gives to the continuation
(define-library (frontend lisp lower proof failed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY look run-let)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof tests) stores const-let put)
		(prefix (only (frontend lisp lower proof tests) F) frontend/lisp/lower/proof/tests:))
	(export F constant-let symbol-set two-set pair-set NIL ERR)
	(begin
		(define F (unit "frontend/lisp/lower/proof/failed"))
		(import-unit F frontend/lisp/lower/proof/tests:F)
		(define V 'xSetS)

		# -- The constants

		(define NIL (pS (num 0) (num 0)))
		(define (pair-set a b) (pS (num 2) a b))
		(define (symbol-set name) (pS (num 10) (foldr (λ (c r) (pair-set (pS (num 8) (num c)) r)) NIL (string->list name))))
		(define (two-set a b) (pair-set a (pair-set b NIL)))
		(define ERR (two-set (symbol-set "Err") (symbol-set "io")))

		# the let K of the slot of `rt` with the constant that SET proves to be a set and IN to be there. The new fact D + 1 has the
		# object, NAME, and that it stands for the constant
		(define (constant-let k d name set world in env go)
			(let ((f (caddr k)) (d1 (+ d 1)) (i (cdr in)))
				(uses (list name) `(Lsyl (!! lzInPart ,name) (Lsyl (lzConstantAt ,(num i) ,set) (iand ,(world d) ,((car in) d))))
					(run-let k ANY
						`(Lsyl (lz_opSlot ,(num (cadr f)) ,(num (caddr f)) ,(num i))
							(iand (iand ,(stores d1) (Lsyl anl (Lsyl lzWorldE ,(world d1)))) (iand (iand ,(look (env d1) (cadr f)) ,(look (env d1) (caddr f))) ,(fst 'anr))))
						(go (cadddr k) (put (cadr k) (pS ANY V) env) d1)))))

		# -- `io-failed`

		(define given #"(lz_hasRuntime P /\ lz_linked Y C L) /\ ((lz_world U Y C L H M z /\ lz_cont Y C H k c) /\ (skv_is G u1 (pr yo_any k) /\ skv_is G u2 (pr yo_any z))) -> lz_goes U I T P Y C L H M G lzb_43 (lm_rt (lm_one lp_errIo) c)")
		(theorem F lzIoFailed ((U I T P Y C L H M G class) (k c z set) (bound g a set)) given
			(let*
				((part (λ path (λ (d) (apply pth (cons (up d) path))))) (world (part 'anr 'anl 'anl)) (cont (part 'anr 'anl 'anr))
					(env0 (λ (d) (list (list 1 ((part 'anr 'anr 'anl) d) #false) (list 2 ((part 'anr 'anr 'anr) d) #false))))
					(slot (part 'anl 'anr 'anr 'anr 'anr 'anr 'anl)))
				`(!! iald g (skr_sets
					,(const-let (body-of 43) 1 64 7 env0 (λ (k env)
						(constant-let k 1 'a ERR world (cons slot 7) env (λ (k env d)
							(all-of '(g) `(Lsyl (lz_toReturn ,(num 4) ,(num 1) ,(num 2) ,V ,V ,V ,ERR ,V)
								(iand ,((part 'anl 'anl) d) (iand (iand ,(world d) (iand ,(snd 'anr) ,(cont d)))
									(iand (iand ,(look (env d) 4) ,(look (env d) 1)) ,(look (env d) 2))))))))))))))
		(theorem F pub lz_ioFailed ((U I T P Y C L H M G class) (k c z set)) given (named '(!! lzIoFailed q1 q2)))
))
