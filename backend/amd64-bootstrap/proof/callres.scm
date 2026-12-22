# The result of the bottom's step of read or write with the event of the ELF's syscall is the ELF's rax
(define-library (backend amd64-bootstrap proof callres)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-bootstrap proof callbot) F) backend/amd64-bootstrap/proof/callbot:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/callres"))
		(import-unit F backend/amd64-bootstrap/proof/callbot:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (str . xs) (fold string-append "" xs))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# CTX -> E. VS M -> E. VS Q by K at CTX /\ M
		(define (under vs k) (foldr (λ (v e) `(!! eximd ,v ,e)) `(exp ,k) vs))
		# H at hypotheses H1 .. Hn, each a proof in the context
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		(define (inj a b c d e) `(xInjD ,a ,b ,c ,d ,e))
		(define s2 '(xSetP xSetS xSetS))
		(define s3 `(xSetP xSetS ,s2))
		# the event of read and write, and its result
		(theorem F abp_scEvR ((K F B L R N E class) (bound d set)) #"linux_amd64_readRel K F B L R N E -> E. d E = linux_amd64_readEvent F L R d"
			'(Lsyl (!! eex w @ !! eximi d @ Lsyl anl anr) anr))
		(theorem F abp_scEvW ((K F B L R E class))
			#"linux_amd64_writeRel K F B L R E -> xSet (bytes_slice K B L) /\ E = linux_amd64_writeEvent F (bytes_slice K B L) R"
			'(iand (Lsyl abp_scSliceSet anl) (Lsyl anl anr)))
		(theorem F abp_scSameR ((K B N K2 B2 N2 E class) (f l r f2 l2 r2 set))
			#"linux_amd64_readRel K f B l r N E -> linux_amd64_readRel K2 f2 B2 l2 r2 N2 E -> r = r2"
			(let* ((s4 `(xSetP xSetS ,s3))
					(e1 (inj 'abp_mzSet s4 'abp_mzSet s4 `(mEqTrd (opsSym ,(at 3 2)) ,(at 3 3))))
					(e2 (inj 'xSetS s3 'xSetS s3 (snd e1)))
					(e3 (inj 'xSetS s2 'xSetS s2 (snd e2))))
				`(exp (Lmpd (Lsyl (!! abp_scEvR d1) anl) ,(cases '(d1)
					`(Lmpd (Lsyl (!! abp_scEvR d2) ,(at 2 1)) ,(cases '(d2) (fst (inj 'xSetS 'xSetS 'xSetS 'xSetS (snd e3))))))))))
		(theorem F abp_scSameW ((K B K2 B2 E class) (f l r f2 l2 r2 set))
			#"linux_amd64_writeRel K f B l r E -> linux_amd64_writeRel K2 f2 B2 l2 r2 E -> r = r2"
			(let* ((ev (λ (p y) `(mEqTrd ,(snd `(Lsyl abp_scEvW ,p)) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 (opsSym ,y)))))))
					(n1 `(xSetN ,(bkM-nat 1)))
					(e1 (inj n1 s3 n1 s3 `(mEqTrd (opsSym ,(ev (up 3) (at 3 2))) ,(ev (at 3 1) (at 3 3)))))
					(e2 (inj 'xSetS s2 'xSetS s2 (snd e1))))
				`(exp (!! opsUse y1 ,(fst '(Lsyl abp_scEvW anl)) (!! opsUse y2 ,(fst `(Lsyl abp_scEvW ,(at 2 1)))
					,(snd (inj 'xSetS 'xSetS 'xSetS 'xSetS (snd e2))))))))
		# the ELF's syscall as `readRel` or `writeRel`
		(theorem F abp_scCallR ((N W M K0 F B L S K2 E class) (bound k set))
			#"abp_scCall N W M K0 F B L mz S K2 E -> E. k linux_amd64_readRel k F B L (x_reg S x_rax) K2 E"
			(let ((r (snd 'anl)))
				`(!! eex r @ !! eximi k @ mpbid (Lsyl abp_scRrC (iand ,(fst r) (iand ,(fst (snd r)) ,same)))
					,(snd (app 'abp_sysRead (snd (snd r)) (fst 'anr))))))
		(theorem F abp_scCallW ((N W M K0 F B L S K2 E class) (bound k set))
			#"abp_scCall N W M K0 F B L u1 S K2 E -> E. k linux_amd64_writeRel k F B L (x_reg S x_rax) E"
			(let ((r (snd 'anl)))
				`(!! eex r @ !! eximi k @ mpbid (Lsyl abp_scWwC (iand ,(fst r) (iand ,(fst (snd r)) ,same)))
					,(fst (snd (app 'abp_sysWrite (snd (snd r)) (fst 'anr)))))))
		(define (stmt read)
			(str "abp_scCall N W m k xf xa xn " (if read "mz" "u1") " s m2 e -> mem_raw_readable m xa xn -> yb_bits (pMul u8 u8) xn -> "
				"pr (yb_state m g (yb_let x (linux_amd64_" (if read "read" "write") " f a n) j)) (pr e b) e. yb_step P L -> "
				"E. rr E. n2 (rr = x_reg s x_rax /\\ b = yb_state n2 (yb_set g x (pr (yb_bv u40) rr)) j)"))
		(define (pf read)
			(let* ((rset `(Lsyl abpD_natSet ,(fst (snd (fst (snd (snd (app 'abp_scAfter (up 3) (if read `(orld ,same) `(orrd ,same)) (at 3 1) (at 3 2)))))))))
					# 4 rax named, 5 the pair of the step, 6 the ELF's relation, 7 the bottom's step
					(end (λ (d)
						(let* ((pe (inj 'xSetS 'xSetS 'xSetS '(abp_scStateSet xSetS xSetS xSetS xSetS)
									`(mEqTrd (opsSym ,(at d 5)) ,(fst (at d 7)))))
								(regs `(iand (iand ,same ,same) (iand ,same (opsSym ,(at d 4)))))
								(elf (if read
									`(mpbid (Lsyl abp_scRnC (iand ,same ,(fst pe))) (mpbid (Lsyl abp_scRrC ,regs) ,(at d 6)))
									`(mpbid (Lsyl abp_scWnC ,(fst pe)) (mpbid (Lsyl abp_scWwC ,regs) ,(at d 6)))))
								(eq (app (if read 'abp_scSameR 'abp_scSameW) elf (snd (snd (at d 7))))))
							`(iand (mEqTrd (opsSym ,eq) ,(at d 4)) ,(if (= d 7) (snd pe) `(mEqTrd ,(snd pe) (Lsyl abp_letYsC (iand (opsSym anr) ,same))))))))
					(out (if read (under '(rr n2) `(imp ,(cases '(e2) (end 7))))
						(under '(rr) `(imp ,(cases '(e2) `(!! xPut n2 xSetS ,(end 8)))))))
					(step `(sylc xElL (Lsyl xEq2 (opsSym ,(at 6 5))) ,(at 6 3))))
				(exps 3 `(!! opsUse v ,rset (!! opsUse t (La1i ,s2) (Lmpd (Lsyl (!! ,(if read 'abp_scCallR 'abp_scCallW) k0) ,(up 5))
					,(cases '(k0) `(Lmpd (Lsyl ,(if read '(!! abp_scStepR x1 p1 c1 rr n2 e2) '(!! abp_scStepW x1 p1 c1 rr e2)) ,step) ,(cases '(x1 p1 c1) `(imp ,out))))))))))
		(theorem F pub abp_scResR ((P L N W class) (m g x j f a n k xf xa xn s m2 e b set) (bound rr n2 set)) (stmt #t) (pf #t))
		(theorem F pub abp_scResW ((P L N W class) (m g x j f a n k xf xa xn s m2 e b set) (bound rr n2 set)) (stmt #f) (pf #f))))
