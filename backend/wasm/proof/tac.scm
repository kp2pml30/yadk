# Pieces of proof terms for the units of the WASM backend
(define-library (backend wasm proof tac)
	(import (owl toplevel) (only (backend object proof tac) up at pth pS ne))
	(export ex alts into item rest first eqs same tuple-eq parts-eq nth alone V Z set-of tag-ne tag-clash tag-payload on-op on-code on-store on-stack on-locals
		on-labels on-calls fetched)
	(begin
		# The goal A /\ P -> Q keeps the fact A and only the part of P in use, as the parts of a definition share their names
		(define (with fact) `(Lmpd anr (Lsyl ,fact anl)))
		(define (ex xs k) (with `(Lcom12 ,(foldr (λ (x k) `(!! eex ,x ,k)) `(Lcom12 (exp ,k)) xs))))
		(define (alts . ks) (with (fold (λ (a b) `(eord ,a (exp ,b))) `(exp ,(car ks)) (cdr ks))))
		(define (into p k) `(Lsyl ,k (iand anl ,p)))
		# such a K for the goal P -> Q
		(define (alone k) `(Lsyl ,k (iand (La1i tru) Lid)))
		# part I of the K parts of P
		(define (item p i k) (cond ((= k 1) p) ((= i (- k 1)) `(Lsyl anr ,p)) (else (item `(Lsyl anl ,p) i (- k 1)))))
		(define rest (pth 'anr 'anr))
		(define first (pth 'anr 'anl))
		# the equalities that a `congr_` lemma asks for
		(define (eqs . es) (let ((r (reverse es))) (fold (λ (t e) `(iand ,e ,t)) (car r) (cdr r))))
		(define same '(La1i mEqId))
		(define (tuple-eq . es) (let ((r (reverse es))) (fold (λ (t e) `(sylc xPairEq ,e ,t)) (car r) (cdr r))))
		# from the equality E of the tuples with the parts LS and RS, in sets, those of the parts
		(define (parts-eq e ls rs)
			(if (null? (cdr ls)) (list e)
				(let ((both `(xInjD ,(car ls) ,(apply pS (cdr ls)) ,(car rs) ,(apply pS (cdr rs)) ,e)))
					(cons `(Lsyl anl ,both) (parts-eq `(Lsyl anr ,both) (cdr ls) (cdr rs))))))
		(define (nth l i) (if (= i 0) (car l) (nth (cdr l) (- i 1))))

		(define V 'xSetS)
		(define Z '(xSetN pZeroNat))
		# The tags of the model, as terms
		(define (val t) (cond ((symbol? t) (cdr (assq t '((mz . 0) (u1 . 1) (u2 . 2) (u4 . 4) (u8 . 8)))))
			((eq? (car t) 'ms) (+ 1 (val (cadr t)))) ((eq? (car t) 'Tb0) (* 2 (val (cadr t)))) (else (+ 1 (* 2 (val (cadr t)))))))
		(define (nat-of t) (cond ((symbol? t) (cdr (assq t '((mz . pZeroNat) (u1 . tu1) (u2 . tu2) (u4 . tu4) (u8 . tu8)))))
			((eq? (car t) 'ms) `(pSuccNat ,(nat-of (cadr t)))) ((eq? (car t) 'Tb0) `(gd0 ,(nat-of (cadr t)))) (else `(gd1 ,(nat-of (cadr t))))))
		(define (set-of t) `(xSetN ,(nat-of t)))
		# a tag is a binary numeral; `ms` occurs only before a power of 2
		(define (numeral-of t) (cond ((symbol? t) 'mEqId)
			((eq? (car t) 'ms) `(Tsucb0 ,(cdr (assq (cadr t) '((u2 . tu1) (u4 . tu2) (u8 . tu4))))))
			((eq? (car t) 'Tb0) `(Tb0eq ,(numeral-of (cadr t)))) (else `(Tb1eq ,(numeral-of (cadr t))))))
		(define (tag-ne s t) `(bwd_neBy ,(numeral-of s) ,(numeral-of t) ,(ne (val s) (val t))))
		# `O` is by FACT the instruction of the family F with the tag S and the payload X, and by P that of T and Y
		(define (inner f fact s x p t y)
			`(Lsyl anr (xInjD ,(set-of f) (xSetP ,(set-of s) ,x) ,(set-of f) (xSetP ,(set-of t) ,y) (mEqTrd (opsSym ,fact) ,p))))
		(define (tag-clash f fact s x p t y) `(xTag ,(set-of s) ,(set-of t) ,(tag-ne s t) ,same ,(inner f fact s x p t y)))
		(define (tag-payload f fact s x p y) `(Lsyl anr (xInjD ,(set-of s) ,x ,(set-of s) ,y ,(inner f fact s x p s y))))

		# The parts of `bwd_on` at the path ON are sets
		(define (on-op on) (pth on 'anr 'anl 'anl 'anl))
		(define (on-code on) `(Lsyl ws_seqSet ,(pth on 'anr 'anl 'anl 'anr)))
		(define (on-store on) (pth on 'anr 'anl 'anr 'anl))
		(define (on-stack on) (pth on 'anr 'anl 'anr 'anr))
		(define (on-locals on) (pth on 'anr 'anr 'anl 'anl))
		(define (on-labels on) (pth on 'anr 'anr 'anl 'anr))
		(define (on-calls on) (pth on 'anr 'anr 'anr))
		# A step from its fetch, which K takes; behind it the names are 1 the instruction, 2 the store, 3 the code, 4 the operands,
		# 5 the locals, 6 the labels and 7 the calls
		(define (fetched on k)
			(let ((put (λ (x i part p) `(!! bwd_putD ,x (Lsyl ,(part on) ,(up i)) ,p))))
				(put 'i 0 on-op (put 'g 1 on-store (put 'k 2 on-code (put 'v 3 on-stack (put 'l 4 on-locals (put 'b 5 on-labels (put 'r 6 on-calls
					(k `(mpbird (Lsyl congr_w32_fetch ,(eqs same (at 7 1) (at 7 2) (at 7 3) (at 7 4) (at 7 5) (at 7 6) (at 7 7)))
						(Lsyl (Lsyl bwd_onFetchI ,on) ,(up 7)))))))))))))))
