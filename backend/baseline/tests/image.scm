# `bl-image` in SX as an ELF, to compare: 2 octets on stdin, a shape and the power of 2 of its records; it makes the blocks itself, and
# its answer is the length of the image, so that no time goes into the output
# Usage: ya-elab -I . image.scm OUT

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src base) (backend amd64-baseline image) (backend object lower)
	(frontend sx source read) (only (frontend sx source eval) from-list) (frontend sx baseline stack) (bootstrap sx lang nat))

(define-sx shapes (sx-bl-image)
	(define-type Out (or ('ok (List Nat)) 'err))
	(define-fn (turned) (List Nat) '(Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 (Cons 8 (Cons 9 (Cons 10 (Cons 11 (Cons 12 (Cons 1 Nil)))))))))))))
	# N additions, of 64 names in turn
	(define-fn (adds (n Nat)) BTerm (match n ('Z '(bJump 1 Nil)) (_ `(bLet ,(nat-add 20 (nat-mod2k n 6)) (bAdd 64 1 2) ,(adds (nat-pred n))))))
	# N arms in arms
	(define-fn (nested (n Nat)) BTerm (match n ('Z '(bJump 1 Nil)) (_ `(bBranch 1 ,(nested (nat-pred n)) (bJump 1 Nil)))))
	# N blocks of 12 parameters, each at the place before in the next
	(define-fn (jumps (n Nat)) (List BBlock)
		(match n ('Z 'Nil) (_ `(Cons (bBlock ,(list-rep 12 '(bBv 64)) (bJump 1 ,(turned))) ,(jumps (nat-pred n))))))
	(define-fn (body (t BTerm)) (List BBlock) `(Cons (bBlock Nil (bLet 1 (bConst 64 7) (bLet 2 (bConst 64 9) (bJump 1 Nil)))) (Cons (bBlock Nil ,t) Nil)))
	(define-fn (made (s Nat) (n Nat)) (List BBlock)
		(match s
			(0 (body `(bLet 1 (bConst 64 7) (bLet 2 (bConst 64 9) ,(adds n)))))
			(1 (body `(bLet 1 (bConst 64 7) ,(nested n))))
			(_ `(Cons (bBlock Nil (bLet 1 (bConst 64 7) (bExit 1))) ,(jumps n)))))
	(define-fn (octets (k Nat) (n Nat)) (List Nat) (match k ('Z 'Nil) (_ `(Cons ,(nat-mod2k n 8) ,(octets (nat-pred k) (nat-shr n 8))))))
	# shapes from 128 on only make the blocks
	(define-fn (measured (l (List Nat))) Out
		(match l
			(('Cons s ('Cons k 'Nil))
				(if (nat-lt s 128)
					(match (bl-image (made s (nat-shl 1 k))) (('Some o) `(ok ,(octets 4 (list-len o)))) ('None 'err))
					`(ok ,(octets 4 (list-len (made (nat-sub s 128) (nat-shl 1 k)))))))
			(_ 'err))))

(define (main sys)
	(define (some what x) (if (eq? x 'None) (error "image: refused by " what) (cadr x)))
	(lets ((blocks (some "the compiler" (sk-compile (sx-source-of shapes 'measured)))) (elf (some "the backend" (bl-image (some "the lowering" (ol-program blocks))))))
		(write-file (sys-fs sys) (cadr (command-line sys)) (map nat->number (from-list elf)))
		0))
