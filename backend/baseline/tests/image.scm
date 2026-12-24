# `bl-image` in SX as an ELF, to compare: 4 octets on stdin, the number of a shape and that of its records, the lowest octet first. It makes
# the blocks itself, as those of shapes.scm, and its answer is the length of the image, so that no time goes into the output
# Usage: ya-elab -I . image.scm OUT

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src base) (backend amd64-baseline image) (backend object lower)
	(frontend sx source read) (only (frontend sx source eval) from-list) (frontend sx baseline stack) (bootstrap sx lang nat))

(define-sx shapes (sx-bl-image)
	(define-type Out (or ('ok (List Nat)) 'err))
	(define-fn (leave) BTerm '(bJump 1 Nil))
	(define-fn (op (s Nat)) BOp
		(match s
			(0 '(bConst 64 9223372036854775807)) (1 '(bAddr 1)) (2 '(bAdd 64 1 2)) (3 '(bEq 1 2)) (4 '(bZext 64 3)) (5 '(bTrunc 32 1))
			(6 '(bShl 64 3 1)) (7 '(bLoad 1 8)) (8 '(bRead 1 2 1)) (_ '(bMmap 1))))
	# N ops, for 64 names in turn
	(define-fn (ops (f BOp) (n Nat)) BTerm (match n ('Z (leave)) (_ `(bLet ,(nat-add 20 (nat-mod2k n 6)) ,f ,(ops f (nat-pred n))))))
	(define-fn (stores (n Nat)) BTerm (match n ('Z (leave)) (_ `(bDo (bStore 1 8 2) ,(stores (nat-pred n))))))
	# N arms: each in the 1st one of the last, the same with a comparison, or each in the 2nd one
	(define-fn (nested (n Nat)) BTerm (match n ('Z (leave)) (_ `(bBranch 1 ,(nested (nat-pred n)) ,(leave)))))
	(define-fn (compared (n Nat)) BTerm (match n ('Z (leave)) (_ `(bLet 20 (bEq 1 2) (bBranch 20 ,(compared (nat-pred n)) ,(leave))))))
	(define-fn (chain (n Nat)) BTerm (match n ('Z (leave)) (_ `(bBranch 1 ,(leave) ,(chain (nat-pred n))))))
	(define-fn (body (s Nat) (n Nat)) BTerm
		(match s
			(10 (stores n))
			(11 (nested (nat-half n)))
			(12 (compared (nat-half n)))
			(13 (chain (nat-half n)))
			(_ (ops (op s) n))))
	# N blocks with the parameters TS, each a jump to the next kind of block with the arguments XS
	(define-fn (jumps (ts (List BTy)) (xs (List Nat)) (n Nat)) (List BBlock)
		(match n ('Z 'Nil) (_ `(Cons (bBlock ,ts (bJump 1 ,xs)) ,(jumps ts xs (nat-pred n))))))
	(define-fn (turned) (List Nat) '(Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 (Cons 8 (Cons 9 (Cons 10 (Cons 11 (Cons 12 (Cons 1 Nil)))))))))))))
	(define-fn (made (s Nat) (n Nat)) (List BBlock)
		(match s
			(14 `(Cons (bBlock Nil (bLet 1 (bConst 64 7) (bExit 1))) ,(jumps '(Cons (bBv 64) Nil) '(Cons 1 Nil) (nat-half n))))
			(15 `(Cons (bBlock Nil (bLet 1 (bConst 64 7) (bExit 1))) ,(jumps (list-rep 12 '(bBv 64)) (turned) (nat-half n))))
			(_
				`(Cons (bBlock Nil (bJump 1 Nil))
					(Cons (bBlock Nil (bLet 1 (bConst 64 7) (bLet 2 (bConst 64 9) (bLet 3 (bConst 32 9) ,(body s n))))) Nil)))))
	(define-fn (octets (k Nat) (n Nat)) (List Nat) (match k ('Z 'Nil) (_ `(Cons ,(nat-mod2k n 8) ,(octets (nat-pred k) (nat-shr n 8))))))
	(define-fn (measured (l (List Nat))) Out
		(match l
			(('Cons s ('Cons a ('Cons b ('Cons c 'Nil))))
				(match (bl-image (made s (nat-add a (nat-shl (nat-add b (nat-shl c 8)) 8))))
					(('Some o) `(ok ,(octets 4 (list-len o))))
					('None 'err)))
			(_ 'err))))

(define (main sys)
	(define (some what x) (if (eq? x 'None) (error "image: refused by " what) (cadr x)))
	(lets ((blocks (some "the compiler" (sk-compile (sx-source-of shapes 'measured)))) (elf (some "the backend" (bl-image (some "the lowering" (ol-program blocks))))))
		(write-file (sys-fs sys) (cadr (command-line sys)) (map nat->number (from-list elf)))
		0))
