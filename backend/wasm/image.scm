# A program of the bottom subset to the octets of a WASM module that runs on WASIp1. Block l is function l + 5 with an i64 for each
# parameter and 1 more in front, and no results; every other name is a local, which makes 4096 in all. A jump is a tail call.
# Behind the 3 imports are `_start`, which enters block 0, and `hang`, which calls itself
# The memory starts with 16 pages that the program does not get, and the words of blocks are below their 2^20 octets, so an
# address is never the word of a block

(define-library (backend wasm image)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select) (backend amd64-bootstrap image) (backend wasm select))
	(export sx-bw-image bw-image)
	(begin
		(define-sx sx-bw-image (sx-bw-select)
			# -- The code

			(define-fn (bw-code (t BTerm) (r (List Nat))) (List Nat)
				(match t
					(('bLet x f k) (bw-op x f (bw-code k r)))
					(('bDo g m) (bw-op 0 g (bw-code m r)))
					(('bBranch c u v) (bw-low c (bw-if (bw-code u `(Cons 5 ,(bw-code v `(Cons 11 ,r)))))))
					(_ (bw-end t r))))
			# octets C behind their number
			(define-fn (bw-sized (c (List Nat)) (r (List Nat))) (List Nat) (bw-32 (list-len c) (list-append c r)))
			(define-fn (bw-section (i Nat) (c (List Nat)) (r (List Nat))) (List Nat) `(Cons ,i ,(bw-sized c r)))
			# a function of n parameters
			(define-fn (bw-func (n Nat) (c (List Nat)) (r (List Nat))) (List Nat)
				(bw-sized (bw-32 1 (bw-32 (nat-sub 4096 n) `(Cons #x7E ,c))) r))
			(define-fn (bw-funcs (bs (List BBlock))) (List Nat)
				(match bs
					('Nil 'Nil)
					(('Cons ('bBlock ts t) r) (bw-func (nat-inc (list-len ts)) (bw-code t '(Cons 11 Nil)) (bw-funcs r)))))

			# -- The other sections

			# the most parameters of a block or arguments of an indirect jump
			(define-fn (bw-max (x Nat) (y Nat)) Nat (if (nat-lt x y) y x))
			(define-fn (bw-most-in (t BTerm)) Nat
				(match t
					((or ('bLet _ _ k) ('bDo _ k)) (bw-most-in k))
					(('bBranch _ u v) (bw-max (bw-most-in u) (bw-most-in v)))
					(('bJumpInd _ ys) (list-len ys))
					((or ('bJump _ _) ('bExit _)) 0)))
			(define-fn (bw-most (bs (List BBlock))) Nat
				(match bs ('Nil 0) (('Cons ('bBlock ts t) r) (bw-max (list-len ts) (bw-max (bw-most-in t) (bw-most r))))))
			# the types of 0 to n parameters, n that of XS
			(define-fn (bw-i64s (xs (List Nat)) (r (List Nat))) (List Nat) (match xs ('Nil r) (('Cons _ s) `(Cons #x7E ,(bw-i64s s r)))))
			(define-fn (bw-types (xs (List Nat)) (r (List Nat))) (List Nat)
				(let ((k `(Cons #x60 ,(bw-32 (list-len xs) (bw-i64s xs (bw-32 0 r)))))) (match xs ('Nil k) (('Cons _ s) (bw-types s k)))))
			# before them those of fd_read and fd_write, and of proc_exit
			(define-fn (bw-all-types (xs (List Nat))) (List Nat)
				`(Cons #x60 ,(bw-32 4 `(Cons #x7F (Cons #x7F (Cons #x7F (Cons #x7F ,(bw-32 1
					`(Cons #x7F (Cons #x60 ,(bw-32 1 `(Cons #x7F ,(bw-32 0 (bw-types xs 'Nil))))))))))))))
			(define-fn (bw-block-types(bs (List BBlock)) (r (List Nat))) (List Nat)
				(match bs ('Nil r) (('Cons ('bBlock ts _) s) (bw-32 (nat-add 3 (list-len ts)) (bw-block-types s r)))))
			(define-fn (bw-numbers (bs (List BBlock)) (l Nat) (r (List Nat))) (List Nat)
				(match bs ('Nil r) (('Cons _ s) (bw-32 (bw-block-at l) (bw-numbers s (nat-inc l) r)))))
			(define-fn (bw-name (s (List Nat)) (r (List Nat))) (List Nat) (bw-sized s r))
			# a function of the module `wasi_snapshot_preview1`
			(define-fn (bw-import (s (List Nat)) (t Nat) (r (List Nat))) (List Nat)
				(bw-name
					'(Cons #x77 (Cons #x61 (Cons #x73 (Cons #x69 (Cons #x5F (Cons #x73 (Cons #x6E (Cons #x61 (Cons #x70 (Cons #x73 (Cons #x68
						(Cons #x6F (Cons #x74 (Cons #x5F (Cons #x70 (Cons #x72 (Cons #x65 (Cons #x76 (Cons #x69 (Cons #x65 (Cons #x77 (Cons #x31
						Nil))))))))))))))))))))))
					(bw-name s `(Cons 0 ,(bw-32 t r)))))
			(define-fn (bw-imports) (List Nat)
				# fd_read, fd_write, proc_exit
				(bw-import '(Cons #x66 (Cons #x64 (Cons #x5F (Cons #x72 (Cons #x65 (Cons #x61 (Cons #x64 Nil))))))) 0
					(bw-import '(Cons #x66 (Cons #x64 (Cons #x5F (Cons #x77 (Cons #x72 (Cons #x69 (Cons #x74 (Cons #x65 Nil)))))))) 0
						(bw-import
							'(Cons #x70 (Cons #x72 (Cons #x6F (Cons #x63 (Cons #x5F (Cons #x65 (Cons #x78 (Cons #x69 (Cons #x74 Nil)))))))))
							1 'Nil))))
			(define-fn (bw-exports) (List Nat)
				# memory, _start
				(bw-name '(Cons #x6D (Cons #x65 (Cons #x6D (Cons #x6F (Cons #x72 (Cons #x79 Nil)))))) `(Cons 2
					,(bw-32 0 (bw-name '(Cons #x5F (Cons #x73 (Cons #x74 (Cons #x61 (Cons #x72 (Cons #x74 Nil)))))) `(Cons 0 ,(bw-32 3 'Nil)))))))
			# the module of N blocks BS, whose functions have at most as many parameters as XS
			(define-fn (bw-module (bs (List BBlock)) (n Nat) (xs (List Nat))) (List Nat)
				`(Cons 0 (Cons #x61 (Cons #x73 (Cons #x6D (Cons 1 (Cons 0 (Cons 0 (Cons 0
					,(bw-section 1 (bw-32 (nat-add 3 (list-len xs)) (bw-all-types xs))
					(bw-section 2 (bw-32 3 (bw-imports))
					(bw-section 3 (bw-32 (nat-add 2 n) (bw-32 2 (bw-32 2 (bw-block-types bs 'Nil))))
					(bw-section 4 (bw-32 1 `(Cons #x70 (Cons 0 ,(bw-32 (nat-inc n) 'Nil))))
					(bw-section 5 (bw-32 1 `(Cons 0 ,(bw-32 16 'Nil)))
					(bw-section 7 (bw-32 2 (bw-exports))
					(bw-section 9 (bw-32 1 (bw-32 0 (bw-i32 1 `(Cons 11 ,(bw-32 n (bw-numbers bs 0 'Nil))))))
					(bw-section 10
						(bw-32 (nat-add 2 n) (bw-func 0 (bw-const 0 (bw-tail 5 '(Cons 11 Nil))) (bw-func 0 (bw-tail 4 '(Cons 11 Nil)) (bw-funcs bs))))
						'Nil)))))))))))))))))

			# -- What it takes: as the backend for amd64, but the ops of WASIp1 for those of Linux, as many arguments of a jump as
			# the block has parameters, and fewer than 1000 of them, as engines ask for

			# the number of parameters of each block + 1, by the bits of the block's number, the lowest first
			(define-type Arities (or 'noArity ('arity Nat Arities Arities)))
			(define-fn (bw-put-arity (m Arities) (l Nat) (n Nat)) Arities
				(match l
					('Z (match m ('noArity `(arity ,n noArity noArity)) (('arity _ a b) `(arity ,n ,a ,b))))
					(('B0 i)
						(match m
							('noArity `(arity 0 ,(bw-put-arity 'noArity i n) noArity))
							(('arity u c d) `(arity ,u ,(bw-put-arity c i n) ,d))))
					(('B1 j)
						(match m
							('noArity `(arity 0 noArity ,(bw-put-arity 'noArity j n)))
							(('arity v e f) `(arity ,v ,e ,(bw-put-arity f j n)))))))
			(define-fn (bw-arity (m Arities) (l Nat)) Nat
				(match m
					('noArity 0)
					(('arity n a b) (match l ('Z n) (('B0 i) (bw-arity a i)) (('B1 j) (bw-arity b j))))))
			(define-fn (bw-arities (bs (List BBlock)) (l Nat) (m Arities)) Arities
				(match bs
					('Nil m)
					(('Cons ('bBlock ts _) r) (bw-arities r (nat-inc l) (bw-put-arity m l (nat-inc (list-len ts)))))))
			(define-fn (bw-fits-op (f BOp) (n Nat) (e (List Bind))) Bool
				(match f
					((or ('bFdRead y z w) ('bFdWrite y z w)) (bool-and (ab-name y) (bool-and (ab-name z) (ab-name w))))
					((or ('bRead _ _ _) ('bWrite _ _ _)) 'False)
					(_ (ab-fits-op f n e))))
			(define-fn (bw-fits (t BTerm) (m Arities) (n Nat) (e (List Bind))) Bool
				(match t
					(('bLet x f k)
						(if (bool-and (ab-name x) (bw-fits-op f n e)) (bw-fits k m n `(Cons (bind ,x ,(ab-ty f e)) ,e)) 'False))
					(('bDo g i) (if (bw-fits-op g n e) (bw-fits i m n e) 'False))
					(('bBranch c u v) (if (ab-name c) (if (bw-fits u m n e) (bw-fits v m n e) 'False) 'False))
					(('bJump l xs) (bool-and (nat-eq (nat-inc (list-len xs)) (bw-arity m l)) (ab-names xs)))
					(('bJumpInd v ys) (bool-and (ab-name v) (bool-and (ab-names ys) (nat-lt (list-len ys) 1000))))
					(('bExit c) (ab-name c))))
			(define-fn (bw-fits-all (bs (List BBlock)) (m Arities) (n Nat)) Bool
				(match bs
					('Nil 'True)
					(('Cons ('bBlock ts t) r)
						(if (bool-and (nat-lt (list-len ts) 1000) (bw-fits t m n (ab-params ts 1))) (bw-fits-all r m n) 'False))))
			(define-fn (bw-image (bs (List BBlock))) (Option (List Nat))
				(let ((n (list-len bs)))
					(match (bool-and (bool-and (ab-start bs) (nat-lt n #xFFFFF)) (bw-fits-all bs (bw-arities bs 0 'noArity) n))
						('False 'None)
						('True
							(let ((o (bw-module bs n (list-rep (nat-inc (bw-most bs)) 0)))) (if (nat-lt (list-len o) #x100000000) `(Some ,o) 'None)))))))))
