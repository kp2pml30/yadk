# The octets of a module (code.scm), in 1 pass: sections and functions behind their lengths. Numbers of 32 bits take 5 octets,
# constants of 64 bits 10 and locals 2, whatever they are

(define-library (backend wasm module)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select) (backend amd64-bootstrap image) (backend wasm code))
	(export sx-bw-module bw-file)
	(begin
		(define-sx sx-bw-module (sx-bw-code)
			# -- Numbers in LEB128, before the octets R

			# the lowest 7 bits of x, with more to come
			(define-fn (bw-7 (x Nat) (r (List Nat))) (List Nat) `(Cons ,(nat-add 128 (nat-low x 7)) ,r))
			(define-fn (bw-28 (x Nat) (r (List Nat))) (List Nat)
				(bw-7 x (bw-7 (nat-shr x 7) (bw-7 (nat-shr x 14) (bw-7 (nat-shr x 21) r)))))
			# x below 2^32 unsigned, or below 2^31 signed
			(define-fn (bw-32 (x Nat) (r (List Nat))) (List Nat) (bw-28 x `(Cons ,(nat-shr x 28) ,r)))
			# x below 2^64, signed: the last octet has bit 63 as its lowest 7
			(define-fn (bw-64 (x Nat) (r (List Nat))) (List Nat)
				(let ((y (nat-shr x 28)))
					(bw-28 x (bw-28 y (bw-7 (nat-shr y 28) `(Cons ,(match (nat-shr y 35) ('Z 0) (_ 127)) ,r))))))
			(define-fn (bw-local (x Nat) (r (List Nat))) (List Nat) (bw-7 x `(Cons ,(nat-shr x 7) ,r)))

			# -- The code

			# an access without alignment
			(define-fn (bw-access (o Nat) (i Nat) (r (List Nat))) (List Nat) `(Cons ,o ,(bw-32 0 (bw-32 i r))))
			# type n + 2 is that of a function of n parameters
			(define-fn (bw-ins (i WIns) (r (List Nat))) (List Nat)
				(match i
					(('wGet x) `(Cons #x20 ,(bw-local x r)))
					(('wSet x) `(Cons #x21 ,(bw-local x r)))
					(('wConst c) `(Cons #x42 ,(bw-64 c r)))
					(('wConst32 c) `(Cons #x41 ,(bw-32 c r)))
					('wAdd `(Cons #x7C ,r))
					('wSub `(Cons #x7D ,r))
					('wShl `(Cons #x86 ,r))
					('wShr `(Cons #x88 ,r))
					('wMul `(Cons #x7E ,r))
					('wDivu `(Cons #x80 ,r))
					('wRemu `(Cons #x82 ,r))
					('wAnd `(Cons #x83 ,r))
					('wOr `(Cons #x84 ,r))
					('wXor `(Cons #x85 ,r))
					('wSar `(Cons #x87 ,r))
					('wLts `(Cons #x53 ,r))
					('wDivs `(Cons #x7F ,r))
					('wRems `(Cons #x81 ,r))
					('wShl32 `(Cons #x74 ,r))
					('wShr32 `(Cons #x76 ,r))
					('wSar32 `(Cons #x75 ,r))
					('wLts32 `(Cons #x48 ,r))
					('wDivs32 `(Cons #x6D ,r))
					('wRems32 `(Cons #x6F ,r))
					('wEq `(Cons #x51 ,r))
					('wLtu `(Cons #x54 ,r))
					('wEqz32 `(Cons #x45 ,r))
					('wWrap `(Cons #xA7 ,r))
					('wExtend `(Cons #xAD ,r))
					('wLoad (bw-access #x29 0 r))
					('wLoad8 (bw-access #x31 0 r))
					('wStore (bw-access #x37 0 r))
					('wStore8 (bw-access #x3C 0 r))
					(('wLoad32 o) (bw-access #x28 o r))
					(('wStore32 o) (bw-access #x36 o r))
					('wGrow `(Cons #x40 ,(bw-32 0 r)))
					(('wCall f) `(Cons #x10 ,(bw-32 f r)))
					(('wTail f) `(Cons #x12 ,(bw-32 f r)))
					(('wTailInd n) `(Cons #x13 ,(bw-32 (nat-add 2 n) (bw-32 0 r))))))
			# up to the octet E, `end` or `else`
			(define-fn (bw-lines (is (List WIns)) (e Nat) (r (List Nat))) (List Nat)
				(match is ('Nil `(Cons ,e ,r)) (('Cons i s) (bw-ins i (bw-lines s e r)))))
			(define-fn (bw-code (c WCode) (e Nat) (r (List Nat))) (List Nat)
				(match c
					('wEnd `(Cons ,e ,r))
					(('wThen i k) (bw-ins i (bw-code k e r)))
					(('wIf a b k) `(Cons 4 (Cons #x40 ,(bw-lines a 5 (bw-lines b 11 (bw-code k e r))))))
					(('wFork u v) `(Cons 4 (Cons #x40 ,(list-append (bw-code u 5 'Nil) (bw-code v 11 `(Cons ,e ,r))))))))
			# octets C behind their number
			(define-fn (bw-sized (c (List Nat)) (r (List Nat))) (List Nat) (bw-32 (list-len c) (list-append c r)))
			(define-fn (bw-funcs (fs (List WFunc))) (List Nat)
				(match fs
					('Nil 'Nil)
					(('Cons ('wFunc n c) r) (bw-sized (bw-32 1 (bw-32 (nat-sub 4096 n) `(Cons #x7E ,(bw-code c 11 'Nil)))) (bw-funcs r)))))

			# -- The other sections

			# the types of 0 to n parameters, n the length of XS; before them those of fd_read and fd_write, and of proc_exit
			(define-fn (bw-i64s (xs (List Nat)) (r (List Nat))) (List Nat) (match xs ('Nil r) (('Cons _ s) `(Cons #x7E ,(bw-i64s s r)))))
			(define-fn (bw-types (xs (List Nat)) (r (List Nat))) (List Nat)
				(let ((k `(Cons #x60 ,(bw-32 (list-len xs) (bw-i64s xs (bw-32 0 r)))))) (match xs ('Nil k) (('Cons _ s) (bw-types s k)))))
			(define-fn (bw-all-types (xs (List Nat))) (List Nat)
				`(Cons #x60 ,(bw-32 4 `(Cons #x7F (Cons #x7F (Cons #x7F (Cons #x7F ,(bw-32 1
					`(Cons #x7F (Cons #x60 ,(bw-32 1 `(Cons #x7F ,(bw-32 0 (bw-types xs 'Nil))))))))))))))
			(define-fn (bw-types-of (fs (List WFunc))) (List Nat)
				(match fs ('Nil 'Nil) (('Cons ('wFunc n _) r) (bw-32 (nat-add 2 n) (bw-types-of r)))))
			(define-fn (bw-numbers (fs (List WFunc)) (l Nat)) (List Nat)
				(match fs ('Nil 'Nil) (('Cons _ r) (bw-32 l (bw-numbers r (nat-inc l))))))
			# a function of the module `wasi_snapshot_preview1`
			(define-fn (bw-import (s (List Nat)) (t Nat) (r (List Nat))) (List Nat)
				(bw-sized
					'(Cons #x77 (Cons #x61 (Cons #x73 (Cons #x69 (Cons #x5F (Cons #x73 (Cons #x6E (Cons #x61 (Cons #x70 (Cons #x73 (Cons #x68
						(Cons #x6F (Cons #x74 (Cons #x5F (Cons #x70 (Cons #x72 (Cons #x65 (Cons #x76 (Cons #x69 (Cons #x65 (Cons #x77 (Cons #x31
						Nil))))))))))))))))))))))
					(bw-sized s `(Cons 0 ,(bw-32 t r)))))
			(define-fn (bw-imports) (List Nat)
				# fd_read, fd_write, proc_exit
				(bw-import '(Cons #x66 (Cons #x64 (Cons #x5F (Cons #x72 (Cons #x65 (Cons #x61 (Cons #x64 Nil))))))) 0
					(bw-import '(Cons #x66 (Cons #x64 (Cons #x5F (Cons #x77 (Cons #x72 (Cons #x69 (Cons #x74 (Cons #x65 Nil)))))))) 0
						(bw-import
							'(Cons #x70 (Cons #x72 (Cons #x6F (Cons #x63 (Cons #x5F (Cons #x65 (Cons #x78 (Cons #x69 (Cons #x74 Nil)))))))))
							1 'Nil))))
			(define-fn (bw-exports) (List Nat)
				# memory, _start
				(bw-sized '(Cons #x6D (Cons #x65 (Cons #x6D (Cons #x6F (Cons #x72 (Cons #x79 Nil)))))) `(Cons 2
					,(bw-32 0 (bw-sized '(Cons #x5F (Cons #x73 (Cons #x74 (Cons #x61 (Cons #x72 (Cons #x74 Nil)))))) `(Cons 0 ,(bw-32 3 'Nil)))))))
			(define-fn (bw-section (i Nat) (c (List Nat)) (r (List Nat))) (List Nat) `(Cons ,i ,(bw-sized c r)))
			# the module of FS, whose functions have at most m parameters; its memory has 16 pages, its table 1 entry more than FS
			(define-fn (bw-octets (m Nat) (fs (List WFunc))) (List Nat)
				(let ((n (list-len fs)))
					`(Cons 0 (Cons #x61 (Cons #x73 (Cons #x6D (Cons 1 (Cons 0 (Cons 0 (Cons 0
						,(bw-section 1 (bw-32 (nat-add 3 m) (bw-all-types (list-rep m 0)))
						(bw-section 2 (bw-32 3 (bw-imports))
						(bw-section 3 (bw-32 n (bw-types-of fs))
						(bw-section 4 (bw-32 1 `(Cons #x70 (Cons 0 ,(bw-32 (nat-inc n) 'Nil))))
						(bw-section 5 (bw-32 1 `(Cons 0 ,(bw-32 16 'Nil)))
						(bw-section 7 (bw-32 2 (bw-exports))
						(bw-section 9 (bw-32 1 (bw-32 0 `(Cons #x41 ,(bw-32 1 `(Cons 11 ,(bw-32 n (bw-numbers fs 3)))))))
						(bw-section 10 (bw-32 n (bw-funcs fs)) 'Nil))))))))))))))))))
			# the octets, unless the module isn't valid, or there are too many for their number to have 32 bits
			(define-fn (bw-file (m Nat) (fs (List WFunc))) (Option (List Nat))
				(match (bw-valid m fs)
					('False 'None)
					('True (let ((o (bw-octets m fs))) (if (nat-lt (list-len o) #x100000000) `(Some ,o) 'None))))))))
