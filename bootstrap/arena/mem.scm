# The arena and the stack of frames in memory: the only code of the lowering that reads or writes it. Cells are 64-bit
# words in 1 table, the arena from cell 0 up to hp, the stack from sp to its end; a second table holds the code values of
# the return points, which a frame names by their number. Code is a list of instructions and the levels of its values:
# value l of n is index n - 1 - l

(define-library (bootstrap arena mem)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (model yair sx))
	(export sx-ar-mem ar-word ar-sig ar-ix ar-room ar-write ar-reads ar-read ar-back ar-abort ar-wrap ar-tables)
	(begin
		(define-sx sx-ar-mem (sx-yair-sx)
			# an operation, an effect, or a jump to `lAbort` if a (bv 1) is 1
			(define-type Ins (or ('iOp (Op Lab) (IrList Idx)) ('iEff Eff (IrList Idx)) ('iAbortIf Idx)))
			(define-fn (idx-dbl (i Idx)) Idx (match i ('cz 'cz) (('s j) `(s (s ,(idx-dbl j))))))
			(define-fn (nat-idx (n Nat)) Idx
				(match n ('Z 'cz) (('B0 m) (idx-dbl (nat-idx m))) (('B1 m) `(s ,(idx-dbl (nat-idx m))))))
			(define-fn (ar-ix (n Nat) (l Nat)) Idx (nat-idx (nat-pred (nat-sub n l))))
			(define-fn (ar-ix2 (n Nat) (l Nat) (m Nat)) (IrList Idx) `(pair ,(ar-ix n l) (pair ,(ar-ix n m) nil)))
			(define-fn (ar-word) Ty '(tWord w64))
			# the signature of a return point: the result, then sp and hp
			(define-fn (ar-sig) (IrList Ty) '(pair (tWord w64) (pair (tWord w64) (pair (tWord w64) nil))))
			(define-fn (ar-cells) Ins '(iOp (fTable cz (tWord w64)) nil))

			# abort unless k cells are free between hp and sp; hp + k is value n + 1 and k value n, of 3
			(define-fn (ar-room (n Nat) (hp Nat) (sp Nat) (k Nat)) (List Ins)
				`(Cons (iOp (fConst64 ,k) nil)
					(Cons (iOp fAdd64 ,(ar-ix2 (nat-inc n) hp n))
						(Cons (iOp fLtU64 ,(ar-ix2 (nat-add n 2) sp (nat-inc n))) (Cons (iAbortIf cz) Nil)))))
			# the values VS to the cells from value a on; h is the table and o the word 1
			(define-fn (ar-write-on (vs (List Nat)) (n Nat) (h Nat) (o Nat) (a Nat)) (List Ins)
				(match vs
					('Nil 'Nil)
					(('Cons v r)
						`(Cons (iOp fAdd64 ,(ar-ix2 n a o))
							(Cons (iEff (eSet (tWord w64)) (pair ,(ar-ix (nat-inc n) h) ,(ar-ix2 (nat-inc n) n v)))
								,(ar-write-on r (nat-inc n) h o n))))))
			# w and the values VS to the cells from value a on: 2 + |VS| values
			(define-fn (ar-write (n Nat) (a Nat) (w Nat) (vs (List Nat))) (List Ins)
				`(Cons ,(ar-cells) (Cons (iOp (fConst64 1) nil)
					(Cons (iEff (eSet (tWord w64)) (pair (s cz) ,(ar-ix2 (nat-add n 2) a w)))
						,(ar-write-on vs (nat-add n 2) n (nat-inc n) a)))))
			# cell a + i as the last of `ar-reads i` values
			(define-fn (ar-reads (i Nat)) Nat (match i ('Z 2) (_ 4)))
			(define-fn (ar-read (n Nat) (a Nat) (i Nat)) (List Ins)
				(match i
					('Z `(Cons ,(ar-cells) (Cons (iOp (fGet (tWord w64)) (pair cz (pair ,(ar-ix (nat-inc n) a) nil))) Nil)))
					(_
						`(Cons (iOp (fConst64 ,i) nil)
							(Cons (iOp fAdd64 ,(ar-ix2 (nat-inc n) a n))
								(Cons ,(ar-cells) (Cons (iOp (fGet (tWord w64)) (pair cz (pair (s cz) nil))) Nil)))))))
			# the code value of return point number a as value n + 1, of 2
			(define-fn (ar-back (n Nat) (a Nat)) (List Ins)
				`(Cons (iOp (fTable (s cz) (tCode ,(ar-sig))) nil)
					(Cons (iOp (fGet (tCode ,(ar-sig))) (pair cz (pair ,(ar-ix (nat-inc n) a) nil))) Nil)))
			# reads past the table, which faults
			(define-fn (ar-abort) (Term Lab)
				'(op (fTable cz (tWord w64)) nil (op (fConst64 #xFFFFFFFFFFFFFFFF) nil
					(op (fGet (tWord w64)) (pair (s cz) (pair cz nil)) (op (fConst1 1) nil (exit cz))))))
			(define-fn (ar-wrap (is (List Ins)) (t (Term Lab))) (Term Lab)
				(match is
					('Nil t)
					(('Cons i r)
						(let ((u (ar-wrap r t)))
							(match i
								(('iOp f a) `(op ,f ,a ,u))
								(('iEff f a) `(eff ,f ,a ,u))
								(('iAbortIf x) `(br ,x (op (fAddr lAbort nil) nil (jmp cz nil)) ,u)))))))

			(define-fn (ar-words (ns (List Nat))) (IrList (Val Lab))
				(match ns ('Nil 'nil) (('Cons n r) `(pair (wordV ,n) ,(ar-words r)))))
			(define-fn (ar-codes (ls (List Lab))) (IrList (Val Lab))
				(match ls ('Nil 'nil) (('Cons l r) `(pair (codeV ,l) ,(ar-codes r)))))
			# 2^k cells of each table, the first NS and LS, the rest 0 and `lDone`; entered with hp past NS and no frame
			(define-fn (ar-tables (k Nat) (ns (List Nat)) (ls (List Lab))) (Data Lab)
				(let ((n (nat-pow2 k)))
					`(data (old ,k (pair (wordV ,n) (pair (wordV ,(list-len ns)) nil))
						(pair (tab cz (tWord w64) ,(ar-words (list-take-pad ns n 0)))
							(pair (tab (s cz) (tCode ,(ar-sig)) ,(ar-codes (list-take-pad ls n 'lDone))) nil))) nil))))))
