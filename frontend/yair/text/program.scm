# The datums of a text (frontend/sx/text) to its program (model/yair/object/syntax.scm). This is the definition of what the text of
# a YAIR program means, given what such a program does (means.mm0):
#   - a text is (dialect NAME) and (block NAME ((X TYPE) ...) ITEM ...) in any order; the blocks are numbered from 0 in theirs, and
#     a run starts at the first one. It is the raw program: no ghosts, no `pre`, no formulas, no names of theorems
#   - an item is (let X OP) or OP alone; the last one of a body is (branch C (ITEM ...) (ITEM ...)), (jump B (X ...)),
#     (jump-indirect X (X ...)), (linux_amd64_exit X) or (ref_new X X (B (X ...)) (B (X ...))), and nothing else is
#   - the operands are names, but for constants, blocks, types and the order `na`. A name is a parameter or a `let` before it
#     in the same body or around it, and is not set again there; it becomes its position, the first parameter 1. A name `na`
#     hides the order, so that no load or store can follow it
# Refused is all else, among it a name that is not there and an op of a dialect that the text does not declare. Not looked for:
# whether an operand has the type that its op asks for, and whether an op has a value just where it is in a `let` (check.scm)

(define-library (frontend yair text program)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend sx text datum) (frontend yair text bottom))
	(export sx-yair-program yr-program)
	(begin
		(define-sx sx-yair-program (sx-datum sx-yair-low)
			# a map from numbers, by their bits
			(define-type (YMap t) (or 'yLeaf ('yNode (Option t) (YMap t) (YMap t))))
			(define-fn (yr-at (m (YMap t)) (x Nat)) (Option t)
				(match m
					('yLeaf 'None)
					(('yNode v a b) (match x ('Z v) (('B0 y) (yr-at a y)) (('B1 z) (yr-at b z))))))
			(define-fn (yr-put (m (YMap t)) (x Nat) (w t)) (YMap t)
				(match x
					('Z (match m ('yLeaf `(yNode (Some ,w) yLeaf yLeaf)) (('yNode _ a b) `(yNode (Some ,w) ,a ,b))))
					(('B0 y) (match m ('yLeaf `(yNode None ,(yr-put 'yLeaf y w) yLeaf)) (('yNode u c d) `(yNode ,u ,(yr-put c y w) ,d))))
					(('B1 z) (match m ('yLeaf `(yNode None yLeaf ,(yr-put 'yLeaf z w))) (('yNode v e f) `(yNode ,v ,e ,(yr-put f z w)))))))

			# -- The words of YAIR

			(define-type YForm
				(or 'yDialect 'yBlock 'yBv 'yCode 'yNa 'yLet 'yBranch 'yJump 'yJumpInd 'yExit 'yConst 'yAddr
					'yAdd 'ySub 'yEq 'yLtu 'yZext 'yTrunc 'yShl 'yLshr 'yMul 'yDivu 'yRemu
					'yAnd 'yOr 'yXor 'yShlBy 'yLshrBy 'yAshrBy 'yAshr 'yLts 'ySext 'yDivs 'yRems
					'yLoad 'yStore 'yForget 'yWord 'yCodeOf 'yRead 'yWrite 'yMmap 'yAsk 'yList
					'yAny 'yToAny 'yCast 'yGetKind 'ySame 'yNumSlots 'yNumOctets 'yGet 'ySet 'yGetOctets 'ySetOctets
					'yEmpty 'yKind 'yNew 'yNewOpaque))
			(define-fn (yr-any (m (YMap YForm))) (YMap YForm)
				(yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put m
					#x616e79 'yAny) # any
					#x746f2d616e79 'yToAny) # to-any
					#x63617374 'yCast) # cast
					#x616e792d6765742d6b696e64 'yGetKind) # any-get-kind
					#x616e792d6571 'ySame) # any-eq
					#x616e792d6e756d2d736c6f7473 'yNumSlots) # any-num-slots
					#x616e792d6e756d2d6f6374657473 'yNumOctets) # any-num-octets
					#x616e792d726561642d736c6f74 'yGet) # any-read-slot
					#x616e792d77726974652d736c6f74 'ySet) # any-write-slot
					#x616e792d726561642d6f6374657473 'yGetOctets) # any-read-octets
					#x616e792d77726974652d6f6374657473 'ySetOctets)) # any-write-octets
			(define-fn (yr-core) (YMap YForm)
				(yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-any 'yLeaf)
					#x6469616c656374 'yDialect) # dialect
					#x626c6f636b 'yBlock) # block
					#x6276 'yBv) # bv
					#x636f6465 'yCode) # code
					#x6e61 'yNa) # na
					#x6c6574 'yLet) # let
					#x6272616e6368 'yBranch) # branch
					#x6a756d70 'yJump) # jump
					#x6a756d702d696e646972656374 'yJumpInd) # jump-indirect
					#x636f6e7374 'yConst) # const
					#x61646472 'yAddr)) # addr
			(define-fn (yr-int-wide (m (YMap YForm))) (YMap YForm)
				(yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put m
					#x696e745f616e64 'yAnd) # int_and
					#x696e745f6f72 'yOr) # int_or
					#x696e745f786f72 'yXor) # int_xor
					#x696e745f73686c4279 'yShlBy) # int_shlBy
					#x696e745f6c7368724279 'yLshrBy) # int_lshrBy
					#x696e745f617368724279 'yAshrBy) # int_ashrBy
					#x696e745f61736872 'yAshr) # int_ashr
					#x696e745f6c7473 'yLts) # int_lts
					#x696e745f73657874 'ySext) # int_sext
					#x696e745f64697673 'yDivs) # int_divs
					#x696e745f72656d73 'yRems)) # int_rems
			(define-fn (yr-int (m (YMap YForm))) (YMap YForm)
				(yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-put (yr-int-wide m)
					#x696e745f616464 'yAdd) # int_add
					#x696e745f737562 'ySub) # int_sub
					#x696e745f6571 'yEq) # int_eq
					#x696e745f6c7475 'yLtu) # int_ltu
					#x696e745f7a657874 'yZext) # int_zext
					#x696e745f7472756e63 'yTrunc) # int_trunc
					#x696e745f73686c 'yShl) # int_shl
					#x696e745f6c736872 'yLshr) # int_lshr
					#x696e745f6d756c 'yMul) # int_mul
					#x696e745f64697675 'yDivu) # int_divu
					#x696e745f72656d75 'yRemu)) # int_remu
			(define-fn (yr-mem-raw (m (YMap YForm))) (YMap YForm)
				(yr-put (yr-put (yr-put m
					#x6d656d5f7261775f6c6f6164 'yLoad) # mem_raw_load
					#x6d656d5f7261775f73746f7265 'yStore) # mem_raw_store
					#x6d656d5f7261775f666f72676574 'yForget)) # mem_raw_forget
			(define-fn (yr-code-ptr (m (YMap YForm))) (YMap YForm)
				(yr-put (yr-put m
					#x636f64655f7074725f776f7264 'yWord) # code_ptr_word
					#x636f64655f7074725f636f6465 'yCodeOf)) # code_ptr_code
			(define-fn (yr-linux (m (YMap YForm))) (YMap YForm)
				(yr-put (yr-put (yr-put (yr-put (yr-put (yr-put m
					#x6c696e75785f616d6436345f72656164 'yRead) # linux_amd64_read
					#x6c696e75785f616d6436345f7772697465 'yWrite) # linux_amd64_write
					#x6c696e75785f616d6436345f6d6d6170 'yMmap) # linux_amd64_mmap
					#x6c696e75785f616d6436345f61736b 'yAsk) # linux_amd64_ask
					#x6c696e75785f616d6436345f6c697374 'yList) # linux_amd64_list
					#x6c696e75785f616d6436345f65786974 'yExit)) # linux_amd64_exit
			(define-fn (yr-ref (m (YMap YForm))) (YMap YForm)
				(yr-put (yr-put (yr-put (yr-put m
					#x7265665f656d707479 'yEmpty) # ref_empty
					#x7265665f6b696e64 'yKind) # ref_kind
					#x7265665f6e6577 'yNew) # ref_new
					#x7265665f6e65774f7061717565 'yNewOpaque)) # ref_newOpaque
			# M with the words of the dialect X
			(define-fn (yr-dialect (x Nat) (m (YMap YForm))) (Option (YMap YForm))
				(if (nat-eq x #x696e74) `(Some ,(yr-int m)) # int
					(if (nat-eq x #x6d656d5f726177) `(Some ,(yr-mem-raw m)) # mem_raw
						(if (nat-eq x #x636f64655f707472) `(Some ,(yr-code-ptr m)) # code_ptr
							(if (nat-eq x #x6c696e75785f616d643634) `(Some ,(yr-linux m)) # linux_amd64
								(if (nat-eq x #x726566) `(Some ,(yr-ref m)) 'None)))))) # ref

			# -- Why a text is refused, and the datum where: no such item or parameter here, a name set twice, no such type, no
			# such op or end on such operands, a body without an end or with something behind it, an op of the spec that is not there yet

			(define-type YWhy (or 'whyItem 'whyTwice 'whyType 'whyOp 'whyEnd 'whyLater))
			(define-type (YRes t) (or ('yIs t) ('yNo YWhy Datum)))

			# -- Types, a list of them

			(define-fn (yr-type (t OTy) (r (Option (List OTy)))) (Option (List OTy))
				(match r (('Some l) `(Some (Cons ,t ,l))) ('None 'None)))
			(define-fn (yr-code (s (Option (List OTy))) (r (Option (List OTy)))) (Option (List OTy))
				(match s (('Some l) (yr-type `(oCodeOf ,l) r)) ('None 'None)))
			(define-fn (yr-types (d Datum) (g (YMap YForm))) (Option (List OTy))
				(match d
					('dNil '(Some Nil))
					(('dPair ('dPair ('dName w) a) r)
						(match (yr-at g w)
							(('Some 'yBv) (match a (('dPair ('dNumber n) 'dNil) (yr-type `(oBv ,n) (yr-types r g))) (_ 'None)))
							(('Some 'yCode) (yr-code (yr-types a g) (yr-types r g)))
							(_ 'None)))
					(('dPair ('dName v) q) (match (yr-at g v) (('Some 'yAny) (yr-type 'oAny (yr-types q g))) (_ 'None)))
					(_ 'None)))

			# -- Ops. A name in scope has its position and its width, 0 for a `code` value and an `any`

			(define-type YVar (or ('yVar Nat Nat)))
			(define-type YArg (or ('aVar Nat Nat) ('aNum Nat) ('aCode (List OTy)) 'aNa 'aBad))
			(define-fn (yr-arg (d Datum) (g (YMap YForm)) (e (YMap YVar))) YArg
				(match d
					(('dName x)
						(match (yr-at e x) (('Some ('yVar i n)) `(aVar ,i ,n)) ('None (match (yr-at g x) (('Some 'yNa) 'aNa) (_ 'aBad)))))
					(('dNumber n) `(aNum ,n))
					(_ (match (yr-types `(dPair ,d dNil) g) (('Some ('Cons ('oCodeOf s) _)) `(aCode ,s)) (_ 'aBad)))))
			(define-fn (yr-args (d Datum) (g (YMap YForm)) (e (YMap YVar))) (List YArg)
				(match d (('dPair a r) `(Cons ,(yr-arg a g e) ,(yr-args r g e))) (_ 'Nil)))
			# an op and the width of its value
			(define-type YOp (or ('yOp OOp Nat)))
			(define-fn (yr-is (f BOp) (n Nat)) (Option YOp) `(Some (yOp (oB ,f) ,n)))
			(define-fn (yr-op (f YForm) (as (List YArg))) (Option YOp)
				(match as
					('Nil (match f ('yEmpty '(Some (yOp oEmpty 0))) ('yKind (yr-is '(bConst 64 7) 64)) (_ 'None)))
					(('Cons ('aNum n) ('Cons ('aNum c) 'Nil)) (match f ('yConst (yr-is `(bConst ,n ,c) n)) (_ 'None)))
					(('Cons ('aNum n) ('Cons ('aVar y w) 'Nil))
						(match f
							('yZext (yr-is `(bZext ,n ,y) n))
							('yTrunc (yr-is `(bTrunc ,n ,y) n))
							('yShl (yr-is `(bShl ,w ,n ,y) w))
							('yLshr (yr-is `(bLshr ,n ,y) w))
							('yAshr (yr-is `(bAshr ,w ,n ,y) w))
							('ySext (yr-is `(bSext ,n ,y) n))
							(_ 'None)))
					(('Cons ('aCode s) ('Cons ('aVar y _) 'Nil))
						(match f
							('yCodeOf (match (yt-types s) (('Some u) (yr-is `(bCode ,u ,y) 0)) ('None 'None)))
							('yCast `(Some (yOp (oCast ,s ,y) 0)))
							(_ 'None)))
					(('Cons ('aVar y _) 'Nil)
						(match f
							('yWord (yr-is `(bWord ,y) 64))
							('yMmap (yr-is `(bMmap ,y) 64))
							('yToAny `(Some (yOp (oToAny ,y) 0)))
							('yGetKind `(Some (yOp (oKind ,y) 64)))
							('yNumSlots `(Some (yOp (oSlots ,y) 64)))
							('yNumOctets `(Some (yOp (oOctets ,y) 64)))
							(_ 'None)))
					(('Cons ('aVar y w) ('Cons ('aVar z _) 'Nil))
						(match f
							('yAdd (yr-is `(bAdd ,w ,y ,z) w))
							('ySub (yr-is `(bSub ,w ,y ,z) w))
							('yEq (yr-is `(bEq ,y ,z) 1))
							('yLtu (yr-is `(bLtu ,y ,z) 1))
							('yMul (yr-is `(bMul ,w ,y ,z) w))
							('yDivu (yr-is `(bDivu ,y ,z) w))
							('yRemu (yr-is `(bRemu ,y ,z) w))
							('yAnd (yr-is `(bAnd ,y ,z) w))
							('yOr (yr-is `(bOr ,y ,z) w))
							('yXor (yr-is `(bXor ,y ,z) w))
							('yShlBy (yr-is `(bShlBy ,w ,y ,z) w))
							('yLshrBy (yr-is `(bLshrBy ,w ,y ,z) w))
							('yAshrBy (yr-is `(bAshrBy ,w ,y ,z) w))
							('yLts (yr-is `(bLts ,w ,y ,z) 1))
							('yDivs (yr-is `(bDivs ,w ,y ,z) w))
							('yRems (yr-is `(bRems ,w ,y ,z) w))
							('yForget (yr-is `(bForget ,y ,z) 0))
							('ySame `(Some (yOp (oSame ,y ,z) 1)))
							('yGet `(Some (yOp (oGet ,y ,z) 0)))
							(_ 'None)))
					(('Cons ('aVar x _) ('Cons ('aVar y _) ('Cons ('aVar z _) 'Nil)))
						(match f
							('yRead (yr-is `(bRead ,x ,y ,z) 64))
							('yWrite (yr-is `(bWrite ,x ,y ,z) 64))
							('yList (yr-is `(bList ,x ,y ,z) 64))
							('ySet `(Some (yOp (oSet ,x ,y ,z) 0)))
							(_ 'None)))
					# the number of a system call and its words
					(('Cons ('aNum c) ('Cons ('aVar x _) ('Cons ('aVar y _) ('Cons ('aVar z _) ('Cons ('aVar w _) 'Nil)))))
						(match f ('yAsk (yr-is `(bAsk ,c ,x ,y ,z ,w) 64)) (_ 'None)))
					(('Cons ('aVar y _) ('Cons ('aNum k) ('Cons 'aNa 'Nil)))
						(match f ('yLoad (yr-is `(bLoad ,y ,k) (nat-mul 8 k))) (_ 'None)))
					(('Cons ('aVar y _) ('Cons ('aNum k) ('Cons ('aVar z _) ('Cons 'aNa 'Nil))))
						(match f ('yStore (yr-is `(bStore ,y ,k ,z) 0)) (_ 'None)))
					# N bits are whole octets
					(('Cons ('aNum ('B0 ('B0 ('B0 k)))) ('Cons ('aVar y _) ('Cons ('aVar z _) 'Nil)))
						(match f ('yGetOctets `(Some (yOp (oLoad ,k ,y ,z) ,(nat-mul 8 k)))) (_ 'None)))
					(('Cons ('aNum ('B0 ('B0 ('B0 k)))) ('Cons ('aVar x _) ('Cons ('aVar y _) ('Cons ('aVar z _) 'Nil))))
						(match f ('ySetOctets `(Some (yOp (oStore ,k ,x ,y ,z) 0))) (_ 'None)))
					(_ 'None)))
			# (W A ...); BS has the numbers of the blocks
			(define-fn (yr-apply (d Datum) (g (YMap YForm)) (bs (YMap Nat)) (e (YMap YVar))) (Option YOp)
				(match d
					(('dPair ('dName w) a)
						(match (yr-at g w)
							(('Some 'yAddr)
								(match a (('dPair ('dName b) 'dNil) (match (yr-at bs b) (('Some l) `(Some (yOp (oAddr ,l) 0))) ('None 'None))) (_ 'None)))
							(('Some f) (yr-op f (yr-args a g e)))
							('None 'None)))
					(_ 'None)))

			# -- Bodies

			(define-fn (yr-names (d Datum) (e (YMap YVar))) (Option (List Nat))
				(match d
					('dNil '(Some Nil))
					(('dPair ('dName x) r)
						(match (yr-at e x)
							(('Some ('yVar i _)) (match (yr-names r e) (('Some l) `(Some (Cons ,i ,l))) ('None 'None)))
							('None 'None)))
					(_ 'None)))
			# (B (X ...))
			(define-type YTarget (or ('yTarget Nat (List Nat))))
			(define-fn (yr-target (d Datum) (bs (YMap Nat)) (e (YMap YVar))) (Option YTarget)
				(match d
					(('dPair ('dName x) ('dPair xs 'dNil))
						(match (yr-at bs x)
							(('Some b) (match (yr-names xs e) (('Some l) `(Some (yTarget ,b ,l))) ('None 'None)))
							('None 'None)))
					(_ 'None)))
			(define-fn (yr-new (sizes (Option (List Nat))) (ok (Option YTarget)) (fail (Option YTarget))) (Option OTerm)
				(match sizes
					(('Some ('Cons r ('Cons b _)))
						(match ok
							(('Some ('yTarget h as)) (match fail (('Some ('yTarget m cs)) `(Some (oNew ,r ,b ,h ,as ,m ,cs))) ('None 'None)))
							('None 'None)))
					(_ 'None)))
			# the end of a body: the form F on A
			(define-fn (yr-end (f YForm) (a Datum) (bs (YMap Nat)) (e (YMap YVar))) (Option OTerm)
				(match a
					(('dPair p ('dPair q ('dPair s ('dPair t 'dNil))))
						(match f
							('yNew (yr-new (yr-names `(dPair ,p (dPair ,q dNil)) e) (yr-target s bs e) (yr-target t bs e)))
							(_ 'None)))
					(('dPair ('dName x) ('dPair xs 'dNil))
						(match (yr-names xs e)
							(('Some l)
								(match f
									('yJump (match (yr-at bs x) (('Some b) `(Some (oJump ,b ,l))) ('None 'None)))
									('yJumpInd (match (yr-at e x) (('Some ('yVar i _)) `(Some (oJumpInd ,i ,l))) ('None 'None)))
									(_ 'None)))
							('None 'None)))
					(('dPair ('dName y) 'dNil)
						(match f ('yExit (match (yr-at e y) (('Some ('yVar j _)) `(Some (oExit ,j))) ('None 'None))) (_ 'None)))
					(_ 'None)))
			(define-fn (yr-let (i Nat) (f OOp) (k (YRes OTerm))) (YRes OTerm)
				(match k (('yIs t) `(yIs (oLet ,i ,f ,t))) (('yNo w d) `(yNo ,w ,d))))
			(define-fn (yr-do (f OOp) (k (YRes OTerm))) (YRes OTerm)
				(match k (('yIs t) `(yIs (oDo ,f ,t))) (('yNo w d) `(yNo ,w ,d))))
			(define-fn (yr-branch (c Nat) (k (YRes OTerm)) (j (YRes OTerm))) (YRes OTerm)
				(match k
					(('yIs t) (match j (('yIs u) `(yIs (oBranch ,c ,t ,u))) (('yNo w d) `(yNo ,w ,d))))
					(('yNo v h) `(yNo ,v ,h))))
			# the items D, the next position I
			(define-fn (yr-body (d Datum) (i Nat) (e (YMap YVar)) (g (YMap YForm)) (bs (YMap Nat))) (YRes OTerm)
				(match d
					(('dPair ('dPair ('dName w) a) r)
						(match (yr-at g w)
							(('Some 'yLet)
								(match a
									(('dPair ('dName x) ('dPair o 'dNil))
										(match (yr-at e x)
											('None
												(match (yr-apply o g bs e)
													(('Some ('yOp f n)) (yr-let i f (yr-body r (nat-inc i) (yr-put e x `(yVar ,i ,n)) g bs)))
													('None `(yNo whyOp (dPair (dName ,w) ,a)))))
											(_ `(yNo whyTwice (dPair (dName ,w) ,a)))))
									(_ `(yNo whyItem (dPair (dName ,w) ,a)))))
							(('Some 'yBranch)
								(match a
									(('dPair ('dName c) ('dPair u ('dPair v 'dNil)))
										(match r
											('dNil
												(match (yr-at e c)
													(('Some ('yVar y _)) (yr-branch y (yr-body u i e g bs) (yr-body v i e g bs)))
													('None `(yNo whyOp (dPair (dName ,w) (dPair (dName ,c) dNil))))))
											(_ `(yNo whyEnd (dPair (dName ,w) (dPair (dName ,c) dNil))))))
									(_ `(yNo whyItem (dPair (dName ,w) dNil)))))
							(('Some h)
								(match h
									('yNewOpaque `(yNo whyLater (dPair (dName ,w) ,a)))
									((or 'yJump 'yJumpInd 'yExit 'yNew)
										(match r
											('dNil (match (yr-end h a bs e) (('Some t) `(yIs ,t)) ('None `(yNo whyOp (dPair (dName ,w) ,a)))))
											(_ `(yNo whyEnd (dPair (dName ,w) ,a)))))
									(_
										(match (yr-apply `(dPair (dName ,w) ,a) g bs e)
											(('Some ('yOp q _)) (yr-do q (yr-body r i e g bs)))
											('None `(yNo whyOp (dPair (dName ,w) ,a)))))))
							('None `(yNo whyItem (dPair (dName ,w) ,a)))))
					('dNil '(yNo whyEnd dNil))
					(_ `(yNo whyItem ,d))))

			# -- Blocks

			# the scope behind the parameters, the next position, and their types
			(define-type YHead (or ('yHead (YMap YVar) Nat (List OTy))))
			(define-fn (yr-param (t OTy) (h (YRes YHead))) (YRes YHead)
				(match h (('yIs ('yHead e i ts)) `(yIs (yHead ,e ,i (Cons ,t ,ts)))) (('yNo w d) `(yNo ,w ,d))))
			(define-fn (yr-params (d Datum) (i Nat) (e (YMap YVar)) (g (YMap YForm))) (YRes YHead)
				(match d
					('dNil `(yIs (yHead ,e ,i Nil)))
					(('dPair ('dPair ('dName x) t) r)
						(match (yr-at e x)
							('None
								(match (yr-types t g)
									(('Some ('Cons s 'Nil))
										(yr-param s (yr-params r (nat-inc i) (yr-put e x `(yVar ,i ,(match s (('oBv n) n) (_ 0)))) g)))
									(_ `(yNo whyType (dPair (dName ,x) ,t)))))
							(_ `(yNo whyTwice (dName ,x)))))
					(_ `(yNo whyItem ,d))))
			(define-fn (yr-block (d Datum) (g (YMap YForm)) (bs (YMap Nat))) (YRes OBlock)
				(match d
					(('dPair ps k)
						(match (yr-params ps 1 'yLeaf g)
							(('yIs ('yHead e i ts)) (match (yr-body k i e g bs) (('yIs t) `(yIs (oBlock ,ts ,t))) (('yNo w a) `(yNo ,w ,a))))
							(('yNo v h) `(yNo ,v ,h))))
					(_ '(yNo whyItem dNil))))
			# B before the blocks R; the datum of a refusal in the block X is under its name
			(define-fn (yr-more (x Nat) (b (YRes OBlock)) (r (YRes (List OBlock)))) (YRes (List OBlock))
				(match b
					(('yIs k) (match r (('yIs l) `(yIs (Cons ,k ,l))) (('yNo w d) `(yNo ,w ,d))))
					(('yNo v h) `(yNo ,v (dPair (dName ,x) (dPair ,h dNil))))))

			# -- The text

			(define-type YScope (or ('yScope (YMap YForm) (YMap Nat) Nat)))
			# the words, the blocks and the count of these, for the items D behind those of S
			(define-fn (yr-scope (d Datum) (s YScope)) (YRes YScope)
				(match d
					('dNil `(yIs ,s))
					(('dPair ('dPair ('dName w) ('dPair ('dName x) a)) r)
						(match s
							(('yScope g bs n)
								(match (yr-at g w)
									(('Some 'yDialect)
										(match (yr-dialect x g)
											(('Some m) (match a ('dNil (yr-scope r `(yScope ,m ,bs ,n))) (_ `(yNo whyItem (dName ,x)))))
											('None `(yNo whyItem (dName ,x)))))
									(('Some 'yBlock)
										(match (yr-at bs x)
											('None (yr-scope r `(yScope ,g ,(yr-put bs x n) ,(nat-inc n))))
											(_ `(yNo whyTwice (dName ,x)))))
									(_ `(yNo whyItem (dName ,w)))))))
					(('dPair b _) `(yNo whyItem ,b))
					(_ `(yNo whyItem ,d))))
			(define-fn (yr-blocks (d Datum) (g (YMap YForm)) (bs (YMap Nat))) (YRes (List OBlock))
				(match d
					(('dPair ('dPair ('dName w) ('dPair ('dName x) a)) r)
						(match (yr-at g w)
							(('Some 'yBlock) (yr-more x (yr-block a g bs) (yr-blocks r g bs)))
							(_ (yr-blocks r g bs))))
					(_ '(yIs Nil))))
			(define-fn (yr-program (d Datum)) (YRes (List OBlock))
				(match (yr-scope d `(yScope ,(yr-core) yLeaf 0))
					(('yIs ('yScope g bs _)) (yr-blocks d g bs))
					(('yNo w t) `(yNo ,w ,t)))))))
