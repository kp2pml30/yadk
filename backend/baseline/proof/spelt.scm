# A program with its octets: `blv_spells` holds for something. Each word is a store over zeros
(define-library (backend baseline proof spelt)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text def-text)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul bkM-suc)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) pS num ne named)
		(only (frontend sx text terms) up at fst snd tr sym)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp source machine) flat)
		(prefix (only (backend baseline proof records) F) backend/baseline/proof/records:)
		(prefix (only (backend object proof zeros) F) backend/object/proof/zeros:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/spelt"))
		(import-unit F backend/baseline/proof/records:F)
		(import-unit F backend/object/proof/zeros:F)
		(define F
			(congr-lemmas F
				'((blv_at 2 #f) (blv_put 7 #f) (blv_word 4 #t) (blv_record 5 #t) (blv_item 4 #t) (blv_row 3 #t) (blv_names 6 #t) (blv_kind 3 #t) (blv_isFew 1 #t)
					(blv_isName 1 #t) (blv_op 7 #t) (blv_do 4 #t) (blv_goes 4 #t) (blv_blockGoes 5 #t) (blv_end 7 #t) (blv_isBody 4 #f) (blv_bodyRule 3 #f)
					(blv_block 6 #t) (blv_blocksRule 3 #f) (blv_blocks 6 #t) (blv_header 3 #t) (blv_small 2 #t))))

		(define (text n)
			(cond ((= n 0) "mz") ((= n 1) "u1") ((even? n) (str "(Tb0 " (text (quotient n 2)) ")")) (else (str "(Tb1 " (text (quotient n 2)) ")"))))
		(define refl '(La1i mEqId))
		(define (joined rule ps) (foldr (λ (p q) (if q (list rule p q) p)) #false ps))
		(define (closed . ps) (joined 'iand (map (λ (p) (list 'La1i p)) ps)))
		(define (all-of . ps) (joined 'iand ps))
		# a closed proof of `~ paLT A B`, for A >= B
		(define (nlt a b) (if (= a b) (list 'ordIrrefl (bkM-nat a)) (list 'sxrLtAsym (bkM-nat b) (bkM-lt b a))))
		(define (pair a b) `(sylc xPairEq ,a ,b))

		# -- 1 store, and the words after it
		(theorem F blsBitsC ((N K X Y class)) #"N = K /\ X = Y -> (yb_bits N X <-> yb_bits K Y)" (proof (by congr)))
		(theorem F blsLoadC ((M A B X class)) #"A = B -> (mem_raw_loadRel M A u8 X <-> mem_raw_loadRel M B u8 X)" (proof (by congr)))
		(theorem F blsSeqC ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)" (proof (by congr)))
		(define bits (λ (p) `(mpbird (Lsyl blsBitsC (iand (La1i ,(bkM-mul 8 8)) ,refl)) (La1i ,p))))
		(theorem F blsStored ((M A X Y class) (hx #"yb_bits u40 X") (hy #"mem_raw_loadRel M A u8 Y"))
			#"mem_raw_storeRel M A u8 X (seq_write M A (mem_raw_le u8 X) u8)"
			`(ax_mp hy (iand anl (iand ,(bits 'hx) ,refl))))
		(theorem F blsHere ((M N A X class) (ha #"pNat A") (hs #"mem_raw_storeRel M A u8 X N")) #"mem_raw_loadRel N A u8 X" '(ax_mp hs (ax_mp ha mem_raw_storeLoad)))
		(theorem F blsThere
			((M N A B X Z class) (ha #"pNat A") (hb #"pNat B") (hc #"~ paLT B (pAdd A u8) \/ ~ paLT A (pAdd B u8)") (hs #"mem_raw_storeRel M A u8 X N")
				(hz #"mem_raw_loadRel M B u8 Z"))
			#"mem_raw_loadRel N B u8 Z"
			'(ax_mp hz (ax_mp hs (ax_mp hc (ax_mp hb (ax_mp ha abp_loadKeep))))))
		(theorem F blsZero ((N A class) (hn #"pNat N") (ha #"pNat A") (h #"~ paLT N (pAdd A u8)")) #"mem_raw_loadRel (seq_rep mz N) A u8 mz"
			(let ((slice `(Lsyl obl_repSlice (iand ,(closed 'ha (bkM-nat 8) 'hn) (La1i h)))))
				`(ax_mp tru (iand (iand (orrd ,refl) (mpbird (Lsyl blsSeqC ,slice) (La1i (ax_mp ,(bkM-nat 8) (!! obl_repOct z)))))
					(iand ,(bits 'obl_zeroBits) (mEqTrd ,slice (opsSym (Lsyl obl_leZero (La1i tru)))))))))

		# -- The octets: a word that isn't 0 is a store
		(define size 256)
		(define stores '((0 . 1) (1 . 1) (16 . 1) (17 . 64) (19 . 1) (23 . 3) (24 . 22) (28 . 1)))
		(define (memory k) (if (= k 0) (str "(seq_rep mz " (text size) ")") (str "bls_after" k)))
		(define (value k j) (cond ((= k 0) 0) ((= (car (list-ref stores (- k 1))) j) (cdr (list-ref stores (- k 1)))) (else (value (- k 1) j))))
		(define (load-name k j) (string->symbol (str "blsLoad" k "_" j)))
		(def F bls_program () class #"yb_set mz mz (pr mz (yb_let u1 (yb_const u40 (Tb1 u1)) (linux_amd64_exit u1)))")
		(def F bls_put ((M A X class)) class #"seq_write M A (mem_raw_le u8 X) u8")
		(define (put-text text m k) (let ((w (list-ref stores (- k 1)))) (str "bls_put " m " " (text (* 8 (car w))) " " (text (cdr w)))))
		# as `text`, with the names of the powers of 2, as the .mm0 has them
		(define (short n)
			(cond
				((assv n '((0 . "mz") (1 . "u1") (2 . "u2") (4 . "u4") (8 . "u8") (16 . "u10") (32 . "u20") (64 . "u40") (128 . "u80") (256 . "u100"))) => cdr)
				(else (str (if (even? n) "(Tb0 " "(Tb1 ") (short (quotient n 2)) ")"))))
		(define (add-class u name access body) (put u 'decls (cons (list 'def name access (def-text name '() 'class body) #false) (get u 'decls '()))))
		(define F
			(add-class (fold (λ (u k) (add-class u (string->symbol (memory k)) 'local (put-text text (memory (- k 1)) k))) F (iota 1 1 (+ (length stores) 1)))
				'bls_octets 'pub (let nested ((k (length stores))) (put-text short (if (= k 1) "(seq_rep mz u100)" (str "(" (nested (- k 1)) ")")) k))))
		(theorem F blsBits ((X class) (hn #"pNat X") (hl #"paLT X word_mod64")) #"yb_bits u40 X"
			`(iani (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64))) (iani hn (mpbir (ordLtCongR abp_pow64) hl))))
		(define (word-bits x) `(blsBits ,(bkM-nat x) ,(bkM-lt x (expt 2 64))))
		(define (clear a b)
			(define (past a b) `(mpbir (noteqi (ax_mp ,(bkM-add a 8) ordLtCongR)) ,(nlt b (+ a 8))))
			(if (< b a) `(ax_mp ,(past b a) orr) `(ax_mp ,(past a b) orl)))
		# every word of the octets K, each by its name and its proof
		(define (add-words u k proof)
			(fold (λ (u j) (add-theorem u (load-name k j) '() (str "mem_raw_loadRel " (memory k) " " (text (* 8 j)) " u8 " (text (value k j))) (proof j)))
				u (iota 0 1 (quotient size 8))))
		(define F
			(add-words F 0
				(λ (j) `(blsZero ,(bkM-nat size) ,(bkM-nat (* 8 j)) (mpbir (noteqi (ax_mp ,(bkM-add (* 8 j) 8) ordLtCongR)) ,(nlt size (+ (* 8 j) 8)))))))
		(define F
			(fold
				(λ (u k)
					(lets
						((w (list-ref stores (- k 1))) (at (* 8 (car w))) (stored (string->symbol (str "blsStore" k)))
							(u
								(add-theorem u stored '() (str "mem_raw_storeRel " (memory (- k 1)) " " (text at) " u8 " (text (cdr w)) " " (memory k))
									`(blsStored ,(word-bits (cdr w)) ,(load-name (- k 1) (car w))))))
						(add-words u k
							(λ (j)
								(if (= (car w) j) `(blsHere ,(bkM-nat at) ,stored)
									`(blsThere ,(bkM-nat at) ,(bkM-nat (* 8 j)) ,(clear at (* 8 j)) ,stored ,(load-name (- k 1) j)))))))
				F (iota 1 1 (+ (length stores) 1))))

		# -- Records
		(theorem F blsWord ((O P J A X class) (e #"pAdd P (pMul u8 J) = A") (h #"mem_raw_loadRel O A u8 X")) #"blv_word O P J X" '(mpbir (ax_mp e blsLoadC) h))
		(theorem F blsWordC ((O P Q J X Y class)) #"P = Q /\ X = Y -> (blv_word O P J X <-> blv_word O Q J Y)" (proof (by congr)))
		(theorem F blsAfterC ((P Q T S E class)) #"P = Q /\ T = S -> blv_at (pAdd (pAdd P u40) (pMul u8 E)) (pAdd T (ms E)) = blv_at (pAdd (pAdd Q u40) (pMul u8 E)) (pAdd S (ms E))"
			(proof (by congr)))
		(define (sets . names) (map (λ (n) (list (string->symbol (str "h" n)) (str "xSet " n))) names))
		(define V 'xSetS)
		(define (is k n) (sym (at n k)))
		(theorem F blsRecord
			((O P T Q S E I N A B C D V class) (hP #"xSet P") (hT #"xSet T") (hI #"xSet I") (hN #"xSet N") (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")
				(hD #"xSet D") (hV #"xSet V") (hq #"pAdd (pAdd P u40) (pMul u8 E) = Q") (hs #"pAdd T (ms E) = S")
				(w0 #"blv_word O P mz I") (w1 #"blv_word O P u1 N") (w2 #"blv_word O P u2 E") (w3 #"blv_word O P (Tb1 u1) A") (w4 #"blv_word O P u4 B")
				(w5 #"blv_word O P (Tb1 u2) C") (w6 #"blv_word O P (Tb0 (Tb1 u1)) D") (w7 #"blv_word O P (Tb1 (Tb1 u1)) V"))
			#"blv_record O (blv_at P T) (blv_put I N A B C D V) E (blv_at Q S)"
			(lets
				((w (λ (h k) `(mpbird (Lsyl blsWordC (iand ,(at 9 1) ,(if k (at 9 k) refl))) (La1i ,h))))
					(put (λ (names body) (foldr (λ (x p) `(!! xPut ,(car x) ,(cdr x) ,p)) body names))))
				(named
					`(ax_mp tru ,(put '((p . hP) (t . hT))
						`(iand
							(iand ,(pair (is 1 2) (is 2 2))
								(mEqTrd (sylc xPairEq (La1i (ax_mp hq Teqcom)) (La1i (ax_mp hs Teqcom))) (Lsyl blsAfterC (iand ,(is 1 2) ,(is 2 2)))))
							,(put '((i . hI) (n . hN) (a . hA) (b . hB) (c . hC) (d . hD) (v . hV))
								`(iand ,(pair (is 3 9) (pair (is 4 9) (pair (is 5 9) (pair (is 6 9) (pair (is 7 9) (pair (is 8 9) (is 9 9)))))))
									(iand (iand (iand ,(w 'w0 3) ,(w 'w1 4)) (iand ,(w 'w2 #f) ,(w 'w3 5)))
										(iand (iand ,(w 'w4 6) ,(w 'w5 7)) (iand ,(w 'w6 8) ,(w 'w7 9))))))))))))
		(define octets (memory (length stores)))
		(define (at-word p j) `(blsWord (Teqtr (ax_mp ,(bkM-mul 8 j) Taddeq2) ,(bkM-add p (* 8 j))) ,(load-name (length stores) (quotient (+ p (* 8 j)) 8))))
		(define (number j) (value (length stores) j))
		# the record at the octet P, with T instructions before it
		(define (record-text p t)
			(let ((x (λ (j) (str " " (text (number (+ (quotient p 8) j)))))))
				(str "blv_record " octets " (blv_at " (text p) " " (text t) ") (blv_put" (x 0) (x 1) (x 3) (x 4) (x 5) (x 6) (x 7) ") mz (blv_at " (text (+ p 64)) " " (text (+ t 1)) ")")))
		(define (record-proof p t)
			(let ((x (λ (j) (num (number (+ (quotient p 8) j))))))
				`(blsRecord ,(num p) ,(num t) ,(x 0) ,(x 1) ,(x 3) ,(x 4) ,(x 5) ,(x 6) ,(x 7)
					(Teqtr (ax_mp ,(bkM-mul 8 0) Taddeq2) (Teqtr (ax_mp ,(bkM-add p 64) Taddeq1) (Tadd0 ,(bkM-nat (+ p 64)))))
					(Teqtr (ax_mp ,(bkM-suc 0) Taddeq2) ,(bkM-add t 1)) ,@(map (λ (j) (at-word p j)) (iota 0 1 8)))))
		(define F (fold (λ (u p) (add-theorem u (string->symbol (str "blsRecord" p)) '() (record-text p (- (quotient p 64) 1)) (record-proof p (- (quotient p 64) 1)))) F '(64 128 192)))

		# -- The rules of a body and of blocks
		(theorem F blsLeaf ((G wff) (R Y class) (bound y i set) (h #"G /\ y = Y -> iterEdge i y R")) #"G /\ xSet Y -> sx_ind R Y"
			'(imp (!! sx_indI0c y (exp (!! iald i h)))))
		(theorem F blsClose ((G wff) (R X Z Y class) (bound x z y i set)
				(h #"((((G /\ x = X) /\ z = Z) /\ y = Y) /\ x es. i) /\ z es. i -> iterEdge i y R"))
			#"(G /\ (sx_ind R X /\ sx_ind R Z)) /\ xSet Y -> sx_ind R Y"
			`(Lmpd anr (Lmpd ,(snd (snd (up 1))) (Lmpd ,(fst (snd (up 1))) (Lsyl (!! sx_indI2c x z y (exp (exp (exp (!! iald i (exp (exp h))))))) ,(fst (up 1)))))))
		(def F local blsBody ((O P H class) (i y set) (dummy u v w g k j x f r t set)) wff
			(flat #"E. u E. g E. k E. v (blv_end O P u H g k v /\ y = blv_isBody u g k v) \/
				E. u E. g E. x E. f E. k E. v E. w E. r E. t ((((blv_isName x /\ blv_op P H g x f r t) /\ blv_record O u r mz w) /\ blv_isBody w (yb_set g x t) k v e. i) /\
				y = blv_isBody u g (yb_let x f k) v) \/
				E. u E. g E. f E. k E. v E. w E. r (((blv_do H g f r /\ blv_record O u r mz w) /\ blv_isBody w g k v e. i) /\ y = blv_isBody u g (yb_do f k) v) \/
				E. u E. g E. x E. k E. j E. v E. w E. t (((pr x (yb_bv u1) e. g /\
				blv_record O u (blv_put (pAdd H (Tb1 (Tb1 u4))) mz mz x mz mz mz) mz w) /\ (blv_isBody w g k t e. i /\ blv_isBody t g j v e. i)) /\
				y = blv_isBody u g (yb_branch x k j) v)"))
		(theorem F blsBodyC ((O P H class) (i y j x set)) #"i = j /\ y = x -> (blsBody O P H i y <-> blsBody O P H j x)" (proof (by congr)))
		(define (eqs p) `(Lsyl (bi2i mSetEq) ,p))
		(theorem F blsBodyAt ((O P H class) (i y set)) #"iterEdge i y (blv_bodyRule O P H) <-> blsBody O P H i y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 e1) `(!! relationAt i1 y1 (exp (Lsyl blsBodyC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define (put names body) (foldr (λ (x p) `(!! xPut ,(car x) ,(cdr x) ,p)) body names))
		(theorem F blsEndC ((O P U H G K V X A B C class)) #"X = U /\ (A = G /\ (B = K /\ C = V)) -> (blv_end O P X H A B C <-> blv_end O P U H G K V)" (proof (by congr)))
		(define body-set '(xSetP (xSetP hU hG) (xSetP hK hV)))
		(theorem F blsEnd ((O P U H G K V class) (hU #"xSet U") (hG #"xSet G") (hK #"xSet K") (hV #"xSet V"))
			#"blv_end O P U H G K V -> sx_ind (blv_bodyRule O P H) (blv_isBody U G K V)"
			(named `(Lsyl (!! blsLeaf y1 i1 (Lsyl (bi2i blsBodyAt) (orld (orld (orld
				,(put '((u . hU) (g . hG) (k . hK) (v . hV))
					`(iand (mpbird (Lsyl blsEndC ,(all-of (at 5 2) (at 5 3) (at 5 4) (at 5 5))) ,(fst (up 4)))
						,(tr (at 5 1) (pair (pair (is 2 5) (is 3 5)) (pair (is 4 5) (is 5 5)))))))))))
				(iand Lid (La1i ,body-set)))))
		(def F local blsLetSide ((O P H U W G X F R T class)) wff #"(blv_isName X /\ blv_op P H G X F R T) /\ blv_record O U R mz W")
		(theorem F blsLetC ((O P H U W G X F R T A B C D E J K class))
			#"A = U /\ (B = W /\ (C = G /\ (D = X /\ (E = F /\ (J = R /\ K = T))))) -> (blsLetSide O P H A B C D E J K <-> blsLetSide O P H U W G X F R T)" (proof (by congr)))
		(theorem F blsNextC ((W G X T K V A B C D E J class))
			#"A = W /\ (B = G /\ (C = X /\ (D = T /\ (E = K /\ J = V)))) -> blv_isBody A (yb_set B C D) E J = blv_isBody W (yb_set G X T) K V" (proof (by congr)))
		(theorem F blsLet
			((O P H U W G X F R T K V class) (hU #"xSet U") (hW #"xSet W") (hG #"xSet G") (hX #"xSet X") (hF #"xSet F") (hR #"xSet R") (hT #"xSet T")
				(hK #"xSet K") (hV #"xSet V"))
			#"blsLetSide O P H U W G X F R T /\ sx_ind (blv_bodyRule O P H) (blv_isBody W (yb_set G X T) K V) -> sx_ind (blv_bodyRule O P H) (blv_isBody U G (yb_let X F K) V)"
			# G /\ x1 /\ z1 /\ y1 /\ x1 es. i1 /\ z1 es. i1, then the 9 names
			(let ((e (λ (k) (at 14 (+ 5 k)))))
				(named
					`(Lsyl
						(!! blsClose x1 z1 y1 i1 (Lsyl (bi2i blsBodyAt) (orld (orld (orrd
							,(put '((u . hU) (g . hG) (x . hX) (f . hF) (k . hK) (v . hV) (w . hW) (r . hR) (t . hT))
								`(iand
									(iand (mpbird (Lsyl blsLetC ,(all-of (e 1) (e 7) (e 2) (e 3) (e 4) (e 8) (e 9))) ,(up 14))
										(Lsyl smMem (iand ,(tr (at 14 1) (sym `(Lsyl blsNextC ,(all-of (e 7) (e 2) (e 3) (e 9) (e 5) (e 6))))) ,(at 14 4))))
									,(tr (at 14 3) (pair (pair (sym (e 1)) (sym (e 2))) (pair (pair refl (pair (sym (e 3)) (pair (sym (e 4)) (sym (e 5))))) (sym (e 6))))))))))))
						(iand (iand anl (iand anr anr)) (La1i (xSetP (xSetP hU hG) (xSetP (xSetP ,(num 5) (xSetP hX (xSetP hF hK))) hV))))))))
		(def F local blsBlocks ((O P H class) (i y set) (dummy u v w b d set)) wff
			(flat #"E. u y = pr (pr u mz) u \/
				E. u E. b E. d E. v E. w (((~ pr b mz e. d /\ blv_block O P H u b w) /\ pr (pr w d) v e. i) /\ y = pr (pr u (yb_set d b mz)) v)"))
		(theorem F blsBlocksC ((O P H class) (i y j x set)) #"i = j /\ y = x -> (blsBlocks O P H i y <-> blsBlocks O P H j x)" (proof (by congr)))
		(theorem F blsBlocksAt ((O P H class) (i y set)) #"iterEdge i y (blv_blocksRule O P H) <-> blsBlocks O P H i y"
			(with-dummies (d1 d2 d3 d4 d5) `(!! relationAt i1 y1 (exp (Lsyl blsBlocksC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F blsNoBlocks ((O P H U class) (hU #"xSet U")) #"sx_ind (blv_blocksRule O P H) (pr (pr U mz) U)"
			(named `(ax_mp tru (Lsyl (!! blsLeaf y1 i1 (Lsyl (bi2i blsBlocksAt) (orld
				,(put '((u . hU)) (tr (at 2 1) (pair (pair (is 2 2) refl) (is 2 2)))))))
				(iand Lid (La1i (xSetP (xSetP hU ,(num 0)) hU)))))))
		(def F local blsOneSide ((O P H U B D W class)) wff #"~ pr B mz e. D /\ blv_block O P H U B W")
		(theorem F blsOneC ((O P H U B D W E F J K class)) #"E = U /\ (F = B /\ (J = D /\ K = W)) -> (blsOneSide O P H E F J K <-> blsOneSide O P H U B D W)" (proof (by congr)))
		(theorem F blsSetC ((D B E F class)) #"E = D /\ F = B -> yb_set E F mz = yb_set D B mz" (proof (by congr)))
		(theorem F blsMoreBlocks ((O P H U B D V W class) (hU #"xSet U") (hB #"xSet B") (hD #"xSet D") (hV #"xSet V") (hW #"xSet W"))
			#"blsOneSide O P H U B D W /\ sx_ind (blv_blocksRule O P H) (pr (pr W D) V) -> sx_ind (blv_blocksRule O P H) (pr (pr U (yb_set D B mz)) V)"
			(let ((e (λ (k) (at 10 (+ 5 k)))))
				(named
					`(Lsyl
						(!! blsClose x1 z1 y1 i1 (Lsyl (bi2i blsBlocksAt) (orrd
							,(put '((u . hU) (b . hB) (d . hD) (v . hV) (w . hW))
								`(iand
									(iand (mpbird (Lsyl blsOneC ,(all-of (e 1) (e 2) (e 3) (e 5))) ,(up 10))
										(Lsyl smMem (iand ,(tr (at 10 1) (pair (pair (sym (e 5)) (sym (e 3))) (sym (e 4)))) ,(at 10 4))))
									,(tr (at 10 3) (pair (pair (sym (e 1)) (sym `(Lsyl blsSetC (iand ,(e 3) ,(e 2))))) (sym (e 4)))))))))
						(iand (iand anl (iand anr anr)) (La1i (xSetP (xSetP hU (abp_setSet hD (xSetP hB ,(num 0)))) hV)))))))

		(define (header . js) (joined 'iani (map (λ (j) (at-word 0 j)) js)))

		# -- Rows of 0 and of 1, for any set as a number
		(define nothing `(Lsyl xNone (iand ,refl anr)))
		(theorem F blsHit ((X W G class) (a set) (hx #"xSet X")) #"pr X a e. yb_set G X W <-> a = W"
			`(ibii (Lsyl (eori anr (sylc absurd anl ,refl)) (bi1i (smSetAt hx xSetS))) (Lsyl (bi2i (smSetAt hx xSetS)) (orld (iand ,refl Lid)))))
		(theorem F blsNone ((x set) (Q wff)) #"paLT x mz -> Q"
			'(sylc absurd (Lsyl ordZeroLeast (Lsyl lzUnderNat (iand (La1i pZeroNat) lzUnderNext))) Lid))
		(theorem F blsFirst ((x set)) #"paLT x u1 -> x = mz"
			(let ((next `(mpbird (La1i (ordLtCongR ,(bkM-suc 0))) Lid)))
				`(sylc ordLtOne (Lsyl lzUnderNat (iand (La1i pZeroNat) ,next)) ,next)))
		(define (below-one p) `(mpbird (Lsyl word_ltCongL ,p) (La1i ,(bkM-lt 0 1))))
		(theorem F blsRowNone () #"blv_row mz u1 mz"
			(named `(ax_mp tru (iand (!! iald i (!! iald w (La1i (Lsyl xNone (iand ,refl Lid))))) (!! iald k (La1i blsNone))))))
		(theorem F blsAtC ((A B W S class)) #"A = B -> (pr A W e. S <-> pr B W e. S)" (proof (by congr)))
		(theorem F blsIsC ((A B W class)) #"A = B -> (W = B <-> W = A)" (proof (by congr)))
		(theorem F blsRowOne ((K class) (hK #"xSet K")) #"blv_row (yb_set mz mz K) mz u1"
			(named `(ax_mp tru (iand
				(!! iald i (!! iald w (La1i (Lsyl
					(!! xPut k ,(num 0) (iand ,(below-one 'anr) ,(tr 'anl (sym `(mEqTrd (Lsyl Taddeq2 anr) (La1i (Tadd0 pZeroNat)))))))
					(Lsyl (eori anl ,nothing) (bi1i (smSetAt xSetS xSetS)))))))
				(!! iald k (La1i (!! xPut t hK (!! iald w
					(bitrd (Lsyl blsAtC (mEqTrd (Lsyl Taddeq2 (Lsyl blsFirst anl)) (La1i (Tadd0 pZeroNat))))
						(bitrd (La1i (blsHit ,(num 0))) (Lsyl blsIsC anr)))))))))))
		(theorem F blsOnlyZero ((bound k set)) #"A. k (pr k mz e. yb_set mz mz mz <-> paLT k u1)"
			`(ax_mp tru (!! iald k (La1i (ibii ,(below-one `(Lsyl (eori anl ,nothing) (bi1i (smSetAt xSetS ,(num 0))))) (Lsyl (bi2i (smSetAt xSetS ,(num 0))) (orld (iand blsFirst ,refl))))))))

		# -- The program
		(define const "(yb_const u40 (Tb1 u1))")
		(define exit "(linux_amd64_exit u1)")
		(define body (str "(yb_let u1 " const " " exit ")"))
		(define program (str "(yb_set mz mz (pr mz " body "))"))
		(define types "(yb_set mz u1 (yb_bv u40))")
		(define (cursor p t) (str "(blv_at " (text p) " " (text t) ")"))
		(define (cursor-set p t) (pS (num p) (num t)))
		(define word-type (pS (num 0) (num 64)))
		(define const-set (pS (num 0) (num 0) (num 64) (num 3)))
		(define exit-set (pS (num 4) (num 3) (num 1)))
		(define program-set (pS (num 5) (num 1) const-set exit-set))
		(define types-set `(abp_setSet ,(num 0) (xSetP ,(num 1) ,word-type)))
		(define (left k p) (if (= k 0) p `(orld ,(left (- k 1) p))))
		(theorem F blsConst ((P G class)) (str "blv_op P mz G u1 " const " (blv_put u1 u40 u1 mz mz mz (Tb1 u1)) (yb_bv u40)")
			# the first of the 10 cases of `blv_op`
			(named `(ax_mp tru ,(left 9
				(put `((n . ,(num 64)) (k . ,(num 3)))
					`(iand (iand ,(pair refl (pair refl (pair (is 1 2) (is 2 2)))) (mpbird (Lsyl blsBitsC (iand ,(at 2 1) ,(at 2 2))) (La1i ,(word-bits 3))))
						(iand ,(pair `(La1i (Teqcom (Tadd01 ,(bkM-nat 1)))) (pair (is 1 2) (pair refl (pair refl (pair refl (pair refl (is 2 2)))))))
							,(pair refl (is 1 2)))))))))
		(theorem F blsPutC ((O U V I J A B class))
			#"I = J /\ A = B -> (blv_record O U (blv_put I mz mz A mz mz mz) mz V <-> blv_record O U (blv_put J mz mz B mz mz mz) mz V)" (proof (by congr)))
		(theorem F blsExit ((P class)) (str "blv_end " octets " P " (cursor 192 2) " mz " types " " exit " " (cursor 256 3))
			(named `(ax_mp tru (orld (orrd
				(!! xPut c ,(num 1)
					(iand ,(pair refl (pair refl (is 1 1)))
						(iand (sylc xElL ,(pair (is 1 1) refl) (La1i (ax_mp tru (Lsyl (bi2i (smSetAt ,(num 1) ,word-type)) (orld (iand ,refl ,refl))))))
							(mpbird (Lsyl blsPutC (iand (La1i (Tadd01 ,(bkM-nat 22))) ,(at 1 1))) (La1i blsRecord192))))))))))
		(theorem F blsLetHere ((P class)) (str "blsLetSide " octets " P mz " (cursor 128 1) " " (cursor 192 2) " mz u1 " const " (blv_put u1 u40 u1 mz mz mz (Tb1 u1)) (yb_bv u40)")
			`(iani (iani (iani ,(bkM-nat 1) ,(nlt 4000 1)) blsConst) blsRecord128))
		(theorem F blsBodyHere ((P class)) (str "sx_ind (blv_bodyRule " octets " P mz) (blv_isBody " (cursor 128 1) " mz " body " " (cursor 256 3) ")")
			`(ax_mp
				(iani blsLetHere (ax_mp blsExit (blsEnd ,(cursor-set 192 2) ,types-set ,exit-set ,(cursor-set 256 3))))
				(blsLet ,(cursor-set 128 1) ,(cursor-set 192 2) ,(num 0) ,(num 1) ,const-set ,(pS (num 1) (num 64) (num 1) (num 0) (num 0) (num 0) (num 3)) ,word-type
					,exit-set ,(cursor-set 256 3))))
		(def F local blsBlockSide ((O P H U B V S K E W class) (dummy j t x set)) wff
			(flat #"(A. x (pr B x e. P <-> x = pr S K) /\ (blv_record O U (blv_put H mz mz B mz mz mz) E W /\ (blv_isFew E /\ blv_row S u1 E))) /\
				(A. j A. t (paLT j E /\ pr (ms j) t e. S -> E. x (blv_item O U j x /\ blv_kind H t x)) /\ sx_ind (blv_bodyRule O P H) (blv_isBody W S K V))"))
		(theorem F blsBlockC ((O P H U B V S K E W A C D J class))
			#"A = S /\ (C = K /\ (D = E /\ J = W)) -> (blsBlockSide O P H U B V A C D J <-> blsBlockSide O P H U B V S K E W)" (proof (by congr)))
		(theorem F blsBlockSideHere ()
			(str "blsBlockSide " octets " " program " mz " (cursor 64 0) " mz " (cursor 256 3) " mz " body " mz " (cursor 128 1))
			(named `(ax_mp tru (iand
				(iand (!! iald x (La1i (blsHit ,(num 0)))) ,(closed 'blsRecord64 `(iani pZeroNat ,(nlt 400 0)) 'blsRowNone))
				(iand (!! iald j (!! iald t (La1i ,nothing))) (La1i blsBodyHere))))))
		(theorem F blsBlock () (str "blv_block " octets " " program " mz " (cursor 64 0) " mz " (cursor 256 3))
			(named `(ax_mp tru
				,(put `((s . ,(num 0)) (k . ,program-set) (e . ,(num 0)) (w . ,(cursor-set 128 1)))
					`(mpbird (Lsyl blsBlockC ,(all-of (at 4 1) (at 4 2) (at 4 3) (at 4 4))) (La1i blsBlockSideHere))))))
		(theorem F blsBlocksHere () (str "sx_ind (blv_blocksRule " octets " " program " mz) (pr (pr " (cursor 64 0) " (yb_set mz mz mz)) " (cursor 256 3) ")")
			`(ax_mp
				(iani (iani (mt (Lsyl xNone (iand ,refl Lid)) ,(ne 0 1)) blsBlock) (blsNoBlocks ,(cursor-set 256 3)))
				(blsMoreBlocks ,(cursor-set 64 0) ,(num 0) ,(num 0) ,(cursor-set 256 3) ,(cursor-set 256 3))))
		(theorem F blsToC ((O U R V W class)) #"V = W -> (blv_record O U R mz V <-> blv_record O U R mz W)" (proof (by congr)))
		(theorem F blsDomainC ((D E N class) (bound k set)) #"D = E -> (A. k (pr k mz e. D <-> paLT k N) <-> A. k (pr k mz e. E <-> paLT k N))" (proof (by congr)))
		(theorem F blsIndC ((R U V D E class)) #"D = E -> (sx_ind R (pr (pr U D) V) <-> sx_ind R (pr (pr U E) V))" (proof (by congr)))
		(theorem F blsAll () (str "blv_blocks " octets " " program " mz u1 " (cursor 64 0) " " (cursor 256 3))
			(named `(iani
				(ax_mp tru (!! xPut w ,(cursor-set 128 1) (mpbird (Lsyl blsToC anr) (La1i blsRecord64))))
				(ax_mp tru (!! xPut d (abp_setSet ,(num 0) ,(pS (num 0) (num 0)))
					(iand (mpbird (Lsyl (!! blsDomainC k) anr) (La1i (!! blsOnlyZero k))) (mpbird (Lsyl blsIndC anr) (La1i blsBlocksHere))))))))
		(def F local blsSpellSide ((O K R P N T class) (dummy h set)) wff
			(flat #"(blv_header O N R /\ (blv_small N T /\ blv_row P mz N)) /\
				E. h ((R = mz /\ h = mz \/ R = u1 /\ h = blv_up) /\ blv_blocks O P h N (blv_at u40 mz) (blv_at K T))"))
		(theorem F blsSpellC ((O K R P N T A B class)) #"A = N /\ B = T -> (blsSpellSide O K R P A B <-> blsSpellSide O K R P N T)" (proof (by congr)))
		(theorem F blsRankC ((O P H J N U V class)) #"H = J -> (blv_blocks O P H N U V <-> blv_blocks O P J N U V)" (proof (by congr)))
		(theorem F blsWhole () (str "blsSpellSide " octets " u100 mz " program " u1 (Tb1 u1)")
			(named `(iani
				(iani (iani ,(header 0 1 2) ,(header 3 4 5 6 7)) (iani (iani ,(nlt 250000 1) ,(nlt 2000000 3)) (blsRowOne (xSetP ,(num 0) ,program-set))))
				(ax_mp tru (!! xPut h ,(num 0) (iand (orld (iand ,refl anr)) (mpbird (Lsyl blsRankC anr) (La1i blsAll))))))))
		(theorem F pub bls_spells () #"blv_spells bls_octets u100 mz bls_program"
			(named `(ax_mp tru
				,(put `((n . ,(num 1)) (t . ,(num 3))) `(mpbird (Lsyl blsSpellC (iand ,(at 2 1) ,(at 2 2))) (La1i blsWhole))))))
	))
