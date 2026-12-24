# The numbers of a new object
(define-library (backend collector proof numbers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) sym)
		(only (backend collector proof pure) ref-kind)
		(prefix (only (backend collector proof clear) F) backend/collector/proof/clear:)
		(prefix (only (backend collector proof made) F) backend/collector/proof/made:)
		(prefix (only (backend object proof newcode) F) backend/object/proof/newcode:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/numbers"))
		(import-unit F backend/collector/proof/clear:F)
		(import-unit F backend/collector/proof/made:F)
		(import-unit F backend/object/proof/newcode:F)
		(define str string-append)

		(theorem F cgq_bound_ ((P Q class)) #"(pNat P /\ pNat Q) /\ (~ paLT Q P /\ ~ paLT u800000000000 Q) -> ~ paLT u800000000000 P"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub cgq_bounds ((N M H L A P Q class))
			#"obl_store N M H L A P Q -> (pNat P /\ ~ paLT u800000000000 P) /\ (pNat Q /\ ~ paLT u800000000000 Q)"
			(let ((end 'obl_storeEnd))
				`(iand (iand ,(pth end 'anl 'anl) (Lsyl cgq_bound_ ,end)) (iand ,(pth end 'anl 'anr) ,(pth end 'anr 'anr)))))

		# --The sizes, c the octets up to a multiple of 8
		(define nats #"((pNat p /\ pNat x) /\ (pNat y /\ pNat c)) /\ ((pNat v /\ pNat j) /\ (pNat w /\ pNat z))")
		(define eqs #"((v = pAdd p (pMul u8 (pAdd x u1)) /\ j = pAdd (pMul u8 (pAdd x u1)) c) /\ (w = pAdd p j /\ z = pAdd p (pMul u8 x)))")
		(define (sums p) (str "(" nats #") /\ " eqs " -> " p))
		(theorem F cgq_start_ ((p x y c v j w z set)) (sums "pAdd (pAdd p (pMul u8 x)) u8 = v") (proof (by lia :cert ((0 -1)))))
		(theorem F cgq_end_ ((p x y c v j w z set)) (sums "pAdd p j = pAdd v c") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F cgq_head_ ((p x y c v j w z set)) (sums "pAdd z u8 = v") (proof (by lia :cert ((0 -1) (3 1)))))
		(theorem F cgq_word_ ((p x y c v j w z set))
			(sums #"~ paLT u800000000000 p -> paLT x u80000000 /\ paLT y u100000000 -> paLT c (pAdd y u8) -> paLT w u1000000000000")
			(proof (by lia :cert ((1 1) (2 1) (4 1) (5 8) (6 1) (7 1)))))
		(define small #"((paLT x u80000000 /\ paLT y u100000000) /\ ~ (x = mz /\ y = mz))")
		(define (sizes v j w z h)
			(str "((" small #" /\ (cgc_tile " v " x y p " j #" /\ (pAdd p " j " = " w #" /\ yb_bits u40 " w "))) /\\ (cgc_head x y " h #" /\ (pNat " z #" /\ pAdd " z " u8 = " v ")))"))
		(theorem F cgq_roundLt ((B C class)) #"cgc_round B C -> paLT C (pAdd B u8)" (named '(Lsyl anr anr)))
		(theorem F cgq_tileEx ((V R B Q N class) (c set) (bound k set)) #"cgc_round B c /\ obl_region V R c Q N -> E. k (cgc_round B k /\ obl_region V R k Q N)"
			(put-names '() `((k ,V)) (λ (lf eq) (lf '(and (cgc_round B k) (obl_region V R k Q N)) 'Lid))))
		(theorem F cgq_tileOf ((V R B Q N class) (c set) (bound k set)) #"cgc_round B c /\ obl_region V R c Q N -> cgc_tile V R B Q N" '(!! cgq_tileEx k))
		(theorem F cgq_sizesAt ((p x y c v j w z h set) (bound k set))
			(str "((" nats #") /\ " eqs #") /\ ((~ paLT u800000000000 p /\ " small #") /\ (cgc_round y c /\ h = pAdd (pAdd u8000000000000000 (pMul u100000000 x)) y)) -> " (sizes "v" "j" "w" "z" "h"))
			(let* ((nat (λ path (apply pth (cons 'anl (cons 'anl path))))) (small (pth 'anr 'anl 'anr)) (round (pth 'anr 'anr 'anl)))
				`(iand
					(iand ,small (iand
						(Lsyl (!! cgq_tileOf k) (iand ,round (iand
							(iand (iand ,(nat 'anr 'anl 'anl) ,(nat 'anl 'anl 'anr)) (iand ,(nat 'anl 'anr 'anr) (iand ,(nat 'anl 'anl 'anl) ,(nat 'anr 'anl 'anr))))
							(iand (Lsyl cgq_start_ anl) (Lsyl cgq_end_ anl)))))
						(iand ,(sym (pth 'anl 'anr 'anr 'anl))
							(Lsyl obl_bits48 (iand ,(nat 'anr 'anr 'anl) ,(mps 'cgq_word_ 'anl (pth 'anr 'anl 'anl) (fst small) `(Lsyl cgq_roundLt ,round)))))))
					(iand (iand ,(fst small) ,(pth 'anr 'anr 'anr)) (iand ,(nat 'anr 'anr 'anr) (Lsyl cgq_head_ anl))))))
		(theorem F cgq_sizesOut ((p x y v1 j1 w1 z1 h1 set) (bound v j w z h set))
			(str (sizes "v1" "j1" "w1" "z1" "h1") " -> E. v E. j E. w E. z E. h " (sizes "v" "j" "w" "z" "h"))
			(put-names '() (map (λ (n) (list n V)) '(v j w z h)) (λ (lf eq)
				(lf '(and (and (and (and (paLT x (u80000000)) (paLT y (u100000000))) (not (and (= x (mz)) (= y (mz)))))
						(and (cgc_tile v x y p j) (and (= (pAdd p j) w) (yb_bits (u40) w)))) (and (cgc_head x y h) (and (pNat z) (= (pAdd z (u8)) v)))) 'Lid))))
		(theorem F pub cgq_sizes ((p x y set) (bound v j w z h set))
			(str #"(pNat p /\ ~ paLT u800000000000 p) /\ ((pNat x /\ pNat y) /\ " small ") -> E. v E. j E. w E. z E. h " (sizes "v" "j" "w" "z" "h"))
			# facts: 1 the round octets, then v1, j1, w1, z1, h1, each finite and equal to its term
			(let* ((of (λ (d . path) (apply pth (cons (up d) path)))) (np (λ (d) (of d 'anl 'anl))) (nx (λ (d) (of d 'anr 'anl 'anl))) (ny (λ (d) (of d 'anr 'anl 'anr)))
					(nc (λ (d) `(Lsyl cgc_roundNat ,(at d 1)))) (n (λ (i) `(Lsyl indNatCv ,(fst (at 6 i))))) (is (λ (i) (snd (at 6 i))))
					(plus (λ (p q) `(sylc pAddNat ,p ,q))) (times (λ (k p) `(sylc pMulNat (La1i ,(bkM-nat k)) ,p)))
					(slots (λ (d) (times 8 (plus (nx d) `(La1i ,(bkM-nat 1)))))))
				`(Lmpd (Lsyl (!! cgc_roundOf c k r) ,(pth 'anr 'anl 'anr)) ,(elim '(c)
					`(!! opsUseNat v1 ,(plus (np 1) (slots 1)) (!! opsUseNat j1 ,(plus (slots 2) (nc 2)) (!! opsUseNat w1 ,(plus (np 3) `(Lsyl indNatCv ,(fst 'anr)))
						(!! opsUseNat z1 ,(plus (np 4) (times 8 (nx 4))) (!! opsUseNat h1 ,(plus (plus `(La1i ,(bkM-nat (expt 2 63))) (times (expt 2 32) (nx 5))) (ny 5))
							(Lsyl (!! cgq_sizesOut v j w z h) (Lsyl (!! cgq_sizesAt k) (iand
								(iand (iand (iand (iand ,(np 6) ,(nx 6)) (iand ,(ny 6) ,(nc 6))) (iand (iand ,(n 2) ,(n 3)) (iand ,(n 4) ,(n 5))))
									(iand (iand ,(is 2) ,(is 3)) (iand ,(is 4) ,(is 5))))
								(iand (iand ,(of 6 'anl 'anr) ,(of 6 'anr 'anr)) (iand ,(at 6 1) ,(is 6)))))))))))))))

		# --The new object
		(theorem F cgq_madeAt ((I X Y O H class) (k s d set) (bound e set))
			#"(yo_makes I X Y O H /\ ~ (X = mz /\ Y = mz)) /\ (k = yo_refKind /\ (s = seq_rep (yo_ofObj mz) X /\ d = seq_rep mz Y)) -> k = yo_refKind /\ (((pNat O /\ ~ E. e pr O e e. I) /\ (s = seq_rep (yo_ofObj mz) X /\ d = seq_rep mz Y)) /\ H = yb_set I O (yo_object k X Y s d))"
			(let ((made '(Lsyl (!! cgf_makesE e) anl)))
				`(iand anrl (iand (iand ,(fst made) anrr) (mEqTrd ,(snd made)
					,(congr 'congr_yb_set same same (congr 'congr_yo_object (sym 'anrl) same same (sym (pth 'anr 'anr 'anl)) (sym (pth 'anr 'anr 'anr)))))))))
		(theorem F pub cgq_made ((I X Y O H class) (bound k s d e set))
			#"yo_makes I X Y O H /\ ((pNat X /\ pNat Y) /\ ~ (X = mz /\ Y = mz)) -> E. k E. s E. d (k = yo_refKind /\ (((pNat O /\ ~ E. e pr O e e. I) /\ (s = seq_rep (yo_ofObj mz) X /\ d = seq_rep mz Y)) /\ H = yb_set I O (yo_object k X Y s d)))"
			`(!! xPut k ,ref-kind (Lmpd (Lsyl (!! obl_repSet s ,(pS (num 1) (num 0))) ,(pth 'anl 'anr 'anl 'anl)) (!! eximd s (exp
				(Lmpd (Lsyl (!! obl_repSet d ,(num 0)) ,(pth (up 2) 'anr 'anl 'anr)) (!! eximd d (exp
					(Lsyl (!! cgq_madeAt e) (iand (iand ,(pth (up 3) 'anl) ,(pth (up 3) 'anr 'anr)) (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))))))))))

		# --The counts that the lowering knows
		(define word (pS (num 0) (num 64)))
		(theorem F cgq_atIs ((G Y T X class)) #"yb_at G Y T X -> pr Y (pr T X) e. G" 'Lid)
		(define (known-at ty) `(exp (exp ,(mps 'obl_knownNum
			(mps `(obl_knownIs ,word hX) `(iand ,(pth 'anll 'anr 'anr 'anl) ,(ty `(Lsyl obl_formNew ,(pth 'anll 'anl 'anl)))) '(Lsyl cgq_atIs anr)) 'anlr))))
		(theorem F pub cgq_knownSlots ((U A C D E I X class) (g r b set) (hX #"xSet X"))
			#"obl_inBody (sx_oNew r b U A C D) E g -> sx_isNat I /\ ol_known r E = sx_kNum I -> yb_at g (natv r) (yb_bv u40) X -> X = natv I" (known-at fst))
		(theorem F pub cgq_knownOctets ((U A C D E I X class) (g r b set) (hX #"xSet X"))
			#"obl_inBody (sx_oNew r b U A C D) E g -> sx_isNat I /\ ol_known b E = sx_kNum I -> yb_at g (natv b) (yb_bv u40) X -> X = natv I" (known-at (λ (p) (pth p 'anr 'anl))))))
