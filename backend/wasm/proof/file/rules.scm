# The rules of binary.mm0 as theorems on classes, in any context `G`
(define-library (backend wasm proof file rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (bootstrap sx enc ind) F) bootstrap/sx/enc/ind:)
		(prefix (only (model wasm wasm32 example vec) F) model/wasm/wasm32/example/vec:)
		(prefix (only (model wasm wasm32 binary) F) model/wasm/wasm32/binary:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/file/rules"))
		(import-unit F model/wasm/wasm32/binary:F)
		(import-unit F model/wasm/wasm32/example/vec:F)
		(import-unit F bootstrap/sx/enc/ind:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define F (congr-lemmas F '((pr 2 #f))))

		(theorem F pub bwr_byte ((X S N class)) #"xSet X /\ seq_of S N seq_univ -> wb_byte (seq_cons X S) X S"
			`(iand
				,(get-names `((i (La1i ,(num 0))) (x anl)) (λ (lf eq)
					`(iand (iand anlr anr) (mpbird (sylc seq_consHead (Lsyl anr anll) anlr) anr))))
				(opsSym (Lsyl w32ex_dropCons anr))))

		# -- The least classes. Q is the body of the rule R at the sets i and y, S that at the class Y
		(theorem F bwr_mem ((x i set) (T class)) #"x = T /\ x es. i -> T e. i" '(sylc xElL anl (Lsyl sx_elOf (Lsyl (bi2i mMember) anr))))
		(theorem F bwr_in0 ((G wff) (R Y class) (bound i y set) (Q (wff i y)) (S (wff i)) (e #"iterEdge i y R <-> Q") (c #"y = Y -> (Q <-> S)")
				(hy #"G -> xSet Y") (h #"G -> S"))
			#"G -> wb_ind R Y"
			'(Lmpd hy (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i e) (mpbird (Lsyl c anr) (Lsyl h anl))))))))
		(theorem F bwr_in1 ((G wff) (R X Y class) (bound i x y set) (Q (wff i y)) (S (wff i)) (e #"iterEdge i y R <-> Q") (c #"y = Y -> (Q <-> S)")
				(hx #"G -> wb_ind R X") (hy #"G -> xSet Y") (h #"G /\ X e. i -> S"))
			#"G -> wb_ind R Y"
			'(Lmpd hy (Lmpd hx (!! sx_indI1c x y (exp (exp (!! iald i (exp (Lsyl (bi2i e) (mpbird (Lsyl c anlr)
				(Lsyl h (iand an3l (Lsyl bwr_mem (iand anllr anr))))))))))))))
		(def F local bwr_from3 ((R class) (a1 a2 a3 y set) (dummy i set)) wff #"A. i (a1 es. i /\ (a2 es. i /\ a3 es. i) -> iterEdge i y R)")
		(theorem F bwr_step3 ((R class) (b1 b2 b3 a1 a2 a3 d set) (bound y i set))
			#"(incl b1 d /\ (incl b2 d /\ incl b3 d)) /\ y es. d -> (sx_in R b1 a1 /\ (sx_in R b2 a2 /\ sx_in R b3 a3)) /\ bwr_from3 R a1 a2 a3 y -> sx_in R d y"
			(let ((in (λ steps `(sylc sx_inLeast ,(apply pth (ilist 'anlr 'anl steps)) (sylc sx_lcDown ,(apply pth (ilist 'anll 'anl steps)) anr)))))
				`(exp (iand anlr (!! iald i (exp
					(Lmpd (Lmpd (iand ,(in 'anl) (iand ,(in 'anr 'anl) ,(in 'anr 'anr))) (Lsyl (!! eal i) ,(pth 'anlr 'anr)))
						(sylc sx_lcAt anr ,(pth 'anll 'anr)))))))))
		(theorem F bwr_in3 ((G wff) (R X1 X2 X3 Y class) (bound i x1 x2 x3 y set) (Q (wff i y)) (S (wff i)) (e #"iterEdge i y R <-> Q") (c #"y = Y -> (Q <-> S)")
				(h1 #"G -> wb_ind R X1") (h2 #"G -> wb_ind R X2") (h3 #"G -> wb_ind R X3") (hy #"G -> xSet Y")
				(h #"G /\ (X1 e. i /\ (X2 e. i /\ X3 e. i)) -> S"))
			#"G -> wb_ind R Y"
			(lets ((use (λ (x p q) `(!! opsUse ,x ,p ,q)))
					(from (λ (x d h) `(Lsyl (bi1i sx_indS) (mpbird (Lsyl sx_indCong ,(at d x)) (Lsyl ,h ,(up d)))))))
				(use 'y 'hy (use 'x1 '(Lsyl sx_indSet (Lsyl h1 anl)) (use 'x2 `(Lsyl sx_indSet (Lsyl h2 ,(up 2))) (use 'x3 `(Lsyl sx_indSet (Lsyl h3 ,(up 3)))
					(use 'b1 (from 2 4 'h1) (use 'b2 (from 3 5 'h2) (use 'b3 (from 4 6 'h3)
						(use 'u '(La1i (! ws_hull2 b1 b2 u)) (use 'v '(La1i (! ws_hull2 u b3 v)) (use 'd '(La1i (! hullExists v y d))
							`(mpbid (Lsyl sx_indCong ,(at 10 1)) (Lsyl sx_indOf (sylc (!! bwr_step3 y i)
								(iand (iand
										(sylc ws_inclTr (sylc ws_inclTr ,(fst (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10)))
										(iand (sylc ws_inclTr (sylc ws_inclTr ,(snd (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10)))
											(sylc ws_inclTr ,(snd (at 10 9)) ,(fst (at 10 10)))))
									,(snd (at 10 10)))
								(iand (iand ,(at 10 5) (iand ,(at 10 6) ,(at 10 7)))
									(!! iald i (exp (Lsyl (bi2i e) (mpbird (Lsyl c ,(at 11 1))
										(Lsyl h (iand ,(up 11)
											(iand (Lsyl bwr_mem (iand ,(at 11 2) ,(pth 'anr 'anl)))
												(iand (Lsyl bwr_mem (iand ,(at 11 3) ,(pth 'anr 'anr 'anl)))
													(Lsyl bwr_mem (iand ,(at 11 4) ,(pth 'anr 'anr 'anr)))))))))))))))))))))))))))

		# -- LEB128
		(def F local bwr_lebStep ((I Y class) (dummy s n o x p b q j m set)) wff
			#"E. s E. n E. o E. x E. p E. b E. q (Y = pr (pr s n) (pr o (pr x p)) /\ ((finiteNat n /\ finiteNat x) /\ wb_byte o b q) /\ (wb_lebLast s n b x /\ p = q \/ ~ paLT b u80 /\ E. j E. m (((finiteNat j /\ ~ j = mz) /\ pAdd j wb_7 = n) /\ (pr (pr s j) (pr q (pr m p)) e. I /\ pAdd x u80 = pAdd (pMul u80 m) b))))")
		(theorem F bwr_lebStepC ((I J Y Z class)) #"I = J /\ Y = Z -> (bwr_lebStep I Y <-> bwr_lebStep J Z)" (proof (by congr)))
		(theorem F bwr_lebAt ((i y set)) #"iterEdge i y wb_lebRule <-> bwr_lebStep i y"
			(with-dummies (s n o x p b q j m) '(!! relationAt i1 y1 (exp (Lsyl bwr_lebStepC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))))
