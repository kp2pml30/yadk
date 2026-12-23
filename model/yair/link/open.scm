(define-library (model yair link open)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(prefix (only (model yair object machine) F) model/yair/object/machine:)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (model yair link safe) F) model/yair/link/safe:))
	(export F)
	(begin
		(define F (unit "model/yair/link/open"))
		(import-unit F model/yair/object/machine:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F model/yair/link/safe:F)
		(def F yl_at ((H M G class)) class #"pr (pr H M) G")
		(def F yl_or ((A B class) (dummy x set)) class #"{x | x ec. A \/ x ec. B}")
		(def F yl_out ((B class)) class #"pr (Tb1 (Tb0 (Tb1 u1))) B")
		(def F yl_wait ((B class)) class #"pr (Tb0 (Tb1 (Tb1 u1))) B")
		(def F yl_open ((P N class) (dummy x b s c set)) class
			#"{x | x ec. P \/ E. b E. s E. c (x = pr b (pr s (yl_out b)) /\ pr b (pr s c) e. N)}")
		(def F yl_fun ((G class) (dummy i x y set)) wff #"A. i A. x A. y (pr i x e. G -> pr i y e. G -> x = y)")
		(def F yl_back ((P G K H M A T class) (dummy j q set)) wff
			#"yl_fun A /\ E. j E. q ((yb_at G K (yb_code (yb_types A)) j /\ yo_enters P j A q) /\ T = yo_state H M A q)")
		(def F yl_ready ((P R C W G class) (dummy f k i n a t set)) wff
			#"A. f A. k A. i A. n A. a (pr C (pr (pr W G) (pr f (pr k (yl_at i n a)))) e. R -> E. t yl_back P G k i n a t)")
		(def F yl_step ((P N X Q R class) (dummy s t h m g b c e f k i n a r set)) class
			#"relationClass s t (pr s t e. yo_step (yl_open P N) \/ E. h E. m E. g E. b E. c (pr b (pr (yb_types g) c) e. N /\ (E. e ((s = yo_state h m g (yl_out b) /\ pr c (pr (yl_at h m g) e) e. Q) /\ (c ec. X /\ t = pr e mz \/ ~ c ec. X /\ t = pr e (yo_state h m g (yl_wait (pr b c))))) \/ E. f E. k E. i E. n E. a E. r (((s = yo_state h m g (yl_wait (pr b c)) /\ yl_ready (yl_open P N) R c (pr h m) g) /\ pr c (pr (yl_at h m g) (pr f (pr k (yl_at i n a)))) e. R) /\ (yl_back (yl_open P N) g k i n a r /\ t = pr f r)))))")
		(def F yl_start ((P N class)) class #"yo_start (yl_open P N)")
		(def F yl_traces ((P N X Q R class)) class #"traces (yl_start P N) (yl_step P N X Q R)")

		(define F (congr-lemmas F '((yo_newStep 6 #t) (yo_valueOp 5 #t) (yo_step 1 #f) (yo_start 1 #f) (traces 2 #f))))
		(theorem F yoNone ((A class) (Q wff)) #"A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F yoOpen0 ((P class)) #"yl_open P mz = P"
			`(!! ax_gen y (bitr
				(!! mBeta x @ oreqd xClel (!! exeqd b @ !! exeqd s @ !! exeqd c @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
				(ibii (eori Lid (!! eex b @ !! eex s @ !! eex c @ Lsyl yoNone anr)) orl))))
		(theorem F yoPairIs ((a b y set) (bound s t set)) #"zOp a b y -> E. s E. t zOp s t y"
			(put-as 's 'xSetS (put-as 't 'xSetS
				`(Lsyl (bi2i xOp) (mEqTrd (Lsyl (bi1i xOp) ,(up 2)) (opsSym ,(cong2 (at 2 1) (at 2 2))))))))
		(theorem F yoPairs ((R class) (bound s t y set) (h #"y ec. R -> E. s E. t zOp s t y")) #"relationClass s t (pr s t e. R) = R"
			`(!! ax_gen y (bitr relationBit (ibii
				(!! eex s @ !! eex t @ Lsyl ylMem (iand (Lsyl (bi1i xOp) anl) anr))
				(Lmpd h (!! eximd s @ !! eximd t @ exp @ iand anr
					@ Lsyl (bi2i (!! df_clel y)) @ Lsyl (!! iex y) @ iand (Lsyl (bi1i xOp) anr) anl))))))
		(theorem F yoRel ((bound a b s t set) (P (wff a b))) #"relationClass s t (pr s t e. relationClass a b P) = relationClass a b P"
			'(!! yoPairs s t y (Lsyl (!! eex a @ !! eex b @ Lsyl (!! yoPairIs s t) anl) (bi1i relationBit))))
		(define (dummies n) (map (λ (i) (string->symbol (string-append "q" (number->string i)))) (iota 1 1 (+ n 1))))
		(theorem F yoStepRel ((P class) (bound s t set)) #"relationClass s t (pr s t e. yo_step P) = yo_step P"
			(with-dummies ,(dummies 18) 'yoRel))
		(theorem F yoStep0 ((P class)) #"yl_step P mz mz mz mz = yo_step P"
			(with-dummies ,(dummies 7) '(Teqtr
				(ax_mp tru @ !! mAbsCond p @ !! exeqd s @ !! exeqd t @ aneq2d @ La1i @ ibii
					(eori (xElR (ax_mp yoOpen0 congr_yo_step))
						(!! eex h @ !! eex m @ !! eex g @ !! eex b @ !! eex c @ Lsyl yoNone anl))
					(Lsyl orl (xElR (Teqcom (ax_mp yoOpen0 congr_yo_step)))))
				(!! yoStepRel s t))))
		(theorem F pub yl_closed ((P class)) #"yl_traces P mz mz mz mz = yo_traces P"
			'(ax_mp (iani (ax_mp yoOpen0 congr_yo_start) yoStep0) congr_traces))))
