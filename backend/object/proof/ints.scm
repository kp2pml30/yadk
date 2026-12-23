# The ops of `int`, passed through
(define-library (backend object proof ints)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(backend object proof simtac)
		(only (backend object proof opinv) el el-ex el-and el-or leaf inj)
		(prefix (only (backend object proof sims) F) backend/object/proof/sims:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/ints"))
		(import-unit F backend/object/proof/sims:F)
		(define F (congr-lemmas F '((yb_int 3 #t))))

		(theorem F obl_intVal ((F G V class) (bound n z set)) #"yb_int F G V -> E. n E. z (V = pr (yb_bv n) z /\ yb_bits n z)"
			(named '(!! eximi n (!! eximi z anl))))
		(theorem F obl_intOp ((P D F G M V class)) #"yb_int F G V -> yb_op P D F G M V M mz"
			(named `(orld (orld (iand (orld (orrd Lid)) (iand ,same ,same))))))
		(theorem F obl_doesInt ((P D F G M V N X class)) #"abp_ybFunOp F /\ yb_int F G V -> V = pr (yb_bv N) X /\ yb_bits N X -> obl_does P D F G M (yb_bv N) X"
			`(exp (iand anll (iand (Lsyl obl_intOp (mpbid ,(congr 'congr_yb_int same same 'anrl) anlr)) (Lsyl anl (Lsyl anr anrr))))))

		# The op I of OPS, by its tag, with the operands A and B: what its values have by its definition
		(define ops '(yb_add yb_sub yb_eq yb_ltu yb_zext yb_trunc yb_shl yb_lshr))
		(define rests
			'((and (= N w1) (paRem (pAdd x1 y1) (pow2 w1) Z)) (and (= N w1) (paRem (pAdd Z y1) (pow2 w1) x1))
				(and (= N (u1)) (or (and (= x1 y1) (= Z (u1))) (and (not (= x1 y1)) (= Z (mz)))))
				(and (= N (u1)) (or (and (paLT x1 y1) (= Z (u1))) (and (not (paLT x1 y1)) (= Z (mz)))))
				(and (and (= N a1) (not (paLT a1 w1))) (= Z x1)) (and (and (= N a1) (not (paLT w1 a1))) (paRem x1 (pow2 a1) Z))
				(and (= N w1) (paRem (pMul x1 (pow2 a1)) (pow2 w1) Z)) (and (= N w1) (word_div x1 (pow2 a1) Z))))
		(define (two? i) (< i 4))
		(define (int-of i)
			(let ((op (list-ref ops i)) (word '(yb_at G b1 (yb_bv w1) x1)))
				(named (put-names '() (if (two? i) `((a1 hA) (b1 hB) (w1 ,V) (x1 ,V) (y1 ,V)) `((b1 hB) (a1 hA) (w1 ,V) (x1 ,V))) (λ (lf eq)
					`(iand ,(lf (if (two? i) '(and (yb_at G a1 (yb_bv w1) x1) (yb_at G b1 (yb_bv w1) y1)) word) 'anl)
						,(dis (remainder i 4) 4 `(iand ,(lf `(= F (,op a1 b1)) same) ,(lf (list-ref rests i) 'anr)))))))))
		(theorem F obl_ofAdd ((G N Z A B class) (w x y set) (hA #"xSet A") (hB #"xSet B"))
			#"(yb_at G A (yb_bv w) x /\ yb_at G B (yb_bv w) y) /\ (N = w /\ paRem (pAdd x y) (pow2 w) Z) -> yb_int2 (yb_add A B) G N Z" (int-of 0))
		(theorem F obl_ofSub ((G N Z A B class) (w x y set) (hA #"xSet A") (hB #"xSet B"))
			#"(yb_at G A (yb_bv w) x /\ yb_at G B (yb_bv w) y) /\ (N = w /\ paRem (pAdd Z y) (pow2 w) x) -> yb_int2 (yb_sub A B) G N Z" (int-of 1))
		(theorem F obl_ofEq ((G N Z A B class) (w x y set) (hA #"xSet A") (hB #"xSet B"))
			#"(yb_at G A (yb_bv w) x /\ yb_at G B (yb_bv w) y) /\ (N = u1 /\ (x = y /\ Z = u1 \/ ~ x = y /\ Z = mz)) -> yb_int2 (yb_eq A B) G N Z" (int-of 2))
		(theorem F obl_ofLtu ((G N Z A B class) (w x y set) (hA #"xSet A") (hB #"xSet B"))
			#"(yb_at G A (yb_bv w) x /\ yb_at G B (yb_bv w) y) /\ (N = u1 /\ (paLT x y /\ Z = u1 \/ ~ paLT x y /\ Z = mz)) -> yb_int2 (yb_ltu A B) G N Z" (int-of 3))
		(theorem F obl_ofZext ((G N Z A B class) (w x set) (hA #"xSet A") (hB #"xSet B"))
			#"yb_at G B (yb_bv w) x /\ ((N = A /\ ~ paLT A w) /\ Z = x) -> yb_int1 (yb_zext A B) G N Z" (int-of 4))
		(theorem F obl_ofTrunc ((G N Z A B class) (w x set) (hA #"xSet A") (hB #"xSet B"))
			#"yb_at G B (yb_bv w) x /\ ((N = A /\ ~ paLT w A) /\ paRem x (pow2 A) Z) -> yb_int1 (yb_trunc A B) G N Z" (int-of 5))
		(theorem F obl_ofShl ((G N Z A B class) (w x set) (hA #"xSet A") (hB #"xSet B"))
			#"yb_at G B (yb_bv w) x /\ (N = w /\ paRem (pMul x (pow2 A)) (pow2 w) Z) -> yb_int1 (yb_shl A B) G N Z" (int-of 6))
		(theorem F obl_ofLshr ((G N Z A B class) (w x set) (hA #"xSet A") (hB #"xSet B"))
			#"yb_at G B (yb_bv w) x /\ (N = w /\ word_div x (pow2 A) Z) -> yb_int1 (yb_lshr A B) G N Z" (int-of 7))

		# The op I on names of the program, so on those of the output by LEMMA above
		(define (up-of i lemma)
			(let* ((rest (λ (j) (snd (inj (num 1) (pS (num i) V V) (num 1) (pS (num j) V V) (fst 'anr)))))
					(names (inj V V V V (snd (inj (num i) (pS V V) (num i) (pS V V) (rest i)))))
					(word (λ (eq p) (mps `(obl_envWord ,V ,V) (fst (up 3)) `(mpbird ,(congr 'congr_yb_at same eq same same) ,p))))
					(done (λ (or p) (ex '(n1 z1) `(iand ,(at 3 1) (,or ,p)))))
					(yes (if (two? i)
						(done 'orld `(Lsyl (,lemma obl_ms2Set obl_ms2Set) (iand (iand ,(word (fst names) (fst (at 3 2))) ,(word (snd names) (snd (at 3 2)))) ,(snd 'anr))))
						(done 'orrd `(mpbird ,(congr 'congr_yb_int1 `(sylc xPairEq ,same (sylc xPairEq ,same (sylc xPairEq ,(fst names) ,same))) same same same)
							(Lsyl (,lemma ,V obl_ms2Set) (iand ,(word (snd names) (at 3 2)) ,(snd 'anr)))))))
					(case (λ (j) (leaf (if (= i j) yes `(xTag ,(num i) ,(num j) ,(ne i j) ,same ,(rest j)))))))
				(named `(exp ,(el 'anr (el-ex '(n1 z1) (el-and (el-or (el-ex '(a1 b1 w1 x1 y1) (el-and (apply el-or (map case (iota 0 1 4)))))
					(el-ex '(b1 a1 w1 x1) (el-and (apply el-or (map case (iota 4 1 8)))))))))))))
		(theorem F obl_upAdd ((L A G P Q V class) (a b t set)) #"obl_env L A G t P Q -> yb_int (yb_add a b) G V -> yb_int (yb_add (ms (ms a)) (ms (ms b))) t V" (up-of 0 'obl_ofAdd))
		(theorem F obl_upSub ((L A G P Q V class) (a b t set)) #"obl_env L A G t P Q -> yb_int (yb_sub a b) G V -> yb_int (yb_sub (ms (ms a)) (ms (ms b))) t V" (up-of 1 'obl_ofSub))
		(theorem F obl_upEq ((L A G P Q V class) (a b t set)) #"obl_env L A G t P Q -> yb_int (yb_eq a b) G V -> yb_int (yb_eq (ms (ms a)) (ms (ms b))) t V" (up-of 2 'obl_ofEq))
		(theorem F obl_upLtu ((L A G P Q V class) (a b t set)) #"obl_env L A G t P Q -> yb_int (yb_ltu a b) G V -> yb_int (yb_ltu (ms (ms a)) (ms (ms b))) t V" (up-of 3 'obl_ofLtu))
		(theorem F obl_upZext ((L A G P Q V class) (a b t set)) #"obl_env L A G t P Q -> yb_int (yb_zext a b) G V -> yb_int (yb_zext a (ms (ms b))) t V" (up-of 4 'obl_ofZext))
		(theorem F obl_upTrunc ((L A G P Q V class) (a b t set)) #"obl_env L A G t P Q -> yb_int (yb_trunc a b) G V -> yb_int (yb_trunc a (ms (ms b))) t V" (up-of 5 'obl_ofTrunc))
		(theorem F obl_upShl ((L A G P Q V class) (a b t set)) #"obl_env L A G t P Q -> yb_int (yb_shl a b) G V -> yb_int (yb_shl a (ms (ms b))) t V" (up-of 6 'obl_ofShl))
		(theorem F obl_upLshr ((L A G P Q V class) (a b t set)) #"obl_env L A G t P Q -> yb_int (yb_lshr a b) G V -> yb_int (yb_lshr a (ms (ms b))) t V" (up-of 7 'obl_ofLshr))
		(theorem F obl_funTrunc ((a b set)) #"T. -> abp_ybFunOp (yb_trunc a b)"
			(named (dis 9 14 (put-names '() `((c ,V) (d ,V)) (λ (lf eq) (lf '(= (yb_trunc a b) (yb_trunc c d)) same))))))

		# The let of the op I, with the names NAMES in the source op, whose typed parts are by FORM and which becomes B by BOTTOM
		(define (parts-of form names) (named-parts (let-parts 'obl_formB form) names))
		(define (decoded p) `(La1i (Teqtr yod_opB ,p)))
		(define (other result p) `(iand (sylc obl_knownOther (La1i ,result) (La1i (obl_bvNotAny ,V))) (Lsyl (obl_fitsBits ,V ,V) ,p)))
		(define (sim-int i up is-fun form names b yod bottom result)
			(let* ((op (list-ref ops i)) (up-a (λ (a) (if (two? i) `(ms (ms ,a)) a))) (set-a (if (two? i) (ms2-set nat) nat)) (up-op `(,op ,(up-a 'a) (ms (ms b))))
					(up-is (of-names `((a ,nat) (b ,nat)) `(imp ENV (imp (yb_int (,op a b) G V) (yb_int ,up-op T V))) up)))
				(sim-let (pS (num 1) (num i) nat nat) (decoded yod)
					`(Lmpd ,(mps 'obp_opIntE same (let-op 1)) (exp (Lmpd (Lsyl (!! obl_intVal n3 z3) anrl) ,(elim '(n3 z3)
						(let-to guard 3 (list (pS (num 1) (num i) set-a (ms2-set nat)) (pS (num 0) V) V (pS (num 0) V) V)
							((text-let (lower-b bottom) b (parts-of form names)) 3)
							`(iand ,(fst (at 3 3)) ,(snd (at 3 2)))
							(other result (snd 'anr))
							`(iand (sylc obl_doesInt (iand (La1i ,(of-names `((a ,set-a) (b ,(ms2-set nat))) `(abp_ybFunOp (,op a b)) `(ax_mp tru ,is-fun)))
								,(mps up-is (env 3) (fst (at 3 2)))) anr) (La1i (obl_valWordI ,V ,V)))))))))))
		(theorem F pub obl_simConst ((P D Q L class) (x j c k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bConst j c)) k)"
			(let ((names (parts-of 'obl_formBConst '(j c))))
				(sim-let (pS (num 0) (num 0) nat nat) (decoded 'sxd_opConst)
					`(Lmpd (Lsyl ,(of-names `((n1 ,nat) (c1 ,nat)) '(imp (yo_op Q (yb_const n1 c1) H M G V H2 M2 E) (and (and (yb_bits n1 c1) (= V (pr (yb_bv n1) c1))) END)) 'obp_opConstE) ,(let-op 1))
						(exp ,(let-to guard 2 (list (pS (num 0) (num 0) nat nat) (pS (num 0) nat) nat (pS (num 0) nat) nat)
							((text-let (lower-b 'obq_bottomConst) '(sx_bConst j c) names) 2)
							`(iand (Lsyl anr anrl) anrr)
							`(iand (sylc obl_knownConst (iand ,(cdr (assq 'c (names 2))) (La1i obq_resultConst)) (La1i (obl_bvNotAny ,nat))) (Lsyl (obl_fitsBits ,nat ,nat) (Lsyl anl anrl)))
							`(iand (Lsyl (obl_doesConst ,nat ,nat) (Lsyl anl anrl)) (La1i (obl_valWordI ,nat ,nat)))))))))
		(theorem F pub obl_simAdd ((P D Q L class) (x j y z k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bAdd j y z)) k)"
			(sim-int 0 'obl_upAdd 'obl_funAdd 'obl_formBAdd '(j y z) '(sx_bAdd j (ol_x y) (ol_x z)) 'sxd_opAdd 'obq_bottomAdd 'obq_resultAdd))
		(theorem F pub obl_simSub ((P D Q L class) (x j y z k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bSub j y z)) k)"
			(sim-int 1 'obl_upSub 'obl_funSub 'obl_formBSub '(j y z) '(sx_bSub j (ol_x y) (ol_x z)) 'sxd_opSub 'obq_bottomSub 'obq_resultSub))
		(theorem F pub obl_simEq ((P D Q L class) (x y z k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bEq y z)) k)"
			(sim-int 2 'obl_upEq 'obl_funEq 'obl_formBEq '(y z) '(sx_bEq (ol_x y) (ol_x z)) 'sxd_opEq 'obq_bottomEq 'obq_resultEq))
		(theorem F pub obl_simLtu ((P D Q L class) (x y z k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bLtu y z)) k)"
			(sim-int 3 'obl_upLtu 'obl_funLtu 'obl_formBLtu '(y z) '(sx_bLtu (ol_x y) (ol_x z)) 'sxd_opLtu 'obq_bottomLtu 'obq_resultLtu))
		(theorem F pub obl_simZext ((P D Q L class) (x j y k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bZext j y)) k)"
			(sim-int 4 'obl_upZext 'obl_funZext 'obl_formBZext '(j y) '(sx_bZext j (ol_x y)) 'sxd_opZext 'obq_bottomZext 'obq_resultZext))
		(theorem F pub obl_simTrunc ((P D Q L class) (x j y k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bTrunc j y)) k)"
			(sim-int 5 'obl_upTrunc 'obl_funTrunc 'obl_formBTrunc '(j y) '(sx_bTrunc j (ol_x y)) 'sxd_opTrunc 'obq_bottomTrunc 'obq_resultTrunc))
		(theorem F pub obl_simShl ((P D Q L class) (x j i y k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bShl j i y)) k)"
			(sim-int 6 'obl_upShl 'obl_funShl 'obl_formBShl '(j i y) '(sx_bShl j i (ol_x y)) 'sxd_opShl 'obq_bottomShl 'obq_resultShl))
		(theorem F pub obl_simLshr ((P D Q L class) (x i y k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bLshr i y)) k)"
			(sim-int 7 'obl_upLshr 'obl_funLshr 'obl_formBLshr '(i y) '(sx_bLshr i (ol_x y)) 'sxd_opLshr 'obq_bottomLshr 'obq_resultLshr))
		))
