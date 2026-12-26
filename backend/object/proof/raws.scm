# The ops of the program on raw memory and its system calls, which the output does in its own memory
(define-library (backend object proof raws)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(backend object proof simtac)
		(backend object proof met)
		(prefix (only (backend object proof effects) F) backend/object/proof/effects:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/raws"))
		(import-unit F backend/object/proof/effects:F)
		(define n2-set (ms2-set nat))
		(define (parts-of form names) (named-parts (let-parts 'obl_formB form) names))
		(define (do-parts-of form names) (named-parts (do-parts 'obl_formB form) names))
		(define (decoded p) `(La1i (Teqtr yod_opB ,p)))
		(define (given d) `(iand ,(fits d) (iand ,(store d) ,(env d))))
		(define (sides d text) `(iand (iand ,(guard d) (iand ,(inbody d) (iand ,(store d) ,(env d)))) ,text))
		(theorem F obl_rightIn ((G A B Q wff) (h #"G /\ B -> A -> Q")) #"G -> A /\ B -> Q" '(exp (Lmpd anrl (Lsyl h (iand anl anrr)))))

		(met-let F obl_simBLoad obl_letBLoad ((P D Q L class) (x y i k set)) "yb_layout P D" "x (sx_oB (sx_bLoad y i)) k"
			(let* ((size-is (snd (at 4 4))) (type-is `(sylc xPairEq ,same ,size-is)))
				(sim-let (pS (num 2) (num 0) nat nat) (decoded 'sxd_opLoad)
					`(Lmpd ,(mps `(!! obl_rawLoadDoes x3 ,nat ,nat) (given 1) (let-op 1)) (obl_rightIn ,(elim '(x3)
						`(!! opsUseNat n3 ,(pth 'anr 'anl 'anr 'anl 'anl 'anl)
							,(let-to guard 4 (list (pS (num 2) (num 0) n2-set nat) (pS (num 0) V) V (pS (num 0) V) V)
								((text-let (lower-b 'obq_bottomLoad) '(sx_bLoad (ol_x y) i) (parts-of 'obl_formBLoad '(y i))) 4)
								`(iand (mEqTrd ,(pth (at 4 3) 'anl 'anl) (sylc xPairEq (opsSym ,type-is) ,same)) ,(at 4 2))
								`(iand (sylc obl_knownOther (La1i obq_resultLoad) (La1i (obl_bvNotAny ,V)))
									(Lsyl (obl_fitsBits ,V ,V) (mpbird ,(congr 'congr_yb_bits size-is same) ,(pth (at 4 3) 'anl 'anr))))
								`(iand (mpbird ,(congr 'congr_obl_does same same same same same type-is same) ,(snd (at 4 3))) (La1i (obl_valWordI ,V ,V)))))))))))

		# An op with several outcomes: with a value, and with none. DOES has the sets of its operands
		(define (sim-call tag up here form names b yod bottom result does)
			(sim-let (apply pS (append tag here)) (decoded yod)
				(mps `(obl_callMeetsAt ,(apply pS (append tag up)) ,(apply pS (append tag here)))
					(sides 1 ((text-let (lower-b bottom) b (parts-of form names)) 1)) (b-is 1) `(iand ,(decoded yod) (La1i ,result))
					(mps (cons does here) (given 1) (let-op 1)))))
		(define (sim-effect tag up here form names b yod bottom does)
			(sim-do (apply pS (append tag here)) (decoded yod)
				(mps `(obl_doMeetsAt ,(apply pS (append tag up)) ,(apply pS (append tag here)))
					(sides 1 (do-body 1 `(La1i (Teqtr obq_doB (ax_mp mEqId (ax_mp ,bottom sx_bDo_eq)))) ((do-parts-of form names) 1) (λ (rest) `(sx_bDo ,b ,rest))))
					(b-is 1) (decoded yod) (mps (cons does here) (given 1) (let-op 1)))))
		(met-do F obl_simBStore obl_doBStore ((P D Q L class) (y i z k set)) "yb_layout P D" "(sx_oB (sx_bStore y i z)) k"
			(sim-effect (list (num 2) (num 1)) (list n2-set nat n2-set) (list nat nat nat) 'obl_formBStore '(y i z) '(sx_bStore (ol_x y) i (ol_x z)) 'sxd_opStore 'obq_bottomStore 'obl_storeDoes))
		(met-do F obl_simBForget obl_doBForget ((P D Q L class) (y z k set)) "yb_layout P D" "(sx_oB (sx_bForget y z)) k"
			(sim-effect (list (num 2) (num 2)) (list n2-set n2-set) (list nat nat) 'obl_formBForget '(y z) '(sx_bForget (ol_x y) (ol_x z)) 'sxd_opForget 'obq_bottomForget 'obl_forgetDoes))
		(met-let F obl_simBRead obl_letBRead ((P D Q L class) (x y z w k set)) "yb_layout P D" "x (sx_oB (sx_bRead y z w)) k"
			(sim-call (list (num 4) (num 0)) (list n2-set n2-set n2-set) (list nat nat nat) 'obl_formBRead '(y z w) '(sx_bRead (ol_x y) (ol_x z) (ol_x w)) 'sxd_opRead 'obq_bottomRead 'obq_resultRead 'obl_readDoes))
		(met-let F obl_simBWrite obl_letBWrite ((P D Q L class) (x y z w k set)) "yb_layout P D" "x (sx_oB (sx_bWrite y z w)) k"
			(sim-call (list (num 4) (num 1)) (list n2-set n2-set n2-set) (list nat nat nat) 'obl_formBWrite '(y z w) '(sx_bWrite (ol_x y) (ol_x z) (ol_x w)) 'sxd_opWrite 'obq_bottomWrite 'obq_resultWrite 'obl_writeDoes))
		(met-let F obl_simBList obl_letBList ((P D Q L class) (x y z w k set)) "yb_layout P D" "x (sx_oB (sx_bList y z w)) k"
			(sim-call (list (num 4) (num 5)) (list n2-set n2-set n2-set) (list nat nat nat) 'obl_formBList '(y z w) '(sx_bList (ol_x y) (ol_x z) (ol_x w)) 'sxd_opList 'obq_bottomList 'obq_resultList 'obl_listDoes))
		(met-let F obl_simBAsk obl_letBAsk ((P D Q L class) (x c y z w u k set)) "yb_layout P D" "x (sx_oB (sx_bAsk c y z w u)) k"
			(sim-call (list (num 4) (num 4)) (list nat n2-set n2-set n2-set n2-set) (list nat nat nat nat nat) 'obl_formBAsk '(c y z w u)
				'(sx_bAsk c (ol_x y) (ol_x z) (ol_x w) (ol_x u)) 'sxd_opAsk 'obq_bottomAsk 'obq_resultAsk 'obl_askDoes))
		(met-let F obl_simBFdRead obl_letBFdRead ((P D Q L class) (x y z w k set)) "yb_layout P D" "x (sx_oB (sx_bFdRead y z w)) k"
			(sim-call (list (num 16) (num 0)) (list n2-set n2-set n2-set) (list nat nat nat) 'obl_formBFdRead '(y z w) '(sx_bFdRead (ol_x y) (ol_x z) (ol_x w)) 'sxd_opFdRead 'obq_bottomFdRead 'obq_resultFdRead 'obl_fdReadDoes))
		(met-let F obl_simBFdWrite obl_letBFdWrite ((P D Q L class) (x y z w k set)) "yb_layout P D" "x (sx_oB (sx_bFdWrite y z w)) k"
			(sim-call (list (num 16) (num 1)) (list n2-set n2-set n2-set) (list nat nat nat) 'obl_formBFdWrite '(y z w) '(sx_bFdWrite (ol_x y) (ol_x z) (ol_x w)) 'sxd_opFdWrite 'obq_bottomFdWrite 'obq_resultFdWrite 'obl_fdWriteDoes))
		(met-let F obl_simBMmap obl_letBMmap ((P D Q L class) (x y k set)) "yb_layout P D" "x (sx_oB (sx_bMmap y)) k"
			(sim-call (list (num 4) (num 2)) (list n2-set) (list nat) 'obl_formBMmap '(y) '(sx_bMmap (ol_x y)) 'sxd_opMmap 'obq_bottomMmap 'obq_resultMmap 'obl_mmapDoes))
		))
