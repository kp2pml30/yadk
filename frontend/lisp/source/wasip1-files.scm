# That `lm_wasmCorrect` says something of each file: it has a history at all
(define-library (frontend lisp source wasip1-files)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset ialds)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend lisp source steps) wits)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend lisp source wasip1) F) frontend/lisp/source/wasip1:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/wasip1-files"))
		(import-unit F frontend/lisp/source/wasip1:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define F (congr-lemmas F '((pr 2 #f))))

		(def F local lwMeant ((E S class)) wff #"S = lm_ev E mz (pr lm_kRun mz)")
		(theorem F lwMeantC ((E S T class)) #"S = T -> (lwMeant E S <-> lwMeant E T)" (proof (by congr)))
		(theorem F lwMeantAt ((E class) (s set)) #"s ec. lm_start E <-> lwMeant E s" '(ax_mp mEqId (!! indBeta t1 lwMeantC)))
		(theorem F lwChainL ((a b y set) (R class)) #"a =s b -> (io_chain a R y <-> io_chain b R y)" '(!! exeqd n (Lsyl foldInit Lid)))
		(theorem F lwWasip1At ((H class) (g set) (bound x y h k set))
			#"g ec. lm_wasip1 H <-> E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x lw_step y)) /\ io_chain g io_adds k)"
			'(!! mBeta z @ !! exeqd x @ !! exeqd y @ !! exeqd h @ !! exeqd k @ aneq2d lwChainL))
		(theorem F lwFileAt ((O class) (h set) (bound m set)) #"h ec. wasm_traces O <-> E. m (wb_module O m /\ h ec. wasip1_traces m)"
			'(!! mBeta z @ !! exeqd m @ aneq2d xClel))
		(theorem F pub lw_mayStop ((P O class) (e set)) #"mz e. lm_wasip1 (lm_limited P O e)"
			`(ax_mp tru
				,(wits `((s ,(tset '(0 e 0 (6 . 0) . 0))) (h ,(num-set 0)) (k ,(num-set 0)) (x ,(tset '(0 . 0))) (y ,(tset '(h . k))) (g ,(num-set 0)))
					(lets ((is (λ (i) (at 6 i)))
							(starts `(Lsyl xTrace0 (iand (Lsyl (bi2i lwMeantAt) ,(is 1)) ,(is 2))))
							(none `(Lsyl ioR0 ,(tr (is 5) (to `(sylc xPairEq ,(is 2) ,(is 3)) (is 4))))))
						`(Lsyl (bi2i (!! df_clel g))
							,(ex '(g)
								`(iand ,(is 6)
									(Lsyl (bi2i (!! lwWasip1At x y h k))
										,(ex '(x y h k)
											`(iand (iand (iand ,(is 4) ,(is 5)) (iand ,starts ,none)) (Lsyl ioR0 ,(to (is 3) (is 6)))))))))))))
		(theorem F pub lw_fileRuns ((K class) (bound i o m set))
			#"lm_wasmCorrect K -> A. i A. o (pr i o e. K -> E. m (wb_module o m /\ mz e. wasip1_traces m))"
			(ialds '(i o)
				`(exp
					,(open '(Lmpd anr (Lsyl (!! eal o) (Lsyl (!! eal i) anl)))
						(list '(p)
							(open `(Lsyl (bi1i (!! df_clel h)) (Lmpd (La1i lw_mayStop) (Lsyl refines_start ,(snd 'anr))))
								(list '(h)
									`(Lmpd (Lsyl (bi1i (!! lwFileAt m)) ,(snd 'anr))
										(!! eximd m (exp
											(iand ,(fst 'anr) (Lsyl (bi2i (!! df_clel h)) ,(ex '(h) `(iand ,(fst (at 2 1)) ,(snd 'anr)))))))))))))))))
