# The record steps for the test, branch, variable and binding
(define-library (frontend lisp reader proof rowrecords)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof working) F) frontend/lisp/reader/proof/working:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/rowrecords"))
		(import-unit F frontend/lisp/reader/proof/working:F)

		(theorem F lrlWrittenSize ((U E class))
			#"pNat U /\ pNat E -> (pNat (pAdd u40 (pMul u8 E)) /\ pNat (ms E)) /\ lrl_wrote U E = pAdd U (pAdd u40 (pMul u8 E))"
			(let* ((header `(La1i ,(nat 64))) (payload `(sylc pMulNat (La1i ,(nat 8)) anr)))
				`(iand (iand (sylc pAddNat ,header ,payload) (Lsyl pSuccNat anr)) (Daddass anl ,header ,payload))))
		# Name the operands afresh for the existential witnesses of blv_lispOp.
		# The cursor V may depend on the original operands (notably i in ll_var).
		(define (eq-pair a b) `(sylc xPairEq ,a ,b))
		(define (put a b) (eq-pair refl (eq-pair refl (eq-pair refl (eq-pair a (eq-pair b refl))))))
		(define (record eq len was)
			`(mpbird (Lsyl lrlRecordAllC (iand ,refl (iand ,eq (iand ,len ,refl)))) ,was))
		(theorem F lrlWrittenTest ((O C L N U V class) (x set))
			"blv_record O U (blv_put (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2))))) mz N x mz mz mz) mz V -> blv_lispOp O C L N U (ll_isFalse x) V"
			`(!! opsUse x1 (La1i xSetS) (Lsyl (!! lrlPutIsFalse x1) (iand ,(sym (eq-pair refl (eq-pair refl 'anr))) ,(record (put 'anr refl) refl 'anl)))))
		(theorem F lrlWrittenVar ((O C L N U V class) (g i j set))
			#"blv_record O U (blv_put (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u2))))) mz N g j mz mz) i V /\ blv_zeros O U mz i -> blv_lispOp O C L N U (ll_var g i j) V"
			(let ((g (at 3 1)) (i (at 3 2)) (j (at 3 3)))
				`(!! opsUse g1 (La1i xSetS) (!! opsUse i1 (La1i xSetS) (!! opsUse j1 (La1i xSetS)
					(Lsyl (!! lrlPutVar g1 i1 j1) (iand ,(sym (eq-pair refl (eq-pair refl (eq-pair g (eq-pair i j)))))
						(iand ,(record (put g j) i (fst (up 3))) (mpbird (Lsyl lrlZerosAllC (iand ,refl (iand ,refl ,i))) ,(snd (up 3)))))))))))
		(theorem F lrlWrittenBind ((O C L N U V class) (g x set))
			#"blv_record O U (blv_put (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) mz N g x mz mz) N V /\ blv_zeros O U mz N -> blv_lispOp O C L N U (ll_bind g x) V"
			(let ((g (at 2 1)) (x (at 2 2)))
				`(!! opsUse g1 (La1i xSetS) (!! opsUse x1 (La1i xSetS) (Lsyl (!! lrlPutBind g1 x1)
					(iand ,(sym (eq-pair refl (eq-pair refl (eq-pair g x)))) (iand ,(record (put g x) refl (fst (up 2))) ,(snd (up 2)))))))))

		# At every instruction count the write supplies both the record and its zero words.
		(define (written new) `(Lmpd anr (Lsyl (!! eal t1) ,(down new))))
		(define (op-step op set f len)
			(let* ((w (written (snd 'anr))) (facts (if (eq? op 'lrlWrittenTest) (fst w) w)) (old (snd (fst 'anr))))
				`(!! iald m1 (!! iald g1 (!! iald k1 (exp (Lsyl (lrl_stepOp hJ ,set)
					(iand (iand ,old (Lsyl lrlWrittenSize (iand ,(snd (snd old)) ,(down len))))
						(iand (!! iald t1 (exp (Lsyl ,op ,facts))) ,(down f))))))))))
		(theorem F pub lrl_recordTest ((P L M A Q O Y T F U J class) (f p x set) (hJ "xSet J"))
			(flat #"pNat f -> lrl_recordStep P L M A Q O Y T F U (pr f p) J mz (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2))))) f x mz mz mz
				(pr (ms f) p) (lra_let f (ll_isFalse x) J)")
			(op-step 'lrlWrittenTest (tset '(15 5 . x)) 'Lid `(La1i ,(nat 0))))

		# The branch has no payload. Its step counts u1 rather than ms mz.
		(theorem F lrlRecordUnit () "ms mz = u1" (proof (by lia)))
		(theorem F lrlRecordStepC ((M N L A U C J V D R K I class))
			"D = R -> (lrl_workStep M N L A U C J V D K I <-> lrl_workStep M N L A U C J V R K I)" (proof (by congr)))
		(theorem F pub lrl_recordBranch ((P L M A Q O Y T F U J class) (f p x set) (hJ "xSet J"))
			(flat #"lrl_recordStep P L M A Q O Y T F U (pr f p) J mz (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz x mz mz mz
				(pr f (pr f p)) (lra_one x J)")
			`(!! ax_gen m1 (!! ax_gen g1 (!! ax_gen k1 (mpbird (Lsyl lrlRecordStepC (La1i lrlRecordUnit))
				(Lsyl (lrl_stepOne hJ xSetS) (iand (iand ,(snd 'anl) (Lsyl lrlNoWords (iand ,refl ,(snd (snd (snd 'anl))))))
					(!! iald t1 (exp (mpbid (Lsyl lrlRecordEndC (Lsyl xEq2 (La1i (Taddeq2 lrlRecordUnit)))) ,(fst (written 'anr))))))))))))
		(theorem F pub lrl_recordVar ((P L M A Q O Y T F U J class) (f p g i j set) (hJ "xSet J"))
			(flat #"pNat f /\ pNat i -> lrl_recordStep P L M A Q O Y T F U (pr f p) J i (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u2))))) f g j mz mz
				(pr (ms f) p) (lra_let f (ll_var g i j) J)")
			(op-step 'lrlWrittenVar (tset '(15 1 g i . j)) 'anl 'anr))
		(theorem F pub lrl_recordBind ((P L M A Q O Y T F U J class) (f p g x set) (hJ "xSet J"))
			(flat #"pNat f -> lrl_recordStep P L M A Q O Y T F U (pr f p) J f (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) f g x mz mz
				(pr (ms f) p) (lra_let f (ll_bind g x) J)")
			(op-step 'lrlWrittenBind (tset '(15 6 g . x)) 'Lid 'Lid))
))
