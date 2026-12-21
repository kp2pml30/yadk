# Decoders by recursion along 2 arguments (YAIR's `Term` and `Ty` group, WASM's `Code`): `sxb_tr R1 R2 C S0 N X` is
# `N` at a node of head `S0`, else `C` at `(X, (sxb_tr (R1 at X), sxb_tr (R2 at X)))`; a node with fewer recursive
# arguments takes for the others a node of head `S0`. As `sxb_sp` (bootstrap sx-compiler decode spine), with 2 premises per edge
(define-library (bootstrap sx-compiler decode tree)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler decode list) F) bootstrap/sx-compiler/decode/list:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/tree"))
		(import-unit F bootstrap/sx-compiler/decode/list:F)
		(def F sxbr_tr ((R1 R2 C S0 N class) (dummy i q y p r v set)) class
			#"relationClass i q (E. y E. v (sx_head y = S0 /\ (v = N /\ q = ws_pr y v)) \/ E. y E. p E. r E. v (p es. i /\ (r es. i /\ (~ sx_head y = S0 /\ (ws_fst p = sxb_ap R1 y /\ (ws_fst r = sxb_ap R2 y /\ (v = sxb_ap C (ws_pr y (ws_pr (ws_snd p) (ws_snd r))) /\ q = ws_pr y v)))))))")
		(def F sxb_tr ((R1 R2 C S0 N X class) (dummy z n set)) class
			#"{z | E. n (sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr X n) /\ z es. n)}")
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define (fst h) `(mEqTrd (Lsyl ws_fstEq ,h) (La1i ws_fstPr)))
		(define (snd h) `(mEqTrd (Lsyl ws_sndEq ,h) (La1i ws_sndPr)))
		(define refl '(La1i mEqId))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		# part j of a right-nested conjunction of n parts at path `at`
		(define (part j n at) (Ll (append (if (< j (- n 1)) '(anl) '()) (rep 'anr (min j (- n 1))) (list at))))
		# the parts of `p /\ (r /\ (~ head /\ (fst p /\ (fst r /\ (v /\ q)))))`, and of `head /\ (v /\ q)`
		(define (st k at) (part k 7 at))
		(define (bs k at) (part k 3 at))
		# part k from the right of a left-nested context: k `anl` then `anr`
		(define (lft k) (Ll (cons 'anr (rep 'anl k))))
		(define (exn vs body) `(Lcom12 @ ,@(apply append (map (λ (v) `(!! eex ,v @)) vs)) Lcom12 @ exp ,body))
		(theorem F sxbr_trAt ((R1 R2 C S0 N class) (i q set) (bound y p r v set))
			#"iterEdge i q (sxbr_tr R1 R2 C S0 N) <-> E. y E. v (sx_head y = S0 /\ (v = N /\ q = ws_pr y v)) \/ E. y E. p E. r E. v (p es. i /\ (r es. i /\ (~ sx_head y = S0 /\ (ws_fst p = sxb_ap R1 y /\ (ws_fst r = sxb_ap R2 y /\ (v = sxb_ap C (ws_pr y (ws_pr (ws_snd p) (ws_snd r))) /\ q = ws_pr y v))))))"
			(lets ((eqy '(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)) (memi '(Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl)))
				`(!! relationAt j k @ exp @ oreqd (!! exeqd y @ !! exeqd v @ aneq2d @ aneq2d ,eqy)
					(!! exeqd y @ !! exeqd p @ !! exeqd r @ !! exeqd v @ aneqd ,memi @ aneqd ,memi @ aneq2d @ aneq2d @ aneq2d @ aneq2d ,eqy))))
		(theorem F pub sxb_trEq ((R1 R2 C S0 N X Y class)) #"X = Y -> sxb_tr R1 R2 C S0 N X = sxb_tr R1 R2 C S0 N Y"
			'(!! mAbsCond z @ !! exeqd n @ aneq1d @ Lsyl sx_indCong (sylc ws_prEq Lid (La1i mEqId))))
		(define pr-set '(La1i (ax_mp ws_setSet (ax_mp ws_setSet ws_prSet))))
		(theorem F sxb_trI0s ((R1 R2 C S0 N class) (bound y v set))
			#"v = N -> sx_head y = S0 -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr y v)"
			`(exp @ sylc (!! sx_indI0c q @ exp @ !! iald i @ Lsyl (bi2i (!! sxbr_trAt y p r v)) @ Lsyl orl @
					Lsyl (!! iex y) @ Lsyl (!! iex v) @ iand (Lsyl anr anl) @ iand (Lsyl anl anl) anr)
				Lid ,pr-set))
		(theorem F pub sxb_trI0 ((R1 R2 C S0 N Y class))
			#"ws_isSet Y -> ws_isSet N -> sx_head Y = S0 -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr Y N)"
			'(exp @ exp @ !! opsUse a (Lsyl (!! sxb_setE a) anll) @ !! opsUse b (Lsyl (!! sxb_setE b) anllr) @
				mpbid (Lsyl sx_indCong (sylc ws_prEq anlr anr)) (sylc (!! sxb_trI0s a b) anr (mEqTrd (Lsyl sx_headEq anlr) anllr))))
		# context `((((((((~ head /\ fst X) /\ fst W) /\ v) /\ u = X) /\ t = W) /\ q) /\ u es. i) /\ t es. i)`
		(theorem F sxb_trI1s ((R1 R2 C S0 N X W class) (bound y v set))
			#"~ sx_head y = S0 -> ws_fst X = sxb_ap R1 y -> ws_fst W = sxb_ap R2 y -> v = sxb_ap C (ws_pr y (ws_pr (ws_snd X) (ws_snd W))) -> sx_ind (sxbr_tr R1 R2 C S0 N) X -> sx_ind (sxbr_tr R1 R2 C S0 N) W -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr y v)"
			(lets ((h `(exp @ exp @ exp @ !! iald i @ exp @ exp @ Lsyl (bi2i (!! sxbr_trAt y u t v)) @ Lsyl orr @
						Lsyl (!! iex y) @ Lsyl (!! iex u) @ Lsyl (!! iex t) @ Lsyl (!! iex v) @
						iand ,(lft 1) @ iand ,(lft 0) @ iand ,(Ll (rep 'anl 8)) @
						iand (mEqTrd (Lsyl ws_fstEq ,(lft 4)) ,(lft 7)) @
						iand (mEqTrd (Lsyl ws_fstEq ,(lft 3)) ,(lft 6)) @
						iand (mEqTrd ,(lft 5) (sylc sxb_apEq ,refl (sylc ws_prEq ,refl
							(sylc ws_prEq (Lsyl ws_sndEq ,(sym (lft 4))) (Lsyl ws_sndEq ,(sym (lft 3)))))))
						,(lft 2))))
				`(exp @ exp @ exp @ exp @ exp @
					Lmpd ,pr-set @ Lmpd anr @ Lmpd anlr @ Lsyl (!! sx_indI2c u t q ,h) anll)))
		(theorem F pub sxb_trI1 ((R1 R2 C S0 N Y P Q class))
			#"ws_isSet Y -> ~ sx_head Y = S0 -> ws_fst P = sxb_ap R1 Y -> ws_fst Q = sxb_ap R2 Y -> ws_isSet (sxb_ap C (ws_pr Y (ws_pr (ws_snd P) (ws_snd Q)))) -> sx_ind (sxbr_tr R1 R2 C S0 N) P -> sx_ind (sxbr_tr R1 R2 C S0 N) Q -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr Y (sxb_ap C (ws_pr Y (ws_pr (ws_snd P) (ws_snd Q)))))"
			# context `((7 hypotheses /\ a = Y) /\ b = value)`
			(lets ((h (λ (j) (L (lft j) 'anl 'anl)))
					(nhd `(mtbird (Lsyl Teqeq1 (Lsyl sx_headEq anlr)) ,(h 5)))
					(fp `(mEqTrd ,(h 4) (sylc sxb_apEq ,refl ,(sym 'anlr))))
					(fq `(mEqTrd ,(h 3) (sylc sxb_apEq ,refl ,(sym 'anlr))))
					(be `(mEqTrd anr (sylc sxb_apEq ,refl (sylc ws_prEq ,(sym 'anlr) ,refl)))))
				`(exp @ exp @ exp @ exp @ exp @ exp @
					!! opsUse a (Lsyl (!! sxb_setE a) ,(Ll (rep 'anl 6))) @
					!! opsUse b (Lsyl (!! sxb_setE b) ,(L (lft 2) 'anl)) @
					mpbid (Lsyl sx_indCong (sylc ws_prEq anlr anr))
						(Lmpd ,(h 0) (Lmpd ,(h 1) (Lmpd ,be (Lmpd ,fq (Lmpd ,fp (Lsyl (!! sxb_trI1s a b) ,nhd)))))))))
		# inversion: a graph element comes from `S0` or from 2 graph elements
		(def F local sxb_trInvD ((R1 R2 C S0 N Q class) (dummy y p r v set)) wff
			#"E. y E. v (sx_head y = S0 /\ (v = N /\ Q = ws_pr y v)) \/ E. y E. p E. r E. v (sx_ind (sxbr_tr R1 R2 C S0 N) p /\ (sx_ind (sxbr_tr R1 R2 C S0 N) r /\ (~ sx_head y = S0 /\ (ws_fst p = sxb_ap R1 y /\ (ws_fst r = sxb_ap R2 y /\ (v = sxb_ap C (ws_pr y (ws_pr (ws_snd p) (ws_snd r))) /\ Q = ws_pr y v))))))")
		(theorem F sxb_trInvCong ((R1 R2 C S0 N Q S class)) #"Q = S -> (sxb_trInvD R1 R2 C S0 N Q <-> sxb_trInvD R1 R2 C S0 N S)"
			'(oreqd (!! exeqd y @ !! exeqd v @ aneq2d @ aneq2d Teqeq1)
				(!! exeqd y @ !! exeqd p @ !! exeqd r @ !! exeqd v @ aneq2d @ aneq2d @ aneq2d @ aneq2d @ aneq2d @ aneq2d Teqeq1)))
		(theorem F sxb_trInvPAt ((R1 R2 C S0 N class) (t set) (bound w set))
			#"t ec. {w | sx_ind (sxbr_tr R1 R2 C S0 N) w /\ sxb_trInvD R1 R2 C S0 N w} <-> sx_ind (sxbr_tr R1 R2 C S0 N) t /\ sxb_trInvD R1 R2 C S0 N t"
			'(!! mBeta w @ Lsyl (aneqd sx_indCong sxb_trInvCong) (bi2i mSetEq)))
		(theorem F sxb_trInvB ((R1 R2 C S0 N Q class) (bound y v set))
			#"E. y E. v (sx_head y = S0 /\ (v = N /\ Q = ws_pr y v)) -> sxb_trInvD R1 R2 C S0 N Q"
			(with-dummies (p r) 'orl))
		(theorem F sxb_trInvS ((R1 R2 C S0 N Q class) (bound y p r v set))
			#"E. y E. p E. r E. v (sx_ind (sxbr_tr R1 R2 C S0 N) p /\ (sx_ind (sxbr_tr R1 R2 C S0 N) r /\ (~ sx_head y = S0 /\ (ws_fst p = sxb_ap R1 y /\ (ws_fst r = sxb_ap R2 y /\ (v = sxb_ap C (ws_pr y (ws_pr (ws_snd p) (ws_snd r))) /\ Q = ws_pr y v)))))) -> sxb_trInvD R1 R2 C S0 N Q"
			'orr)
		(define inv-step
			(lets ((ip (λ (k) `(Lsyl anl (Lsyl (bi1i (!! sxb_trInvPAt w)) (sylc sx_hypAt ,(L 'anl 'anl) ,(st k 'anr))))))
					(base (exn '(y v) `(iand (mpbird (Lsyl sx_indCong ,(tr (bs 2 'anr) `(sylc ws_prEq ,refl ,(bs 1 'anr))))
							(sxn_syl3 sxb_trI0 (La1i ws_setSet) (sylc sxb_setEq ,(bs 1 'anr) (La1i ws_setSet)) ,(bs 0 'anr)))
						(Lsyl (!! sxb_trInvB y v) (Lsyl (!! iex y) (Lsyl (!! iex v) anr))))))
					(step (exn '(y p r v) `(iand (mpbird (Lsyl sx_indCong ,(tr (st 6 'anr) `(sylc ws_prEq ,refl ,(st 5 'anr))))
							(Lmpd ,(ip 1) (Lmpd ,(ip 0) (Lmpd (sylc sxb_setEq ,(st 5 'anr) (La1i ws_setSet)) (Lmpd ,(st 4 'anr) (Lmpd ,(st 3 'anr)
								(Lmpd ,(st 2 'anr) (Lmpd (La1i ws_setSet) (La1i sxb_trI1)))))))))
						(Lsyl (!! sxb_trInvS y p r v) (Lsyl (!! iex y) (Lsyl (!! iex p) (Lsyl (!! iex r) (Lsyl (!! iex v)
							(iand ,(ip 0) (iand ,(ip 1) ,(L 'anr 'anr 'anr))))))))))))
				`(exp @ Lsyl (bi2i (!! sxb_trInvPAt w)) @ Lmpd (Lsyl (bi1i (!! sxbr_trAt y p r v)) anr) @ eord ,base ,step)))
		(theorem F sxb_trInvI ((R1 R2 C S0 N Q class)) #"sx_ind (sxbr_tr R1 R2 C S0 N) Q -> sxb_trInvD R1 R2 C S0 N Q"
			`(Lsyl anr @ Lsyl (!! sx_abE w u (aneqd sx_indCong sxb_trInvCong)) @ !! sx_indInd2 i q z ,inv-step))
		# a graph element is a pair with a set as its second part
		(theorem F sxb_trPair ((R1 R2 C S0 N Q class)) #"sx_ind (sxbr_tr R1 R2 C S0 N) Q -> Q = ws_pr (ws_fst Q) (ws_snd Q) /\ ws_isSet (ws_snd Q)"
			(lets ((pt (λ (qe) `(iand ,(tr qe `(sylc ws_prEq ,(sym (fst qe)) ,(sym (snd qe))))
						(sylc sxb_setEq ,(sym (snd qe)) (La1i ws_setSet))))))
				`(Lmpd sxb_trInvI (eord ,(exn '(y v) (pt (bs 2 'anr))) ,(exn '(y p r v) (pt (st 6 'anr)))))))
		# `fn W`: every graph element with the first part of `W` has its second part
		(def F local sxb_trFnD ((R1 R2 C S0 N W class) (dummy r set)) wff
			#"A. r (sx_ind (sxbr_tr R1 R2 C S0 N) r -> ws_fst r = ws_fst W -> ws_snd r = ws_snd W)")
		(theorem F sxb_trFnCong ((R1 R2 C S0 N W V class)) #"W = V -> (sxb_trFnD R1 R2 C S0 N W <-> sxb_trFnD R1 R2 C S0 N V)"
			'(!! aleqd r @ imeq2d @ imeqd (Lsyl Teqeq2 ws_fstEq) (Lsyl Teqeq2 ws_sndEq)))
		(theorem F sxb_trFnPAt ((R1 R2 C S0 N class) (t set) (bound w set)) #"t ec. {w | sxb_trFnD R1 R2 C S0 N w} <-> sxb_trFnD R1 R2 C S0 N t"
			'(!! mBeta w @ Lsyl sxb_trFnCong (bi2i mSetEq)))
		(theorem F sxb_trFnEs ((R1 R2 C S0 N W class) (q set))
			#"sxb_trFnD R1 R2 C S0 N W -> sx_ind (sxbr_tr R1 R2 C S0 N) q -> ws_fst q = ws_fst W -> ws_snd q = ws_snd W"
			'(!! get r @ bi1d @ Lsyl (imeqd sx_indCong @ imeqd (Lsyl Teqeq1 ws_fstEq) (Lsyl Teqeq1 ws_sndEq)) (bi2i mSetEq)))
		(theorem F sxb_trFnE ((R1 R2 C S0 N W Q class))
			#"sxb_trFnD R1 R2 C S0 N W -> sx_ind (sxbr_tr R1 R2 C S0 N) Q -> ws_fst Q = ws_fst W -> ws_snd Q = ws_snd W"
			'(exp @ !! opsUse q (Lsyl sx_indSet anr) @ Lmpd (Lsyl anr anl) @
				mpbid (Lsyl (imeqd sx_indCong @ imeqd (Lsyl Teqeq1 ws_fstEq) (Lsyl Teqeq1 ws_sndEq)) anr)
					(Lsyl sxb_trFnEs (Lsyl anl anl))))
		# 2 x 2 cases of an edge `q` (context `a1`) and a graph element `r` (context `anr`); `fr`: `ws_fst r = ws_fst q`
		(define fun-step
			(lets ((a1 '(Lsyl anr anl)) (fr (L 'anr 'anl 'anl)) (ih (L 'anl 'anll 'anl 'anl))
					(rinv (L 'sxb_trInvI 'anlr 'anl))
					(y2y (λ (re qe) (tr (sym (fst re)) fr (fst qe))))
					(contra (λ (ne eq) `(sylc absurd ,ne ,eq)))
					(qb (exn '(y v) `(Lmpd ,rinv @ eord
						,(exn '(y2 v2) (tr (snd (bs 2 'anr)) (bs 1 'anr) (sym (bs 1 a1)) (sym (snd (bs 2 a1)))))
						,(exn '(y2 p2 t2 v2) (contra (st 2 'anr)
							(tr `(Lsyl sx_headEq ,(y2y (st 6 'anr) (bs 2 a1))) (bs 0 a1)))))))
					(qs (exn '(y p s v) `(Lmpd ,rinv @ eord
						,(exn '(y2 v2) (contra (st 2 a1) (tr `(Lsyl sx_headEq ,(sym (y2y (bs 2 'anr) (st 6 a1)))) (bs 0 'anr))))
						,(lets ((yy (y2y (st 6 'anr) (st 6 a1)))
								(fnp (λ (k) `(Lsyl (bi1i (!! sxb_trFnPAt w)) (sylc sx_hypAt ,ih ,(st k a1)))))
								(fp (λ (k) (tr (st (+ k 3) 'anr) `(sylc sxb_apEq ,refl ,yy) (sym (st (+ k 3) a1)))))
								(sp (λ (k) `(sxn_syl3 sxb_trFnE ,(fnp k) ,(st k 'anr) ,(fp k))))
								(vv (tr (st 5 'anr) `(sylc sxb_apEq ,refl (sylc ws_prEq ,yy (sylc ws_prEq ,(sp 0) ,(sp 1)))) (sym (st 5 a1)))))
							(exn '(y2 p2 t2 v2) (tr (snd (st 6 'anr)) vv (sym (snd (st 6 a1))))))))))
				`(exp @ Lsyl (bi2i (!! sxb_trFnPAt w)) @ !! iald r @ exp @ exp @
					Lmpd (Lsyl (bi1i (!! sxbr_trAt y p s v)) (Lsyl anr anll)) @ eord ,qb ,qs)))
		(theorem F sxb_trFun ((R1 R2 C S0 N Q class)) #"sx_ind (sxbr_tr R1 R2 C S0 N) Q -> sxb_trFnD R1 R2 C S0 N Q"
			`(Lsyl (!! sx_abE w u sxb_trFnCong) @ !! sx_indInd2 i q z ,fun-step))
		(theorem F sxb_trMem ((R1 R2 C S0 N X class) (x set) (bound m set))
			#"x ec. sxb_tr R1 R2 C S0 N X <-> E. m (sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr X m) /\ x es. m)"
			'(!! mBeta z @ !! exeqd m @ aneq2d @ ibid ax_8 (Lsyl ax_8 eqcom)))
		(define at-to
			`(Lcom12 @ !! eex m @ exp @ sylc ax_9
				(Lsyl (bi1i mSetEq) ,(tr '(La1i (ax_mp ws_sndPr Teqcom))
					'(sxn_syl3 sxb_trFnE (Lsyl sxb_trFun anr) (Lsyl anl anl) (La1i (mEqTr ws_fstPr (ax_mp ws_fstPr Teqcom))))
					'(La1i ws_sndPr)))
				(Lsyl anr anl)))
		(define at-from
			'(exp @ !! put m @ exp @ iand (mpbird (Lsyl sx_indCong (sylc ws_prEq (La1i mEqId) (Lsyl (bi2i mSetEq) anl))) (Lsyl anl anr))
				(sylc ax_9 (Lsyl eqcom anl) (Lsyl anr anr))))
		(theorem F sxb_trAtS ((R1 R2 C S0 N X class) (n set)) #"sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr X n) -> sxb_tr R1 R2 C S0 N X = n"
			`(!! iald x @ bitrd (La1i (!! sxb_trMem m)) @ bitr4d (ibid ,at-to ,at-from) (La1i mMember)))
		(theorem F pub sxb_trVal ((R1 R2 C S0 N X V class))
			#"ws_isSet V -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr X V) -> sxb_tr R1 R2 C S0 N X = V"
			'(exp @ !! opsUse n anl @
				mEqTrd (Lsyl sxb_trAtS (mpbird (Lsyl sx_indCong (sylc ws_prEq (La1i mEqId) anr)) (Lsyl anr anl))) anr))
		(theorem F pub sxb_trValQ ((R1 R2 C S0 N Q class))
			#"sx_ind (sxbr_tr R1 R2 C S0 N) Q -> sxb_tr R1 R2 C S0 N (ws_fst Q) = ws_snd Q"
			'(sylc sxb_trVal (Lsyl anr sxb_trPair) (mpbid (Lsyl sx_indCong (Lsyl anl sxb_trPair)) Lid)))
		(theorem F pub sxb_trZ ((R1 R2 C S0 N X class))
			#"ws_isSet X -> ws_isSet N -> sx_head X = S0 -> sxb_tr R1 R2 C S0 N X = N"
			'(exp @ exp @ sylc sxb_trVal anlr (sxn_syl3 sxb_trI0 anll anlr anr)))
		(theorem F sxb_trExCong ((R1 R2 C S0 N A B class))
			#"A = B -> (sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr A (sxb_tr R1 R2 C S0 N A)) <-> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr B (sxb_tr R1 R2 C S0 N B)))"
			'(Lsyl sx_indCong (sylc ws_prEq Lid sxb_trEq)))
		(theorem F sxb_trExPAt ((R1 R2 C S0 N class) (t set) (bound x set))
			#"t ec. {x | sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr x (sxb_tr R1 R2 C S0 N x))} <-> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr t (sxb_tr R1 R2 C S0 N t))"
			'(!! mBeta x @ Lsyl sxb_trExCong (bi2i mSetEq)))
		# context `((~ head /\ set) /\ child 1) /\ child 2`
		(theorem F sxb_trExS ((R1 R2 C S0 N class) (y set))
			#"~ sx_head y = S0 -> ws_isSet (sxb_ap C (ws_pr y (ws_pr (sxb_tr R1 R2 C S0 N (sxb_ap R1 y)) (sxb_tr R1 R2 C S0 N (sxb_ap R2 y))))) -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr (sxb_ap R1 y) (sxb_tr R1 R2 C S0 N (sxb_ap R1 y))) -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr (sxb_ap R2 y) (sxb_tr R1 R2 C S0 N (sxb_ap R2 y))) -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr y (sxb_tr R1 R2 C S0 N y))"
			(lets ((sndp '(La1i (ax_mp ws_sndPr Teqcom)))
					(sv `(sylc sxb_setEq (sylc sxb_apEq ,refl (sylc ws_prEq ,refl (sylc ws_prEq ,sndp ,sndp))) ,(lft 2)))
					(ind1 `(Lmpd ,(lft 0) (Lmpd ,(lft 1) (Lmpd ,sv (Lmpd (La1i ws_fstPr) (Lmpd (La1i ws_fstPr)
						(Lmpd ,(Ll (rep 'anl 3)) (Lmpd (La1i ws_setSet) (La1i sxb_trI1))))))))))
				`(exp @ exp @ exp @ mpbird (Lsyl sx_indCong (sylc ws_prEq ,refl (sylc sxb_trVal ,sv ,ind1))) ,ind1)))
		# a child in `i` or a set of head `S0` has its value
		(theorem F sxb_trCh ((R1 R2 C S0 N A class) (i set) (bound z x t set) (hN #"ws_isSet N"))
			#"A. z (z es. i -> z ec. {x | sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr x (sxb_tr R1 R2 C S0 N x))}) -> A e. i \/ (ws_isSet A /\ sx_head A = S0) -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr A (sxb_tr R1 R2 C S0 N A))"
			(lets ((ia `(mpbid (Lsyl sxb_trExCong (Lsyl anl anr)) (Lsyl (bi1i (!! sxb_trExPAt x)) (sylc sx_hypAt ,(L 'anll 'anl) (Lsyl (bi1i mMember) (Lsyl anr anr))))))
					(i0 '(sxn_syl3 sxb_trI0 (Lsyl anl anr) (La1i hN) (Lsyl anr anr))))
				`(exp @ Lmpd anr @ eord
					(exp @ Lmpd (Lsyl (bi1i (!! df_clel t)) anr) @ Lcom12 @ !! eex t @ Lcom12 @ exp ,ia)
					(exp @ mpbird (Lsyl sx_indCong (sylc ws_prEq ,refl (sylc sxb_trVal (La1i hN) ,i0))) ,i0))))
		# totality on type `RT`: a rule edge `y` not of head `S0` has its children in `i` or of head `S0`, and `C` makes
		# sets there; context of `step` `((ih /\ edge) /\ ~ head)`
		(define ex-step
			(lets ((base `(exp @ mpbird (Lsyl sx_indCong (sylc ws_prEq ,refl (Lsyl (ax_mp hN sxb_trVal) (Lsyl (ax_mp hN (ax_mp ws_setSet sxb_trI0)) anr))))
						(Lsyl (ax_mp hN (ax_mp ws_setSet sxb_trI0)) anr)))
					(ch (λ (hT) `(sylc (!! sxb_trCh z x t hN) ,(L 'anl 'anl) (sylc ,hT (Lsyl anr anl) anr))))
					(sa (λ (hT) `(sylc sxb_setEq (La1i ws_sndPr) (Lsyl anr (Lsyl sxb_trPair ,(ch hT))))))
					(sv `(!! opsUse b ,(sa 'hT1) @ !! opsUse c (Lsyl ,(sa 'hT2) anl) @
						sylc sxb_setEq (sylc sxb_apEq ,refl (sylc ws_prEq ,refl (sylc ws_prEq anlr anr)))
							(sylc hs ,(L 'anr 'anl 'anl 'anl) ,(L 'anr 'anl 'anl))))
					(step `(exp @ Lmpd ,(ch 'hT2) @ Lmpd ,(ch 'hT1) @ Lmpd ,sv @ Lsyl sxb_trExS anr)))
				`(exp @ Lsyl (bi2i (!! sxb_trExPAt x)) @ casesd ,base ,step)))
		(theorem F pub sxb_trEx ((R1 R2 C S0 N RT X class) (bound i y z b c set)
				(hT1 #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R1 y e. i \/ (ws_isSet (sxb_ap R1 y) /\ sx_head (sxb_ap R1 y) = S0)")
				(hT2 #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R2 y e. i \/ (ws_isSet (sxb_ap R2 y) /\ sx_head (sxb_ap R2 y) = S0)")
				(hs #"iterEdge i y RT -> ~ sx_head y = S0 -> ws_isSet (sxb_ap C (ws_pr y (ws_pr b c)))") (hN #"ws_isSet N"))
			#"sx_ind RT X -> sx_ind (sxbr_tr R1 R2 C S0 N) (ws_pr X (sxb_tr R1 R2 C S0 N X))"
			`(Lsyl (!! sx_abE x u sxb_trExCong) @ !! sx_indInd2 i y z ,ex-step))
		(theorem F pub sxb_trS ((R1 R2 C S0 N RT X class) (bound i y z b c set)
				(hT1 #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R1 y e. i \/ (ws_isSet (sxb_ap R1 y) /\ sx_head (sxb_ap R1 y) = S0)")
				(hT2 #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R2 y e. i \/ (ws_isSet (sxb_ap R2 y) /\ sx_head (sxb_ap R2 y) = S0)")
				(hs #"iterEdge i y RT -> ~ sx_head y = S0 -> ws_isSet (sxb_ap C (ws_pr y (ws_pr b c)))") (hN #"ws_isSet N"))
			#"sx_ind RT X -> ~ sx_head X = S0 -> sxb_tr R1 R2 C S0 N X = sxb_ap C (ws_pr X (ws_pr (sxb_tr R1 R2 C S0 N (sxb_ap R1 X)) (sxb_tr R1 R2 C S0 N (sxb_ap R2 X))))"
			(lets ((xy (λ (qe) (tr '(La1i (ax_mp ws_fstPr Teqcom)) (fst qe))))
					(base (exn '(y2 v2) `(sylc absurd (Lsyl anr anl) ,(tr `(Lsyl sx_headEq ,(xy (bs 2 'anr))) (bs 0 'anr)))))
					(sp (λ (k) (tr `(Lsyl sxb_trEq ,(tr `(sylc sxb_apEq ,refl ,(xy (st 6 'anr))) (sym (st (+ k 3) 'anr))))
						`(Lsyl sxb_trValQ ,(st k 'anr)))))
					(step (exn '(y2 p2 t2 v2) (tr '(La1i (ax_mp ws_sndPr Teqcom)) (snd (st 6 'anr)) (st 5 'anr)
						`(sylc sxb_apEq ,refl (sylc ws_prEq ,(sym (xy (st 6 'anr))) (sylc ws_prEq ,(sym (sp 0)) ,(sym (sp 1)))))))))
				`(exp @ Lmpd (Lsyl sxb_trInvI (Lsyl (!! sxb_trEx i y z b c hT1 hT2 hs hN) anl)) @ eord ,base ,step)))
		(theorem F pub sxb_trSet ((R1 R2 C S0 N RT X class) (bound i y z b c set)
				(hT1 #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R1 y e. i \/ (ws_isSet (sxb_ap R1 y) /\ sx_head (sxb_ap R1 y) = S0)")
				(hT2 #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R2 y e. i \/ (ws_isSet (sxb_ap R2 y) /\ sx_head (sxb_ap R2 y) = S0)")
				(hs #"iterEdge i y RT -> ~ sx_head y = S0 -> ws_isSet (sxb_ap C (ws_pr y (ws_pr b c)))") (hN #"ws_isSet N"))
			#"sx_ind RT X -> ws_isSet (sxb_tr R1 R2 C S0 N X)"
			'(Lsyl (sylc sxb_setEq (La1i ws_sndPr) (Lsyl anr sxb_trPair)) (!! sxb_trEx i y z b c hT1 hT2 hs hN)))))
