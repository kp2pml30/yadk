# Decoders by recursion along 1 argument (lists, `Idx`, code lists): `sxb_sp R C S0 N X` is `N` at a node of head
# `S0`, else `C` at `(X, sxb_sp (R at X))`; `R`, `C` graphs (bootstrap sx-compiler decode ap). Defined through the least graph closed
# under these 2 equations (bootstrap sx enc ind), functional, total on every type whose rule meets `hT` and `hs` of `sxb_spEx`
(define-library (bootstrap sx-compiler decode spine)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler decode ap) F) bootstrap/sx-compiler/decode/ap:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/spine"))
		(import-unit F bootstrap/sx-compiler/decode/ap:F)
		(def F sxbr_sp ((R C S0 N class) (dummy i q y p v set)) class
			#"relationClass i q (E. y E. v (sx_head y = S0 /\ (v = N /\ q = ws_pr y v)) \/ E. y E. p E. v (p es. i /\ (~ sx_head y = S0 /\ (ws_fst p = sxb_ap R y /\ (v = sxb_ap C (ws_pr y (ws_snd p)) /\ q = ws_pr y v)))))")
		(def F sxb_sp ((R C S0 N X class) (dummy z n set)) class
			#"{z | E. n (sx_ind (sxbr_sp R C S0 N) (ws_pr X n) /\ z es. n)}")
		# `(L a b c)` is `a` after `b` after `c`
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define (fst h) `(mEqTrd (Lsyl ws_fstEq ,h) (La1i ws_fstPr)))
		(define (snd h) `(mEqTrd (Lsyl ws_sndEq ,h) (La1i ws_sndPr)))
		(define refl '(La1i mEqId))
		# the parts of `p es. i /\ (~ head /\ (fst /\ (v /\ q)))` at path `at`, and of `head /\ (v /\ q)`
		(define (st k at) (list-ref (list (L 'anl at) (L 'anl 'anr at) (L 'anl 'anr 'anr at) (L 'anl 'anrr 'anr at)
			(L 'anr 'anrr 'anr at)) k))
		(define (bs k at) (list-ref (list (L 'anl at) (L 'anl 'anr at) (L 'anr 'anr at)) k))
		(define (ex2 a b body) `(Lcom12 @ !! eex ,a @ !! eex ,b @ Lcom12 @ exp ,body))
		(define (ex3 a b c body) `(Lcom12 @ !! eex ,a @ !! eex ,b @ !! eex ,c @ Lcom12 @ exp ,body))
		(theorem F sxbr_spAt ((R C S0 N class) (i q set) (bound y p v set))
			#"iterEdge i q (sxbr_sp R C S0 N) <-> E. y E. v (sx_head y = S0 /\ (v = N /\ q = ws_pr y v)) \/ E. y E. p E. v (p es. i /\ (~ sx_head y = S0 /\ (ws_fst p = sxb_ap R y /\ (v = sxb_ap C (ws_pr y (ws_snd p)) /\ q = ws_pr y v))))"
			(lets ((eqy '(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)) (memi '(Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl)))
				`(!! relationAt j k @ exp @ oreqd (!! exeqd y @ !! exeqd v @ aneq2d @ aneq2d ,eqy)
					(!! exeqd y @ !! exeqd p @ !! exeqd v @ aneqd ,memi @ aneq2d @ aneq2d @ aneq2d ,eqy))))
		(theorem F pub sxb_spEq ((R C S0 N X Y class)) #"X = Y -> sxb_sp R C S0 N X = sxb_sp R C S0 N Y"
			'(!! mAbsCond z @ !! exeqd n @ aneq1d @ Lsyl sx_indCong (sylc ws_prEq Lid (La1i mEqId))))
		(theorem F sxb_setE ((A class) (bound a set)) #"ws_isSet A -> E. a a = A" 'Lid)
		(theorem F sxb_setEq ((A B class)) #"A = B -> ws_isSet A -> ws_isSet B"
			'(exp @ Lmpd anr @ !! eximd a @ exp @ mEqTrd anr (Lsyl anl anl)))
		(define pr-set '(La1i (ax_mp ws_setSet (ax_mp ws_setSet ws_prSet))))
		(theorem F sxb_spI0s ((R C S0 N class) (bound y v set))
			#"v = N -> sx_head y = S0 -> sx_ind (sxbr_sp R C S0 N) (ws_pr y v)"
			`(exp @ sylc (!! sx_indI0c q @ exp @ !! iald i @ Lsyl (bi2i (!! sxbr_spAt y p v)) @ Lsyl orl @
					Lsyl (!! iex y) @ Lsyl (!! iex v) @ iand (Lsyl anr anl) @ iand (Lsyl anl anl) anr)
				Lid ,pr-set))
		(theorem F pub sxb_spI0 ((R C S0 N Y class))
			#"ws_isSet Y -> ws_isSet N -> sx_head Y = S0 -> sx_ind (sxbr_sp R C S0 N) (ws_pr Y N)"
			'(exp @ exp @ !! opsUse a (Lsyl (!! sxb_setE a) anll) @ !! opsUse b (Lsyl (!! sxb_setE b) anllr) @
				mpbid (Lsyl sx_indCong (sylc ws_prEq anlr anr)) (sylc (!! sxb_spI0s a b) anr (mEqTrd (Lsyl sx_headEq anlr) anllr))))
		(theorem F sxb_spI1s ((R C S0 N class) (bound y x v set))
			#"~ sx_head y = S0 -> ws_fst x = sxb_ap R y -> v = sxb_ap C (ws_pr y (ws_snd x)) -> sx_ind (sxbr_sp R C S0 N) x -> sx_ind (sxbr_sp R C S0 N) (ws_pr y v)"
			(lets ((h `(exp @ exp @ !! iald i @ exp @ Lsyl (bi2i (!! sxbr_spAt y u v)) @ Lsyl orr @
						Lsyl (!! iex y) @ Lsyl (!! iex u) @ Lsyl (!! iex v) @ iand anr @ iand an5l @
						iand (mEqTrd (Lsyl ws_fstEq anllr) an4lr) @
						iand (mEqTrd an3lr (sylc sxb_apEq ,refl (sylc ws_prEq ,refl (Lsyl ws_sndEq ,(sym 'anllr))))) anlr)))
				`(exp @ exp @ exp @ sxn_syl3 (!! sx_indI1c u q ,h) anl anr ,pr-set)))
		(theorem F pub sxb_spI1 ((R C S0 N Y P class))
			#"ws_isSet Y -> ~ sx_head Y = S0 -> ws_fst P = sxb_ap R Y -> ws_isSet (sxb_ap C (ws_pr Y (ws_snd P))) -> sx_ind (sxbr_sp R C S0 N) P -> sx_ind (sxbr_sp R C S0 N) (ws_pr Y (sxb_ap C (ws_pr Y (ws_snd P))))"
			(lets ((nhd '(mtbird (Lsyl Teqeq1 (Lsyl sx_headEq anllr)) an6lr))
					(fe (tr '(Lsyl ws_fstEq anlr) 'an5lr `(sylc sxb_apEq ,refl ,(sym 'anllr))))
					(be `(mEqTrd anr (sylc sxb_apEq ,refl (sylc ws_prEq ,(sym 'anllr) (Lsyl ws_sndEq ,(sym 'anlr))))))
					(ic '(mpbird (Lsyl sx_indCong anlr) an3lr)))
				`(exp @ exp @ exp @ exp @ !! opsUse a (Lsyl (!! sxb_setE a) an4l) @
					!! opsUse c (Lsyl (!! sxb_setE c) (Lsyl sx_indSet anlr)) @ !! opsUse b (Lsyl (!! sxb_setE b) an3lr) @
					mpbid (Lsyl sx_indCong (sylc ws_prEq anllr anr))
						(Lmpd ,ic (Lmpd ,be (Lmpd ,fe (Lsyl (!! sxb_spI1s a c b) ,nhd)))))))
		# inversion: a graph element comes from `S0` or from a graph element
		(def F local sxb_spInvD ((R C S0 N Q class) (dummy y p v set)) wff
			#"E. y E. v (sx_head y = S0 /\ (v = N /\ Q = ws_pr y v)) \/ E. y E. p E. v (sx_ind (sxbr_sp R C S0 N) p /\ (~ sx_head y = S0 /\ (ws_fst p = sxb_ap R y /\ (v = sxb_ap C (ws_pr y (ws_snd p)) /\ Q = ws_pr y v))))")
		(theorem F sxb_spInvCong ((R C S0 N Q S class)) #"Q = S -> (sxb_spInvD R C S0 N Q <-> sxb_spInvD R C S0 N S)"
			'(oreqd (!! exeqd y @ !! exeqd v @ aneq2d @ aneq2d Teqeq1)
				(!! exeqd y @ !! exeqd p @ !! exeqd v @ aneq2d @ aneq2d @ aneq2d @ aneq2d Teqeq1)))
		(theorem F sxb_spInvPAt ((R C S0 N class) (t set) (bound w set))
			#"t ec. {w | sx_ind (sxbr_sp R C S0 N) w /\ sxb_spInvD R C S0 N w} <-> sx_ind (sxbr_sp R C S0 N) t /\ sxb_spInvD R C S0 N t"
			'(!! mBeta w @ Lsyl (aneqd sx_indCong sxb_spInvCong) (bi2i mSetEq)))
		(theorem F sxb_spInvB ((R C S0 N Q class) (bound y v set))
			#"E. y E. v (sx_head y = S0 /\ (v = N /\ Q = ws_pr y v)) -> sxb_spInvD R C S0 N Q"
			(with-dummies (p) 'orl))
		(theorem F sxb_spInvS ((R C S0 N Q class) (bound y p v set))
			#"E. y E. p E. v (sx_ind (sxbr_sp R C S0 N) p /\ (~ sx_head y = S0 /\ (ws_fst p = sxb_ap R y /\ (v = sxb_ap C (ws_pr y (ws_snd p)) /\ Q = ws_pr y v)))) -> sxb_spInvD R C S0 N Q"
			'orr)
		(define inv-step
			(lets ((ip `(Lsyl anl (Lsyl (bi1i (!! sxb_spInvPAt w)) (sylc sx_hypAt ,(L 'anl 'anl) ,(st 0 'anr)))))
					(base (ex2 'y 'v `(iand (mpbird (Lsyl sx_indCong ,(tr (bs 2 'anr) `(sylc ws_prEq ,refl ,(bs 1 'anr))))
							(sxn_syl3 sxb_spI0 (La1i ws_setSet) (sylc sxb_setEq ,(bs 1 'anr) (La1i ws_setSet)) ,(bs 0 'anr)))
						(Lsyl (!! sxb_spInvB y v) (Lsyl (!! iex y) (Lsyl (!! iex v) anr))))))
					(step (ex3 'y 'p 'v `(iand (mpbird (Lsyl sx_indCong ,(tr (st 4 'anr) `(sylc ws_prEq ,refl ,(st 3 'anr))))
							(Lmpd ,ip (Lmpd (sylc sxb_setEq ,(st 3 'anr) (La1i ws_setSet)) (Lmpd ,(st 2 'anr) (Lmpd ,(st 1 'anr)
								(Lmpd (La1i ws_setSet) (La1i sxb_spI1)))))))
						(Lsyl (!! sxb_spInvS y p v) (Lsyl (!! iex y) (Lsyl (!! iex p) (Lsyl (!! iex v) (iand ,ip anrr)))))))))
				`(exp @ Lsyl (bi2i (!! sxb_spInvPAt w)) @ Lmpd (Lsyl (bi1i (!! sxbr_spAt y p v)) anr) @ eord ,base ,step)))
		(theorem F sxb_spInvI ((R C S0 N Q class)) #"sx_ind (sxbr_sp R C S0 N) Q -> sxb_spInvD R C S0 N Q"
			`(Lsyl anr @ Lsyl (!! sx_abE w u (aneqd sx_indCong sxb_spInvCong)) @ !! sx_indInd2 i q z ,inv-step))
		# a graph element is a pair with a set as its second part
		(theorem F sxb_spPair ((R C S0 N Q class)) #"sx_ind (sxbr_sp R C S0 N) Q -> Q = ws_pr (ws_fst Q) (ws_snd Q) /\ ws_isSet (ws_snd Q)"
			(lets ((part (λ (qe v) `(iand ,(tr qe `(sylc ws_prEq ,(sym (fst qe)) ,(sym (snd qe))))
						(sylc sxb_setEq ,(sym (snd qe)) (La1i ws_setSet))))))
				`(Lmpd sxb_spInvI (eord ,(ex2 'y 'v (part (bs 2 'anr) 'v)) ,(ex3 'y 'p 'v (part (st 4 'anr) 'v))))))
		# `fn W`: every graph element with the first part of `W` has its second part
		(def F local sxb_spFnD ((R C S0 N W class) (dummy r set)) wff
			#"A. r (sx_ind (sxbr_sp R C S0 N) r -> ws_fst r = ws_fst W -> ws_snd r = ws_snd W)")
		(theorem F sxb_spFnCong ((R C S0 N W V class)) #"W = V -> (sxb_spFnD R C S0 N W <-> sxb_spFnD R C S0 N V)"
			'(!! aleqd r @ imeq2d @ imeqd (Lsyl Teqeq2 ws_fstEq) (Lsyl Teqeq2 ws_sndEq)))
		(theorem F sxb_spFnPAt ((R C S0 N class) (t set) (bound w set)) #"t ec. {w | sxb_spFnD R C S0 N w} <-> sxb_spFnD R C S0 N t"
			'(!! mBeta w @ Lsyl sxb_spFnCong (bi2i mSetEq)))
		(theorem F sxb_spFnEs ((R C S0 N W class) (q set))
			#"sxb_spFnD R C S0 N W -> sx_ind (sxbr_sp R C S0 N) q -> ws_fst q = ws_fst W -> ws_snd q = ws_snd W"
			'(!! get r @ bi1d @ Lsyl (imeqd sx_indCong @ imeqd (Lsyl Teqeq1 ws_fstEq) (Lsyl Teqeq1 ws_sndEq)) (bi2i mSetEq)))
		(theorem F sxb_spFnE ((R C S0 N W Q class))
			#"sxb_spFnD R C S0 N W -> sx_ind (sxbr_sp R C S0 N) Q -> ws_fst Q = ws_fst W -> ws_snd Q = ws_snd W"
			'(exp @ !! opsUse q (Lsyl sx_indSet anr) @ Lmpd (Lsyl anr anl) @
				mpbid (Lsyl (imeqd sx_indCong @ imeqd (Lsyl Teqeq1 ws_fstEq) (Lsyl Teqeq1 ws_sndEq)) anr)
					(Lsyl sxb_spFnEs (Lsyl anl anl))))
		# 2 x 2 cases of an edge `q` (context `a1`) and a graph element `r` (context `a2`); `fr`: `ws_fst r = ws_fst q`
		(define fun-step
			(lets ((a1 '(Lsyl anr anl)) (fr (L 'anr 'anl 'anl)) (ih (L 'anl 'anll 'anl 'anl))
					(rinv (L 'sxb_spInvI 'anlr 'anl))
					(y2y (λ (re qe) (tr (sym (fst re)) fr (fst qe))))
					(contra (λ (ne eq) `(sylc absurd ,ne ,eq)))
					(qb (ex2 'y 'v `(Lmpd ,rinv @ eord
						,(ex2 'y2 'v2 (tr (snd (bs 2 'anr)) (bs 1 'anr) (sym (bs 1 a1)) (sym (snd (bs 2 a1)))))
						,(ex3 'y2 'p2 'v2 (contra (st 1 'anr)
							(tr `(Lsyl sx_headEq ,(y2y (st 4 'anr) (bs 2 a1))) (bs 0 a1)))))))
					(qs (ex3 'y 'p 'v `(Lmpd ,rinv @ eord
						,(ex2 'y2 'v2 (contra (st 1 a1) (tr `(Lsyl sx_headEq ,(sym (y2y (bs 2 'anr) (st 4 a1)))) (bs 0 'anr))))
						,(lets ((yy (y2y (st 4 'anr) (st 4 a1)))
								(fnp `(Lsyl (bi1i (!! sxb_spFnPAt w)) (sylc sx_hypAt ,ih ,(st 0 a1))))
								(fp (tr (st 2 'anr) `(sylc sxb_apEq ,refl ,yy) (sym (st 2 a1))))
								(sp `(sxn_syl3 sxb_spFnE ,fnp ,(st 0 'anr) ,fp))
								(vv (tr (st 3 'anr) `(sylc sxb_apEq ,refl (sylc ws_prEq ,yy ,sp)) (sym (st 3 a1)))))
							(ex3 'y2 'p2 'v2 (tr (snd (st 4 'anr)) vv (sym (snd (st 4 a1))))))))))
				`(exp @ Lsyl (bi2i (!! sxb_spFnPAt w)) @ !! iald r @ exp @ exp @
					Lmpd (Lsyl (bi1i (!! sxbr_spAt y p v)) (Lsyl anr anll)) @ eord ,qb ,qs)))
		(theorem F sxb_spFun ((R C S0 N Q class)) #"sx_ind (sxbr_sp R C S0 N) Q -> sxb_spFnD R C S0 N Q"
			`(Lsyl (!! sx_abE w u sxb_spFnCong) @ !! sx_indInd2 i q z ,fun-step))
		(theorem F sxb_spMem ((R C S0 N X class) (x set) (bound m set))
			#"x ec. sxb_sp R C S0 N X <-> E. m (sx_ind (sxbr_sp R C S0 N) (ws_pr X m) /\ x es. m)"
			'(!! mBeta z @ !! exeqd m @ aneq2d @ ibid ax_8 (Lsyl ax_8 eqcom)))
		(define at-to
			`(Lcom12 @ !! eex m @ exp @ sylc ax_9
				(Lsyl (bi1i mSetEq) ,(tr '(La1i (ax_mp ws_sndPr Teqcom))
					'(sxn_syl3 sxb_spFnE (Lsyl sxb_spFun anr) (Lsyl anl anl) (La1i (mEqTr ws_fstPr (ax_mp ws_fstPr Teqcom))))
					'(La1i ws_sndPr)))
				(Lsyl anr anl)))
		(define at-from
			'(exp @ !! put m @ exp @ iand (mpbird (Lsyl sx_indCong (sylc ws_prEq (La1i mEqId) (Lsyl (bi2i mSetEq) anl))) (Lsyl anl anr))
				(sylc ax_9 (Lsyl eqcom anl) (Lsyl anr anr))))
		(theorem F sxb_spAtS ((R C S0 N X class) (n set)) #"sx_ind (sxbr_sp R C S0 N) (ws_pr X n) -> sxb_sp R C S0 N X = n"
			`(!! iald x @ bitrd (La1i (!! sxb_spMem m)) @ bitr4d (ibid ,at-to ,at-from) (La1i mMember)))
		(theorem F pub sxb_spVal ((R C S0 N X V class))
			#"ws_isSet V -> sx_ind (sxbr_sp R C S0 N) (ws_pr X V) -> sxb_sp R C S0 N X = V"
			'(exp @ !! opsUse n anl @
				mEqTrd (Lsyl sxb_spAtS (mpbird (Lsyl sx_indCong (sylc ws_prEq (La1i mEqId) anr)) (Lsyl anr anl))) anr))
		(theorem F pub sxb_spValQ ((R C S0 N Q class))
			#"sx_ind (sxbr_sp R C S0 N) Q -> sxb_sp R C S0 N (ws_fst Q) = ws_snd Q"
			'(sylc sxb_spVal (Lsyl anr sxb_spPair) (mpbid (Lsyl sx_indCong (Lsyl anl sxb_spPair)) Lid)))
		(theorem F pub sxb_spZ ((R C S0 N X class))
			#"ws_isSet X -> ws_isSet N -> sx_head X = S0 -> sxb_sp R C S0 N X = N"
			'(exp @ exp @ sylc sxb_spVal anlr (sxn_syl3 sxb_spI0 anll anlr anr)))
		(theorem F sxb_spExCong ((R C S0 N A B class))
			#"A = B -> (sx_ind (sxbr_sp R C S0 N) (ws_pr A (sxb_sp R C S0 N A)) <-> sx_ind (sxbr_sp R C S0 N) (ws_pr B (sxb_sp R C S0 N B)))"
			'(Lsyl sx_indCong (sylc ws_prEq Lid sxb_spEq)))
		(theorem F sxb_spExPAt ((R C S0 N class) (t set) (bound x set))
			#"t ec. {x | sx_ind (sxbr_sp R C S0 N) (ws_pr x (sxb_sp R C S0 N x))} <-> sx_ind (sxbr_sp R C S0 N) (ws_pr t (sxb_sp R C S0 N t))"
			'(!! mBeta x @ Lsyl sxb_spExCong (bi2i mSetEq)))
		(theorem F sxb_spExS ((R C S0 N class) (y set))
			#"~ sx_head y = S0 -> ws_isSet (sxb_ap C (ws_pr y (sxb_sp R C S0 N (sxb_ap R y)))) -> sx_ind (sxbr_sp R C S0 N) (ws_pr (sxb_ap R y) (sxb_sp R C S0 N (sxb_ap R y))) -> sx_ind (sxbr_sp R C S0 N) (ws_pr y (sxb_sp R C S0 N y))"
			(lets ((sv `(sylc sxb_setEq (sylc sxb_apEq ,refl (sylc ws_prEq ,refl (La1i (ax_mp ws_sndPr Teqcom)))) anlr))
					(ind1 `(Lmpd anr (Lmpd ,sv (Lmpd (La1i ws_fstPr) (Lmpd anll (Lmpd (La1i ws_setSet) (La1i sxb_spI1))))))))
				`(exp @ exp @ mpbird (Lsyl sx_indCong (sylc ws_prEq ,refl (sylc sxb_spVal ,sv ,ind1))) ,ind1)))
		# totality on type `RT`: a rule edge `y` not of head `S0` derives from `R` at `y`, and `C` makes sets there
		(define ex-step
			(lets ((base `(exp @ mpbird (Lsyl sx_indCong (sylc ws_prEq ,refl (Lsyl (ax_mp hN sxb_spVal) (Lsyl (ax_mp hN (ax_mp ws_setSet sxb_spI0)) anr))))
						(Lsyl (ax_mp hN (ax_mp ws_setSet sxb_spI0)) anr)))
					# context `((ih /\ edge) /\ ~ head) /\ (x = A /\ x ec. i)`, `A` the argument
					(ia `(mpbid (Lsyl sxb_spExCong (Lsyl anl anr)) (Lsyl (bi1i (!! sxb_spExPAt x)) (sylc sx_hypAt ,(L 'anll 'anl) (Lsyl (bi1i mMember) (Lsyl anr anr))))))
					(sa `(sylc sxb_setEq (La1i ws_sndPr) (Lsyl anr (Lsyl sxb_spPair ,ia))))
					(sv `(!! opsUse b ,sa @ sylc sxb_setEq (sylc sxb_apEq ,refl (sylc ws_prEq ,refl anr))
						(sylc hs ,(L 'anr 'anl 'anl 'anl) ,(L 'anr 'anl 'anl))))
					(step `(exp @ Lmpd (Lsyl (bi1i (!! df_clel t)) (sylc hT (Lsyl anr anl) anr)) @ Lcom12 @ !! eex t @ Lcom12 @ exp @
						sxn_syl3 sxb_spExS (Lsyl anr anl) ,sv ,ia)))
				`(exp @ Lsyl (bi2i (!! sxb_spExPAt x)) @ casesd ,base ,step)))
		(theorem F pub sxb_spEx ((R C S0 N RT X class) (bound i y z b set)
				(hT #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R y e. i")
				(hs #"iterEdge i y RT -> ~ sx_head y = S0 -> ws_isSet (sxb_ap C (ws_pr y b))") (hN #"ws_isSet N"))
			#"sx_ind RT X -> sx_ind (sxbr_sp R C S0 N) (ws_pr X (sxb_sp R C S0 N X))"
			`(Lsyl (!! sx_abE x u sxb_spExCong) @ !! sx_indInd2 i y z ,ex-step))
		(theorem F pub sxb_spS ((R C S0 N RT X class) (bound i y z b set)
				(hT #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R y e. i")
				(hs #"iterEdge i y RT -> ~ sx_head y = S0 -> ws_isSet (sxb_ap C (ws_pr y b))") (hN #"ws_isSet N"))
			#"sx_ind RT X -> ~ sx_head X = S0 -> sxb_sp R C S0 N X = sxb_ap C (ws_pr X (sxb_sp R C S0 N (sxb_ap R X)))"
			(lets ((xy (λ (qe) (tr '(La1i (ax_mp ws_fstPr Teqcom)) (fst qe))))
					(base (ex2 'y2 'v2 `(sylc absurd (Lsyl anr anl) ,(tr `(Lsyl sx_headEq ,(xy (bs 2 'anr))) (bs 0 'anr)))))
					(sp (tr `(Lsyl sxb_spEq ,(tr `(sylc sxb_apEq ,refl ,(xy (st 4 'anr))) (sym (st 2 'anr))))
						`(Lsyl sxb_spValQ ,(st 0 'anr))))
					(step (ex3 'y2 'p2 'v2 (tr '(La1i (ax_mp ws_sndPr Teqcom)) (snd (st 4 'anr)) (st 3 'anr)
						`(sylc sxb_apEq ,refl (sylc ws_prEq ,(sym (xy (st 4 'anr))) ,(sym sp)))))))
				`(exp @ Lmpd (Lsyl sxb_spInvI (Lsyl (!! sxb_spEx i y z b hT hs hN) anl)) @ eord ,base ,step)))
		(theorem F pub sxb_spSet ((R C S0 N RT X class) (bound i y z b set)
				(hT #"iterEdge i y RT -> ~ sx_head y = S0 -> sxb_ap R y e. i")
				(hs #"iterEdge i y RT -> ~ sx_head y = S0 -> ws_isSet (sxb_ap C (ws_pr y b))") (hN #"ws_isSet N"))
			#"sx_ind RT X -> ws_isSet (sxb_sp R C S0 N X)"
			'(Lsyl (sylc sxb_setEq (La1i ws_sndPr) (Lsyl anr sxb_spPair)) (!! sxb_spEx i y z b hT hs hN)))))
