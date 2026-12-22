# The label trie: `ab_quad_at` gives back the quad `ab_label` put at a label, and the quad of any other label as before
(define-library (backend amd64-bootstrap proof sx trie)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/trie"))
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(define refl '(La1i mEqId))
		(define bi '(La1i biid))
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		(define (arg-set k p) `(Lsyl sxx_fstSet ,(let loop ((k k) (p `(Lsyl sxx_sndSet ,p))) (if (= k 1) p (loop (- k 1) `(Lsyl sxx_sndSet ,p))))))
		(define (nat-s p) `(Lsyl sx_indSet ,p))
		(define no-s '(La1i sx_noLabel_set))
		(define q0-s '(La1i (ax_mp sx_Z_set (ax_mp sx_Z_set (ax_mp sx_Z_set (ax_mp sx_Z_set sx_quad_set))))))
		(define (lab-s a b c) `(sxn_syl3 ab_labelSet ,a ,b ,c))
		(define (lbl a b c) `(sxn_syl3 sx_label_eq ,a ,b ,c))
		(define (qa-l p) `(sylc ab_quad_atEq ,p ,refl))
		(define (if-c a b) `(sxn_syl3 ws_ifEq ,bi ,a ,b))
		(define if-hd '(Lsyl ws_ifT (La1i sx_headNode)))
		(define (exps k p) (if (= k 0) p `(exp ,(exps (- k 1) p))))

		# one step of each function
		(theorem F local abs_qaStep ((L M class))
			#"ws_isSet L -> ws_isSet M -> sx_isNat M -> ab_quad_at L M = ws_if (sx_head L = sym_noLabel) (sx_quad sx_Z sx_Z sx_Z sx_Z) (ws_if (sx_head M = sym_Z) (sx_arg1 L) (ws_if (sx_head M = sym_B0) (ab_quad_at (sx_arg2 L) (sx_arg1 M)) (ab_quad_at (sx_arg3 L) (sx_arg1 M))))"
			(lets ((fx '(La1i ws_fstPr)) (sx '(La1i ws_sndPr))
					(nat '(mpbird (La1i (ax_mp ws_sndPr sx_indCong)) anr))
					(hl `(Lsyl Teqeq1 (Lsyl sx_headEq ,fx)))
					(hm `(Lsyl Teqeq1 (Lsyl sx_headEq ,sx)))
					(rc (λ (ar) (tr '(La1i ab_quad_at__rc_app) `(sylc ab_quad_atEq (Lsyl ,ar ,fx) (Lsyl sxx_arg1Eq ,sx))))))
				(exps 2 (tr `(sylc ab_quad_at_eq ,(h 1 3) ,(h 2 3)) `(Lsyl ws_ifT ,nat)
					`(sxn_syl3 ws_ifEq ,hl ,refl (sxn_syl3 ws_ifEq ,hm (Lsyl sxx_arg1Eq ,fx) (sxn_syl3 ws_ifEq ,hm ,(rc 'sxx_arg2Eq) ,(rc 'sxx_arg3Eq))))))))
		(theorem F local abs_lbStep ((L N Q class))
			#"ws_isSet L -> ws_isSet N -> ws_isSet Q -> sx_isNat N -> ab_label L N Q = ws_if (sx_head N = sym_Z) (ws_if (sx_head L = sym_noLabel) (sx_label Q sx_noLabel sx_noLabel) (sx_label Q (sx_arg2 L) (sx_arg3 L))) (ws_if (sx_head N = sym_B0) (ws_if (sx_head L = sym_noLabel) (sx_label (sx_quad sx_Z sx_Z sx_Z sx_Z) (ab_label sx_noLabel (sx_arg1 N) Q) sx_noLabel) (sx_label (sx_arg1 L) (ab_label (sx_arg2 L) (sx_arg1 N) Q) (sx_arg3 L))) (ws_if (sx_head L = sym_noLabel) (sx_label (sx_quad sx_Z sx_Z sx_Z sx_Z) sx_noLabel (ab_label sx_noLabel (sx_arg1 N) Q)) (sx_label (sx_arg1 L) (sx_arg2 L) (ab_label (sx_arg3 L) (sx_arg1 N) Q))))"
			(lets ((fx '(La1i ws_fstPr))
					(fs (tr '(Lsyl ws_fstEq (La1i ws_sndPr)) '(La1i ws_fstPr)))
					(ss (tr '(Lsyl ws_sndEq (La1i ws_sndPr)) '(La1i ws_sndPr)))
					(nat `(mpbird (Lsyl sx_indCong ,fs) anr))
					(hn `(Lsyl Teqeq1 (Lsyl sx_headEq ,fs)))
					(hl `(Lsyl Teqeq1 (Lsyl sx_headEq ,fx)))
					(a (λ (k) `(Lsyl ,(list-ref '(sxx_arg1Eq sxx_arg2Eq sxx_arg3Eq) (- k 1)) ,fx)))
					(rc (λ (lp) (tr '(La1i ab_label__rc_app) `(sxn_syl3 ab_labelEq ,lp (Lsyl sxx_arg1Eq ,fs) ,ss)))))
				(exps 3 (tr `(sxn_syl3 ab_label_eq ,(h 1 4) ,(h 2 4) ,(h 3 4)) `(Lsyl ws_ifT ,nat)
					`(sxn_syl3 ws_ifEq ,hn (sxn_syl3 ws_ifEq ,hl ,(lbl ss refl refl) ,(lbl ss (a 2) (a 3)))
						(sxn_syl3 ws_ifEq ,hn (sxn_syl3 ws_ifEq ,hl ,(lbl refl (rc refl) refl) ,(lbl (a 1) (rc (a 2)) (a 3)))
							(sxn_syl3 ws_ifEq ,hl ,(lbl refl refl (rc refl)) ,(lbl (a 1) (a 2) (rc (a 3))))))))))

		# ab_label at each form of label
		(theorem F local abs_lbZ ((L Q class))
			#"ws_isSet L -> ws_isSet Q -> ab_label L sx_Z Q = ws_if (sx_head L = sym_noLabel) (sx_label Q sx_noLabel sx_noLabel) (sx_label Q (sx_arg2 L) (sx_arg3 L))"
			`(exp ,(tr (mp* 'abs_lbStep 'anl '(La1i sx_Z_set) 'anr '(La1i sx_isNat_Z)) if-hd)))
		(theorem F local abs_lb0 ((L N Q class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> ab_label L (sx_B0 N) Q = ws_if (sx_head L = sym_noLabel) (sx_label (sx_quad sx_Z sx_Z sx_Z sx_Z) (ab_label sx_noLabel N Q) sx_noLabel) (sx_label (sx_arg1 L) (ab_label (sx_arg2 L) N Q) (sx_arg3 L))"
			(lets ((nn (h 3 4)) (lb `(sxn_syl3 ab_labelEq ,refl (La1i sx_arg1Node) ,refl)))
				(exps 3 (tr (mp* 'abs_lbStep (h 1 4) `(Lsyl sx_B0_set ,(nat-s nn)) (h 2 4) `(sylc sx_isNat_B0 ,nn ,(h 4 4)))
					`(Lsyl ws_ifF ,(ne 'B0 'Z)) if-hd (if-c (lbl refl lb refl) (lbl refl lb refl))))))
		(theorem F local abs_lb1 ((L N Q class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat N -> ab_label L (sx_B1 N) Q = ws_if (sx_head L = sym_noLabel) (sx_label (sx_quad sx_Z sx_Z sx_Z sx_Z) sx_noLabel (ab_label sx_noLabel N Q)) (sx_label (sx_arg1 L) (sx_arg2 L) (ab_label (sx_arg3 L) N Q))"
			(lets ((lb `(sxn_syl3 ab_labelEq ,refl (La1i sx_arg1Node) ,refl)))
				(exps 2 (tr (mp* 'abs_lbStep (h 1 3) `(Lsyl sx_B1_set ,(nat-s 'anr)) (h 2 3) '(Lsyl sx_isNat_B1 anr))
					`(Lsyl ws_ifF ,(ne 'B1 'Z)) `(Lsyl ws_ifF ,(ne 'B1 'B0)) (if-c (lbl refl refl lb) (lbl refl refl lb))))))

		# ab_quad_at at each form of label, at any labels and at a node
		(theorem F local abs_qaLZ ((L class))
			#"ws_isSet L -> ab_quad_at L sx_Z = ws_if (sx_head L = sym_noLabel) (sx_quad sx_Z sx_Z sx_Z sx_Z) (sx_arg1 L)"
			(tr (mp* 'abs_qaStep 'Lid '(La1i sx_Z_set) '(La1i sx_isNat_Z)) (if-c refl if-hd)))
		(theorem F local abs_qaL0 ((L M class))
			#"ws_isSet L -> sx_isNat M -> ~ M = sx_Z -> ab_quad_at L (sx_B0 M) = ws_if (sx_head L = sym_noLabel) (sx_quad sx_Z sx_Z sx_Z sx_Z) (ab_quad_at (sx_arg2 L) M)"
			(exps 2 (tr (mp* 'abs_qaStep (h 1 3) `(Lsyl sx_B0_set ,(nat-s (h 2 3))) `(sylc sx_isNat_B0 ,(h 2 3) ,(h 3 3)))
				(if-c refl (tr `(Lsyl ws_ifF ,(ne 'B0 'Z)) if-hd `(sylc ab_quad_atEq ,refl (La1i sx_arg1Node)))))))
		(theorem F local abs_qaL1 ((L M class))
			#"ws_isSet L -> sx_isNat M -> ab_quad_at L (sx_B1 M) = ws_if (sx_head L = sym_noLabel) (sx_quad sx_Z sx_Z sx_Z sx_Z) (ab_quad_at (sx_arg3 L) M)"
			(exps 1 (tr (mp* 'abs_qaStep 'anl `(Lsyl sx_B1_set ,(nat-s 'anr)) '(Lsyl sx_isNat_B1 anr))
				(if-c refl (tr `(Lsyl ws_ifF ,(ne 'B1 'Z)) `(Lsyl ws_ifF ,(ne 'B1 'B0)) `(sylc ab_quad_atEq ,refl (La1i sx_arg1Node)))))))
		(define (lab-n n) `(sxn_syl3 sx_label_set ,(h 1 n) ,(h 2 n) ,(h 3 n)))
		(theorem F local abs_qaZ ((A B C class))
			#"ws_isSet A -> ws_isSet B -> ws_isSet C -> ab_quad_at (sx_label A B C) sx_Z = A"
			(exps 2 (tr `(Lsyl abs_qaLZ ,(lab-n 3)) `(Lsyl ws_ifF ,(ne 'label 'noLabel)) '(La1i sx_arg1Node))))
		(theorem F local abs_qa0 ((A B C M class))
			#"ws_isSet A -> ws_isSet B -> ws_isSet C -> sx_isNat M -> ~ M = sx_Z -> ab_quad_at (sx_label A B C) (sx_B0 M) = ab_quad_at B M"
			(exps 4 (tr (mp* 'abs_qaL0 (lab-n 5) (h 4 5) (h 5 5)) `(Lsyl ws_ifF ,(ne 'label 'noLabel)) (qa-l '(La1i sx_arg2Node)))))
		(theorem F local abs_qa1 ((A B C M class))
			#"ws_isSet A -> ws_isSet B -> ws_isSet C -> sx_isNat M -> ab_quad_at (sx_label A B C) (sx_B1 M) = ab_quad_at C M"
			(exps 3 (tr (mp* 'abs_qaL1 (lab-n 4) (h 4 4)) `(Lsyl ws_ifF ,(ne 'label 'noLabel)) (qa-l '(La1i sx_arg3Node)))))
		(theorem F local abs_qaNo ((M class)) #"sx_isNat M -> ab_quad_at sx_noLabel M = sx_quad sx_Z sx_Z sx_Z sx_Z"
			(tr (mp* 'abs_qaStep no-s (nat-s 'Lid) 'Lid) if-hd))
		(theorem F local abs_qaIf ((G P wff) (X Y M R S class)
				(h1 #"G -> P -> ab_quad_at X M = R") (h2 #"G -> ~ P -> ab_quad_at Y M = S"))
			#"G -> ab_quad_at (ws_if P X Y) M = ws_if P R S"
			(let ((side (λ (if-l hy) `(exp ,(tr (qa-l `(Lsyl ,if-l anr)) `(Lmpd anr (Lsyl ,hy anl)) (sym `(Lsyl ,if-l anr)))))))
				`(casesd ,(side 'ws_ifT 'h1) ,(side 'ws_ifF 'h2))))
		(theorem F local abs_ifId ((P wff) (A class)) #"ws_if P A A = A" '(cases ws_ifT ws_ifF))

		# the label put: induction on N for every labels
		(theorem F local abs_atZ ((L Q class)) #"ws_isSet L -> ws_isSet Q -> ab_quad_at (ab_label L sx_Z Q) sx_Z = Q"
			(exps 1 (tr (qa-l (mp* 'abs_lbZ 'anl 'anr))
				`(abs_qaIf (a1d ,(mp* 'abs_qaZ 'anr no-s no-s)) (a1d ,(mp* 'abs_qaZ 'anr (arg-set 2 'anl) (arg-set 3 'anl))))
				'(La1i abs_ifId))))
		(theorem F local abs_at0 ((L N Q class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> ab_quad_at (ab_label sx_noLabel N Q) N = Q -> ab_quad_at (ab_label (sx_arg2 L) N Q) N = Q -> ab_quad_at (ab_label L (sx_B0 N) Q) (sx_B0 N) = Q"
			(lets ((g (λ (i) (h i 6))) (sN (nat-s (g 3))))
				(exps 5 (tr (qa-l (mp* 'abs_lb0 (g 1) (g 2) (g 3) (g 4)))
					`(abs_qaIf (a1d ,(tr (mp* 'abs_qa0 q0-s (lab-s no-s sN (g 2)) no-s (g 3) (g 4)) (g 5)))
						(a1d ,(tr (mp* 'abs_qa0 (arg-set 1 (g 1)) (lab-s (arg-set 2 (g 1)) sN (g 2)) (arg-set 3 (g 1)) (g 3) (g 4)) (g 6))))
					'(La1i abs_ifId)))))
		(theorem F local abs_at1 ((L N Q class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat N -> ab_quad_at (ab_label sx_noLabel N Q) N = Q -> ab_quad_at (ab_label (sx_arg3 L) N Q) N = Q -> ab_quad_at (ab_label L (sx_B1 N) Q) (sx_B1 N) = Q"
			(lets ((g (λ (i) (h i 5))) (sN (nat-s (g 3))))
				(exps 4 (tr (qa-l (mp* 'abs_lb1 (g 1) (g 2) (g 3)))
					`(abs_qaIf (a1d ,(tr (mp* 'abs_qa1 q0-s no-s (lab-s no-s sN (g 2)) (g 3)) (g 4)))
						(a1d ,(tr (mp* 'abs_qa1 (arg-set 1 (g 1)) (arg-set 2 (g 1)) (lab-s (arg-set 3 (g 1)) sN (g 2)) (g 3)) (g 5))))
					'(La1i abs_ifId)))))
		(theorem F local abs_atCgL ((Q N X Y class))
			#"X = Y -> (ab_quad_at (ab_label X N Q) N = Q <-> ab_quad_at (ab_label Y N Q) N = Q)"
			`(Teqeqd (sylc ab_quad_atEq (sxn_syl3 ab_labelEq Lid ,refl ,refl) ,refl) ,refl))
		(theorem F local abs_atCgN ((Q X Y class) (bound l set))
			#"X = Y -> (A. l ab_quad_at (ab_label l X Q) X = Q <-> A. l ab_quad_at (ab_label l Y Q) Y = Q)"
			`(!! aleqd l (Teqeqd (sylc ab_quad_atEq (sxn_syl3 ab_labelEq ,refl Lid ,refl) Lid) ,refl)))
		(define (get-at cg) `(exp @ mpbid (Lsyl ,cg (Lsyl (bi2i mSetEq) anl)) anr))
		(theorem F local abs_atRen ((Q N class) (bound l k set))
			#"A. l ab_quad_at (ab_label l N Q) N = Q -> A. k ab_quad_at (ab_label k N Q) N = Q"
			`(!! iald k (!! get l ,(get-at 'abs_atCgL))))
		(theorem F local abs_atInst ((Q N L class) (bound k set))
			#"A. k ab_quad_at (ab_label k N Q) N = Q -> ws_isSet L -> ab_quad_at (ab_label L N Q) N = Q"
			`(exp @ !! opsUse a anr @ mpbid (Lsyl abs_atCgL anr) @ Lsyl (!! get k ,(get-at 'abs_atCgL)) anll))
		(define arg2-l '(La1i (ax_mp (ax_mp (ax_mp ws_setSet sxx_sndSet) sxx_sndSet) sxx_fstSet)))
		(define arg3-l '(La1i (ax_mp (ax_mp (ax_mp (ax_mp ws_setSet sxx_sndSet) sxx_sndSet) sxx_sndSet) sxx_fstSet)))
		# the step for every labels, from the hypothesis renamed apart from the labels it is used at
		(define (inst n s) `(sylc abs_atInst ,(h 1 n) ,s))
		(theorem F local abs_at0All ((N Q class) (bound l k set))
			#"A. k ab_quad_at (ab_label k N Q) N = Q -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> A. l ab_quad_at (ab_label l (sx_B0 N) Q) (sx_B0 N) = Q"
			(exps 3 `(!! iald l ,(mp* 'abs_at0 '(La1i ws_setSet) (h 2 4) (h 3 4) (h 4 4) (inst 4 no-s) (inst 4 arg2-l)))))
		(theorem F local abs_at1All ((N Q class) (bound l k set))
			#"A. k ab_quad_at (ab_label k N Q) N = Q -> ws_isSet Q -> sx_isNat N -> A. l ab_quad_at (ab_label l (sx_B1 N) Q) (sx_B1 N) = Q"
			(exps 2 `(!! iald l ,(mp* 'abs_at1 '(La1i ws_setSet) (h 2 3) (h 3 3) (inst 3 no-s) (inst 3 arg3-l)))))
		(theorem F pub abs_atLabel ((L N Q class))
			#"sx_isLabels L -> sx_isNat N -> sx_isQuad Q -> ab_quad_at (ab_label L N Q) N = Q"
			(lets ((K '(cab w (wal l (wceq (ab_quad_at (ab_label (cv l) (cv w) Q) (cv w)) Q))))
					(abI '(!! sx_abI w v (!! abs_atCgN l))) (abE '(!! sx_abE w v (!! abs_atCgN l)))
					(ih (λ (n) `(Lsyl (!! abs_atRen l k) (Lsyl ,abE ,(h 3 n)))))
					(hz `(sylc ,abI (La1i sx_Z_set) (!! iald l (sylc abs_atZ (La1i ws_setSet) Lid))))
					(h0 (exps 3 `(sylc ,abI (Lsyl sx_B0_set ,(nat-s (h 2 4))) ,(mp* '(!! abs_at0All l k) (ih 4) (h 1 4) (h 2 4) (h 4 4)))))
					(h1 (exps 2 `(sylc ,abI (Lsyl sx_B1_set ,(nat-s (h 2 3))) ,(mp* '(!! abs_at1All l k) (ih 3) (h 1 3) (h 2 3)))))
					(ind `(! sxa_natIndD (ws_isSet Q) ,K N x ,hz ,h0 ,h1)))
				(exps 2 `(sylc abs_atInst (Lsyl (!! abs_atRen l k) (Lsyl ,abE (sylc ,ind ,(nat-s (h 3 3)) ,(h 2 3)))) ,(nat-s (h 1 3))))))

		# the other labels: induction on N for every labels and label M, as a pair; at each N, cases of M
		(theorem F local abs_neCg ((Q N X A B class))
			#"ws_fst X = A -> ws_snd X = B -> ((sx_isNat (ws_snd X) -> ~ ws_snd X = N -> ab_quad_at (ab_label (ws_fst X) N Q) (ws_snd X) = ab_quad_at (ws_fst X) (ws_snd X)) <-> (sx_isNat B -> ~ B = N -> ab_quad_at (ab_label A N Q) B = ab_quad_at A B))"
			`(exp @ imeqd (Lsyl sx_indCong anr) @ imeqd (noteqd (Teqeqd anr ,refl))
				(Teqeqd (sylc ab_quad_atEq (sxn_syl3 ab_labelEq anl ,refl ,refl) anr) (sylc ab_quad_atEq anl anr))))
		(theorem F local abs_neCgP ((Q N X Y class))
			#"X = Y -> ((sx_isNat (ws_snd X) -> ~ ws_snd X = N -> ab_quad_at (ab_label (ws_fst X) N Q) (ws_snd X) = ab_quad_at (ws_fst X) (ws_snd X)) <-> (sx_isNat (ws_snd Y) -> ~ ws_snd Y = N -> ab_quad_at (ab_label (ws_fst Y) N Q) (ws_snd Y) = ab_quad_at (ws_fst Y) (ws_snd Y)))"
			'(sylc abs_neCg ws_fstEq ws_sndEq))
		(theorem F local abs_neCgN ((Q X Y class) (bound p set))
			#"X = Y -> (A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = X -> ab_quad_at (ab_label (ws_fst p) X Q) (ws_snd p) = ab_quad_at (ws_fst p) (ws_snd p)) <-> A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = Y -> ab_quad_at (ab_label (ws_fst p) Y Q) (ws_snd p) = ab_quad_at (ws_fst p) (ws_snd p)))"
			`(!! aleqd p (imeqd ,bi (imeqd (noteqd (Teqeqd ,refl Lid)) (Teqeqd (sylc ab_quad_atEq (sxn_syl3 ab_labelEq ,refl Lid ,refl) ,refl) ,refl)))))
		(theorem F local abs_neRen ((Q N class) (bound p q set))
			#"A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = N -> ab_quad_at (ab_label (ws_fst p) N Q) (ws_snd p) = ab_quad_at (ws_fst p) (ws_snd p)) -> A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> ab_quad_at (ab_label (ws_fst q) N Q) (ws_snd q) = ab_quad_at (ws_fst q) (ws_snd q))"
			`(!! iald q (!! get p ,(get-at 'abs_neCgP))))
		(theorem F local abs_neInst ((Q N A B class) (bound q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> ab_quad_at (ab_label (ws_fst q) N Q) (ws_snd q) = ab_quad_at (ws_fst q) (ws_snd q)) -> ws_isSet A -> ws_isSet B -> sx_isNat B -> ~ B = N -> ab_quad_at (ab_label A N Q) B = ab_quad_at A B"
			`(exp @ exp @ !! opsUse a (sylc ws_prSet ,(h 2 3) ,(h 3 3)) @
				mpbid (sylc abs_neCg ,(tr '(Lsyl ws_fstEq anr) '(La1i ws_fstPr)) ,(tr '(Lsyl ws_sndEq anr) '(La1i ws_sndPr))) @
				Lsyl (!! get q ,(get-at 'abs_neCgP)) ,(h 1 4)))
		(theorem F local abs_neCgM ((Q L N X Y class))
			#"X = Y -> ((~ X = N -> ab_quad_at (ab_label L N Q) X = ab_quad_at L X) <-> (~ Y = N -> ab_quad_at (ab_label L N Q) Y = ab_quad_at L Y))"
			`(imeqd (noteqd (Teqeqd Lid ,refl)) (Teqeqd (sylc ab_quad_atEq ,refl Lid) (sylc ab_quad_atEq ,refl Lid))))
		(theorem F local abs_neM ((G wff) (L N Q M class) (bound m set)
				(hz #"G -> ~ sx_Z = N -> ab_quad_at (ab_label L N Q) sx_Z = ab_quad_at L sx_Z")
				(h0 #"G -> sx_isNat m -> ~ m = sx_Z -> ~ sx_B0 m = N -> ab_quad_at (ab_label L N Q) (sx_B0 m) = ab_quad_at L (sx_B0 m)")
				(h1 #"G -> sx_isNat m -> ~ sx_B1 m = N -> ab_quad_at (ab_label L N Q) (sx_B1 m) = ab_quad_at L (sx_B1 m)"))
			#"G -> sx_isNat M -> ~ M = N -> ab_quad_at (ab_label L N Q) M = ab_quad_at L M"
			(lets ((K '(cab u (wi (wn (wceq (cv u) N)) (wceq (ab_quad_at (ab_label L N Q) (cv u)) (ab_quad_at L (cv u))))))
					(abI '(!! sx_abI u v abs_neCgM)))
				`(exp @ Lsyl (!! sx_abE u v abs_neCgM) @ sylc
					(! sxa_natIndD G ,K M m
						(sylc ,abI (La1i sx_Z_set) hz)
						,(exps 3 `(sylc ,abI (Lsyl sx_B0_set ,(nat-s (h 2 4))) ,(mp* 'h0 (h 1 4) (h 2 4) (h 4 4))))
						,(exps 2 `(sylc ,abI (Lsyl sx_B1_set ,(nat-s (h 2 3))) ,(mp* 'h1 (h 1 3) (h 2 3)))))
					anl anr)))
		(theorem F local abs_neZ ((L Q M class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat M -> ~ M = sx_Z -> ab_quad_at (ab_label L sx_Z Q) M = ab_quad_at L M"
			(lets ((sL (λ (n) `(Lsyl anl ,(h 1 n)))) (sQ (λ (n) `(Lsyl anr ,(h 1 n))))
					(lb (λ (n) (qa-l (mp* 'abs_lbZ (sL n) (sQ n)))))
					(p0 (tr (lb 4) `(abs_qaIf (a1d ,(tr (mp* 'abs_qa0 (sQ 4) no-s no-s (h 2 4) (h 3 4)) `(Lsyl abs_qaNo ,(h 2 4))))
							(a1d ,(mp* 'abs_qa0 (sQ 4) (arg-set 2 (sL 4)) (arg-set 3 (sL 4)) (h 2 4) (h 3 4))))
						(sym (mp* 'abs_qaL0 (sL 4) (h 2 4) (h 3 4)))))
					(p1 (tr (lb 3) `(abs_qaIf (a1d ,(tr (mp* 'abs_qa1 (sQ 3) no-s no-s (h 2 3)) `(Lsyl abs_qaNo ,(h 2 3))))
							(a1d ,(mp* 'abs_qa1 (sQ 3) (arg-set 2 (sL 3)) (arg-set 3 (sL 3)) (h 2 3))))
						(sym (mp* 'abs_qaL1 (sL 3) (h 2 3))))))
				`(exp @ !! abs_neM m (La1i (ax_mp mEqId (Lcom12 absurd))) ,(exps 3 p0) ,(exps 2 p1))))
		(theorem F local abs_ne0 ((L N Q M class) (bound q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> ab_quad_at (ab_label (ws_fst q) N Q) (ws_snd q) = ab_quad_at (ws_fst q) (ws_snd q)) -> ws_isSet L -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> sx_isNat M -> ~ M = sx_B0 N -> ab_quad_at (ab_label L (sx_B0 N) Q) M = ab_quad_at L M"
			(lets ((g (λ (i n) (if (= n 1) (h i 5) `(Lsyl ,(h i 5) ,(h 1 n)))))
					(sN (λ (n) (nat-s (g 4 n))))
					(lb (λ (n) (qa-l (mp* 'abs_lb0 (g 2 n) (g 3 n) (g 4 n) (g 5 n)))))
					(no-lb (λ (n) (lab-s no-s (sN n) (g 3 n))))
					(a-lb (λ (n) (lab-s (arg-set 2 (g 2 n)) (sN n) (g 3 n))))
					(a1 (λ (n) (arg-set 1 (g 2 n)))) (a3 (λ (n) (arg-set 3 (g 2 n))))
					(ih (λ (s) (mp* 'abs_neInst (g 1 4) s (nat-s (h 2 4)) (h 2 4) `(mtd ,(h 4 4) (La1i sx_B0_eq)))))
					(pz (tr (lb 1) `(abs_qaIf (a1d ,(mp* 'abs_qaZ q0-s (no-lb 1) no-s)) (a1d ,(mp* 'abs_qaZ (a1 1) (a-lb 1) (a3 1))))
						(sym `(Lsyl abs_qaLZ ,(g 2 1)))))
					(p0 (tr (lb 4) `(abs_qaIf (a1d ,(tr (mp* 'abs_qa0 q0-s (no-lb 4) no-s (h 2 4) (h 3 4)) (ih no-s) `(Lsyl abs_qaNo ,(h 2 4))))
							(a1d ,(tr (mp* 'abs_qa0 (a1 4) (a-lb 4) (a3 4) (h 2 4) (h 3 4)) (ih (arg-set 2 (g 2 4))))))
						(sym (mp* 'abs_qaL0 (g 2 4) (h 2 4) (h 3 4)))))
					(p1 (tr (lb 3) `(abs_qaIf (a1d ,(tr (mp* 'abs_qa1 q0-s (no-lb 3) no-s (h 2 3)) `(Lsyl abs_qaNo ,(h 2 3))))
							(a1d ,(mp* 'abs_qa1 (a1 3) (a-lb 3) (a3 3) (h 2 3))))
						(sym (mp* 'abs_qaL1 (g 2 3) (h 2 3))))))
				(exps 4 `(!! abs_neM m (a1d ,pz) ,(exps 3 p0) ,(exps 2 p1)))))
		(theorem F local abs_ne1 ((L N Q M class) (bound q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> ab_quad_at (ab_label (ws_fst q) N Q) (ws_snd q) = ab_quad_at (ws_fst q) (ws_snd q)) -> ws_isSet L -> ws_isSet Q -> sx_isNat N -> sx_isNat M -> ~ M = sx_B1 N -> ab_quad_at (ab_label L (sx_B1 N) Q) M = ab_quad_at L M"
			(lets ((g (λ (i n) (if (= n 1) (h i 4) `(Lsyl ,(h i 4) ,(h 1 n)))))
					(sN (λ (n) (nat-s (g 4 n))))
					(lb (λ (n) (qa-l (mp* 'abs_lb1 (g 2 n) (g 3 n) (g 4 n)))))
					(no-lb (λ (n) (lab-s no-s (sN n) (g 3 n))))
					(a-lb (λ (n) (lab-s (arg-set 3 (g 2 n)) (sN n) (g 3 n))))
					(a1 (λ (n) (arg-set 1 (g 2 n)))) (a2 (λ (n) (arg-set 2 (g 2 n))))
					(ih (λ (s) (mp* 'abs_neInst (g 1 3) s (nat-s (h 2 3)) (h 2 3) `(mtd ,(h 3 3) (La1i sx_B1_eq)))))
					(pz (tr (lb 1) `(abs_qaIf (a1d ,(mp* 'abs_qaZ q0-s no-s (no-lb 1))) (a1d ,(mp* 'abs_qaZ (a1 1) (a2 1) (a-lb 1))))
						(sym `(Lsyl abs_qaLZ ,(g 2 1)))))
					(p0 (tr (lb 4) `(abs_qaIf (a1d ,(tr (mp* 'abs_qa0 q0-s no-s (no-lb 4) (h 2 4) (h 3 4)) `(Lsyl abs_qaNo ,(h 2 4))))
							(a1d ,(mp* 'abs_qa0 (a1 4) (a2 4) (a-lb 4) (h 2 4) (h 3 4))))
						(sym (mp* 'abs_qaL0 (g 2 4) (h 2 4) (h 3 4)))))
					(p1 (tr (lb 3) `(abs_qaIf (a1d ,(tr (mp* 'abs_qa1 q0-s no-s (no-lb 3) (h 2 3)) (ih no-s) `(Lsyl abs_qaNo ,(h 2 3))))
							(a1d ,(tr (mp* 'abs_qa1 (a1 3) (a2 3) (a-lb 3) (h 2 3)) (ih (arg-set 3 (g 2 3))))))
						(sym (mp* 'abs_qaL1 (g 2 3) (h 2 3))))))
				(exps 3 `(!! abs_neM m (a1d ,pz) ,(exps 3 p0) ,(exps 2 p1)))))
		(define fst-p '(La1i (ax_mp ws_setSet sxx_fstSet)))
		(theorem F local abs_ne0All ((N Q class) (bound p q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> ab_quad_at (ab_label (ws_fst q) N Q) (ws_snd q) = ab_quad_at (ws_fst q) (ws_snd q)) -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = sx_B0 N -> ab_quad_at (ab_label (ws_fst p) (sx_B0 N) Q) (ws_snd p) = ab_quad_at (ws_fst p) (ws_snd p))"
			(exps 3 `(!! iald p ,(mp* 'abs_ne0 (h 1 4) fst-p (h 2 4) (h 3 4) (h 4 4)))))
		(theorem F local abs_ne1All ((N Q class) (bound p q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> ab_quad_at (ab_label (ws_fst q) N Q) (ws_snd q) = ab_quad_at (ws_fst q) (ws_snd q)) -> ws_isSet Q -> sx_isNat N -> A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = sx_B1 N -> ab_quad_at (ab_label (ws_fst p) (sx_B1 N) Q) (ws_snd p) = ab_quad_at (ws_fst p) (ws_snd p))"
			(exps 2 `(!! iald p ,(mp* 'abs_ne1 (h 1 3) fst-p (h 2 3) (h 3 3)))))
		(theorem F pub abs_atLabelNe ((L N M Q class))
			#"sx_isLabels L -> sx_isNat N -> sx_isNat M -> sx_isQuad Q -> ~ M = N -> ab_quad_at (ab_label L N Q) M = ab_quad_at L M"
			(lets ((K '(cab w (wal p (wi (sx_isNat (ws_snd (cv p))) (wi (wn (wceq (ws_snd (cv p)) (cv w)))
						(wceq (ab_quad_at (ab_label (ws_fst (cv p)) (cv w) Q) (ws_snd (cv p))) (ab_quad_at (ws_fst (cv p)) (ws_snd (cv p)))))))))
					(abI '(!! sx_abI w v (!! abs_neCgN p))) (abE '(!! sx_abE w v (!! abs_neCgN p)))
					(ih (λ (n) `(Lsyl (!! abs_neRen p q) (Lsyl ,abE ,(h 3 n)))))
					(hz `(sylc ,abI (La1i sx_Z_set) (!! iald p (sylc abs_neZ ,fst-p Lid))))
					(h0 (exps 3 `(sylc ,abI (Lsyl sx_B0_set ,(nat-s (h 2 4))) ,(mp* '(!! abs_ne0All p q) (ih 4) (h 1 4) (h 2 4) (h 4 4)))))
					(h1 (exps 2 `(sylc ,abI (Lsyl sx_B1_set ,(nat-s (h 2 3))) ,(mp* '(!! abs_ne1All p q) (ih 3) (h 1 3) (h 2 3)))))
					(ind `(! sxa_natIndD (ws_isSet Q) ,K N x ,hz ,h0 ,h1))
					(all `(Lsyl (!! abs_neRen p q) (Lsyl ,abE (sylc ,ind ,(nat-s (h 4 5)) ,(h 2 5))))))
				(exps 4 (mp* 'abs_neInst all (nat-s (h 1 5)) (nat-s (h 3 5)) (h 3 5) (h 5 5)))))))
