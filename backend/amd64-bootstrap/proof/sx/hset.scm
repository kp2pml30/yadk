# The maps of an image are sets
(define-library (backend amd64-bootstrap proof sx hset)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (backend amd64-bootstrap proof sx tyof) F) backend/amd64-bootstrap/proof/sx/tyof:)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:)
		(prefix (only (backend amd64-bootstrap proof bottom) F) backend/amd64-bootstrap/proof/bottom:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/hset"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/tyof:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(import-unit F backend/amd64-bootstrap/proof/bottom:F)
		(define (s . l) (string-concatenate l))
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(theorem F local abs_hsCg ((A B class)) #"A = B -> (xSet A <-> xSet B)" '(:steps (by congr)))
		(theorem F local abs_hsTy ((T class)) #"xSet (sxd_ty T)" '(ax_mp sxd_trSet Lid))
		# abp_setSet, under its sets as premises
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define tp '(Lsyl (bi1i xOp) (Lsyl anl (Lsyl anr anl))))
		(theorem F local abs_hsSet ((G A V class) (bound g k q a b s t x set)) #"xSet G -> xSet (pr A V) -> xSet (yb_set G A V)"
			`(exp @ !! opsUse g anl @ !! opsUse k (Lsyl anr anl) @ !! opsUse q (La1i (!! insertExists q)) @
				Lsyl (!! bsSep s t) @ !! iald t @ exp @ mpbird (Lsyl (! insertAt g k q t) ,(at 4 3)) @
				Lmpd (Lsyl (bi1i (!! relationBit a b)) ,(at 4 4)) @ Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ Lmpd (Lsyl anr anr) @ eord
				(exp @ orrd @ Lsyl (bi1i mSetEq) @ mEqTrd ,tp @ mEqTrd (sylc xPairEq (Lsyl anl anr) (Lsyl anr anr))
					(opsSym ,(at 6 2)))
				(exp @ orld @ Lsyl (bi1i mMember) @ Lsyl (!! eex x @ mpbid (Lsyl xClel @ Lsyl (bi1i mSetEq) anl) anr) @
					Lsyl (bi1i (!! df_clel x)) @ sylc xElL (opsSym ,tp) @ sylc xElR (opsSym ,(at 6 1)) (Lsyl anr anr))))
		(theorem F local abs_tbEtaCg ((X Y class)) #"X = Y -> (X = sx_tbind (sx_arg1 X) (sx_arg2 X) <-> Y = sx_tbind (sx_arg1 Y) (sx_arg2 Y))"
			'(Teqeqd Lid (sylc sx_tbind_eq (Lsyl sxx_arg1Eq Lid) (Lsyl sxx_arg2Eq Lid))))
		(define refl '(La1i mEqId))
		(theorem F local abs_tbEta ((I class)) #"I e. sxt_TBind -> I = sx_tbind (sx_arg1 I) (sx_arg2 I)"
			(lets ((abI '(!! sx_abI w u abs_tbEtaCg)) (abE '(!! sx_abE w u abs_tbEtaCg))
					(hb `(exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_tbind_set))) ,(sym '(sylc sx_tbind_eq (La1i sx_arg1Node) (La1i sx_arg2Node)))))))
				`(Lsyl ,abE (Lsyl (!! sx_isTBindInd a b ,hb) sx_isTBind_elE))))
		(theorem F local abs_hsOfEq ((A B class)) #"A = B -> abs_tyOf A = abs_tyOf B" '(:steps (by congr)))
		(theorem F local abs_hsC ((H T class))
			#"H e. sxt_TBind -> sx_isList sxt_TBind T -> xSet (abs_tyOf T) -> xSet (abs_tyOf (sx_Cons H T))"
			(lets ((inv `(Lsyl sx_isTBindInv (Lsyl sx_isTBind_elE ,(h 1 3))))
					(nX `(Lsyl anl (Lsyl anr ,inv))) (tT `(Lsyl anr (Lsyl anr ,inv)))
					(e1 (tr `(Lsyl abs_hsOfEq (sylc sx_Cons_eq (Lsyl abs_tbEta ,(h 1 3)) ,refl)) (mp* 'abs_tyCons nX tT (h 2 3))))
					(st `(Lmpd (La1i (xSetP sxd_natvSet abs_hsTy)) (Lmpd ,(h 3 3) (La1i (!! abs_hsSet g k q a b s t x))))))
				`(exp (exp (mpbird (Lsyl abs_hsCg ,e1) ,st)))))
		(theorem F local abs_hsN () #"xSet (abs_tyOf sx_Nil)" (quote (ax_mp tru (mpbird (Lsyl abs_hsCg (La1i abs_tyNil)) (La1i (xSetN pZeroNat))))))
		(theorem F local abs_hsPsiCg ((X Y class)) #"X = Y -> (xSet (abs_tyOf X) <-> xSet (abs_tyOf Y))" '(:steps (by congr)))
		(theorem F pub abs_tySet ((E class)) #"sx_isList sxt_TBind E -> xSet (abs_tyOf E)"
			(lets ((abI '(!! sx_abI p1 q1 abs_hsPsiCg)) (ihE '(!! sx_abE p1 q1 abs_hsPsiCg))
					(hn `(ax_mp abs_hsN (ax_mp sx_Nil_set ,abI)))
					(hc `(exp (exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) (Lmpd (Lsyl ,ihE (Lsyl sx_elOf anr)) (Lmpd (Lsyl anr anl) (Lmpd (Lsyl sx_elOf (Lsyl anl anl)) (La1i abs_hsC)))))))))
				`(Lsyl ,ihE (!! sx_isListInd x l ,hn ,hc))))
	))
