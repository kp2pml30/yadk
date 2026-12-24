(define-library (model yair link level)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(prefix (only (model yair link safe) F) model/yair/link/safe:))
	(export F)
	(begin
		(define F (unit "model/yair/link/level"))
		(import-unit F model/yair/link/safe:F)
		(def F yl_img ((K S class) (dummy l u set)) class #"{l | E. u (u ec. S /\ pr u l e. K)}")
		(theorem F ylImgAt ((K S class) (h set) (bound u set)) #"h ec. yl_img K S <-> E. u (u ec. S /\ pr u h e. K)"
			'(!! mBeta l @ !! exeqd u @ aneq2d @ Lsyl ylElL @ Lsyl xEq2 (bi2i mSetEq)))
		(theorem F ylImgI ((K S A B class) (hA #"xSet A") (hB #"xSet B")) #"A e. S /\ pr A B e. K -> B e. yl_img K S"
			(wits '((a hA) (b hB))
				`(Lsyl (bi2i (!! df_clel b)) @ Lsyl (!! iex b) @ iand anr @ Lsyl (bi2i (!! ylImgAt a)) @ Lsyl (!! iex a) @ iand
					(Lsyl ylMem (iand ,(at 2 1) ,(fst (up 2))))
					(mpbird (Lsyl ylElL ,(cong2 (at 2 1) 'anr)) ,(snd (up 2))))))
		(theorem F pub yl_imgTrans ((K U T S class) (k #"pr mz mz e. K") (s #"mz e. S"))
			#"refines U (yl_img K T) -> refines T S -> refines U (yl_img K S)"
			`(exp @ iand
				(a1d @ Lmpd (Lsyl (ylImgI (xSetN pZeroNat) (xSetN pZeroNat)) (iand (Lmpd (La1i s) (Lsyl refines_start anr)) (La1i k)))
					(Lsyl refines_start anl))
				(!! iald h @ syld (Lsyl refines_at anl) @ exp
					,(uses '(u) '(Lsyl (bi1i (!! ylImgAt u)) anr)
						`(Lsyl (bi2i (!! ylImgAt u)) @ Lsyl (!! iex u) @ iand
							(Lmpd ,(fst 'anr) (Lsyl refines_at ,(snd (up 2)))) ,(snd 'anr))))))))
