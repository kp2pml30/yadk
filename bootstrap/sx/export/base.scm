# What the exported declarations stand on: the encoding (bootstrap sx enc ind) and the lemmas the export's
# proofs use
(define-library (bootstrap sx export base)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx enc ind) F) bootstrap/sx/enc/ind:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/export/base"))
		(import-unit F bootstrap/sx/enc/ind:F)
		(theorem F pub sxx_elSet ((A B class)) #"A e. B -> ws_isSet A"
			'(!! eximi x anl))
		(theorem F pub sxx_elEq ((A B K class)) #"A = B -> (A e. K <-> B e. K)"
			'(!! exeqd x (aneq1d Teqeq2)))
		(theorem F pub sxx_ifT ((G p wff) (A B K class) (h1 #"G -> p") (h2 #"G -> A e. K")) #"G -> ws_if p A B e. K"
			'(mpbird (Lsyl sxx_elEq (Lsyl ws_ifT h1)) h2))
		(theorem F pub sxx_ifF ((G p wff) (A B K class) (h1 #"G -> ~ p") (h2 #"G -> B e. K")) #"G -> ws_if p A B e. K"
			'(mpbird (Lsyl sxx_elEq (Lsyl ws_ifF h1)) h2))
		(theorem F pub sxx_ifEl ((G p wff) (A B K class) (h1 #"G /\ p -> A e. K") (h2 #"G /\ ~ p -> B e. K"))
			#"G -> ws_if p A B e. K"
			'(Lmpd (La1i em) (eord (exp (sxx_ifT anr h1)) (exp (sxx_ifF anr h2)))))
		# 2 classes of other heads differ
		(theorem F pub sxx_neHead ((G wff) (X Y S T class) (h1 #"G -> sx_head X = S") (h2 #"G -> sx_head Y = T")
				(h3 #"G -> ~ S = T"))
			#"G -> ~ X = Y"
			'(mtd h3 (exp (mEqTrd (mEqTrd (Lsyl Teqcom (Lsyl h1 anl)) (Lsyl sx_headEq anr)) (Lsyl h2 anl)))))
		# the components of a set pair are sets (as R2.2-zf.3/sound/vals)
		(theorem F sxx_unAt ((q U w p set) (bound y z set))
			#"A. y (E. z (y es. z /\ z es. q) -> y es. U) -> w es. p -> p es. q -> w es. U"
			'(!! get y @ exp @ exp @ exp @ sylc memberFlip (Lsyl eqcom an3l) @ Lmpd
				(Lsyl (!! put z @ exp @ iand (sylc memberFrom anl anrl) (sylc memberFlip anl anrr))
					(iand (sylc memberFlip an3l anlr) anr)) anllr))
		(theorem F sxx_compIn ((t a p q U V set) (bound y z set))
			#"zOp t a p -> A. y (E. z (y es. z /\ z es. q) -> y es. U) -> A. y (E. z (y es. z /\ z es. U) -> y es. V) -> p es. q -> a es. V"
			'(!! eex s @ !! eex w @ exp @ exp @ exp @ Lmpd
				(Lmpd anr @ Lmpd (Lsyl upRight (Lsyl anr an3l)) @ Lsyl sxx_unAt anllr) @ Lmpd
				(Lsyl upRight (Lsyl anlr an3l)) @ Lsyl sxx_unAt anlr))
		(theorem F sxx_projSet
			((P C class) (bound a t p set) (R (wff t))
				(h #"a ec. C <-> E. t E. p (R /\ zOp t a p /\ p ec. P)"))
			#"ws_isSet P -> ws_isSet C"
			'(!! eex q @ !! opsUse U (La1i (! ax_un U y z q)) @ !! opsUse V (La1i (! ax_un V y z U)) @
				Lsyl (!! bsSep aux1) @ !! iald a @ exp @ Lmpd (Lsyl (bi1i h) anr) @ !! opsElim t @ !! opsElim p @
				exp @ Lmpd (Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (Lsyl an3l anl)) (Lsyl anr anr))) @
				Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ Lsyl sxx_compIn (Lsyl anlr anr)))
		(theorem F pub sxx_fstSet ((P class)) #"ws_isSet P -> ws_isSet (ws_fst P)" '(!! sxx_projSet aux1 aux2 aux3 ws_fstAt))
		(theorem F pub sxx_sndSet ((P class)) #"ws_isSet P -> ws_isSet (ws_snd P)" '(!! sxx_projSet aux1 aux2 aux3 ws_sndAt))
		(theorem F pub sxx_setEq ((X Y class)) #"X = Y -> ws_isSet X -> ws_isSet Y" '(!! eximd aux1 @ Lcom12 Teqtr))
		(theorem F pub sxx_ifSet ((p wff) (A B class)) #"ws_isSet A -> ws_isSet B -> ws_isSet (ws_if p A B)"
			'(exp @ Lmpd (La1i em) @ eord
				(exp @ sylc sxx_setEq (Lsyl Teqcom (Lsyl ws_ifT anr)) (Lsyl anl anl))
				(exp @ sylc sxx_setEq (Lsyl Teqcom (Lsyl ws_ifF anr)) (Lsyl anr anl))))
		# (bootstrap sx rec fn)'s rec_ifCd, for units without the recursion
		(theorem F pub sxx_ifCd ((G p q wff) (A B C D class) (h #"G -> (p <-> q)") (ha #"G /\ q -> A = C") (hb #"G /\ ~ q -> B = D"))
			#"G -> ws_if p A B = ws_if q C D"
			(proof
				(yes #"G /\ q -> ws_if p A B = ws_if q C D"
					(mEqTrd (Lsyl ws_ifT (mpbird (Lsyl h anl) anr)) (mEqTrd ha (Lsyl Teqcom (Lsyl ws_ifT anr)))))
				(no #"G /\ ~ q -> ws_if p A B = ws_if q C D"
					(mEqTrd (Lsyl ws_ifF (mpbird (Lsyl (noteqd h) anl) anr)) (mEqTrd hb (Lsyl Teqcom (Lsyl ws_ifF anr)))))
				(cases (Lcom12 (exp yes)) (Lcom12 (exp no)))))
		(theorem F pub sxx_arg1Eq ((X Y class)) #"X = Y -> sx_arg1 X = sx_arg1 Y" '(Lsyl ws_fstEq sx_argsEq))
		(theorem F pub sxx_arg2Eq ((X Y class)) #"X = Y -> sx_arg2 X = sx_arg2 Y" '(Lsyl ws_fstEq @ Lsyl ws_sndEq sx_argsEq))
		(theorem F pub sxx_arg3Eq ((X Y class)) #"X = Y -> sx_arg3 X = sx_arg3 Y"
			'(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq sx_argsEq))
		(theorem F pub sxx_arg4Eq ((X Y class)) #"X = Y -> sx_arg4 X = sx_arg4 Y"
			'(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq sx_argsEq))
		(theorem F pub sxx_arg5Eq ((X Y class)) #"X = Y -> sx_arg5 X = sx_arg5 Y"
			'(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq sx_argsEq))
		(theorem F pub sxx_arg6Eq ((X Y class)) #"X = Y -> sx_arg6 X = sx_arg6 Y"
			'(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq sx_argsEq))
		(theorem F pub sxx_arg7Eq ((X Y class)) #"X = Y -> sx_arg7 X = sx_arg7 Y"
			'(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq
				sx_argsEq))
		(theorem F pub sxx_arg8Eq ((X Y class)) #"X = Y -> sx_arg8 X = sx_arg8 Y"
			'(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq
				@ Lsyl ws_sndEq sx_argsEq))))
