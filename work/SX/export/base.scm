# What the exported declarations stand on: the encoding (SX enc ind) and the lemmas the export's
# proofs use
(define-library (SX export base)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX enc ind) F) SX/enc/ind:))
	(export F)
	(begin
		(define F (unit "SX/export/base"))
		(import-unit F SX/enc/ind:F)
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
