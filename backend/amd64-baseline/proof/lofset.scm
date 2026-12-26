# The layout of an image is a set
(define-library (backend amd64-baseline proof lofset)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd named)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:)
		(prefix (only (backend amd64-bootstrap proof sx hset) F) backend/amd64-bootstrap/proof/sx/hset:)
		(prefix (only (backend amd64-baseline proof words) F) backend/amd64-baseline/proof/words:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/lofset"))
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/hset:F)
		(import-unit F backend/amd64-baseline/proof/words:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define (eqv p) `(Lsyl (bi2i mSetEq) ,p))
		(define (eqs p) `(Lsyl (bi1i mSetEq) ,p))

		# `z` is the entry of `L` for the block of the entry `y` of the elements
		(define (from y z i h k) (s "(" y " = pr " i " " h " /\\ (" z " = pr " i " " k " /\\ pr " i " " k " e. L))"))
		(define (img y z i h k) (s "E. " i " E. " h " E. " k " " (from y z i h k)))
		(theorem F abj_posIn ((A B C L class)) #"A = B -> (pr A C e. L <-> pr B C e. L)" '(:steps (by congr)))
		(theorem F abj_fromCg ((L Y Z I H K Y2 Z2 I2 H2 K2 class))
			(s "((Y = Y2 /\\ Z = Z2) /\\ I = I2) /\\ (H = H2 /\\ K = K2) -> (" (from "Y" "Z" "I" "H" "K") " <-> " (from "Y2" "Z2" "I2" "H2" "K2") ")") '(:steps (by congr)))
		(theorem F abj_imgCg ((L Y Z V class) (bound i h k set)) (s "Z = V -> (" (img "Y" "Z" "i" "h" "k") " <-> " (img "Y" "V" "i" "h" "k") ")") '(:steps (by congr)))
		(theorem F abj_imgNames ((L class) (y z set) (bound i h k i2 h2 k2 set)) (s (img "y" "z" "i" "h" "k") " -> " (img "y" "z" "i2" "h2" "k2"))
			`(!! eex i (!! eex h (!! eex k (!! xPut i2 xSetS (!! xPut h2 xSetS (!! xPut k2 xSetS
				(mpbird (Lsyl abj_fromCg (iand (iand (iand ,same ,same) ,(at 3 1)) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3)))))))))
		(theorem F abj_imgOne ((P L class) (y z v set) (bound i h k i2 h2 k2 b c d set)) (s (from "y" "z" "i" "h" "k") " -> " (from "y" "v" "i2" "h2" "k2") " -> yb_layout P L -> z = v")
			(let* ((p (up 2)) (q '(Lsyl anr anl)) (i-is (eqv `(Lsyl anl (Lsyl xInj ,(tr (sym (fst p)) (fst q))))))
					(k-is (mp* '(!! abpD_layoutL i k k2) 'anr (snd (snd p)) `(mpbird (Lsyl abj_posIn ,i-is) ,(snd (snd q))))))
				`(exp (exp ,(tr (fst (snd p)) `(sylc xPairEq ,i-is ,k-is) (sym (fst (snd q))))))))
		(theorem F abj_imgUnique ((P L class) (y z v set) (bound i h k i2 h2 k2 b c d set)) (s (img "y" "z" "i" "h" "k") " -> " (img "y" "v" "i" "h" "k")" -> yb_layout P L -> z = v")
			'(Lcom12 (Lsyl (Lcom12 (!! eex i (!! eex h (!! eex k (Lcom12 (!! eex i2 (!! eex h2 (!! eex k2 (Lcom12 (!! abj_imgOne i h k i2 h2 k2 b c d)))))))))) (!! abj_imgNames i h k i2 h2 k2))))
		(theorem F abj_imgSome ((L class) (y z set) (bound v i h k set)) (s (img "y" "z" "i" "h" "k") " -> E. v " (img "y" "v" "i" "h" "k"))
			'(!! xPut v xSetS (mpbird (Lsyl (!! abj_imgCg i h k) anr) anl)))
		(theorem F abj_imgMost ((P L class) (y set) (bound x z v i h k i2 h2 k2 b c d set)) (s "yb_layout P L -> E. x A. z (" (img "y" "z" "i" "h" "k") " -> z =s x)")
			(let ((there `(!! eex v (exp (Lmpd (La1i (! ax_6 x v)) (!! eximd x (exp (!! iald z (exp ,(eqs (tr
						(mp* '(!! abj_imgUnique i h k i2 h2 k2 b c d) 'anr (up 3) `(Lsyl anr ,(up 2))) (sym (eqv '(Lsyl anr anl)))))))))))))
					(none `(exp (Lmpd (La1i (! ax_6 x y)) (!! eximd x (exp (!! iald z (exp (sylc absurd ,(up 3) (Lsyl (!! abj_imgSome v i h k) anr))))))))))
				`(cases ,there ,none)))

		(theorem F abj_classIn ((A class) (z set) (bound x set)) #"z ec. A -> z e. A"
			`(Lsyl (bi2i (!! df_clel x)) (!! xPut x xSetS (iand anr (mpbird (Lsyl xClel ,(eqs 'anr)) anl)))))
		(theorem F abj_lofBit ((B class) (z set) (bound a b n h set))
			#"z ec. abg_Lof B <-> E. a E. b (zOp a b z /\ E. n E. h ((sx_isNat n /\ natv n = a) /\ (pr a h e. sxd_elems B /\ b = natv (bl_address (ab_quad_at (abg_labels B) n)))))"
			'(!! relationBit a b))
		(theorem F abj_lofPair ((B class) (z set) (bound a b n h set)) #"z ec. abg_Lof B -> E. a E. b z = pr a b"
			'(Lsyl (!! eximi a (!! eximi b (Lsyl (bi1i xOp) anl))) (bi1i (!! abj_lofBit a b n h))))
		(theorem F abj_inElems ((A B C L class)) #"B = C -> (pr A B e. L <-> pr A C e. L)" '(:steps (by congr)))
		(theorem F abj_lofDom((B class) (i w set) (bound n h h2 set)) #"pr i w e. abg_Lof B -> E. h2 pr i h2 e. sxd_elems B"
			`(Lsyl (!! eex n (!! eex h (!! xPut h2 xSetS (mpbird (Lsyl abj_inElems anr) ,(pth 'anl 'anr 'anl))))) (bi1i (!! abg_LofAt n h))))
		(theorem F abj_entryCg ((Z I W L class)) #"Z = pr I W -> (Z e. L <-> pr I W e. L)" '(:steps (by congr)))
		# any layout of pairs that has numbers of the list only
		(theorem F abj_layoutFrom ((B L class) (m set) (bound z y a b i h k h2 x set) (pair "z ec. L -> E. a E. b z = pr a b") (dom "pr a b e. L -> E. h2 pr a h2 e. sxd_elems B"))
			(s "m = sxd_elems B -> A. z (z ec. L -> E. y (y es. m /\\ " (img "y" "z" "i" "h" "k") "))")
			(let ((in '(Lsyl (!! abj_classIn x) (Lsyl anr anl))))
				`(!! iald z (exp (Lmpd (Lsyl pair anr) (!! opsElim a (!! opsElim b (exp
					(Lmpd (Lsyl dom (mpbid (Lsyl abj_entryCg anr) ,in)) (!! opsElim h2 (exp
						(Lmpd (Lsyl (bi1i (!! df_clel y)) anr) (!! eximd y (exp (iand
							(mpbird (syl5bb (bicom mMember) (Lsyl bCEval ,(up 4))) (Lsyl anr anr))
							(!! xPut i xSetS (!! xPut h xSetS (!! xPut k xSetS (mpbird (Lsyl abj_fromCg (iand (iand (iand ,same ,same) ,(at 3 1)) (iand ,(at 3 2) ,(at 3 3))))
								(Lsyl (iand (Lsyl anl anr) (iand ,(pth 'anl 'anl 'anr) (mpbid (Lsyl abj_entryCg ,(pth 'anl 'anl 'anr)) (Lsyl ,in ,(up 2))))) ,(up 3)))))))))))))))))))))
		(theorem F pub abj_layoutSet ((P B L class) (bound z a b h set) (pair "z ec. L -> E. a E. b z = pr a b") (dom "pr a b e. L -> E. h pr a h e. sxd_elems B")) "yb_layout P L -> xSet L"
			(named '(!! opsUse m (La1i abs_hsEl) (Lmpd (Lsyl (!! abj_layoutFrom z y a b i h1 k h x pair dom) anr)
				(Lmpd (!! iald y (Lsyl (!! abj_imgMost x z v i h1 k i2 h2 k2 b1 c d) anl)) (La1i (!! abs_hsRep x y z t)))))))
		(theorem F pub abj_lofSet ((B class)) #"abg_small B -> xSet (abg_Lof B)"
			'(Lsyl (!! abj_layoutSet z a b h2 (!! abj_lofPair a b n h) (!! abj_lofDom n h h2)) abg_layout))
))
