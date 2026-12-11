# Transpiled once from R1.1.1/yair/slots.mm1 at a6fb92bbe262; this is the source
(define-library (R1.1.1 yair slots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.1.1 yair mem) F) R1.1.1/yair/mem:))
	(export F anlN pj pjL ealN)
	(begin
		(define F (unit "R1.1.1/yair/slots"))
		(import-unit F R1.1.1/yair/mem:F)
		(define (anlN k) (if (= k 0) 'Lid (if (= k 1) 'anl (list 'Lsyl 'anl (anlN (- k 1))))))
		# proof of `(... /\ f_k) /\ ... /\ f_0 -> f_k`, `k` counted from the right
		(define (pj k) (if (= k 0) 'anr (list 'Lsyl 'anr (anlN k))))
		(define (pjL k) (anlN k))
		(define (ealN k h) (if (= k 0) h (list 'eal (ealN (- k 1) h))))
		# Readable span laws, proven once from the word laws
		(theorem F rdHead ((bound u z n set) (V N class) (h p set) (hl #"wLawLtOne V N"))
			#"wW V N n -> yReadable V N h p n -> ~ n =s z -> wNum V N cz z -> wNum V N c1 u -> yReadable V N h p u"
			(fresh
				`(exp @ exp @ exp @ exp @ !! iald q @ syld
					(anim2d @ !! eximd d @ anim2d @ Lmpd ,(pj 2) @ Lmpd ,(pjL 4) @ Lmpd ,(pj 1) @ Lmpd ,(pj 0)
						@ La1i ,(ealN 4 'hl)) (Lsyl readAt ,(pj 3)))))
		(theorem F rdStep
			((bound u z n n2 p p2 set) (V N class) (h set) (hs #"wLawSucc V N") (hp #"wLawPred V N")
				(ha #"wLawAddT V N") (hw #"wLawSubW V N") (hn #"wLawNum V N c1"))
			#"yReadable V N h p n -> ~ n =s z -> wNum V N cz z -> wNum V N c1 u -> wAdd V N p u p2 -> wSub V N n u n2 -> yReadable V N h p2 n2"
			(fresh
				`(exp @ exp @ exp @ exp @ exp @ !! iald q @ syld
					(anim2d @ Lcom12 @ !! eex d @ Lcom12 @ exp @ Lmpd
						(sylc ,(ealN 2 'ha) (Lsyl ,(ealN 3 'hw) anrl) (Lsyl (eal (anr hn)) (Lsyl ,(pj 2) anl)))
						@ !! eximd d2 @ exp @ iand
						(Lmpd anr @ Lmpd (Lsyl anrl anl) @ Lmpd (Lsyl ,(pj 1) (Lsyl anl anl)) @ Lmpd
							(Lsyl ,(pj 2) (Lsyl anl anl)) @ La1i ,(ealN 6 'hs))
						(Lmpd anr @ Lmpd (Lsyl anrr anl) @ Lmpd (Lsyl ,(pj 0) (Lsyl anl anl)) @ Lmpd
							(Lsyl ,(pj 4) (Lsyl anl anl)) @ Lmpd (Lsyl ,(pj 3) (Lsyl anl anl)) @ Lmpd
							(Lsyl ,(pj 2) (Lsyl anl anl)) @ La1i ,(ealN 6 'hp))) (Lsyl readAt ,(pjL 5)))))
		(theorem F ldByte
			((bound b u i q x h p set) (V N class) (ho #"wLawOff0 V N") (hb #"wLawByte0 V N c8"))
			#"wNum V N c1 u /\ wLt V N i u /\ wAdd V N p i q /\ yByte h p x /\ wW V c8 x -> E. b (wAdd V N p i q /\ yByte h q b /\ wByte V c8 x i b)"
			(fresh
				`(!! put b @ exp @ iand
					(iand (Lsyl ,(pj 2) anr)
						(mpbird (Lsyl byteCongB anl) @ mpbird
							(Lsyl byteCongQ @ Lsyl
								(Lmpd ,(pj 2) @ Lmpd ,(pj 3) @ Lmpd ,(pjL 4) @ La1i ,(ealN 4 'ho)) anr)
							(Lsyl ,(pj 1) anr)))
					(mpbird (Lsyl wByteCong3 anl) @ Lsyl
						(Lmpd ,(pj 0) @ Lmpd ,(pj 3) @ Lmpd ,(pjL 4) @ La1i ,(ealN 3 'hb)) anr))))
		(theorem F ldAll
			((bound b i q u x h p set) (V N class) (ho #"wLawOff0 V N") (hb #"wLawByte0 V N c8")
				(ha #"wLawAddT V N") (hl #"wLawLtW V N"))
			#"wW V N p /\ wNum V N c1 u /\ yByte h p x /\ wW V c8 x -> A. i (wLt V N i u -> E. q E. b (wAdd V N p i q /\ yByte h q b /\ wByte V c8 x i b))"
			(fresh
				`(!! iald i @ exp @ Lmpd (sylc ,(ealN 2 'ha) (Lsyl ,(pjL 3) anl) (Lsyl ,(ealN 2 'hl) anr)) @
					!! eximd q @ exp @ Lsyl (ldByte ho hb) @ iand
					(iand (iand (iand (Lsyl ,(pj 2) (Lsyl anl anl)) (Lsyl anr anl)) anr)
						(Lsyl ,(pj 1) (Lsyl anl anl))) (Lsyl ,(pj 0) (Lsyl anl anl)))))
		# A one-octet load from a readable address has a result
		(theorem F ld1Exists
			((bound u z x k p h set) (V N class) (hs #"wLawSelf V N") (hz #"wLawZeroLtOne V N")
				(ho #"wLawOff0 V N") (hb #"wLawByte0 V N c8") (ha #"wLawAddT V N") (hl #"wLawLtW V N"))
			#"wW V N p -> wNum V N cz z -> wNum V N c1 u -> yReadable V N h p u -> E. x E. k (wNum V N c1 k /\ yLoadV V N c8 h p k x)"
			(fresh
				`(exp @ exp @ exp @ Lmpd
					(Lmpd
						(iand ,(pjL 3) @ !! put d @ exp @ iand
							(mpbird (Lsyl wSubCong3 anl) @ Lsyl
								(Lmpd ,(pj 2) @ Lmpd ,(pjL 3) @ La1i ,(ealN 2 'hs)) anr)
							(mpbird (Lsyl wLtCong1 anl) @ Lsyl
								(Lmpd ,(pj 1) @ Lmpd ,(pj 2) @ La1i ,(ealN 2 'hz)) anr)) (Lsyl readAt anr)) @
					!! eximd x @ exp @ !! put k @ exp @ iand
					(mpbird (Lsyl wNumCong anl) @ Lsyl (Lsyl ,(pj 1) anl) anr)
					(mpbird (Lsyl loadVCongK anl) @ Lsyl
						(iand anrr @ Lsyl (ldAll ho hb ha hl) @ iand
							(iand (iand (Lsyl ,(pjL 3) anl) (Lsyl ,(pj 1) anl)) anrl) anrr) anr))))))
