# Successor states exist: register files updated at 1 or 2 registers and memories after a store are sets
(define-library (backend amd64-bootstrap proof exist)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (backend amd64-bootstrap proof bottom) F) backend/amd64-bootstrap/proof/bottom:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/exist"))
		(import-unit F backend/amd64-bootstrap/proof/bottom:F)
		(define F (congr-lemmas F '((x_movEffect 4 #t))))
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define eqL '(Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)))
		(define eqR '(Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))
		(theorem F pub abp_updAt ((R J V class) (i b set))
			#"bytes_at (yb_set R J V) i b <-> i = J /\ b = V \/ ~ i = J /\ bytes_at R i b"
			`(!! relationAt a v @ exp @ oreqd (aneqd ,eqL ,eqR)
				(aneqd (noteqd ,eqL) (bitrd (La1i (bicom xEdge)) (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr))))))
		(theorem F abp_orYes ((a b c wff)) #"a -> (a /\ b \/ ~ a /\ c <-> b)"
			'(ibid (eord (exp anrr) (exp @ sylc absurd anrl anl)) (exp @ orld @ iand anl anr)))
		(theorem F abp_orNot ((a b c wff)) #"~ a -> (a /\ b \/ ~ a /\ c <-> c)"
			'(ibid (eord (exp @ sylc absurd anl anrl) (exp anrr)) (exp @ orrd @ iand anl anr)))
		(theorem F pub abp_updJ ((R J V class) (hj #"xSet J") (hv #"xSet V")) #"x_reg (yb_set R J V) J = V"
			(let ((bv '(mEqTrd (Lsyl (bi2i mSetEq) anlr) (Lsyl anr anr))))
				`(!! ax_gen k @ bitr (!! xAtBit j b) @ bitr
					(!! exeqi j @ !! exeqi b @ aneq1i @ ax_mp (bitrd (La1i abp_updAt) abp_orYes) aneq2a) @ ibii
					(!! eex j @ !! eex b @ mpbid (Lsyl (!! eal k) anlr) (Lsyl (bi2i mMember) anr))
					(!! opsUse c (La1i hj) @ !! opsUse d (La1i hv) @ !! packTwo j b @ exp @ exp @ iand
						(iand (mEqTrd (Lsyl (bi2i mSetEq) anll) (Lsyl anlr anr)) ,bv)
						(Lsyl (bi1i mMember) (mpbid (Lsyl (!! eal k) (opsSym ,bv)) (Lsyl anll anr)))))))
		(theorem F pub abp_updOther ((R J V I class)) #"~ I = J -> x_reg (yb_set R J V) I = x_reg R I"
			'(!! iald k @ bitr4g (!! xAtBit j b) (!! xAtBit j b) @ !! exeqd j @ !! exeqd b @ aneq1d @ aneq2da @
				bitrd (La1i abp_updAt) (Lsyl abp_orNot (mpbird (noteqd (Lsyl Teqeq1 anr)) anl))))
		(theorem F abp_movAt ((R J V class) (hj #"xSet J") (hv #"xSet V")) #"x_movEffect R (yb_set R J V) J V"
			'(iani (abp_updJ hj hv) (!! ax_gen j abp_updOther)))
		(define same '(La1i mEqId))
		(theorem F pub abp_movSet ((R J V class) (bound s set) (hr #"xSet R") (hj #"xSet J") (hv #"xSet V"))
			#"E. s x_movEffect R s J V"
			`(ax_mp (abp_setSet hr (xSetP hj hv)) @ !! eximi s @ mpbird
				(Lsyl congr_x_movEffect (iand ,same (iand Lid (iand ,same ,same)))) (La1i (abp_movAt hj hv))))
		(theorem F abp_set2At ((R J V L W class) (hj #"xSet J") (hv #"xSet V") (hl #"xSet L") (hw #"xSet W"))
			#"~ J = L -> cpu_set2 R (yb_set (yb_set R J V) L W) J V L W"
			'(iand (iand (mEqTrd abp_updOther (La1i (abp_updJ hj hv))) (La1i (abp_updJ hl hw)))
				(La1i (!! ax_gen j @ exp @ mEqTrd (Lsyl abp_updOther anr) (Lsyl abp_updOther anl)))))
		(theorem F pub abp_set2Set
			((R J V L W class) (bound s set) (hr #"xSet R") (hj #"xSet J") (hv #"xSet V") (hl #"xSet L") (hw #"xSet W"))
			#"~ J = L -> E. s cpu_set2 R s J V L W"
			`(Lmpd (La1i (abp_setSet (abp_setSet hr (xSetP hj hv)) (xSetP hl hw))) @ !! eximd s @ exp @ mpbird
				(Lsyl congr_cpu_set2 (iand ,same (iand anr (iand ,same (iand ,same (iand ,same ,same))))))
				(Lsyl (abp_set2At hj hv hl hw) anl)))
		(theorem F pub abp_arithSet ((R J V F class) (bound s set) (hr #"xSet R") (hj #"xSet J") (hv #"xSet V"))
			#"x_word F -> ~ J = x_flags -> E. s a64_arith R s J V"
			(with-dummies (j1 j2 j3)
				`(exp @ !! opsUse f (Lsyl (!! eximi f anr) (Lsyl anl anl)) @ Lmpd
					(Lsyl (abp_set2Set hr hj hv (xSetN ,(bkM-nat 16)) xSetS) (Lsyl anr anl)) @ !! eximd s @ exp @ iand
					(iand (Lsyl anll anr)
						(mpbird (Lsyl congr_x_word (mEqTrd (Lsyl anlr anr) (Lsyl anr anl))) (Lsyl anl anll)))
					(Lsyl anr anr))))
		(theorem F abp_finAt ((W class) (n e set) (bound j b set))
			#"A. j A. b (bytes_at W j b -> finiteNat b) -> bytes_at W n e -> finiteNat e"
			'(! get j n _ _ @ Lcom12 @ ! get b e _ _ @ exp @ exp @ exp @ mpbid (Lsyl bFin (Lsyl anll anl)) @ Lmpd
				(mpbird (bitrd (Lsyl edgeL (Lsyl anr anl)) (Lsyl edgeR (Lsyl anll anl))) anr) (Lsyl anlr anl)))
		(theorem F abp_writeBit ((S A W K class) (t set) (bound i e n set))
			#"t ec. seq_write S A W K -> E. i E. e (zOp i e t /\ (E. n (word_below K n /\ pAdd A n = i /\ bytes_at W n e) \/ (~ seq_win A K i /\ bytes_at S i e)))"
			'(bi1i relationBit))
		# the pairs written are in the second power set of omega; the context is the window's `n`, then the premises
		(theorem F abp_winIn ((A W K class) (O P Q set) (bound n j b i e t set))
			#"E. n (word_below K n /\ pAdd A n = i /\ bytes_at W n e) -> pNat A /\ A. j A. b (bytes_at W j b -> finiteNat b) -> zOmega O -> iPowerBound O P -> iPowerBound P Q -> zOp i e t -> t es. Q"
			(let ((q (up 5)))
				`(!! eex n @ exp @ exp @ exp @ exp @ exp @ Lmpd ,(at 5 5) @ bsOp ,(at 5 3) ,(at 5 4)
					(mpbird (Lsyl (!! omegaFinite i) ,(at 5 2))
						(Lsyl lit_fin (mpbird (Lsyl bNatCong (opsSym (Lsyl anlr ,q)))
							(sylc pAddNat (Lsyl anl ,(at 5 1)) (Lsyl bNatCv (Lsyl anl (Lsyl anll ,q)))))))
					(mpbird (Lsyl (!! omegaFinite e) ,(at 5 2)) (sylc abp_finAt (Lsyl anr ,(at 5 1)) (Lsyl anr ,q))))))
		(theorem F pub abp_writeSet ((S A W K class) (bound j b set) (hs #"xSet S"))
			#"pNat A -> A. j A. b (bytes_at W j b -> finiteNat b) -> xSet (seq_write S A W K)"
			# under the bounds, `t ec. seq_write ..`, its `zOp i e t /\ (..)` and the case
			(let* ((in-write `(Lsyl zUnionI @ iand
						(Lmpd (Lsyl anl ,(at 8 7)) @ Lmpd ,(at 8 4) @ Lmpd ,(at 8 3) @ Lmpd ,(at 8 2) @ Lmpd ,(up 8) @
							Lsyl (!! abp_winIn n j b) ,(at 8 8))
						(Lsyl upRight ,(at 8 5))))
					(in-old `(Lsyl zUnionI @ iand
						(Lsyl (bi1i mMember) (mpbird (Lsyl (!! eal t) ,(at 8 1))
							(sylc bsAtMember (Lsyl anl ,(at 8 7)) (Lsyl anr ,(at 8 8)))))
						(Lsyl upLeft ,(at 8 5))))
					(syl '(exp @ Lmpd (Lmpd anr (Lsyl anl anl)) (Lsyl anr anl))))
				`(exp @ !! opsUse s (La1i hs) @ !! opsUse O (La1i (! omegaExists O)) @
					!! opsUse P (La1i (! powerBound O P)) @ !! opsUse Q (La1i (! powerBound P Q)) @
					!! opsUse u (La1i (! pairExists s Q u)) @ Lmpd
					(!! iald t @ exp @ Lmpd (Lsyl (!! abp_writeBit i e n) ,(at 6 6)) @ Lcom12 @ !! eex i @ !! eex e @
						Lcom12 @ exp @ Lmpd (Lsyl anr anr) @ eord (exp ,in-write) (exp ,in-old)) @
					exp @ !! opsUse U (La1i (! ax_un U t w u)) @ Lsyl (!! bsSep x t) @ Lsyl (alimi ,syl) @ Lsyl (bi2i alan) @
					iand (Lsyl anr anl) anr)))
		(theorem F abp_leFin ((K X class) (bound j b set)) #"A. j A. b (bytes_at (mem_raw_le K X) j b -> finiteNat b)"
			(with-dummies (k q) '(!! ax_gen j @ !! ax_gen b @ Lsyl (!! eex x @ Lsyl anlr anr) @ Lsyl anr @ bi1i (!! xLeRaw x))))
		(theorem F pub abp_storeSet ((M A K X class) (bound m set) (hm #"xSet M"))
			#"pNat A -> (mem_raw_size K /\ mem_raw_writable M A K) /\ yb_bits (pMul u8 K) X -> E. m mem_raw_storeRel M A K X m"
			'(exp @ Lmpd (sylc (abp_writeSet hm) anl (La1i (!! abp_leFin j b))) @ !! eximd m @ exp @
				iand (Lsyl anrl anl) (iand (Lsyl anrr anl) anr)))))
