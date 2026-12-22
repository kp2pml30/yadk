# Frame lemmas of the raw memory: what a store leaves as it was
(define-library (backend amd64-bootstrap proof frame)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/frame"))
		(import-unit F model/yair/bottom/example:F)
		# the steps applied in order
		(define (pth . steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(theorem F abp_leLt
			((G wff) (B I J N class) (nb #"G -> pNat B") (ni #"G -> pNat I") (e #"G -> pAdd B I = J")
				(lt #"G -> paLT J N"))
			#"G -> paLT B N"
			'(Lmpd (bytes_gapCases nb ni e) @ eord (exp @ mpbird (Lsyl word_ltCongL anr) (anwl lt))
				(exp @ Lmpd (anwl lt) @ sylc ordTrans (anwl nb) anr)))
		(theorem F abp_winLt
			((G wff) (A K B L class) (i j k set) (na #"G -> pNat A") (nb #"G -> pNat B") (bk #"G -> word_below K k")
				(ek #"G -> pAdd A k = j") (bi #"G -> word_below L i") (ei #"G -> pAdd B i = j"))
			#"G -> paLT B (pAdd A K)"
			'(abp_leLt nb (word_belowNat bi) (mEqTrd ei (opsSym ek))
				(bytes_shiftLt na (word_belowNat bk) (Lsyl anr bk))))
		(theorem F abp_apart
			((G wff) (A K B L class) (i j set) (na #"G -> pNat A") (nb #"G -> pNat B")
				(d #"G -> (~ paLT B (pAdd A K) \/ ~ paLT A (pAdd B L))") (bi #"G -> word_below L i")
				(ei #"G -> pAdd B i = j"))
			#"G -> ~ seq_win A K j"
			'(Lmpd d @ eord
				(exp @ mtd anr @ anwl @ !! opsElim k @ exp @
					abp_winLt (anwl na) (anwl nb) anrl anrr (anwl bi) (anwl ei))
				(exp @ mtd anr @ anwl @ !! opsElim k @ exp @
					abp_winLt (anwl nb) (anwl na) (anwl bi) (anwl ei) anrl anrr)))
		(theorem F abp_ix
			((bound j set) (G (wff j)) (X B L class) (i b set) (bi #"G -> word_below L i") (e #"G -> pAdd B i = j"))
			#"G -> (bytes_at (bytes_slice X B L) i b <-> bytes_at X j b)"
			'(bitrd (Lsyl bytes_sliceIndex e) (Lsyl bian1 bi)))
		(theorem F abp_sliceAt
			((G wff) (S A W K B L class) (i b set) (na #"G -> pNat A") (nb #"G -> pNat B")
				(d #"G -> (~ paLT B (pAdd A K) \/ ~ paLT A (pAdd B L))"))
			#"G -> (bytes_at (bytes_slice (seq_write S A W K) B L) i b <-> bytes_at (bytes_slice S B L) i b)"
			'(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q))) (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q)))
				(exp @ !! opsUseNat j (sylc pAddNat (anwl nb) (word_belowNat anr)) @
					bitrd (abp_ix anlr (opsSym anrr)) @ bitrd
					(Lsyl seq_writeOut @ abp_apart (anwll na) (anwll nb) (anwll d) anlr (opsSym anrr))
					(Lsyl bicom (abp_ix anlr (opsSym anrr))))))
		(theorem F abp_sliceEq
			((G wff) (S A W K B L class) (na #"G -> pNat A") (nb #"G -> pNat B")
				(d #"G -> (~ paLT B (pAdd A K) \/ ~ paLT A (pAdd B L))"))
			#"G -> bytes_slice (seq_write S A W K) B L = bytes_slice S B L"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd
				(abp_sliceAt na nb d) (La1i (!! bytes_sliceAt j))))
		(theorem F pub abp_sliceKeep ((S A W K B L class))
			#"pNat A -> pNat B -> (~ paLT B (pAdd A K) \/ ~ paLT A (pAdd B L)) -> bytes_slice (seq_write S A W K) B L = bytes_slice S B L"
			'(exp @ exp @ abp_sliceEq anll anlr anr))
		(theorem F abp_wrTotal
			((G wff) (S A W K B L V class) (i set) (bound b set) (na #"G -> pNat A") (w #"G -> seq_of W K V")
				(s #"G -> seq_of (bytes_slice S B L) L V") (bi #"G -> word_below L i"))
			#"G -> E. b bytes_at (bytes_slice (seq_write S A W K) B L) i b"
			'(!! opsUse j
				(Lsyl (!! eex b @ Lsyl (!! eximi j anl) @ Lsyl anr (bi1i (!! bytes_sliceAt j)))
					(sylc (!! seq_total b) s bi)) @ casesd
				(!! opsElim k @ exp @ Lmpd (sylc (!! seq_total b) (anwll w) anrl) @ !! eximd b @ exp @ mpbird
					(bitrd (abp_ix (anw3l bi) (Lsyl anr anll))
						(Lmpd (Lsyl anrr anl) @ sylc seq_writeIn (anw3l na) (Lsyl anrl anl))) anr)
				(exp @ Lmpd (sylc (!! seq_total b) (anwll s) (anwll bi)) @ !! eximd b @ exp @ mpbird
					(bitrd (abp_ix (anw3l bi) (Lsyl anr anll)) (Lsyl seq_writeOut anlr))
					(mpbid (abp_ix (anw3l bi) (Lsyl anr anll)) anr))))
		(define slice-below '(Lsyl anl @ Lsyl (bi1i (!! bytes_sliceAt j)) at))
		(define slice-ex '(Lsyl anr @ Lsyl (bi1i (!! bytes_sliceAt j)) at))
		(theorem F abp_wrBound
			((G wff) (S A W K B L V class) (i b set) (na #"G -> pNat A") (w #"G -> seq_of W K V")
				(s #"G -> seq_of (bytes_slice S B L) L V") (at #"G -> bytes_at (bytes_slice (seq_write S A W K) B L) i b"))
			#"G -> word_below L i /\ b ec. V"
			`(iand ,slice-below @ !! opsUse j ,slice-ex @ casesd
				(!! opsElim k @ exp @ Lsyl anr @ sylc seq_bound (anwll w) @ mpbid
					(Lmpd anrr @ sylc seq_writeIn (anwll na) anrl) (Lsyl anrr anl))
				(exp @ Lsyl anr @ sylc seq_bound (anwll s) @ mpbird (abp_ix (anwll ,slice-below) (Lsyl anrl anl)) @
					mpbid (Lsyl seq_writeOut anr) (Lsyl anrr anl))))
		(theorem F abp_wrUniq
			((G wff) (S A W K B L V class) (i b c set) (na #"G -> pNat A") (w #"G -> seq_of W K V")
				(s #"G -> seq_of (bytes_slice S B L) L V") (at #"G -> bytes_at (bytes_slice (seq_write S A W K) B L) i b")
				(au #"G -> bytes_at (bytes_slice (seq_write S A W K) B L) i c"))
			#"G -> b =s c"
			(let* ((ix `(abp_ix (anwll ,slice-below) (Lsyl anrl anl)))
					(wc `(mpbid ,ix (anwll au)))
					(win '(Lmpd anrr @ sylc seq_writeIn (anwll na) anrl)))
				`(!! opsUse j ,slice-ex @ casesd
					(!! opsElim k @ exp @ Lmpd (mpbid ,win ,wc) @ sylc seq_unique (anwll w) (mpbid ,win (Lsyl anrr anl)))
					(exp @ Lmpd (mpbird ,ix @ mpbid (Lsyl seq_writeOut anr) ,wc) @ sylc seq_unique (anwll s)
						(mpbird ,ix @ mpbid (Lsyl seq_writeOut anr) (Lsyl anrr anl))))))
		(theorem F pub abp_sliceSeq ((S A W K B L V class))
			#"pNat A -> seq_of W K V -> seq_of (bytes_slice S B L) L V -> seq_of (bytes_slice (seq_write S A W K) B L) L V"
			(with-dummies (aux1)
				'(exp @ exp @ iand
					(iand
						(iand (iand (Lsyl seq_nat anr) (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ abp_wrTotal (anwl anll) (anwl anlr) (anwl anr) anr))
						(!! iald i @ !! iald b @ exp @ abp_wrBound (anwl anll) (anwl anlr) (anwl anr) anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ abp_wrUniq (anwll anll) (anwll anlr) (anwll anr) anlr anr))))
		# from a proof P of `mem_raw_storeRel M A K X M2`
		(define (st-eq p) (pth p 'anr 'anr))
		(define (st-nat p) (pth p 'anr 'anl 'anr 'anl))
		(define (st-le p fin eq)
			`(Lsyl xLeSeq @ iand
				(iand (Lsyl (eori (mpbird bNatCong (La1i tu1)) (mpbird bNatCong (La1i tu8))) ,(pth p 'anl 'anl)) ,fin) ,eq))
		(theorem F pub abp_loadKeep ((M A K X M2 B L Y class))
			#"pNat A -> pNat B -> (~ paLT B (pAdd A K) \/ ~ paLT A (pAdd B L)) -> mem_raw_storeRel M A K X M2 -> mem_raw_loadRel M B L Y -> mem_raw_loadRel M2 B L Y"
			(let ((e `(mEqTrd (Lsyl xSliceC ,(st-eq 'anlr)) (abp_sliceEq an4l an3lr anllr))))
				`(exp @ exp @ exp @ exp @ iand (iand (Lsyl anll anr) (mpbird (Lsyl xSeqC ,e) (Lsyl anlr anr)))
					(iand (Lsyl anrl anr) (mEqTrd ,e (Lsyl anrr anr))))))
		(theorem F pub abp_readKeep ((M A K X M2 B L class))
			#"pNat A -> mem_raw_storeRel M A K X M2 -> mem_raw_readable M B L -> mem_raw_readable M2 B L"
			(let ((st '(Lsyl anlr anl)))
				`(exp @ exp @ !! opsUseNat y ,(st-nat 'anlr) @ mpbird (Lsyl xSeqC @ Lsyl xSliceC ,(st-eq st)) @
					Lsyl (bi2i seq_bytes) @ Lmpd (Lsyl (bi1i seq_bytes) (Lsyl anr anl)) @
					Lmpd (Lsyl (bi1i seq_bytes) ,(st-le st 'anrl 'anrr)) @ Lsyl abp_sliceSeq (Lsyl anll anl))))
		(theorem F pub abp_atKeep ((M A K X M2 class) (i o set))
			#"~ seq_win A K i -> mem_raw_storeRel M A K X M2 -> (bytes_at M2 i o <-> bytes_at M i o)"
			'(exp @ bitrd (Lsyl xEdgeC @ Lsyl anrr anr) (Lsyl seq_writeOut anl)))
		# no context of `alimd` may hold the quantified hypothesis
		(theorem F abp_funStore ((M A K X M2 class) (bound i o p set))
			#"pNat A /\ mem_raw_storeRel M A K X M2 -> A. i A. o A. p (bytes_at M i o -> bytes_at M i p -> o = p) -> A. i A. o A. p (bytes_at M2 i o -> bytes_at M2 i p -> o = p)"
			(let* ((c4 (λ (s) `(Lsyl ,s @ Lsyl anl anll)))
					(st (c4 'anlr))
					(wr (λ (h) `(mpbid (Lsyl xEdgeC ,(st-eq st)) ,h)))
					(ws (st-le st (c4 'anrl) (c4 'anrr)))
					(win (λ (h) `(mpbid (Lmpd anrr @ sylc seq_writeIn (anwl ,(c4 'anll)) anrl) (anwl ,h)))))
				`(!! opsUseNat y ,(st-nat 'anr) @ !! alimd i @ !! alimd o @ !! alimd p @ exp @ exp @ exp @ casesd
					(!! opsElim k @ exp @ Lsyl (bi2i mSetEq) @ Lmpd ,(win (wr 'anr)) @ sylc bytes_unique (anwl ,ws)
						,(win (wr 'anlr)))
					(exp @ Lmpd (mpbid (Lsyl seq_writeOut anr) (anwl ,(wr 'anr))) @
						Lmpd (mpbid (Lsyl seq_writeOut anr) (anwl ,(wr 'anlr))) (Lsyl anr @ Lsyl anll anl)))))
		(theorem F pub abp_funKeep ((M A K X M2 class) (bound i o p set))
			#"pNat A -> A. i A. o A. p (bytes_at M i o -> bytes_at M i p -> o = p) -> mem_raw_storeRel M A K X M2 -> A. i A. o A. p (bytes_at M2 i o -> bytes_at M2 i p -> o = p)"
			'(exp @ exp @ Lmpd anlr @ Lsyl abp_funStore (iand anll anr)))))
