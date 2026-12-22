# The value of the bottom's block address is the word that the ELF puts in the cell
(define-library (backend amd64-bootstrap proof valaddr)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof eff) F) backend/amd64-bootstrap/proof/eff:)
		(prefix (only (backend amd64-bootstrap proof inv) F) backend/amd64-bootstrap/proof/inv:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/valaddr"))
		(import-unit F backend/amd64-bootstrap/proof/eff:F)
		(import-unit F backend/amd64-bootstrap/proof/inv:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# instantiate `A. v` at `V`, a set by HV, by P of `phi -> v = V -> D`
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		(theorem F abp_lyC ((b B c C d D L class))
			#"(b = B /\ c = C) /\ d = D -> ((pr b c e. L -> pr b d e. L -> c = d) <-> (pr B C e. L -> pr B D e. L -> C = D))"
			(proof (by congr)))
		(theorem F abp_lyFunJ ((L B C D class) (b c d set))
			#"(pr b c e. L -> pr b d e. L -> c = d) -> d = D -> c = C -> b = B -> (pr B C e. L -> pr B D e. L -> C = D)"
			`(exp @ exp @ exp @ mpbid (Lsyl abp_lyC (iand (iand ,(at 3 3) ,(at 3 2)) ,(at 3 1))) ,(up 3)))
		# a layout's words are functional
		(theorem F abp_lyFun ((L B C D class) (bound b c d set) (hb #"xSet B") (hc #"xSet C") (hd #"xSet D"))
			#"(A. b A. c A. d (pr b c e. L -> pr b d e. L -> c = d)) -> pr B C e. L -> pr B D e. L -> C = D"
			(inst 'hb (inst 'hc (inst 'hd 'abp_lyFunJ))))
		(theorem F abp_lyWord ((P L B C D class) (hb #"xSet B") (hc #"xSet C") (hd #"xSet D"))
			#"yb_layout P L -> pr B C e. L -> pr B D e. L -> C = D"
			(with-dummies (w2 e2)
				`(exp @ exp @ Lmpd ,(at 2 2) (Lmpd ,(at 2 1) (Lsyl (!! abp_lyFun b1 c1 d1 hb hc hd) ,(snd (fst (up 2))))))))
		(theorem F abp_blkC ((b B W L S K P class))
			#"b = B -> ((pr b W e. L /\ pr b (pr S K) e. P) <-> (pr B W e. L /\ pr B (pr S K) e. P))"
			(proof (by congr)))
		(theorem F abp_blockI ((P L S W K B class) (hb #"xSet B"))
			#"pr B W e. L -> pr B (pr S K) e. P -> yb_blockAt P L S W K"
			`(exp @ Lmpd (La1i hb) @ !! eximd b2 @ exp @ mpbird (Lsyl abp_blkC ,(at 2 2)) (iand ,(up 2) ,(at 2 1))))
		(theorem F pub abp_addrOut ((P L G M K2 X class) (b w s k set) (bound v n e t set))
			#"yb_layout P L -> pr b w e. L -> pr b (pr s k) e. P -> mem_raw_loadRel K2 (abp_cell X) u8 w -> A. v A. n A. e (yb_op P L (yb_addr b) G M v n e -> (n = M /\ e = mz) /\ E. t (v = pr (yb_code s) t /\ mem_raw_loadRel K2 (abp_cell X) u8 t))"
			# at depth d, the hypotheses at 1 to 4 and the outcome's facts at 5, as at depth 5
			(let* ((ope `(Lsyl (!! abp_opAddrE s1 k1 w1) ,(at 4 4)))
					(facts (λ (d)
						(let* ((m (at d 5)) (in-p (fst (fst m))) (in-l (snd (fst m))) (vv (snd m))
								(weq `(Lmpd ,(at d 1) (Lmpd ,in-l (Lsyl (abp_lyWord xSetS xSetS xSetS) ,(up d)))))
								(blk (λ (p) `(Lmpd ,p (Lsyl (abp_blockI xSetS) ,(at d 1)))))
								(seq `(Lmpd ,(blk in-p) (Lmpd ,(blk (at d 2)) (Lsyl yb_blockAtOne ,(up d))))))
							(cons `(mEqTrd ,vv (Lsyl congr_pr (iand (Lsyl congr_pr (iand ,same (opsSym ,(fst seq)))) ,same))) weq))))
					(f (facts 6)) (tw `(opsSym ,(at 6 6)))
					(val `(mEqTrd ,(car f) (Lsyl congr_pr (iand ,same ,tw))))
					(ld `(mpbid (Lsyl congr_mem_raw_loadRel (iand ,same (iand ,same (iand ,same (opsSym ,(cdr f)))))) ,(at 6 3)))
					(ld2 `(mpbid (Lsyl congr_mem_raw_loadRel (iand ,same (iand ,same (iand ,same ,tw)))) ,ld)))
				`(exp @ exp @ exp @ !! iald v @ !! iald n @ !! iald e @ exp @
					iand ,(fst ope) (Lmpd ,(snd ope) ,(cases '(s1 k1 w1)
						`(Lmpd (La1i xSetS) (!! eximd t (exp (iand ,val ,ld2)))))))))))
