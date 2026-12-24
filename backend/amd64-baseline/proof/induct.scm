# The induction over a body: the join of its cases
(define-library (backend amd64-baseline proof induct)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof dos) F) backend/amd64-baseline/proof/dos:)
		(prefix (only (backend amd64-baseline proof syslets) F) backend/amd64-baseline/proof/syslets:)
		(prefix (only (backend amd64-baseline proof fuses) F) backend/amd64-baseline/proof/fuses:)
		(prefix (only (backend amd64-baseline proof exits) F) backend/amd64-baseline/proof/exits:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/induct"))
		(import-unit F backend/amd64-baseline/proof/dos:F)
		(import-unit F backend/amd64-baseline/proof/syslets:F)
		(import-unit F backend/amd64-baseline/proof/fuses:F)
		(import-unit F backend/amd64-baseline/proof/exits:F)
		(define (s . xs) (string-concatenate xs))
		(define (ok t) (s "abl_bodyOk (x_len V) V B L Ls " t))
		(define facts "abj_facts V B L Ls")
		(define same '(La1i mEqId))

		# a body, and of a branch also the form and the arms: a let before it may be fused with it
		(define (full t) (s facts " -> " (ok t) " /\\ (sx_head " t " = sym_bBranch -> " t " = sx_bBranch (sx_arg1 " t ") (sx_arg2 " t ") (sx_arg3 " t ") /\\ ("
			(ok (s "(sx_arg2 " t ")")) " /\\ " (ok (s "(sx_arg3 " t ")")) "))"))
		(def F local abl_fullOk ((V B L Ls T class)) wff (full "T"))
		(theorem F abl_fullIs ((V B L Ls T class)) (s "abl_fullOk V B L Ls T <-> (" (full "T") ")") 'biid)
		(theorem F abl_fullCg ((V B L Ls T U class)) "T = U -> (abl_fullOk V B L Ls T <-> abl_fullOk V B L Ls U)" '(:steps (by congr)))
		(theorem F abl_bodyCg ((N V B L Ls T U class)) "T = U -> (abl_bodyOk N V B L Ls T <-> abl_bodyOk N V B L Ls U)" '(:steps (by congr)))
		(theorem F abl_bodiesAre ((V B L Ls class) (bound j set)) #"abl_bodiesOk V B L Ls <-> A. j (sx_isBTerm j -> abl_bodyOk (x_len V) V B L Ls j)" 'biid)
		(define (held p) `(Lsyl (bi1i abl_fullIs) ,p))

		(theorem F abl_fusedCase ((V B L Ls X F J class))
			(s "((" facts #" /\ (sx_isNat X /\ (sx_isBOp F /\ sx_isBTerm J))) /\ ~ sx_head (bl_fuse X F J) = sym_Z) /\ abl_fullOk V B L Ls J -> " (ok "(sx_bLet X F J)"))
			(let* ((types (pth 'anl 'anl 'anr)) (whole `(sxn_syl3 sx_isBTerm_bLet ,(fst types) ,(pth types 'anr 'anl) ,(pth types 'anr 'anr)))
					(branch `(Lmpd (Lsyl abg_fuseBranch ,(pth 'anl 'anr)) (Lsyl anr (Lmpd ,(pth 'anl 'anl 'anl) ,(held 'anr))))) (is `(sxn_syl3 sx_bLet_eq ,same ,same ,(fst branch))))
				`(mpbird (Lsyl abl_bodyCg ,is) (Lsyl abj_fuseOk (iand (iand (iand ,(pth 'anl 'anl 'anl) (mpbid (Lsyl sx_indCong ,is) ,whole))
					(mtbid (Lsyl Teqeq1 (Lsyl sx_headEq (sxn_syl3 bl_fuseEq ,same ,same ,(fst branch)))) ,(pth 'anl 'anr))) ,(snd branch))))))

		# -- The cases

		(define (no-branch c) `(exp (sylc absurd (La1i ,(sx-sym-ne c 'bBranch)) ,(tr (sym '(La1i sx_headNode)) 'anr))))
		# CASE proves a body of the form C, from the types and what is known of its parts, and the facts
		(define (plain c case) `(Lsyl (bi2i abl_fullIs) (exp (iand ,case ,(no-branch c)))))
		(theorem F abl_fullLet ((V B L Ls X F J class)) #"((sx_isNat X /\ sx_isBOp F) /\ sx_isBTerm J) /\ abl_fullOk V B L Ls J -> abl_fullOk V B L Ls (sx_bLet X F J)"
			(let* ((types `(iand ,(pth 'anl 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anl 'anl 'anr)))) (g `(iand anr ,types)) (body (fst `(Lmpd anr ,(held '(Lsyl anr anl))))))
				(plain 'bLet `(casesda
					(casesda (Lsyl (!! abl_callBody m g b w i r k e c v n x j s d q z a f h l p t u y a1 a2 a3 a4 b1 b2 b3 b4 b5) (iand (Lsyl ,g ,(up 2)) (iand anr anlr)))
						(Lsyl (!! abl_letBody m g b p i r k q e c v n x j s d w z a f h o t u) (iand (iand (Lsyl ,g ,(up 2)) (iand anr anlr)) (Lsyl ,body ,(up 2)))))
					(Lsyl abl_fusedCase (iand (iand (Lsyl ,g anl) anr) ,(pth 'anl 'anl 'anr)))))))
		(theorem F abl_fullDo ((V B L Ls F J class)) #"(sx_isBOp F /\ sx_isBTerm J) /\ abl_fullOk V B L Ls J -> abl_fullOk V B L Ls (sx_bDo F J)"
			(plain 'bDo `(Lsyl (!! abl_doBody m g b p i r k q x y l n c e o d v j s w z a f h t u) (iand (iand anr ,(pth 'anl 'anl)) ,(fst `(Lmpd anr ,(held '(Lsyl anr anl))))))))
		(theorem F abl_fullBranch ((V B L Ls C U W class))
			#"(sx_isNat C /\ (sx_isBTerm U /\ sx_isBTerm W)) /\ (abl_fullOk V B L Ls U /\ abl_fullOk V B L Ls W) -> abl_fullOk V B L Ls (sx_bBranch C U W)"
			(let* ((arm (λ (side) (fst `(Lmpd anr ,(held (pth 'anl 'anr side)))))) (types (pth 'anl 'anl)))
				`(Lsyl (bi2i abl_fullIs) (exp (iand
					(Lsyl abj_branchOk (iand (iand anr (sxn_syl3 sx_isBTerm_bBranch ,(fst types) ,(pth types 'anr 'anl) ,(pth types 'anr 'anr))) (iand ,(arm 'anl) ,(arm 'anr))))
					(a1d (iand ,(sym '(sxn_syl3 sx_bBranch_eq (La1i sx_arg1Node) (La1i sx_arg2Node) (La1i sx_arg3Node)))
						(iand (mpbird (Lsyl abl_bodyCg (La1i sx_arg2Node)) ,(arm 'anl)) (mpbird (Lsyl abl_bodyCg (La1i sx_arg3Node)) ,(arm 'anr))))))))))
		(theorem F abl_fullExit ((V B L Ls C class)) #"sx_isNat C -> abl_fullOk V B L Ls (sx_bExit C)"
			(plain 'bExit '(Lsyl abj_exitOk (iand anr (Lsyl sx_isBTerm_bExit anl)))))

		(define set 'ws_setSet)
		(theorem F pub abl_everyBody ((V B L Ls class) (bound a b set)
				(hj #"abj_facts V B L Ls /\ sx_isBTerm (sx_bJump a b) -> abl_bodyOk (x_len V) V B L Ls (sx_bJump a b)")
				(hi #"abj_facts V B L Ls /\ sx_isBTerm (sx_bJumpInd a b) -> abl_bodyOk (x_len V) V B L Ls (sx_bJumpInd a b)"))
			(s facts " -> abl_bodiesOk V B L Ls")
			(let* ((held (λ (p) `(Lsyl (!! sx_abE v w abl_fullCg) (Lsyl sx_elOf ,p)))) (exps (λ (n p) (fold (λ (p _) `(exp ,p)) p (iota 1 1 n))))
					(case (λ (n sets p) (exps n `(sylc (!! sx_abI v w abl_fullCg) (La1i ,sets) ,p)))) (first (λ (n) (if (= n 1) 'Lid (up (- n 1)))))
					(h (λ (n k) (if (= k 1) (first n) (at (- n 1) (- k 1)))))
					(leap (λ (c ty hyp) (case 2 `(ax_mp ,set (ax_mp ,set ,(string->symbol (s "sx_" c "_set")))) (plain (string->symbol c) `(Lsyl ,hyp (iand anr (Lsyl (sylc ,ty anl anr) anl))))))))
				`(Lsyl (bi2i (!! abl_bodiesAre j)) (!! ialda j (Lsyl anl (Lmpd anl (Lsyl (bi1i abl_fullIs) (Lsyl (!! sx_abE v w abl_fullCg) (Lsyl (!! sx_isBTermInd a b c
					,(case 4 `(ax_mp ,set (ax_mp ,set (ax_mp ,set sx_bLet_set))) `(Lsyl abl_fullLet (iand (iand (iand ,(h 4 1) ,(h 4 2)) ,(h 4 3)) ,(held (h 4 4)))))
					,(case 3 `(ax_mp ,set (ax_mp ,set sx_bDo_set)) `(Lsyl abl_fullDo (iand (iand ,(h 3 1) ,(h 3 2)) ,(held (h 3 3)))))
					,(case 5 `(ax_mp ,set (ax_mp ,set (ax_mp ,set sx_bBranch_set))) `(Lsyl abl_fullBranch (iand (iand ,(h 5 1) (iand ,(h 5 2) ,(h 5 4))) (iand ,(held (h 5 3)) ,(held (h 5 5))))))
					,(leap "bJump" 'sx_isBTerm_bJump 'hj)
					,(leap "bJumpInd" 'sx_isBTerm_bJumpInd 'hi)
					,(case 1 `(ax_mp ,set sx_bExit_set) 'abl_fullExit)) anr)))))))))
))
