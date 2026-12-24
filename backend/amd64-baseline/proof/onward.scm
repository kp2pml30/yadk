# The induction over a body where the bottom goes on by 1 silent step, and the words of the blocks
(define-library (backend amd64-baseline proof onward)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(prefix (only (backend amd64-baseline proof knownops) F) backend/amd64-baseline/proof/knownops:)
		(prefix (only (backend amd64-baseline proof letbody) F) backend/amd64-baseline/proof/letbody:)
		(prefix (only (backend amd64-baseline proof bodyat) F) backend/amd64-baseline/proof/bodyat:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/onward"))
		(import-unit F backend/amd64-baseline/proof/knownops:F)
		(import-unit F backend/amd64-baseline/proof/letbody:F)
		(import-unit F backend/amd64-baseline/proof/bodyat:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))

		# -- The words of the blocks

		(define (word-of a w) (s "x_word " w " /\\ (abl_fourI Ls (sx_iLab " a ") " w " /\\ paLT " w " u80000000)"))
		(theorem F abl_addrCg ((Ls A B U W class)) (s "A = B /\\ U = W -> (" (word-of "A" "U") " <-> " (word-of "B" "W") ")") '(:steps (by congr)))
		(theorem F abl_addrHas ((V B L Ls I class) (y b w set) (bound h n u j z set))
			(s "(abj_facts V B L Ls /\\ (sx_isNat I /\\ y = natv I)) /\\ (pr y b e. sxd_prog B /\\ pr y w e. L) -> " (word-of "I" "w"))
			(let* ((facts `(Lsyl (bi1i abj_factsAre) ,(pth 'anl 'anl))) (known (pth 'anr 'anl)) (pos (pth 'anr 'anr 'anl)) (below (pth pos 'anr))
					(num-u `(mpbird (Lsyl bNatCong ,(pth pos 'anl 'anr)) (sylc pAddNat (La1i ,(nat #x400000)) ,(pth pos 'anl 'anl))))
					(less (λ (k) (mp* 'ordTrans num-u below `(La1i ,(lt #x10000000 k)))))
					(same-u `(Lsyl (!! abj_isOne z) (iand ,(pth known 'anr 'anl) ,(pth (up 2) 'anr 'anr)))))
				`(Lmpd (sylc (!! abs_progEl h) ,(pth facts 'anr 'anl) ,(pth 'anr 'anl)) (!! opsElim h (exp
					(Lmpd (Lmpd ,(pth 'anr 'anl) (Lsyl (!! abj_blockAt n u j z) (Lsyl ,(pth facts 'anr 'anr) anl))) (!! opsElim n (!! opsElim u (!! opsElim j (exp
						(mpbid (Lsyl abl_addrCg (iand ,(mp* 'natvInj (pth 'anr 'anl 'anl 'anl) (pth (up 2) 'anl 'anr 'anl) (tr (pth 'anr 'anl 'anl 'anr) (pth (up 2) 'anl 'anr 'anr))) (opsSym ,same-u)))
							(iand (iand ,num-u ,(less (expt 2 64))) (iand ,(pth 'anr 'anl 'anr 'anr 'anl) ,(less #x80000000))))))))))))))
		(theorem F pub abl_addrFrom ((V B L Ls class) (bound i b w y h n u j z set)) "abj_facts V B L Ls -> abl_addrOk (sxd_prog B) L Ls"
			(let ((move (λ (p) `(mpbird (Lsyl abj_posCg anr) (Lsyl ,p ,(pth 'anl 'anr))))))
				`(Lsyl (bi2i (!! abl_addrIs i b w)) (!! iald i (!! iald b (!! iald w (exp (!! opsUse y (La1i sxd_natvSet)
					(Lsyl (!! abl_addrHas h n u j z) (iand (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr 'anl) anr)) (iand ,(move (pth 'anr 'anl)) ,(move (pth 'anr 'anr)))))))))))))

		# -- Silent runs with 1 step more in front

		(theorem F abl_silentEdge ((S class) (b r set)) "iterEdge b r (abp_simSilent S) <-> pr b (pr mz r) e. S"
			`(!! relationAt x y (exp (Lsyl abl_elL (sylc xPairEq (Lsyl (bi2i mSetEq) anl) (Lsyl xEq2 (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F abl_silentRuns ((S class) (b q set)) "abp_simSilentRun S b q <-> abl_runs (abp_simSilent S) b q" 'biid)
		(theorem F abl_silentMore ((S class) (b r q set)) #"pr b (pr mz r) e. S /\ abp_simSilentRun S r q -> abp_simSilentRun S b q"
			`(Lsyl (bi2i abl_silentRuns) (Lsyl abl_runsTrans (iand (Lsyl abl_snoc (iand (La1i (ax_mp mEqId abl_runs0)) (Lsyl (bi2i abl_silentEdge) anl)))
				(Lsyl (bi1i abl_silentRuns) anr)))))

		# -- What the induction says of a body, at 1 state of the bottom

		(define step "(yb_step (sxd_prog B) L)")
		(define rel "(abl_rel (x_len V) V B L Ls)")
		(define (there m g j b q) (s "E. " q " (abp_simSilentRun " step " " b " " q " /\\ (run_ub " step " " q " \\/ abl_onBody (x_len V) (abl_to " rel " " q ") V B Ls " m " " g " " j "))"))
		(def F abl_goesOn ((V B L Ls M G J class) (b set) (dummy q set)) wff (there "M" "G" "J" "b" "q"))
		(theorem F abl_goesOnIs ((V B L Ls M G J class) (b set) (bound q set)) (s "abl_goesOn V B L Ls M G J b <-> " (there "M" "G" "J" "b" "q")) 'biid)
		(theorem F abl_bodyThere ((V B L Ls J class) (bound m g b set))
			"abl_bodyOk (x_len V) V B L Ls J <-> A. m A. g A. b (b = yb_state m g (sxd_term J) -> abl_goesOn V B L Ls m g J b)" 'biid)
		(theorem F abl_atState ((N X V B Ls M G J O D class)) #"M = O /\ G = D -> (abl_onBody N X V B Ls M G J <-> abl_onBody N X V B Ls O D J)" '(:steps (by congr)))
		(theorem F abl_goesOnCg ((V B L Ls M G J O D class) (b c set) (bound q set)) #"b = c /\ (M = O /\ G = D) -> (abl_goesOn V B L Ls M G J b <-> abl_goesOn V B L Ls O D J c)"
			'(syl5bb (!! abl_goesOnIs q) (bitrd (!! exeqd q (aneqd (Lsyl abl_silentC anl) (oreq2d (Lsyl abl_atState anr)))) (La1i (bicom (!! abl_goesOnIs q))))))
		(theorem F abl_bodyAt ((V B L Ls J G class) (m b set) (bound n g c q set))
			#"abl_bodyOk (x_len V) V B L Ls J /\ (xSet G /\ b = yb_state m G (sxd_term J)) -> abl_goesOn V B L Ls m G J b"
			`(!! opsUse n (La1i xSetS) (!! opsUse g ,(pth 'anl 'anr 'anl) (!! opsUse c (La1i xSetS)
				(mpbid (Lsyl (!! abl_goesOnCg q) (iand anr (iand ,(at 3 1) ,(at 3 2))))
					(Lmpd ,(tr 'anr (pth (up 3) 'anr 'anr) (sym `(Lsyl abj_stateCg (iand (iand ,same ,(at 3 2)) ,(at 3 1)))))
						(Lsyl (!! eal c) (Lsyl (!! eal g) (Lsyl (!! eal n) (Lsyl (bi1i (!! abl_bodyThere n g c)) ,(pth (up 3) 'anl)))))))))))
		(theorem F abl_waitCg ((S N R V B Ls M G J class) (a b set))
			#"a = b -> ((run_ub S a \/ abl_onBody N (abl_to R a) V B Ls M G J) <-> (run_ub S b \/ abl_onBody N (abl_to R b) V B Ls M G J))" '(:steps (by congr)))
		(theorem F abl_notSome ((bound x set) (a (wff x))) "~(E. x a) -> A. x ~a" 'dne)
		(theorem F abl_nobody ((N X V B Ls M G J class) (bound i r k set)) "~(E. i E. r E. k abl_atBody N V B Ls M G J i r k) -> abl_onBody N X V B Ls M G J"
			'(Lsyl (bi2i (!! abl_onBodyIs i r k)) (Lsyl (!! alimi i (Lsyl (!! alimi r (Lsyl (!! alimi k absurd) (!! abl_notSome k))) (!! abl_notSome r))) (!! abl_notSome i))))
		(theorem F pub abl_bodyBy ((H wff) (V B L Ls J class) (bound m g b p i r k q set)
				(h #"((H /\ b = yb_state m g (sxd_term J)) /\ E. p pr b p e. yb_step (sxd_prog B) L) /\ E. i E. r E. k abl_atBody (x_len V) V B Ls m g J i r k -> abl_goesOn V B L Ls m g J b"))
			"H -> abl_bodyOk (x_len V) V B L Ls J"
			(let ((here (λ (p) `(Lsyl (bi2i (!! abl_goesOnIs q)) (!! xPut q xSetS (iand (Lsyl abp_simSilent0 anr) (mpbird (Lsyl abl_waitCg anr) (Lsyl ,p anl)))))))
					(nobody '(Lsyl (!! abl_nobody i r k) anr))
					(stuck '(Lsyl (!! abj_ubI p) (iand (Lsyl abj_someState (Lsyl anr anl)) anr))))
				`(Lsyl (bi2i (!! abl_bodyThere m g b)) (!! iald m (!! iald g (!! iald b (exp (casesda (casesda h ,(here `(orrd ,nobody))) ,(here `(orld ,stuck))))))))))
		(theorem F pub abl_onward ((H wff) (V B L Ls J K G D class) (m b n c set) (bound q i r k set)
				(h #"H /\ abl_onBody (x_len V) (abl_to (abl_rel (x_len V) V B L Ls) q) V B Ls n D K -> abl_atBody (x_len V) V B Ls m G J i r k -> abl_go (x_len V) (abl_to (abl_rel (x_len V) V B L Ls) q) (x_addr i) r k"))
			(s "H /\\ ((abl_bodyOk (x_len V) V B L Ls K /\\ (xSet D /\\ c = yb_state n D (sxd_term K))) /\\ pr b (pr mz c) e. " step ") -> abl_goesOn V B L Ls m G J b")
			`(Lsyl (bi2i (!! abl_goesOnIs q)) (Lmpd (Lsyl (bi1i (!! abl_goesOnIs q)) (Lsyl (!! abl_bodyAt o g d e) ,(pth 'anr 'anl))) (!! eximd q (exp (iand
				(Lsyl abl_silentMore (iand ,(pth 'anl 'anr 'anr) ,(pth 'anr 'anl)))
				(Lmpd ,(pth 'anr 'anr) (orim2d (exp (Lsyl (bi2i (!! abl_onBodyIs i r k)) (!! iald i (!! iald r (!! iald k (Lsyl h (iand ,(pth 'anl 'anl 'anl) anr)))))))))))))))
))
