# The start of a branch that fuses no comparison, from behind `fetch` to the 1st item of the arm: the test and `first-arm` together, with `blr_forked` for the 2nd arm
(define-library (backend baseline proof branchopen)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx-compiler decode bridge) sxb-natv)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof relate) core-of writes)
		(only (backend baseline proof regions) region-less)
		(only (backend baseline proof links) args-text)
		(only (backend baseline proof firstarm) first-steps)
		(only (backend baseline proof secondarm) again-by)
		(only (backend baseline proof branchtest) test-steps fetched)
		(prefix (only (backend baseline proof firstall) F) backend/baseline/proof/firstall:)
		(prefix (only (backend baseline proof forked) F) backend/baseline/proof/forked:)
		(prefix (only (backend baseline proof branchtest) F) backend/baseline/proof/branchtest:))
	(export F first-given open)
	(begin
		(define F (unit "backend/baseline/proof/branchopen"))
		(import-unit F backend/baseline/proof/firstall:F)
		(import-unit F backend/baseline/proof/forked:F)
		(import-unit F backend/baseline/proof/branchtest:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define seven (number-text 7))
		(define next-end "(pAdd Z blc_size_branch)")

		# --Small steps
		(define rows `(Lsyl blm_lessLeft ,(region-less 'Lid writes writes)))
		(theorem F blr_rowsOpening ((A B C O S Z class)) "bls_order A B C O S -> blm_less (bls_writes A C S) (blr_opening A B C S Z)" `(Lsyl blm_lessLeft ,rows))
		(theorem F blr_textOpening ((A B C O S Z class)) "bls_order A B C O S -> blm_less (blt_writes A B C S) (blr_opening A B C S Z)"
			(let ((blocks '(("arena" B)))) `(Lsyl blm_lessLeft (Lsyl blm_lessAnd (iand ,rows (Lsyl blm_lessRight ,(region-less 'Lid blocks blocks)))))))
		(theorem F blr_jumpWord ((P L R Bl M A J T X N class) (b set)) "J = T -> (blp_ok P L R Bl M (sxd_from1 (cgr_w A (cgr_w J X))) b N <-> blp_ok P L R Bl M (sxd_from1 (cgr_w A (cgr_w T X))) b N)" (proof (by congr)))
		(theorem F blr_noneBelow ((J X class)) #"(pNat J /\ pNat X) /\ X = mz -> ~ paLT J X" (proof (by lia :cert ((0 1)))))
		(define F (again-by F "Writes" #"blm_same (bls_writes A C S) M N" writes))
		(theorem F blr_textNone ((V I Ls class) (bound j set))
			#"(pNat I /\ (ws_isSet Ls /\ ws_isSet sx_Nil)) /\ sx_isList abs_byte (ab_puts sx_Nil Ls sx_Nil) -> blt_text V Ls sx_Nil I I"
			(let* ((nat (on 'anl 'anl)) (none `(mEqTrd (Lsyl natvEq (Lsyl list_lenEq (sylc abs_oxPutsN ,(on 'anl 'anr 'anl) ,(on 'anl 'anr 'anr)))) (mEqTrd (Lsyl natvEq (La1i abs_lenNil)) (La1i natv_Z))))
					(len `(mpbird (Lsyl bNatCong ,none) ,(n 0))))
				(named `(iand (iand (iand ,nat ,nat) (La1i sx_isList_Nil)) (iand anr (iand
					(!! iald j (exp (sylc absurd (Lsyl blr_noneBelow (iand (iand ,(on 'anr 'anl) (Lsyl ,len anl)) (Lsyl ,none anl))) ,(on 'anr 'anr))))
					(mEqTrd (sylc pAddEq (opsSym (Lsyl blm_zero ,nat)) ,none) (opsSym (Lsyl blm_zero ,nat)))))))))
		(theorem F blr_textFrom ((V Ls Q X Y E class)) "X = Y -> (blt_text V Ls Q X E <-> blt_text V Ls Q Y E)" (proof (by congr)))
		(define (fork m u) (str "((blt_text V Ls X I " m #" /\ blt_text V Ls (blt_jcc J " u ") " m #" C) /\ (sx_isNat " u #" /\ pAdd C (natv " u ") = N))"))
		(theorem F blr_forkC ((V Ls X J I C N M U class) (m u set)) (str #"m = M /\ u = U -> (" (fork "m" "u") " <-> " (fork "M" "U") ")") (proof (by congr)))
		(theorem F blr_forkPut ((V Ls X J I C N M U class) (bound m u set) (hM "xSet M")) (str (fork "M" "U") " -> blt_fork V Ls X J I C N")
			(named `(!! opsUse m (La1i hM) (!! opsUse u (Lsyl sx_indSet ,(on 'anl 'anr 'anl)) ,(ex '(m u) `(mpbird (Lsyl blr_forkC (iand ,(on 'anl 'anr) anr)) ,(on 'anl 'anl)))))))

		# --Where the run goes on: at the 1st item of the arm, with any `Br`
		(define after-classes '(J Vf E A B C O S G In Qn H Sa Da Z Rn Ls Ad Nb Br P L R N))
		(define after-names (foldr (λ (c r) (str " " (symbol->string c) r)) " b" after-classes))
		(define (after m v k w f e)
			(str "(blr_all J " v " Vf " m " A B C O S G In Qn (blo_and H " e ") Sa Da " w " " next-end " " f " Rn mz Ls Ad Nb " k #" /\ ((blm_same (blr_opening A B C S Z) E " m #" /\ blr_blocks E " m #" A Nb) /\ "
				"pr " m " (pr " w " (pr " f " " e ")) e. Br)) -> blp_ok P L R bln_next " m " (sxd_from1 (cgr_w A mz)) b N"))
		(def F local blr_afterOpen((J Vf E A B C O S G In Qn H Sa Da Z Rn Ls Ad Nb Br P L R N class) (b set) (dummy m v k w f e set)) wff (str "A. m A. v A. k A. w A. f A. e (" (after "m" "v" "k" "w" "f" "e") ")"))
		(define vars '(m v k w f e))
		(define bigs '(Mm Vv Kk Ww Fz Eh))
		(define F
			(add-theorem F 'blr_afterOpenC `((,@after-classes ,@bigs class) (b ,@vars set))
				(str #"((((m = Mm /\ v = Vv) /\ k = Kk) /\ w = Ww) /\ f = Fz) /\ e = Eh -> ((" (after "m" "v" "k" "w" "f" "e") ") <-> (" (after "Mm" "Vv" "Kk" "Ww" "Fz" "Eh") "))") '(:steps (by congr))))
		(define F
			(add-theorem F 'blr_afterOpenAt `((,@after-classes ,@bigs class) (b set) (bound ,@vars set) (hM "xSet Mm") (hV "xSet Vv") (hK "xSet Kk") (hW "xSet Ww") (hF "xSet Fz") (hE "xSet Eh"))
				(str "blr_afterOpen" after-names " -> " (after "Mm" "Vv" "Kk" "Ww" "Fz" "Eh"))
				(named (foldr (λ (vh r) `(!! opsUse ,(car vh) (La1i ,(cdr vh)) ,r))
					`(mpbid (Lsyl blr_afterOpenC ,(fold (λ (p i) (if p `(iand ,p ,(at 6 i)) (at 6 i))) #false (iota 1 1 7)))
						(Lsyl ,(fold (λ (p v) (if p `(Lsyl (!! eal ,v) ,p) `(!! eal ,v))) #false vars) ,(up 6)))
					(zip cons vars '(hM hV hK hW hF hE))))))

		# --What is given: `fetch` led from E, where the row starts, to M
		(define jump "(sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")
		(define i7 (str "(pAdd I " seven ")"))
		(define hole (str "(pAdd " i7 " u2)"))
		(define br (str "(blr_forked J Vf E A B C O S G H Sr D W Z F Rn Ls Ad Nb " jump " In Im mz)"))
		(define given
			(str "(" fetched #") /\ (((((blr_between B C Z /\ blr_between B C " next-end #") /\ pNat Rn) /\ ((blm_same (blt_writes A B C S) E M /\ blr_blocks E M A Nb) /\ blr_again E M A)) /\ "
				"((blt_text Vf Ls (blt_jcc " jump #" U) Mi In /\ (sx_isNat U /\ pAdd In (natv U) = Im)) /\ paLT Im " (number-text (expt 2 32)) #")) /\ "
				"((pAdd " i7 #" Qq = pAdd In Qn /\ pNat Qn) /\ blr_afterOpen J Vf E A B C O S G In Qn H Sr D Z Rn Ls Ad Nb " br " P L R N b))"))
		(define g (λ path (apply on path)))
		(define ready (g 'anl 'anl 'anl))
		(define nat-n (pth ready 'anl 'anr))
		(define nat-q (g 'anl 'anl 'anr 'anr))
		(define order (core-of (g 'anl 'anl 'anr 'anl) 'order))
		(define (from-start . path) (apply g (append '(anr anl anl) path)))
		(define jcc (g 'anr 'anl 'anr))
		(define later (g 'anr 'anr 'anr))
		(define first-nat `(sylc pAddNat ,(n first-steps) ,nat-n))

		# --What `add-whole` of firstall.scm asks for at the memory y, where `first-arm` starts. (KNOWN KEY) proves there
		#   ready, all, held       `blm_ready`, `blr_all` where nothing waits, and the word that says that
		#   spots, nat-r, sums     the place of the branch, that Rn is a number, and the octets left
		#   opening, blocks, again what has changed since the row started
		#   jump, offset, near     the text of the jump, its distance, and that this is less than 2^32
		#   later, name            where the run goes on, by `blr_afterOpen`, and that what the jump has fused is a name, or #false
		# SETS prove that E, the elf, the places that wait, the start of the jump and the octets left are sets. SAVED proves, from the facts of the fork, the member of
		# `blr_saved` at the 1st item of the arm, which is 1 context deeper
		(define g1 (λ (p) `(Lsyl ,p anl)))
		(define pool '(p1 p2 p3 p4 p5 p6 p7 p8 p9 p10))
		(define open (λ path (apply on (cons 'anr path))))
		(define mark-set '(xSetP xSetS blm_addSet))
		(define (first-given known sets saved)
			(let* ((all (known 'all)) (core (pth all 'anl 'anl 'anl)) (to (core-of core 'to)) (nat-i (core-of core 'nat-i)) (ends (pth to 'anr 'anl 'anr))
					(set (λ (k) (cdr (assq k sets))))
					(fork `(iand (iand (Lsyl blr_textNone (iand (iand ,nat-i ,ends) ,(pth to 'anr 'anr 'anl))) ,(known 'jump)) ,(known 'offset)))
					(four `(Lsyl blr_forkTwo (iand (iand ,fork ,ends) ,(known 'near))))
					(opened `(iand (Lsyl blm_sameThen (iand ,(g1 (known 'opening)) ,(open 'anr 'anl 'anl))) (Lsyl (!! blr_blocksBoth p1 p2 p3 p4) (iand ,(g1 (known 'blocks)) ,(open 'anr 'anl 'anr)))))
					(tested `(Lsyl (!! blr_testedPut p1 p2 p3 p4 ,(set 'elf) ,(set 'start) ,(set 'left) ,(set 'waits))
						(iand (iand ,all (Lsyl (!! blr_forkPut p1 p2 ,(set 'start)) ,fork)) ,(known 'again))))
					(reached `(Lmpd (iand ,(open 'anl) (iand ,opened (Lsyl (!! blr_forkedIn p1 p2 p3 ,(set 'here) ,mark-set blm_addSet) (iand ,(g1 tested) ,(saved nat-i four)))))
						(Lsyl (!! blr_afterOpenAt p1 p2 p3 p4 p5 p6 xSetS ,(set 'elf) ,(set 'waits) ,(set 'here) ,mark-set blm_addSet) ,(g1 (known 'later))))))
				(define then `(!! iald x (!! iald m (exp ,reached))))
				`(iand (iand (iand (iand ,(known 'ready) (iand ,all ,(known 'nat-r))) (iand ,(known 'spots) (La1i (ax_mp tru blm_same0))))
					(iand (iand ,core ,(known 'held)) (iand (iand ,fork ,(known 'near)) ,(known 'sums))))
					,(if (known 'name) `(iand ,then ,(known 'name)) then))))

		# --At y, behind the test
		(define all-y (on 'anr 'anl 'anl))
		(define same-y (on 'anr 'anr 'anr 'anl))
		(define plain-given
			(first-given
				(λ (key) (case key
					((ready) `(Lsyl blr_allReady (iand (iand ,(g1 ready) ,(g1 nat-n)) ,all-y))) ((all) all-y) ((held) (on 'anr 'anr 'anl))
					((spots) (g1 (from-start 'anl 'anl))) ((nat-r) (g1 (from-start 'anl 'anr))) ((sums) (g1 (g 'anr 'anr 'anl)))
					((opening) `(Lsyl blm_sameThen (iand (Lsyl blm_sameLess (iand (Lsyl blr_textOpening ,(g1 order)) ,(g1 (from-start 'anr 'anl 'anl)))) (Lsyl blm_sameLess (iand (Lsyl blr_rowsOpening ,(g1 order)) ,same-y)))))
					((blocks) `(Lsyl (!! blr_blocksBoth p1 p2 p3 p4) (iand ,(g1 (from-start 'anr 'anl 'anr)) ,(on 'anr 'anr 'anr 'anr))))
					((again) `(Lsyl (!! blr_againWrites p1 p2 p3 p4) (iand (iand ,(g1 order) ,same-y) ,(g1 (from-start 'anr 'anr)))))
					((jump) `(mpbid (Lsyl blr_textFrom (opsSym ,(on 'anr 'anl 'anr))) ,(g1 (pth jcc 'anl 'anl)))) ((offset) (g1 (pth jcc 'anl 'anr))) ((near) (g1 (snd jcc)))
					((later) (g1 later)) ((name) #false) (else (error "branchopen: not known" key))))
				'((here . xSetS) (elf . hV) (waits . hK) (start . blm_addSet) (left . hQ))
				(λ (nat-i four) `(Lsyl (!! blr_savedIn p1 p2 p3 xSetS xSetS blm_addSet) (iand (iand (sylc pAddNat ,(g1 nat-i) ,(n 2)) ,(g1 (pth four 'anr 'anl 'anl))) ,(open 'anr 'anr))))))
		(define F
			(add-theorem F 'blr_testOpens
				`((J V Vf E M A B C O S G I Qq H Sr D W Z F Rn Ls Ad Nb K Mi In Qn Im U Ro P L R N class) (b set) (bound y x m ,@pool set)
					(hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z") (hV "xSet V") (hQ "xSet Qq") (hK "xSet K"))
				(str given " -> blp_ok P L R bln_sink_branch_49 M " (args-text '("A" "(natv Ro)")) " b (pAdd " (number-text test-steps) " (pAdd " (number-text first-steps) " N))")
				(named `(Lsyl (!! blr_testFor0 p1 p2 p3 hM hA hB hC hO hG hZ) (iand
					(iand (iand (iand (iand ,(pth ready 'anl 'anl) ,first-nat) ,(snd ready)) ,(g 'anl 'anl 'anr)) ,(g 'anl 'anr))
					(!! iald y (exp (mpbid (Lsyl blr_jumpWord ,(sxb-natv #x84))
						(Lsyl (!! blr_firstWhole ,@pool hA hB hC hO hG xSetS xSetS) ,plain-given)))))))))
))
