# The state where a 2nd arm starts, from that at the end of the 1st one and from what the walks write
#
# The branch started in M, `undo` starts in E and leaves U, and Fm is the memory behind `restore`. The facts are hypotheses under any context Gi
(define-library (backend baseline proof armstate)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof armways) ring-names)
		(prefix (only (backend baseline proof armsteps) F) backend/baseline/proof/armsteps:)
		(prefix (only (backend baseline proof rearmed) F) backend/baseline/proof/rearmed:)
		(prefix (only (backend baseline proof refilled) F) backend/baseline/proof/refilled:))
	(export F arm-classes arm-sets arm-facts arm-undone arm-ends arm-bind arm-goal order-e core-e hole-to nat-hole nat-a nat-o)
	(begin
		(define F (unit "backend/baseline/proof/armstate"))
		(import-unit F backend/baseline/proof/armsteps:F)
		(import-unit F backend/baseline/proof/rearmed:F)
		(import-unit F backend/baseline/proof/refilled:F)
		(define str string-append)
		(define same '(La1i mEqId))
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# --The word at the hole, with a distance of 4 octets added, is still a word
		(define (digit x) (str "(pNat " x #" /\ paLT " x " u100)"))
		(define digits (str "((" (digit "A") #" /\ " (digit "B") #") /\ (" (digit "C") #" /\ " (digit "D") "))"))
		(define word-end (number-text (expt 2 64)))
		(define half-end (number-text (expt 2 32)))
		(theorem F blh_loadLess ((M Q X class)) (str "mem_raw_loadRel M Q u8 X -> paLT X " word-end) '(mpbid (La1i (ordLtCongR blm_pow64)) (Lsyl (Lsyl anr anr) blm_loadBits)))
		(theorem F blh_highOver ((Y class)) (str #"pNat Y /\ ~ paLT Y " half-end " -> ~ paLT (blh_on mz mz mz mz Y) " word-end) (proof (by lia :cert ((0 4294967296)))))
		(theorem F blh_highLess ((Y class)) (str #"pNat Y /\ paLT (blh_on mz mz mz mz Y) " word-end " -> paLT Y " half-end)
			'(casesd (exp anr) (exp (sylc absurd (Lsyl blh_highOver (iand anll anr)) anlr))))
		(theorem F blh_onLess ((A B C D Y class)) (str "(" digits #" /\ pNat Y) /\ paLT Y " half-end " -> pNat (blh_on A B C D Y) /\\ paLT (blh_on A B C D Y) " word-end)
			(proof (by lia :cert (#false ((0 1) (1 256) (2 65536) (3 16777216) (4 4294967296))))))
		(theorem F blh_sumBits ((V E M Q W X class) (bound a b c d y set)) #"((mem_raw_loadRel M Q u8 W /\ pNat Q) /\ blh_empty M Q) /\ blt_four V E X -> yb_bits u40 (pAdd W X)"
			`(Lmpd (Lsyl (!! blh_split a b c d y) (iand anl (iand ,same anr))) (!! opsElim y (!! opsElim a (!! opsElim b (!! opsElim c (!! opsElim d (exp
				(mpbird ,(congr 'congr_yb_bits same (on 'anr 'anl 'anl 'anr)) (Lsyl blm_bitsOf (Lsyl blh_onLess (iand ,(on 'anr 'anl 'anr)
					(Lsyl blh_highLess (iand ,(on 'anr 'anl 'anr 'anr) (mpbid ,(congr 'congr_paLT (on 'anr 'anl 'anl 'anl) same) (Lsyl blh_loadLess ,(on 'anl 'anl 'anl 'anl)))))))))))))))))

		# --What is given
		(define arm-classes `(P L R J V Vn Vf W M E U Fm A B C O S G Ga I Im In Q Qm H Eh Sr Se D De Z F Cm Tm Jm Rn Re Hw Ls Ad Nb K Kn Xs Ys Od Dd Fu N ,@ring-names))
		(define arm-sets '((hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hK "xSet Cm") (hH "xSet Eh")))
		(define (load m at x) (str "mem_raw_loadRel " m " " at " u8 " x))
		(define (field-of name) (str "(pAdd A blf_" name ")"))
		(define (ring-facts m prefix base at)
			(zip (λ (i r) (cons (string->symbol (str prefix (number->string i))) (load m (str "(pAdd " base " " (number-text (+ at (* 8 i))) ")") (symbol->string r)))) (iota 0 1 12) ring-names))
		(define arm-facts
			(append
				(list
					'(gM . "blr_all J V Vf M A B C O S G I Q H Sr D W Z F (ms Rn) Hw Ls Ad Nb K")
					'(gE . "blr_all J Vn Vf E A B C O S Ga Im Qm (blo_and H Eh) Se De M (pAdd Z blc_size_branch) (pr Cm Tm) Re mz Ls Ad Nb Kn")
					(cons 'gB #"(pNat Tm /\ (~ paLT Tm C /\ ~ paLT O Tm)) /\ bll_fits C Tm Cm Jm Re")
					(cons 'gL #"blk_log E A Cm Jm /\ bll_since M E A C Cm Jm")
					(cons 'gZ #"blr_between B C Z /\ blr_between B C (pAdd Z blc_size_branch)")
					(cons 'gH #"(pNat Eh /\ pAdd Eh u4 = In) /\ ~ paLT Eh I")
					'(gF . "blr_branch M E A Z G O Cm Eh Fu")
					(cons 'gX (load "E" "(pAdd Z blf_branch_scope)" "Xs")) (cons 'gY (load "E" "(pAdd Z blf_branch_wide)" "Ys")) (cons 'gO (load "E" "(pAdd O Eh)" "Od"))
					'(gV . "blt_four Vn Eh Dd")
					(cons 'gD (str #"(pNat Dd /\ paLT Dd " half-end #") /\ pAdd In Dd = Im"))
					'(gN . "pNat Rn"))
				(ring-facts "E" "gR" "Z" (offset "blf_branch_ring"))))
		(define arm-undone '((gU . "blk_undone E U A Cm Jm")))
		# in the order in which the ways have them
		(define arm-ends
			(append
				(list (cons 'fS "blm_same (blr_wrote A O Eh) U Fm") (cons 'fB (load "Fm" (field-of "body") "u1")) (cons 'fG (load "Fm" (field-of "gen") "G"))
					(cons 'fX (load "Fm" (field-of "scope") "Xs")) (cons 'fY (load "Fm" (field-of "wide") "Ys")) (cons 'fC (load "Fm" (field-of "change") "Cm"))
					(cons 'fO (load "Fm" (field-of "open") "Z")) (cons 'fH (load "Fm" (field-of "head") "mz")) (cons 'fQ (load "Fm" "(pAdd O Eh)" "(pAdd Od Dd)")))
				(ring-facts "Fm" "fR" "A" (offset "blf_ring"))))
		(define (arm-bind facts) (map (λ (f) (list (car f) (str "Gi -> " (cdr f)))) facts))
		(define all-facts (append arm-facts (append arm-undone arm-ends)))
		(define classes (filter (λ (v) (not (memq v '(P L R N)))) arm-classes))
		(define binders (append `((Gi wff) (,@classes class)) (append arm-sets (arm-bind all-facts))))
		(define given (append (map car arm-sets) (map car all-facts)))

		(define core-m (pth 'gM 'anl 'anl 'anl))
		(define core-e (pth 'gE 'anl 'anl 'anl))
		(define order-e (core-of core-e 'order))
		(define rest-m (pth 'gM 'anr))
		(define rest-e (pth 'gE 'anr))
		(define nat-hole (pth 'gH 'anl 'anl))
		(define nat-a `(Lsyl bls_natA ,order-e))
		(define nat-o `(Lsyl bls_natO ,order-e))
		(define room (core-of core-e 'room))
		(define hole-to
			`(Lsyl blr_holeTo (iand (iand ,nat-a (iand ,nat-o ,(pth order-e 'anl 'anr 'anr 'anr)))
				(iand (iand (iand ,(core-of core-e 'nat-i) ,(fst room)) ,(snd room)) (iand ,(fst 'gH) (iand ,(pth 'gD 'anl 'anl) ,(snd 'gD)))))))
		(define hole-in `(iand ,order-e (iand ,nat-hole ,hole-to)))
		(define changed `(iand (Lsyl blr_undoneTable gU) fS))
		(define (extend F name text proof) (add-theorem F name (append `((Gi wff) (,@classes class) (bound n x y u set)) (append arm-sets (arm-bind all-facts))) (str "Gi -> " text) proof))
		(define armed `(Lsyl blr_armedSame (iand ,hole-in ,changed)))
		(define hollow `(Lsyl blr_hollowSame (iand ,hole-in ,changed)))
		(define filled
			`(Lsyl blr_filledHas (iand
				(iand (iand ,order-e ,hollow) (iand (iand (iand (iand gO (sylc pAddNat ,nat-o ,nat-hole)) (Lsyl (blr_holeEmpty hH) (Lsyl blr_allBlank gE))) (iand ,same gV)) (iand ,nat-hole fQ)))
				(iand ,(pth (core-of core-e 'to) 'anl 'anl) (Lsyl blr_holeAlone (iand ,(pth rest-m 'anl 'anl 'anr) (iand (iand ,(core-of core-m 'nat-i) ,nat-hole) ,(snd 'gH))))))))
		(define nth-ring (λ (p) (map (λ (i) (string->symbol (str p (number->string i)))) (iota 0 1 12))))
		(define copied
			`(Lsyl blr_ringCopies (iand ,(foldr (λ (x r) (if r `(iand ,x ,r) x)) #false (zip (λ (e f) `(iand ,e ,f)) (nth-ring "gR") (nth-ring "fR"))) (iand ,nat-a ,(pth 'gZ 'anl 'anl)))))
		(define near `(iand (Lsyl blr_wroteFar ,hole-in) fS))
		(define undone '(iand (Lsyl anr gL) gU))
		(define change-m (pth 'gF 'anl 'anl 'anl))
		(define branch-saved (pth 'gF 'anr 'anr))
		(define F (extend F 'blr_armAll "blr_all J Vn Vf Fm A B C O S G Im Qm H Sr D W Z F (ms Rn) mz Ls Ad Nb Kn"
			`(Lsyl (blr_rearmed hA hB hC hO hK) (iand (iand (iand (iand gM gE) (iand gB ,undone))
				(iand (iand ,near ,armed) (iand (iand ,change-m fC) (iand fO (iand fG fH))))) (iand (iand ,branch-saved ,copied) ,filled)))))
		(define F (extend F 'blr_armSame #"blm_same (blr_arming A B C S) E Fm /\ blr_blocks E Fm A Nb"
			`(iand (Lsyl blm_sameLess (iand (Lsyl blr_armedArming ,order-e) ,armed)) (Lsyl blr_blocksBack (iand (iand ,order-e ,armed) ,(pth rest-e 'anr 'anl))))))
		# the names of a higher rank are back, as all places are; and so are the 2 words of the block
		(define fits (snd 'gB))
		(define before `(Lsyl blr_markBefore (iand (iand ,nat-o (iand ,(pth 'gB 'anl 'anl) ,(pth 'gB 'anl 'anr 'anr))) ,fits)))
		(define rewound `(iand (iand ,order-e ,near) (iand ,undone (iand ,(pth fits 'anl 'anr 'anl) ,before))))
		(define behind `(iand (Lsyl bll_behind (iand (Lsyl bll_orderTo (iand ,order-e ,(fst 'gB))) ,fits)) ,(pth fits 'anr 'anl)))
		(define (seen sees in-e in-f) `(Lsyl (!! eal u) (Lsyl blr_seenAs (iand (iand ,sees ,in-e) ,in-f))))
		(define F (extend F 'blr_armAgain "blr_again M Fm A"
			`(iand (!! iald n (!! iald x (!! iald y (exp (Lsyl (blr_wordsBack hK xSetS xSetS xSetS) (iand (iand (Lsyl ,rewound anl) (Lsyl ,behind anl)) anrl))))))
				(!! iald u (iand ,(seen (pth 'gF 'anl 'anr 'anr 'anl) 'gX 'fX) ,(seen (pth 'gF 'anl 'anr 'anr 'anr) 'gY 'fY))))))
		(define (use name) `(!! ,name n x y u ,@given))
		# the goal for the memory FM, with the state S, the widths D and room for R changes
		(define (arm-goal fm s d r)
			(str "(blr_all J Vn Vf " fm " A B C O S G Im Qm H " s " " d " W Z F " r #" mz Ls Ad Nb Kn /\ ((blm_same (blr_arming A B C S) E " fm #" /\ blr_blocks E " fm " A Nb) /\\ "
				"(blr_again M " fm #" A /\ mem_raw_loadRel " fm " (pAdd A blf_body) u8 u1)))"))
		(define F (add-theorem F 'blr_armFull binders (str "Gi -> " (arm-goal "Fm" "Sr" "D" "(ms Rn)")) (named `(iand ,(use 'blr_armAll) (iand ,(use 'blr_armSame) (iand ,(use 'blr_armAgain) fB))))))
		(define F (add-theorem F 'blr_armState binders (str "Gi -> " (arm-goal "Fm" "Sr" "D" "Rn")) `(Lsyl (iand (Lsyl blr_allLess (iand anll anr)) anlr) (iand (blr_armFull ,@given) gN))))
))
