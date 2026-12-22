# The code of each op form that `abp_kOp` gives, as a let and as a do, meets `abp_siteOk` by its site or by a stuck bottom
(define-library (backend amd64-bootstrap proof csop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-suc bkM-lt bkM-ne)
		(prefix (only (backend amd64-bootstrap proof siteconst) F) backend/amd64-bootstrap/proof/siteconst:)
		(prefix (only (backend amd64-bootstrap proof siteaddr) F) backend/amd64-bootstrap/proof/siteaddr:)
		(prefix (only (backend amd64-bootstrap proof siteadd) F) backend/amd64-bootstrap/proof/siteadd:)
		(prefix (only (backend amd64-bootstrap proof sitesub) F) backend/amd64-bootstrap/proof/sitesub:)
		(prefix (only (backend amd64-bootstrap proof sitecmp) F) backend/amd64-bootstrap/proof/sitecmp:)
		(prefix (only (backend amd64-bootstrap proof sitemove) F) backend/amd64-bootstrap/proof/sitemove:)
		(prefix (only (backend amd64-bootstrap proof sitetail) F) backend/amd64-bootstrap/proof/sitetail:)
		(prefix (only (backend amd64-bootstrap proof siteshift) F) backend/amd64-bootstrap/proof/siteshift:)
		(prefix (only (backend amd64-bootstrap proof sitezero) F) backend/amd64-bootstrap/proof/sitezero:)
		(prefix (only (backend amd64-bootstrap proof siteload) F) backend/amd64-bootstrap/proof/siteload:)
		(prefix (only (backend amd64-bootstrap proof siteload1) F) backend/amd64-bootstrap/proof/siteload1:)
		(prefix (only (backend amd64-bootstrap proof sitestore) F) backend/amd64-bootstrap/proof/sitestore:)
		(prefix (only (backend amd64-bootstrap proof sitestore1) F) backend/amd64-bootstrap/proof/sitestore1:)
		(prefix (only (backend amd64-bootstrap proof siteforget) F) backend/amd64-bootstrap/proof/siteforget:)
		(prefix (only (backend amd64-bootstrap proof jumpbot) F) backend/amd64-bootstrap/proof/jumpbot:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/csop"))
		(import-unit F backend/amd64-bootstrap/proof/siteconst:F)
		(import-unit F backend/amd64-bootstrap/proof/siteaddr:F)
		(import-unit F backend/amd64-bootstrap/proof/siteadd:F)
		(import-unit F backend/amd64-bootstrap/proof/sitesub:F)
		(import-unit F backend/amd64-bootstrap/proof/sitecmp:F)
		(import-unit F backend/amd64-bootstrap/proof/sitemove:F)
		(import-unit F backend/amd64-bootstrap/proof/sitetail:F)
		(import-unit F backend/amd64-bootstrap/proof/siteshift:F)
		(import-unit F backend/amd64-bootstrap/proof/sitezero:F)
		(import-unit F backend/amd64-bootstrap/proof/siteload:F)
		(import-unit F backend/amd64-bootstrap/proof/siteload1:F)
		(import-unit F backend/amd64-bootstrap/proof/sitestore:F)
		(import-unit F backend/amd64-bootstrap/proof/sitestore1:F)
		(import-unit F backend/amd64-bootstrap/proof/siteforget:F)
		(import-unit F backend/amd64-bootstrap/proof/jumpbot:F)
		# a context is H1 /\ ... /\ Hn: `(hh n i)` proves Hi
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (hh n i) (if (= i 1) (up (- n 1)) (at (- n 1) (- i 1))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (str . xs) (fold string-append "" xs))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q, not even bound
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		(define (drop path vs k) `(Lmpd ,path ,(cases vs k)))
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		# the numeral `n` as a term
		(define (tb n) (if (= n 0) "mz" (str "(" (if (= (modulo n 2) 0) "Tb0 " "Tb1 ") (tb (quotient n 2)) ")")))
		(define hw "(xSet W /\\ (pNat N /\\ ~ paLT u10000000 (pAdd u400000 N)))")
		(define (hs t) (str "(abp_regs r /\\ (abp_cells k g " t " /\\ abp_mem N k m)) /\\ elf_image k N = W"))
		(define (next t q) (str "E. dd (pr j (pr " t " (pr " q " dd)) e. C /\\ paLT mz dd)"))
		(define lnext (next "(yb_set t x v)" "(pAdd q d)"))
		(define xb "(pNat x /\\ paLT x u1000)")

		(define (L p n) (if (= n 0) p `(Lsyl ,p ,(up n))))
		(define (put kp xbp) `(iand (Lsyl anl ,kp) (iand (Lsyl anr ,kp) ,xbp)))
		(define bk64 (bkM-nat 64))

		# a natural below the successor of a natural is one
		(def F local abp_csFin ((dummy i n set)) class #"{n | finiteNat n /\ A. i (i es. n -> finiteNat i)}")
		(theorem F abp_csFinAt ((t set) (bound i set))
			#"t ec. abp_csFin <-> finiteNat t /\ A. i (i es. t -> finiteNat i)"
			'(!! mBeta x @ aneqd bFin (!! aleqd i @ imeq1d elemEq2)))
		(theorem F abp_csFinInd () #"zIndC abp_csFin"
			'(iani
				(!! ax_gen c @ Lsyl (bi2i abp_csFinAt) @ iand finiteZero
					(!! iald i @ Lsyl absurd (!! eal i)))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i abp_csFinAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! abp_csFinAt aux1)) anl)) anr)
					(!! iald i @ exp @ Lmpd (mpbid (Lsyl (!! eal i) (Lsyl anr anl)) anr) @ eord
						(exp @ Lmpd anr
							(Lsyl (!! eal i) (Lsyl anr (Lsyl (bi1i abp_csFinAt) (Lsyl anl anll)))))
						(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i (!! abp_csFinAt aux2)) (Lsyl anl anll))))))))
		(theorem F abp_csFinEl ((i set) (bound n set)) #"finiteNat n -> i es. n -> finiteNat i"
			'(Lsyl (!! get i2 @ bi1d @ imeqd elemEq bFin)
				(Lsyl anr (Lsyl (bi1i abp_csFinAt) (finiteInduction abp_csFinInd)))))
		(def F local abp_csLe ((a set) (dummy c d set)) class #"{d | A. c (zPlus a d c -> a es. c \/ a =s c)}")
		(theorem F abp_csLeAt ((a t set) (bound c set))
			#"t ec. abp_csLe a <-> A. c (zPlus a t c -> a es. c \/ a =s c)"
			'(!! mBeta x @ !! aleqd c @ imeq1d foldL))
		(theorem F abp_csLeInd ((a set)) #"zIndC (abp_csLe a)"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i abp_csLeAt) @ !! iald c @ exp @ Lsyl orr @ Lsyl eqcom @ mpbid
					(Lsyl plusZero anl) anr)
				(!! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi2i abp_csLeAt) @ !! iald c @ exp @ !! opsUse w
					(mpbid (Lsyl plusSucc anlr) anr) @ Lsyl orl @ mpbird (Lsyl succMember (Lsyl anr anr))
					@ Lmpd (Lsyl anl anr) @ Lsyl (!! eal w) @ Lsyl (bi1i abp_csLeAt) (Lsyl anll anl))))
		(theorem F abp_csPlusLe ((bound a b c set)) #"finiteNat b -> zPlus a b c -> a es. c \/ a =s c"
			'(Lsyl (!! eal c) (Lsyl (bi1i abp_csLeAt) (finiteInduction abp_csLeInd))))
		(theorem F abp_csPlusFin ((bound a b c set)) #"finiteNat b -> zPlus a b c -> finiteNat c -> finiteNat a"
			'(exp @ exp @ Lmpd (sylc abp_csPlusLe anll anlr) @ eord (exp @ sylc abp_csFinEl (Lsyl anr anl) anr)
				(exp @ mpbird (Lsyl bFin anr) (Lsyl anr anl))))
		(theorem F abp_csMsBit ((A class) (x set)) #"x ec. ms A <-> x ec. A \/ x = A"
			'(!! mBeta y @ oreqd clCong bEqSet1))
		(theorem F abp_csSetEq ((X Y class)) #"X = Y -> xSet X -> xSet Y"
			'(!! eximd aux1 @ Lcom12 Teqtr))
		(theorem F abp_csMsSet ((A class) (a set)) #"a = ms A -> xSet A"
			'(Lsyl contra @ exp @ sylc abp_csSetEq
				(mEqTrd anl @ !! iald x @ ibid
					(exp @ Lmpd (Lsyl (bi1i abp_csMsBit) anr) @ eord idd
						(exp @ sylc absurd (Lsyl anr anll) (sylc abp_csSetEq anr (La1i xSetS))))
					(La1i @ Lsyl (bi2i abp_csMsBit) orl)) (La1i xSetS)))
		(theorem F abp_csMsNat ((A class) (bound a set)) #"a = ms A -> finiteNat a -> pNat A"
			'(exp @ Lmpd (Lsyl abp_csMsSet anl) @ !! eximd k @ exp @ iand
				(sylc abp_csFinEl anlr @ Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anll)
					(Lsyl (bi2i abp_csMsBit) (Lsyl orr anr))) anr))
		(theorem F pub abp_csLeNat ((A B class)) #"paLT A (ms B) -> pNat B -> pNat A"
			'(exp @ !! opsUseNat n anr @ !! opsUse d (Lsyl anl anl) @ Lmpd
				(Lsyl (bi1i opsBit) @ mpbird (Lsyl bCEval anrr)
					(Lsyl (bi2i abp_csMsBit) (Lsyl orr (Lsyl anr anlr)))) @ !! opsElim a @ !! opsElim b @ !!
				opsElim c @ exp @ sylc abp_csMsNat (Lsyl anll (Lsyl anl anr)) @ Lmpd
				(!! opsUseNat m (Lsyl pSuccNat (Lsyl anr an3l)) @ mpbird
					(Lsyl bFin
						(sylc labelUnique
							(anwl @ mEqTrd (opsAddPick (Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl)) (Lsyl anr (Lsyl anl anr))) (Lsyl anrr anl))
							(Lsyl anr anr))) (Lsyl anl anr)) @ sylc abp_csPlusFin
				(mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl))
				(Lsyl anr (Lsyl anl anr))))
		(theorem F pub abp_csLt64 ((K class)) #"paLT K u40 -> pNat K"
			`(sylc abp_csLeNat (bi2i (ordLtCongR ,(bkM-suc 63))) (La1i ,(bkM-nat 63))))
		(theorem F pub abp_csLt31 ((K class)) #"paLT K u80000000 -> pNat K"
			`(sylc abp_csLeNat (bi2i (ordLtCongR ,(bkM-suc 2147483647))) (La1i ,(bkM-nat 2147483647))))
		(theorem F abp_csNatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		# the successor of what is below a natural, where it is a set, is a natural
		(theorem F pub abp_csMsLt ((K N class) (bound i set)) #"i = ms K -> paLT K N -> pNat N -> pNat i"
			# over the facts: paLT's d, a name ia of i, a name id of d, and c = ia + id
			(let* ((m (λ (k) (L 'anr (- k 1)))) (iaeq (λ (k) (L 'anr (- k 2)))) (ideq (λ (k) (L 'anr (- k 3))))
					(fid (λ (k) `(sylc (!! natSet n) (Lsyl bNatCv (Lsyl anl ,(m k))) ,(ideq k))))
					(r `(!! opsAddPick ia id c (mEqTrd ,(iaeq 4) ,(L (hh 3 1) 4)) ,(ideq 4) ,(fid 4) anr))
					(fc `(sylc (!! natSet n) ,(L (hh 3 3) 4) (mEqTrd ,r (Lsyl anr ,(m 4)))))
					(fi (app '(!! abp_csPlusFin ia id c) (fid 4) 'anr fc)))
				(exps 2 `(!! opsUse d ,(hh 3 2) (!! opsUse ia (La1i (! xSetS i)) (!! opsUse id (La1i (! xSetS d))
					(!! opsUse c (Lsyl (!! plusTotal id c) ,(fid 3)) (mpbid (Lsyl abp_csNatC ,(iaeq 4)) (Lsyl bNatCv ,fi)))))))))
		(theorem F abp_csLtC ((X Y X2 Y2 class)) #"X = X2 /\ Y = Y2 -> (paLT X Y <-> paLT X2 Y2)" (proof (by congr)))
		(theorem F abp_csLtNat ((A B class)) #"pNat A -> paLT A B -> pNat B"
			'(exp @ !! opsUse d anr @ mpbid (Lsyl abp_csNatC (Lsyl anr anr))
				(sylc pAddNat (Lsyl pSuccNat (Lsyl anl anl)) (Lsyl indNatCv (Lsyl anl anr)))))
		# the sum `M + N` of 64 bits, `N` not 0: `M` is a natural below 64
		(theorem F pub abp_csShM ((M N class)) #"paLT mz N -> pAdd M N = u40 -> pNat M /\ paLT M u40"
			(let* ((pn `(sylc abp_csLtNat (La1i pZeroNat) anl))
					(ne `(mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i ,(bkM-ne 64 0))))
					(ps `(mpbird (Lsyl abp_csNatC anr) (La1i ,bk64)))
					(pm (app 'pAddNatL ne pn ps))
					(lt (app 'ordAddL '(La1i pZeroNat) pm 'anl)))
				`(exp (iand ,pm (mpbid (Lsyl abp_csLtC (iand (Lsyl pAdd0 ,pm) anr)) ,lt)))))

		(theorem F abp_csOpC ((P L F G M V N E F2 class))
			#"F = F2 -> (yb_op P L F G M V N E <-> yb_op P L F2 G M V N E)" (proof (by congr)))
		(theorem F abp_csPrC ((A A2 B class)) #"A = A2 -> pr A B = pr A2 B" (proof (by congr)))
		(theorem F abp_csNatSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		(theorem F abp_csMzSet () #"xSet mz" '(ax_mp pZeroNat abp_csNatSet))
		(define u1set `(ax_mp ,(bkM-nat 1) abp_csNatSet))
		(define u8set `(ax_mp ,(bkM-nat 8) abp_csNatSet))
		(theorem F abp_csSC ((P L N W C A Q K K2 D D2 M G class))
			#"K = K2 /\ D = D2 -> (abp_siteOk P L N W C A (yb_state M G K) Q D <-> abp_siteOk P L N W C A (yb_state M G K2) Q D2)"
			(proof (by congr)))
		(theorem F abp_csLetEq ((X F F2 J class)) #"F = F2 -> yb_let X F J = yb_let X F2 J" (proof (by congr)))
		(theorem F abp_csDoEq ((F F2 J class)) #"F = F2 -> yb_do F J = yb_do F2 J" (proof (by congr)))
		(theorem F abp_csStEq ((A K K2 B class)) #"K = K2 -> mem_raw_store A K B = mem_raw_store A K2 B" (proof (by congr)))
		(theorem F abp_csLdEq ((A K K2 class)) #"K = K2 -> mem_raw_load A K = mem_raw_load A K2" (proof (by congr)))
		(theorem F abp_csBvC ((A B class)) #"A = B -> yb_bv A = yb_bv B" (proof (by congr)))
		(theorem F abp_csTyC ((Y T A B class)) #"A = B -> (pr Y (yb_bv A) e. T <-> pr Y (yb_bv B) e. T)" (proof (by congr)))
		(theorem F abp_csShrC ((W P P2 K class)) #"P = P2 -> (abp_kShr W P K <-> abp_kShr W P2 K)" (proof (by congr)))
		(theorem F abp_csPutC ((W P P2 X class)) #"P = P2 -> (abp_kPut W P X <-> abp_kPut W P2 X)" (proof (by congr)))
		(theorem F abp_csNC ((C J T X Q V V2 D D2 class) (bound dd set))
			#"V = V2 /\ D = D2 -> (E. dd (pr J (pr (yb_set T X V) (pr (pAdd Q D) dd)) e. C /\ paLT mz dd) <-> E. dd (pr J (pr (yb_set T X V2) (pr (pAdd Q D2) dd)) e. C /\ paLT mz dd))"
			(proof (by congr)))
		(theorem F abp_csNDC ((C J T Q D D2 class) (bound dd set))
			#"D = D2 -> (E. dd (pr J (pr T (pr (pAdd Q D) dd)) e. C /\ paLT mz dd) <-> E. dd (pr J (pr T (pr (pAdd Q D2) dd)) e. C /\ paLT mz dd))"
			(proof (by congr)))

		# Quantified facts folded, so that a context holding them binds no name that a case split takes
		(def F local abp_csHb ((P L class) (dummy b w s kk set)) wff
			#"A. b A. w A. s A. kk (pr b w e. L -> pr b (pr s kk) e. P -> paLT w u80000000)")
		(def F local abp_csGap ((F class) (dummy kk y set)) wff
			#"A. kk A. y (F = yb_shl kk y \/ F = yb_lshr kk y -> ~ paLT kk u40 -> pNat kk)")
		(def F local abp_csTy ((Y T V class) (dummy n set)) wff #"A. n (pr Y (yb_bv n) e. T -> V = yb_bv n)")
		(def F local abp_csHasTy ((Y T class) (dummy n set)) wff #"E. n pr Y (yb_bv n) e. T")
		(def F local abp_csShT ((W A B C2 X N class) (dummy mm set)) wff
			#"E. mm (pAdd mm N = u40 /\ ((abp_kShl W A mm /\ abp_kShr W B mm) /\ abp_kPut W C2 X))")
		(def F local abp_csSysR ((W Q X F D V class) (dummy ff aa nn set)) wff
			#"E. ff E. aa E. nn (F = linux_amd64_read ff aa nn /\ ((D = Tb1 u10 /\ V = yb_bv u40) /\ abp_kCall W Q X ff aa nn mz))")
		(def F local abp_csSysW ((W Q X F D V class) (dummy ff aa nn set)) wff
			#"E. ff E. aa E. nn (F = linux_amd64_write ff aa nn /\ ((D = Tb1 u10 /\ V = yb_bv u40) /\ abp_kCall W Q X ff aa nn u1))")
		(def F local abp_csSysM ((W Q X F D V class) (dummy nn set)) wff
			#"E. nn (F = linux_amd64_mmap nn /\ ((D = Tb1 (Tb0 (Tb1 u4)) /\ V = yb_bv u40) /\ abp_kMmap W Q X nn))")

		# The tail of `abp_kTail` after an op that ends at `Q + I`, its offsets added up
		(define (tail-stmt i)
			(str "abp_kTail W Q " (tb i) " X N D -> N = u40 /\\ (D = " (tb (+ i 7)) " /\\ abp_kPut W (pAdd Q " (tb i)
				") X) \\/ paLT N u40 /\\ (D = " (tb (+ i 15)) " /\\ abp_csShT W (pAdd Q " (tb i) ") (pAdd Q " (tb (+ i 4))
				") (pAdd Q " (tb (+ i 8)) ") X N)"))
		(define (tail-proof i)
			(let* ((pos (λ (n) `(sylc pAddEq (La1i mEqId) (La1i ,(bkM-add i n)))))
					(body `(iand anl (iand (iand (Lsyl anl (Lsyl anl anr)) (mpbid (Lsyl abp_csShrC ,(pos 4)) (Lsyl anr (Lsyl anl anr))))
						(mpbid (Lsyl abp_csPutC ,(pos 8)) (Lsyl anr anr)))))
					(left `(orld (iand (Lsyl anl anr) (iand (mEqTrd (Lsyl anl (Lsyl anr anr)) (La1i ,(bkM-add i 7))) (Lsyl anr (Lsyl anr anr))))))
					(right `(orrd (iand (Lsyl anl anr) (iand (mEqTrd (Lsyl anl (Lsyl anr anr)) (La1i ,(bkM-add i 15)))
						(Lsyl (!! eximi mm ,body) (Lsyl anr (Lsyl anr anr))))))))
				`(Lmpd Lid (eord (exp ,left) (exp ,right)))))
		(theorem F abp_csTail7 ((W Q X N D class)) (tail-stmt 7) (tail-proof 7))
		(theorem F abp_csTail11 ((W Q X N D class)) (tail-stmt 11) (tail-proof 11))
		(theorem F abp_csTail14 ((W Q X N D class)) (tail-stmt 14) (tail-proof 14))

		# The bottom has no step: a do of an op of a value, a let of an op of none or of a lshr of a name of no word type.
		# N facts, the step last: Z2 proves anything at them, the step's parts and the op's outcome
		(define (stuck elim n jbi z2)
			(let* ((d (+ n 1))
					(inner `(Lsyl (imp ,(cases '(ov on) z2)) (iand (iand anl (Lsyl anl anr)) (Lsyl anr anr)))))
				(exps (- n 1) `(Lsyl (!! abp_siteStuck u) (!! nexd u (inotda
					,(drop (app `(!! ,elim oe r ov on) (hh d jbi) (hh d d)) '(oe r) inner)))))))
		# at the step's parts: the op at f, whose form is fact FEQ, inverted by INV
		(define (op-inv inv inner feq) `(Lsyl (!! ,inv ,@inner) (mpbid (Lsyl abp_csOpC ,feq) (Lsyl anl anr))))
		(define (dn-proof inv inner extract)
			(stuck 'abp_ybDoE 2 1 `(sylc absurd ,(extract (op-inv inv inner (hh 5 2))) (Lsyl anl (Lsyl anr anr)))))
		(define (dn-stmt form) (str "jb = yb_do f j -> f = " form " -> abp_siteOk P L N W C A (yb_state m g jb) Q D"))
		(define (nz-ex path vars veq xs) (λ (inv) (drop (path inv) vars (app 'abp_csBvNe xs veq))))
		(define (nz-cd path vars veq) (λ (inv) (drop (path inv) vars `(Lsyl abp_csCdNe ,veq))))
		(define xs-bv '(La1i xSetS))
		(define xs-bv1 `(La1i ,u1set))
		(define xs-bv64 `(La1i (ax_mp ,bk64 abp_csNatSet)))
		# a value whose type is a set is not 0
		(theorem F abp_csBvNe ((K B V class)) #"xSet K -> V = pr (yb_bv K) B -> ~ V = mz"
			`(exp (Lmpd anl ,(cases '(a) '(mpbird (noteqd (Lsyl Teqeq1 (mEqTrd (Lsyl anr anl) (Lsyl abp_csPrC (Lsyl abp_csBvC (opsSym anr))))))
				(La1i (xPairNe (xSetP abp_csMzSet xSetS))))))))
		(theorem F abp_csCdNe ((B V class) (s set)) #"V = pr (yb_code s) B -> ~ V = mz"
			`(mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i (xPairNe (xSetP ,u1set xSetS)))))
		(theorem F abp_csDNConst ((P L N W C A Q D class) (m g jb f j n c set)) (dn-stmt "yb_const n c")
			(dn-proof 'abp_opConstE '() (λ (inv) (app 'abp_csBvNe xs-bv (snd (snd inv))))))
		(theorem F abp_csDNAddr ((P L N W C A Q D class) (m g jb f j b set)) (dn-stmt "yb_addr b")
			(dn-proof 'abp_opAddrE '(is ik iw) (nz-cd snd '(is ik iw) '(Lsyl anr anr))))
		(theorem F abp_csDNAdd ((P L N W C A Q D class) (m g jb f j y z set)) (dn-stmt "yb_add y z")
			(dn-proof 'abp_opAddE '(iw ia ib is) (nz-ex snd '(iw ia ib is) '(Lsyl anl anr) xs-bv)))
		(theorem F abp_csDNSub ((P L N W C A Q D class) (m g jb f j y z set)) (dn-stmt "yb_sub y z")
			(dn-proof 'abp_opSubE '(iw ia ib is) (nz-ex snd '(iw ia ib is) '(Lsyl anl anr) xs-bv)))
		(theorem F abp_csDNEq ((P L N W C A Q D class) (m g jb f j y z set)) (dn-stmt "yb_eq y z")
			(dn-proof 'abp_opEqE '(iw ia ib is) (nz-ex snd '(iw ia ib is) '(Lsyl anl anr) xs-bv1)))
		(theorem F abp_csDNLtu ((P L N W C A Q D class) (m g jb f j y z set)) (dn-stmt "yb_ltu y z")
			(dn-proof 'abp_opLtuE '(iw ia ib is) (nz-ex snd '(iw ia ib is) '(Lsyl anl anr) xs-bv1)))
		(theorem F abp_csDNZext ((P L N W C A Q D class) (m g jb f j n y set)) (dn-stmt "yb_zext n y")
			(dn-proof 'abp_opZextE '(iw is) (nz-ex snd '(iw is) '(Lsyl anl anr) xs-bv)))
		(theorem F abp_csDNWord ((P L N W C A Q D class) (m g jb f j y set)) (dn-stmt "code_ptr_word y")
			(dn-proof 'abp_opWordE '(is iw) (nz-ex snd '(is iw) '(Lsyl anr anr) xs-bv64)))
		(theorem F abp_csDNCode ((P L N W C A Q D class) (m g jb f j s y set)) (dn-stmt "code_ptr_code s y")
			(dn-proof 'abp_opCodeE '(iw ik) (nz-cd snd '(iw) '(Lsyl anr (Lsyl anr anr)))))
		(theorem F abp_csDNTrunc ((P L N W C A Q D class) (m g jb f j n y set)) (dn-stmt "yb_trunc n y")
			(dn-proof 'abp_opTruncE '(iw ix is) (nz-ex snd '(iw ix is) '(Lsyl anl anr) xs-bv)))
		(theorem F abp_csDNShl ((P L N W C A Q D class) (m g jb f j kk y set)) (dn-stmt "yb_shl kk y")
			(dn-proof 'abp_opShlE '(iw ix is) (nz-ex snd '(iw ix is) '(Lsyl anl anr) xs-bv)))
		(theorem F abp_csDNLshr ((P L N W C A Q D class) (m g jb f j kk y set)) (dn-stmt "yb_lshr kk y")
			(dn-proof 'abp_opLshrE '(iw ix is) (nz-ex snd '(iw ix is) '(Lsyl anl anr) xs-bv)))
		(theorem F abp_csDNRead ((P L N W C A Q D class) (m g jb f j ff aa nn set)) (dn-stmt "linux_amd64_read ff aa nn")
			(dn-proof 'abp_opReadE '(ix ip ic ir) (nz-ex (λ (x) x) '(ix ip ic ir) '(Lsyl anr anr) xs-bv64)))
		(theorem F abp_csDNWrite ((P L N W C A Q D class) (m g jb f j ff aa nn set)) (dn-stmt "linux_amd64_write ff aa nn")
			(dn-proof 'abp_opWriteE '(ix ip ic ir) (nz-ex snd '(ix ip ic ir) '(Lsyl anr anr) xs-bv64)))
		(theorem F abp_csDNMmap ((P L N W C A Q D class) (m g jb f j nn set)) (dn-stmt "linux_amd64_mmap nn")
			(dn-proof 'abp_opMmapE '(ic ir) (nz-ex snd '(ic ir) '(Lsyl anr anr) xs-bv64)))
		# a load of a natural number of octets, by its width as a set
		(theorem F abp_csDNLdV ((P L N W C A Q D class) (m g jb f j yy kv set))
			#"pNat kv -> jb = yb_do f j -> f = mem_raw_load yy kv -> abp_siteOk P L N W C A (yb_state m g jb) Q D"
			(let* ((xs `(Lsyl abp_csNatSet (sylc pMulNat (La1i ,(bkM-nat 8)) ,(L (hh 6 1) 1))))
					(nz (drop (snd (op-inv 'abp_opLoadE '(ip ix) (hh 6 3))) '(ip ix) (app 'abp_csBvNe xs '(Lsyl anr anr)))))
				(stuck 'abp_ybDoE 3 2 `(sylc absurd ,nz (Lsyl anl (Lsyl anr anr))))))
		(theorem F abp_csDNLd ((P L N W C A Q D K class) (m g jb f j yy set) (hk #"pNat K"))
			#"jb = yb_do f j -> f = mem_raw_load yy K -> abp_siteOk P L N W C A (yb_state m g jb) Q D"
			`(exp (Lmpd (La1i (ax_mp hk abp_csNatSet)) ,(cases '(kv)
				(app 'abp_csDNLdV '(mpbird (Lsyl abp_csNatC anr) (La1i hk)) '(Lsyl anl anl) '(mEqTrd (Lsyl anr anl) (Lsyl abp_csLdEq (opsSym anr))))))))
		# a let of a store or a forget, whose value is 0
		(define (ln-proof inv inner) (stuck 'abp_ybLetE 2 1 `(sylc absurd (Lsyl anl (Lsyl anr anr)) (Lsyl anl (Lsyl anl ,(op-inv inv inner (hh 5 2)))))))
		(define (ln-stmt form) (str "jb = yb_let x f j -> f = " form " -> abp_siteOk P L N W C A (yb_state m g jb) Q D"))
		(theorem F abp_csLNStV ((P L N W C A Q D class) (m g jb x f j yy kv vv set)) (ln-stmt "mem_raw_store yy kv vv")
			(ln-proof 'abp_opStoreE '(ip ix)))
		(theorem F abp_csLNSt ((P L N W C A Q D K class) (m g jb x f j yy vv set) (hk #"xSet K")) (ln-stmt "mem_raw_store yy K vv")
			`(exp (Lmpd (La1i hk) ,(cases '(kv)
				(app 'abp_csLNStV '(Lsyl anl anl) '(mEqTrd (Lsyl anr anl) (Lsyl abp_csStEq (opsSym anr))))))))
		(theorem F abp_csLNFg ((P L N W C A Q D class) (m g jb x f j aa nn set)) (ln-stmt "mem_raw_forget aa nn")
			(ln-proof 'abp_opForgetE '(ip ix)))
		(theorem F abp_csTyEx ((Y T class) (w set)) #"pr Y (yb_bv w) e. T -> abp_csHasTy Y T"
			'(Lmpd (La1i (! xSetS w)) (!! eximd n (exp (mpbird (Lsyl abp_csTyC anr) anl)))))
		(theorem F abp_csLshrNo ((P L N W C A Q D class) (m g jb x f j t kk y k set))
			#"jb = yb_let x f j -> f = yb_lshr kk y -> abp_cells k g t -> ~ abp_csHasTy y t -> abp_siteOk P L N W C A (yb_state m g jb) Q D"
			(let* ((inv (op-inv 'abp_opLshrE '(nw xx s) (hh 7 2)))
					(cell (app '(abp_cellOf xSetS (xSetP abp_csMzSet xSetS) xSetS) (hh 8 3) '(Lsyl anr (Lsyl anl (Lsyl anr anr)))))
					(z3 `(sylc absurd ,(hh 8 4) (Lsyl abp_csTyEx (Lsyl anl (Lsyl anl ,cell))))))
				(stuck 'abp_ybLetE 4 1 (drop `(Lsyl anr ,inv) '(nw xx s) z3))))

		# The facts of a let at its code: `(c i)` proves the i-th in the context of the facts and the op's form
		(define lgoal "abp_siteOk P L N W C (elf_state q r k) (yb_state m g jb) q d")
		(define lctx (str "(((((((((" hw " /\\ yb_layout P L) /\\ abp_ybMap t) /\\ pNat q) /\\ " xb ") /\\ abp_csHb P L) /\\ abp_csGap f) /\\ "
			lnext ") /\\ (" (hs "t") ")) /\\ jb = yb_let x f j)"))
		(define (c i) `(Lsyl ,(hh 10 i) anl))
		(define (cc i k) (L (c i) k))
		# the goal from the site's proof SITE at a context of depth K above the facts, where f and d are as FEQ and DEQ say
		(define (lfin k feq deq site)
			`(mpbird (Lsyl abp_csSC (iand (mEqTrd ,(cc 10 k) (Lsyl abp_csLetEq ,feq)) ,deq)) ,site))
		(define (nx k veq deq) `(mpbid (Lsyl abp_csNC (iand ,veq ,deq)) ,(cc 8 k)))
		(define (lstmt body) (str "(" lctx " /\\ (" body ")) -> " lgoal))
		(theorem F abp_csLConst ((P L N W C class) (q r k m g x f j t d v jb n c set) (bound dd set))
			(lstmt "f = yb_const n c /\\ ((d = Tb1 u8 /\\ v = yb_bv n) /\\ (abp_kMovI W q c /\\ abp_kPut W (pAdd q (Tb0 (Tb1 u2))) x))")
			(let* ((deq '(Lsyl anl (Lsyl anl (Lsyl anr anr)))) (veq '(Lsyl anr (Lsyl anl (Lsyl anr anr)))))
				(lfin 0 '(Lsyl anl anr) deq (app 'abp_constSite `(iand (iand ,(c 5) ,(nx 0 veq deq)) ,(c 1))
					`(iand ,(c 4) (Lsyl anr (Lsyl anr anr))) (c 9)))))
		(theorem F abp_csLAddr ((P L N W C class) (q r k m g x f j t d v jb set) (bound dd b w s kk set))
			(lstmt "f = yb_addr b /\\ (((pr b w e. L /\\ pr b (pr s kk) e. P) /\\ (d = Tb1 (Tb1 u2) /\\ v = yb_code s)) /\\ (abp_kPush32 W q w /\\ abp_kPop W (pAdd q (Tb1 u2)) x))")
			(let* ((b1 '(Lsyl anr anr)) (blk (fst (fst b1))) (deq (fst (snd (fst b1)))) (veq (snd (snd (fst b1))))
					(hbi `(Lsyl (!! eal kk) (Lsyl (!! eal s) (Lsyl (!! eal w) (Lsyl (!! eal b) ,(c 6))))))
					(lt `(Lmpd ,(snd blk) (Lmpd ,(fst blk) ,hbi))))
				(lfin 0 '(Lsyl anl anr) deq (app 'abp_addrSite `(iand (iand ,(c 5) ,(nx 0 veq deq)) ,(c 1)) (c 2) blk lt
					`(iand ,(c 4) ,(snd b1)) (c 9)))))
		# add and sub: the tail at 14 of 64 bits or fewer
		(define (arith-stmt op kop)
			(lstmt (str "f = " op " y z /\\ (((pr y (yb_bv n) e. t /\\ v = yb_bv n) /\\ (paLT mz n /\\ ~ paLT u40 n)) /\\ "
				"((abp_kGet W q y /\\ abp_k" kop " W (pAdd q (Tb1 (Tb1 u1))) z) /\\ abp_kTail W q (Tb0 (Tb1 (Tb1 u1))) x n d))")))
		(define (arith-proof site64 siteN)
			(let* ((b1 '(Lsyl anr anr)) (ty (fst (fst (fst b1)))) (veq (snd (fst (fst b1)))) (lt0 (fst (snd (fst b1))))
					(ga (fst (snd b1))) (tl (snd (snd b1))) (feq '(Lsyl anl anr))
					(left
						(let* ((neq '(Lsyl anl anr)) (deq '(Lsyl anl (Lsyl anr anr))) (pt '(Lsyl anr (Lsyl anr anr)))
								(veq2 `(mEqTrd ,(L veq 1) (Lsyl abp_csBvC ,neq)))
								(ty2 `(mpbid (Lsyl abp_csTyC ,neq) ,(L ty 1))))
							(lfin 1 (L feq 1) deq (app site64 `(iand (iand ,(cc 5 1) ,(nx 1 veq2 deq)) (iand (iand ,(cc 3 1) ,ty2) ,(cc 1 1)))
								`(iand ,(cc 4 1) (iand ,(L ga 1) ,(put pt (cc 5 1)))) (cc 9 1)))))
					(right
						(let* ((sum '(Lsyl anl anr)) (shl '(Lsyl anl (Lsyl anl (Lsyl anr anr)))) (shr '(Lsyl anr (Lsyl anl (Lsyl anr anr))))
								(pt '(Lsyl anr (Lsyl anr anr))) (deq (L '(Lsyl anl (Lsyl anr anr)) 1))
								(shm (app 'abp_csShM (L lt0 2) sum)))
							(lfin 2 (L feq 2) deq (app siteN `(iand (iand ,(cc 5 2) ,(nx 2 (L veq 2) deq))
									(iand (iand (iand ,(cc 3 2) ,(L ty 2)) ,(cc 1 2)) (iand ,shm ,sum)))
								`(iand ,(cc 4 2) (iand (iand ,(L ga 2) ,shl) (iand ,shr ,(put pt (cc 5 2))))) (cc 9 2))))))
				`(Lmpd (Lsyl abp_csTail14 ,tl) (eord (exp ,left) (exp ,(drop '(Lsyl anr (Lsyl anr anr)) '(mm) right))))))
		(theorem F abp_csLAdd ((P L N W C class) (q r k m g x f j t d v jb y z n set) (bound dd set))
			(arith-stmt "yb_add" "Add") (arith-proof 'abp_add64Site 'abp_addNSite))
		(theorem F abp_csLSub ((P L N W C class) (q r k m g x f j t d v jb y z n set) (bound dd set))
			(arith-stmt "yb_sub" "Sub") (arith-proof 'abp_sub64Site 'abp_subNSite))
		(define (cmp-stmt op set)
			(lstmt (str "f = " op " y z /\\ ((d = Tb1 (Tb1 (Tb0 (Tb1 u1))) /\\ v = yb_bv u1) /\\ ((abp_kGet W q y /\\ abp_kCmp W (pAdd q (Tb1 (Tb1 u1))) z) /\\ "
				"((abp_k" set " W (pAdd q (Tb0 (Tb1 (Tb1 u1)))) /\\ abp_cMovzx W (pAdd q (Tb1 u8))) /\\ abp_kPut W (pAdd q (Tb0 (Tb0 (Tb1 u2)))) x)))")))
		(define (cmp-proof site)
			(let* ((b1 '(Lsyl anr anr)) (deq (fst (fst b1))) (veq (snd (fst b1))) (cd (snd b1)) (rest (snd cd)))
				(lfin 0 '(Lsyl anl anr) deq (app site `(iand (iand ,(c 5) ,(nx 0 veq deq)) ,(c 1))
					`(iand ,(c 4) (iand ,(fst cd) (iand ,(fst rest) ,(put (snd rest) (c 5))))) (c 9)))))
		(theorem F abp_csLEq ((P L N W C class) (q r k m g x f j t d v jb y z set) (bound dd set))
			(cmp-stmt "yb_eq" "Sete") (cmp-proof 'abp_eqSite))
		(theorem F abp_csLLtu ((P L N W C class) (q r k m g x f j t d v jb y z set) (bound dd set))
			(cmp-stmt "yb_ltu" "Setb") (cmp-proof 'abp_ltuSite))
		(define (move-stmt form vbody) (lstmt (str "f = " form " /\\ (v = " vbody " /\\ abp_kMove W q x y d)")))
		(define (move-proof site)
			(let* ((veq '(Lsyl anl (Lsyl anr anr))) (mv '(Lsyl anr (Lsyl anr anr))) (deq (fst mv)) (pp (snd mv)))
				(lfin 0 '(Lsyl anl anr) deq (app site `(iand (iand ,(c 5) ,(nx 0 veq deq)) ,(c 1))
					`(iand ,(c 4) (iand ,(fst pp) ,(put (snd pp) (c 5)))) (c 9)))))
		(theorem F abp_csLZext ((P L N W C class) (q r k m g x f j t d v jb n y set) (bound dd set))
			(move-stmt "yb_zext n y" "yb_bv n") (move-proof 'abp_zextSite))
		(theorem F abp_csLWord ((P L N W C class) (q r k m g x f j t d v jb y set) (bound dd set))
			(move-stmt "code_ptr_word y" "yb_bv u40") (move-proof 'abp_wordSite))
		(theorem F abp_csLCode ((P L N W C class) (q r k m g x f j t d v jb s y set) (bound dd set))
			(move-stmt "code_ptr_code s y" "yb_code s") (move-proof 'abp_codeSite))
		(theorem F abp_csLTrunc ((P L N W C class) (q r k m g x f j t d v jb n y set) (bound dd set))
			(lstmt "f = yb_trunc n y /\\ ((v = yb_bv n /\\ (paLT mz n /\\ ~ paLT u40 n)) /\\ (abp_kGet W q y /\\ abp_kTail W q (Tb1 (Tb1 u1)) x n d))")
			(let* ((b1 '(Lsyl anr anr)) (veq (fst (fst b1))) (lt0 (fst (snd (fst b1)))) (get (fst (snd b1))) (tl (snd (snd b1)))
					(feq '(Lsyl anl anr))
					(left
						(let* ((neq '(Lsyl anl anr)) (deq '(Lsyl anl (Lsyl anr anr))) (pt '(Lsyl anr (Lsyl anr anr))))
							(lfin 1 (L feq 1) deq (app 'abp_trunc64Site `(iand (iand ,(cc 5 1) ,(nx 1 (L veq 1) deq)) (iand ,(cc 1 1) ,neq))
								`(iand ,(cc 4 1) (iand ,(L get 1) ,(put pt (cc 5 1)))) (cc 9 1)))))
					(right
						(let* ((sum '(Lsyl anl anr)) (shl '(Lsyl anl (Lsyl anl (Lsyl anr anr)))) (shr '(Lsyl anr (Lsyl anl (Lsyl anr anr))))
								(pt '(Lsyl anr (Lsyl anr anr))) (deq (L '(Lsyl anl (Lsyl anr anr)) 1))
								(shm (app 'abp_csShM (L lt0 2) sum)))
							(lfin 2 (L feq 2) deq (app 'abp_truncSite `(iand (iand ,(cc 5 2) ,(nx 2 (L veq 2) deq)) (iand ,(cc 1 2) (iand ,shm ,sum)))
								`(iand ,(cc 4 2) (iand (iand ,(L get 2) ,shl) (iand ,shr ,(put pt (cc 5 2))))) (cc 9 2))))))
				`(Lmpd (Lsyl abp_csTail7 ,tl) (eord (exp ,left) (exp ,(drop '(Lsyl anr (Lsyl anr anr)) '(mm) right))))))
		# a shift of 64 or more: its count is a natural by the gap's fact
		(define (gap-nat k feq which nlt) `(Lmpd ,nlt (Lmpd (Lsyl ,which ,feq) (Lsyl (!! eal y) (Lsyl (!! eal kk) ,(cc 7 k))))))
		(define (zero-case k feq ty veq site which)
			(let* ((nlt '(Lsyl anl anr)) (z '(Lsyl anr anr)) (deq (fst z)) (pp (snd z))
					(pk (gap-nat k (L feq 1) which nlt)))
				(lfin k (L feq 1) deq (app site `(iand (iand ,(cc 5 k) ,(nx k (L veq 1) deq)) (iand (iand (iand ,(cc 3 k) ,(L ty 1)) ,(cc 1 k)) (iand ,pk ,nlt)))
					`(iand ,(cc 4 k) ,pp) (cc 9 k)))))
		(theorem F abp_csLShl ((P L N W C class) (q r k m g x f j t d v jb n set) (bound dd kk y set))
			(lstmt (str "f = yb_shl kk y /\\ (((pr y (yb_bv n) e. t /\\ v = yb_bv n) /\\ (paLT mz n /\\ ~ paLT u40 n)) /\\ "
				"(paLT kk u40 /\\ ((abp_kGet W q y /\\ abp_kShl W (pAdd q (Tb1 (Tb1 u1))) kk) /\\ abp_kTail W q (Tb1 (Tb1 u2)) x n d) \\/ "
				"~ paLT kk u40 /\\ abp_kZero W q x d))"))
			(let* ((b1 '(Lsyl anr anr)) (ty (fst (fst (fst b1)))) (veq (snd (fst (fst b1)))) (lt0 (fst (snd (fst b1))))
					(feq '(Lsyl anl anr))
					# at depth 1: paLT kk u40 /\ (gs /\ tail)
					(ltk (λ (k) (L '(Lsyl anl anr) (- k 1)))) (gs (λ (k) (L '(Lsyl anl (Lsyl anr anr)) (- k 1))))
					(pk (λ (k) `(Lsyl abp_csLt64 ,(ltk k))))
					(a1
						(let* ((neq '(Lsyl anl anr)) (deq '(Lsyl anl (Lsyl anr anr))) (pt '(Lsyl anr (Lsyl anr anr))))
							(lfin 2 (L feq 2) deq (app 'abp_shl64Site `(iand (iand ,(cc 5 2) ,(nx 2 (L veq 2) deq))
									(iand (iand (iand ,(cc 3 2) ,(L ty 2)) ,(cc 1 2)) (iand (iand ,(pk 2) ,(ltk 2)) ,neq)))
								`(iand ,(cc 4 2) (iand ,(gs 2) ,(put pt (cc 5 2)))) (cc 9 2)))))
					(a2
						(let* ((sum '(Lsyl anl anr)) (shl '(Lsyl anl (Lsyl anl (Lsyl anr anr)))) (shr '(Lsyl anr (Lsyl anl (Lsyl anr anr))))
								(pt '(Lsyl anr (Lsyl anr anr))) (deq (L '(Lsyl anl (Lsyl anr anr)) 1))
								(shm (app 'abp_csShM (L lt0 3) sum)))
							(lfin 3 (L feq 3) deq (app 'abp_shlTSite `(iand (iand ,(cc 5 3) ,(nx 3 (L veq 3) deq))
									(iand (iand (iand ,(cc 3 3) ,(L ty 3)) ,(cc 1 3)) (iand (iand ,(pk 3) ,(ltk 3)) (iand ,shm ,sum))))
								`(iand ,(cc 4 3) (iand (iand ,(gs 3) ,shl) (iand ,shr ,(put pt (cc 5 3))))) (cc 9 3)))))
					(a `(Lmpd (Lsyl abp_csTail11 (Lsyl anr (Lsyl anr anr))) (eord (exp ,a1) (exp ,(drop '(Lsyl anr (Lsyl anr anr)) '(mm) a2))))))
				`(Lmpd ,(snd b1) (eord (exp ,a) (exp ,(zero-case 1 feq ty veq 'abp_shlZeroSite 'orl))))))
		(theorem F abp_csLLshr ((P L N W C class) (q r k m g x f j t d v jb set) (bound dd kk y set))
			(lstmt (str "f = yb_lshr kk y /\\ (abp_csTy y t v /\\ "
				"(paLT kk u40 /\\ ((abp_kGet W q y /\\ abp_kShr W (pAdd q (Tb1 (Tb1 u1))) kk) /\\ abp_kTail W q (Tb1 (Tb1 u2)) x u40 d) \\/ "
				"~ paLT kk u40 /\\ abp_kZero W q x d))"))
			# at depth 1 the type of y; at depth 2 a branch of the shift
			(let* ((feq '(Lsyl anl anr)) (ty 'anr)
					(veq `(Lmpd anr (Lsyl (!! eal n) ,(L '(Lsyl anl (Lsyl anr anr)) 1))))
					(ltk (λ (k) (L '(Lsyl anl anr) (- k 2)))) (gs (λ (k) (L '(Lsyl anl (Lsyl anr anr)) (- k 2))))
					(a1
						(let* ((deq '(Lsyl anl (Lsyl anr anr))) (pt '(Lsyl anr (Lsyl anr anr))))
							(lfin 3 (L feq 3) deq (app 'abp_lshrSite `(iand (iand ,(cc 5 3) ,(nx 3 (L veq 2) deq))
									(iand (iand (iand ,(cc 3 3) ,(L ty 2)) ,(cc 1 3)) (iand (Lsyl abp_csLt64 ,(ltk 3)) ,(ltk 3))))
								`(iand ,(cc 4 3) (iand ,(gs 3) ,(put pt (cc 5 3)))) (cc 9 3)))))
					(a2 `(sylc absurd (La1i (ax_mp ,bk64 ordIrrefl)) (Lsyl anl anr)))
					(a `(Lmpd (Lsyl abp_csTail11 (Lsyl anr (Lsyl anr anr))) (eord (exp ,a1) (exp ,a2))))
					(yes `(Lmpd ,(L '(Lsyl anr (Lsyl anr anr)) 1) (eord (exp ,a) (exp ,(zero-case 2 (L feq 1) ty veq 'abp_lshrZeroSite 'orr)))))
					(cells (L (fst (snd (fst (c 9)))) 1))
					(no (app 'abp_csLshrNo (cc 10 1) (L feq 1) cells 'anr)))
				`(casesd ,(cases '(n) yes) (exp ,no))))
		(theorem F abp_csLLd1 ((P L N W C class) (q r k m g x f j t d v jb yy set) (bound dd set))
			(lstmt "f = mem_raw_load yy u1 /\\ ((d = Tb1 u8 /\\ v = yb_bv u8) /\\ ((abp_kGet W q yy /\\ abp_cMovzxInd W (pAdd q (Tb1 (Tb1 u1)))) /\\ abp_kPut W (pAdd q (Tb0 (Tb1 u2))) x))")
			(let* ((b1 '(Lsyl anr anr)) (deq (fst (fst b1))) (veq (snd (fst b1))))
				(lfin 0 '(Lsyl anl anr) deq (app 'abp_load1Site `(iand (iand ,(c 5) ,(nx 0 veq deq)) ,(c 1)) `(iand ,(c 4) ,(snd b1)) (c 9)))))
		(theorem F abp_csLLd8 ((P L N W C class) (q r k m g x f j t d v jb yy set) (bound dd set))
			(lstmt "f = mem_raw_load yy u8 /\\ ((d = u10 /\\ v = yb_bv u40) /\\ ((abp_kGet W q yy /\\ abp_kPushInd W (pAdd q (Tb1 (Tb1 u1)))) /\\ abp_kPop W (pAdd q (Tb0 (Tb1 u2))) x))")
			(let* ((b1 '(Lsyl anr anr)) (deq (fst (fst b1))) (veq (snd (fst b1))))
				(lfin 0 '(Lsyl anl anr) deq (app 'abp_load8Site `(iand (iand ,(c 5) ,(nx 0 veq deq)) ,(c 1)) `(iand ,(c 4) ,(snd b1)) (c 9)))))

		# Every form of `abp_kOp` as a let; read, write and mmap by the facts of their sites
		(define (sys-h def) (str "(" def " W q x f d v -> " lgoal ")"))
		(define (disp t)
			(if (eq? (car t) 'or) `(eord ,(disp (cadr t)) ,(disp (caddr t))) (cadr t)))
		(define (or2 a b) (list 'or a b))
		(define (lf vs p) (list 'leaf (cases vs p)))
		(define (ll vs lem) (lf vs `(Lsyl ,lem (iand (Lsyl anl anl) anr))))
		(define (lst vs lem) (lf vs (app lem `(Lsyl ,(hh 10 10) (Lsyl anl anl)) '(Lsyl anl anr))))
		(define (lsys path) (list 'leaf path))
		# naming the file of read and write, which no other form has
		(define (lsys3 path) (lf '(ff aa nn) `(Lmpd (Lsyl (!! iex ff) (Lsyl (!! iex aa) (Lsyl (!! iex nn) anr))) (Lsyl ,path anl))))
		(theorem F abp_csLetD ((P L N W C class) (q r k m g x f j t d v jb set) (bound dd set))
			(str "(" lctx " /\\ ((" (sys-h "abp_csSysR") " /\\ " (sys-h "abp_csSysW") ") /\\ " (sys-h "abp_csSysM") ")) -> abp_kOp P L W q x f t d v -> " lgoal)
			(disp (or2
				(or2
					(or2 (or2 (or2 (ll '(n c) 'abp_csLConst) (ll '(b w s kk) 'abp_csLAddr))
							(or2 (ll '(y z n) 'abp_csLAdd) (ll '(y z n) 'abp_csLSub)))
						(or2 (ll '(y z) 'abp_csLEq) (ll '(y z) 'abp_csLLtu)))
					(or2 (or2 (or2 (ll '(n y) 'abp_csLZext) (ll '(y) 'abp_csLWord))
							(or2 (ll '(s y) 'abp_csLCode) (ll '(n y) 'abp_csLTrunc)))
						(or2 (ll '(kk y n) 'abp_csLShl) (ll '(kk y) 'abp_csLLshr))))
				(or2
					(or2 (or2 (ll '(yy) 'abp_csLLd1) (ll '(yy) 'abp_csLLd8))
						(or2 (lst '(yy vv) `(abp_csLNSt ,u1set)) (lst '(yy vv) `(abp_csLNSt ,u8set))))
					(or2 (or2 (lst '(aa nn) 'abp_csLNFg) (lsys3 '(Lsyl anl (Lsyl anl anr))))
						(or2 (lsys3 '(Lsyl anr (Lsyl anl anr))) (lsys '(Lsyl anr anr))))))))
		(define (sys-x form) (str "(" form " -> " lgoal ")"))
		(theorem F pub abp_csLet ((P L N W C class) (q r k m g x f j t d v jb set) (bound dd b w s kk y ff aa nn set))
			(str hw " -> yb_layout P L -> abp_ybMap t -> pNat q -> " xb
				" -> A. b A. w A. s A. kk (pr b w e. L -> pr b (pr s kk) e. P -> paLT w u80000000)"
				" -> A. kk A. y (f = yb_shl kk y \\/ f = yb_lshr kk y -> ~ paLT kk u40 -> pNat kk) -> " lnext " -> (" (hs "t")
				") -> jb = yb_let x f j -> abp_kOp P L W q x f t d v -> "
				(sys-x "E. ff E. aa E. nn (f = linux_amd64_read ff aa nn /\\ ((d = Tb1 u10 /\\ v = yb_bv u40) /\\ abp_kCall W q x ff aa nn mz))") " -> "
				(sys-x "E. ff E. aa E. nn (f = linux_amd64_write ff aa nn /\\ ((d = Tb1 u10 /\\ v = yb_bv u40) /\\ abp_kCall W q x ff aa nn u1))") " -> "
				(sys-x "E. nn (f = linux_amd64_mmap nn /\\ ((d = Tb1 (Tb0 (Tb1 u4)) /\\ v = yb_bv u40) /\\ abp_kMmap W q x nn))") " -> " lgoal)
			(exps 13 (app 'abp_csLetD `(iand ,(up 4) (iand (iand ,(hh 14 12) ,(hh 14 13)) ,(hh 14 14))) (hh 14 11))))

		# The do: a store or forget by its site, else no step
		(define dnext (next "t" "(pAdd q d)"))
		(define dctx (str "((((" hw " /\\ pNat q) /\\ " dnext ") /\\ (" (hs "t") ")) /\\ pNat (x_reg r x_rcx)) /\\ jb = yb_do f j"))
		(define dgoal "abp_siteOk P L N W C (elf_state q r k) (yb_state m g jb) q d")
		(define (dc i) `(Lsyl ,(hh 6 i) anl))
		(define (dfin feq deq site)
			`(mpbird (Lsyl abp_csSC (iand (mEqTrd ,(dc 6) (Lsyl abp_csDoEq ,feq)) ,deq)) ,site))
		(define (dnx deq) `(mpbid (Lsyl abp_csNDC ,deq) ,(dc 3)))
		(define (dstmt body) (str "(" dctx " /\\ (" body ")) -> " dgoal))
		(define deq0 '(Lsyl anl (Lsyl anr anr)))
		(define dcode '(Lsyl anr (Lsyl anr anr)))
		(theorem F abp_csDSt1 ((P L N W C class) (q r k m g f j t d jb yy vv set) (bound dd set))
			(dstmt "f = mem_raw_store yy u1 vv /\\ (d = Tb1 (Tb1 (Tb1 u1)) /\\ ((abp_kGet W q yy /\\ abp_kMovCl W (pAdd q (Tb1 (Tb1 u1))) vv) /\\ abp_cStoreCl W (pAdd q (Tb1 (Tb0 (Tb1 u1))))))")
			(dfin '(Lsyl anl anr) deq0 (app 'abp_store1Site `(iand ,(dnx deq0) ,(dc 1)) `(iand ,(dc 2) ,dcode) (dc 4) (dc 5))))
		(theorem F abp_csDSt8 ((P L N W C class) (q r k m g f j t d jb yy vv set) (bound dd set))
			(dstmt "f = mem_raw_store yy u8 vv /\\ (d = u10 /\\ ((abp_kGet W q yy /\\ abp_kPush W (pAdd q (Tb1 (Tb1 u1))) vv) /\\ abp_kPopInd W (pAdd q (Tb1 (Tb0 (Tb1 u1))))))")
			(dfin '(Lsyl anl anr) deq0 (app 'abp_store8Site `(iand ,(dnx deq0) ,(dc 1)) `(iand ,(dc 2) ,dcode) (dc 4))))
		(theorem F abp_csDFg ((P L N W C class) (q r k m g f j t d jb aa nn set) (bound dd set))
			(dstmt "f = mem_raw_forget aa nn /\\ (d = Tb1 u1 /\\ (abp_kPush8 W q mz /\\ abp_cPopRax W (pAdd q u2)))")
			(dfin '(Lsyl anl anr) deq0 (app 'abp_forgetSite `(iand ,(dnx deq0) ,(dc 1)) `(iand ,(dc 2) ,dcode) (dc 4))))
		(define (dl vs lem) (lf vs lem))
		(define (dno vs lem) (lf vs (app lem `(Lsyl ,(hh 6 6) anl) '(Lsyl anl anr))))
		(theorem F abp_csDoD ((P L N W C class) (q r k m g f j t d v jb set) (bound dd set))
			(str dctx " -> abp_kOp P L W q mz f t d v -> " dgoal)
			(disp (or2
				(or2
					(or2 (or2 (or2 (dno '(n c) 'abp_csDNConst) (dno '(b w s kk) 'abp_csDNAddr))
							(or2 (dno '(y z n) 'abp_csDNAdd) (dno '(y z n) 'abp_csDNSub)))
						(or2 (dno '(y z) 'abp_csDNEq) (dno '(y z) 'abp_csDNLtu)))
					(or2 (or2 (or2 (dno '(n y) 'abp_csDNZext) (dno '(y) 'abp_csDNWord))
							(or2 (dno '(s y) 'abp_csDNCode) (dno '(n y) 'abp_csDNTrunc)))
						(or2 (dno '(kk y n) 'abp_csDNShl) (dno '(kk y) 'abp_csDNLshr))))
				(or2
					(or2 (or2 (dno '(yy) `(abp_csDNLd ,(bkM-nat 1))) (dno '(yy) `(abp_csDNLd ,(bkM-nat 8))))
						(or2 (dl '(yy vv) 'abp_csDSt1) (dl '(yy vv) 'abp_csDSt8)))
					(or2 (or2 (dl '(aa nn) 'abp_csDFg) (dno '(ff aa nn) 'abp_csDNRead))
						(or2 (dno '(ff aa nn) 'abp_csDNWrite) (dno '(nn) 'abp_csDNMmap)))))))
		(theorem F pub abp_csDo ((P L N W C class) (q r k m g f j t d v jb set) (bound dd set))
			(str hw " -> pNat q -> " dnext " -> (" (hs "t") ") -> pNat (x_reg r x_rcx) -> jb = yb_do f j -> abp_kOp P L W q mz f t d v -> " dgoal)
			(exps 6 (app 'abp_csDoD (up 1) (hh 7 7))))
	))
