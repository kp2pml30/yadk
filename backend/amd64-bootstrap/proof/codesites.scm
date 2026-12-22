# Each code of a code map of `abp_codeOk` meets `abp_siteOk`, by the site of its form with the facts that the map gives
(define-library (backend amd64-bootstrap proof codesites)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-bootstrap proof csop) F) backend/amd64-bootstrap/proof/csop:)
		(prefix (only (backend amd64-bootstrap proof sitebr) F) backend/amd64-bootstrap/proof/sitebr:)
		(prefix (only (backend amd64-bootstrap proof sitejump) F) backend/amd64-bootstrap/proof/sitejump:)
		(prefix (only (backend amd64-bootstrap proof siteexit) F) backend/amd64-bootstrap/proof/siteexit:)
		(prefix (only (backend amd64-bootstrap proof sitepro) F) backend/amd64-bootstrap/proof/sitepro:)
		(prefix (only (backend amd64-bootstrap proof sitemmap) F) backend/amd64-bootstrap/proof/sitemmap:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/codesites"))
		(import-unit F backend/amd64-bootstrap/proof/csop:F)
		(import-unit F backend/amd64-bootstrap/proof/sitebr:F)
		(import-unit F backend/amd64-bootstrap/proof/sitejump:F)
		(import-unit F backend/amd64-bootstrap/proof/siteexit:F)
		(import-unit F backend/amd64-bootstrap/proof/sitepro:F)
		(import-unit F backend/amd64-bootstrap/proof/sitemmap:F)
		(import-unit F logic/word/lia:F)
		(define (str . xs) (fold string-append "" xs))
		# a context is H1 /\ ... /\ Hn: `(hh n i)` proves Hi
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (hh n i) (if (= i 1) (up (- n 1)) (at (- n 1) (- i 1))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define (L p n) (if (= n 0) p `(Lsyl ,p ,(up n))))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q, not even bound
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		(define (drop path vs k) `(Lmpd ,path ,(cases vs k)))
		(define set1 '(La1i xSetS))

		# The sites of read and write that the theorems take
		(define (sys-body op c)
			(str "A. q A. r A. k A. m A. g A. j A. t A. x A. f A. a A. n (E. d (pr j (pr (yb_set t x (yb_bv u40)) (pr (pAdd q (Tb1 u10)) d)) e. C /\\ paLT mz d) /\\ "
				"(xSet W /\\ (pNat N /\\ ~ paLT u10000000 (pAdd u400000 N))) -> pNat q /\\ ((pNat x /\\ paLT x u1000) /\\ abp_kCall W q x f a n " c ") -> "
				"(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W -> "
				"abp_siteOk P L N W C (elf_state q r k) (yb_state m g (yb_let x (" op " f a n) j)) q (Tb1 u10))"))
		(def F abp_readSiteOk ((P L N W C class) (dummy q r k m g j t x f a n d set)) wff (sys-body "linux_amd64_read" "mz"))
		(def F abp_writeSiteOk ((P L N W C class) (dummy q r k m g j t x f a n d set)) wff (sys-body "linux_amd64_write" "u1"))

		# --The facts of the map
		(define (hwf n w) (str "(xSet " w " /\\ (pNat " n " /\\ ~ paLT u10000000 (pAdd u400000 " n ")))"))
		(theorem F abp_cdFile ((P L X C class)) (str "abp_codeOk P L X C -> " (hwf "(x_len X)" "X"))
			'(Lsyl (iand (Lsyl (!! seq_materialize s) (Lsyl (bi1i seq_bytes) (Lsyl anl anl))) elf_fileLen) abp_topCodeF))
		# no block's word strictly within the code; where the code lies
		(def F local abp_cdOut ((L Q D class) (dummy b w set)) wff "A. b A. w (pr b w e. L -> ~ (paLT Q w /\\ paLT w (pAdd Q D)))")
		(def F local abp_cdIn ((L X Q D class)) wff
			"(pNat Q /\\ paLT mz D) /\\ ((~ paLT Q u400000 /\\ ~ paLT (x_addr (x_len X)) (pAdd Q D)) /\\ abp_cdOut L Q D)")
		(theorem F abp_cdOutE ((L Q D class) (bound b w set)) "abp_cdOut L Q D -> pr b w e. L -> ~ (paLT Q w /\\ paLT w (pAdd Q D))"
			'(Lsyl (!! eal w) (!! eal b)))
		(theorem F abp_cdAt ((P L X C class) (bound j t q d set))
			"abp_codeOk P L X C -> pr j (pr t (pr q d)) e. C -> (abp_ybMap t /\\ abp_cdIn L X q d) /\\ abp_kBody P L X C j t q d"
			(with-dummies (b s k w y u v)
				'(Lsyl (!! eal d) (Lsyl (!! eal q) (Lsyl (!! eal t) (Lsyl (!! eal j) (Lsyl anr anr)))))))
		(theorem F abp_cdEntC ((C Z Z2 T T2 class) (j d set))
			"T = T2 /\\ Z = Z2 -> (pr j (pr T (pr Z d)) e. C <-> pr j (pr T2 (pr Z2 d)) e. C)" (proof (by congr)))
		(theorem F abp_cdInC ((L X Q Q2 D class)) "Q = Q2 -> (abp_cdIn L X Q D <-> abp_cdIn L X Q2 D)" (proof (by congr)))
		# `abp_cdAt` at types and an address that are sets
		(theorem F abp_cdPos ((P L X C Z T class) (bound j t q d set))
			"abp_codeOk P L X C -> xSet T -> xSet Z -> pr j (pr T (pr Z d)) e. C -> abp_cdIn L X Z d"
			(exps 3 `(!! opsUse t ,(hh 4 2) (!! opsUse q ,(L (hh 4 3) 1)
				(mpbid (Lsyl abp_cdInC anr) ,(snd (fst (app '(!! abp_cdAt j t q d) (L (hh 4 1) 2)
					`(mpbird (Lsyl abp_cdEntC (iand (Lsyl anr anl) anr)) ,(L (hh 4 4) 2))))))))))
		(theorem F abp_cdNext ((P L X C Z T class) (bound j d set))
			"abp_codeOk P L X C -> xSet T -> xSet Z -> E. d pr j (pr T (pr Z d)) e. C -> E. d (pr j (pr T (pr Z d)) e. C /\\ paLT mz d)"
			(exps 2 `(!! eximd d (exp (iand anr ,(snd (fst (app '(!! abp_cdPos j t q d) (hh 4 1) (hh 4 2) (hh 4 3) (hh 4 4)))))))))
		(theorem F abp_cdLtN ((N Z D class))
			"pNat D -> pNat N /\\ ~ paLT u10000000 (pAdd u400000 N) -> pNat Z -> ~ paLT (pAdd u400000 N) (pAdd Z D) -> paLT Z u80000000"
			(proof (by lia :cert ((1 1) (0 1)))))
		(theorem F abp_cdPosNat ((D class)) "paLT mz D -> pNat D" '(sylc abp_csLtNat (La1i pZeroNat) Lid))
		# an address with code after it is below 2^31: the file ends by 0x10000000
		(theorem F abp_cdLt ((P L X C Z T class) (bound j d set))
			"abp_codeOk P L X C -> xSet T -> xSet Z -> E. d pr j (pr T (pr Z d)) e. C -> pNat Z /\\ paLT Z u80000000"
			(let ((in (app '(!! abp_cdPos j t q d) (hh 4 1) (hh 4 2) (hh 4 3) (hh 4 4))))
				(exps 2 (cases '(d)
					`(iand ,(fst (fst in)) ,(app 'abp_cdLtN `(Lsyl abp_cdPosNat ,(snd (fst in))) `(Lsyl anr (Lsyl abp_cdFile ,(hh 4 1))) (fst (fst in)) (snd (fst (snd in)))))))))

		# --The word of a block
		(theorem F abp_cdBl ((P L X C class) (bound b s k w d set))
			"abp_codeOk P L X C -> pr b (pr s k) e. P -> E. w (pr b w e. L /\\ E. d pr k (pr s (pr w d)) e. C)"
			(with-dummies (j t q y u v) '(Lsyl (!! eal k) (Lsyl (!! eal s) (Lsyl (!! eal b) (Lsyl anl anr))))))
		(theorem F abp_cdFun ((P L class) (bound b v w set)) "yb_layout P L -> pr b v e. L -> pr b w e. L -> v = w"
			(with-dummies (e1 w1) '(Lsyl (!! eal w) (Lsyl (!! eal v) (Lsyl (!! eal b) (Lsyl anr anl))))))
		(theorem F abp_cdWC ((C T Z Z2 class) (j set) (bound d set))
			"Z = Z2 -> (E. d pr j (pr T (pr Z d)) e. C <-> E. d pr j (pr T (pr Z2 d)) e. C)" (proof (by congr)))
		(define lc "yb_layout P L /\\ abp_codeOk P L X C")
		(theorem F abp_cdWord ((P L X C class) (bound b w s k d set))
			(str lc " -> pr b w e. L -> pr b (pr s k) e. P -> E. d (pr k (pr s (pr w d)) e. C /\\ paLT mz d) /\\ paLT w u80000000")
			(let ((ex `(mpbid (Lsyl (!! abp_cdWC d) ,(app '(!! abp_cdFun b v w) (fst (L (hh 3 1) 1)) '(Lsyl anl anr) (L (hh 3 2) 1))) (Lsyl anr anr)))
					(cok (snd (L (hh 3 1) 1))))
				(exps 2 (drop (app '(!! abp_cdBl b s k v d) (snd (hh 3 1)) (hh 3 3)) '(v)
					`(iand ,(app '(!! abp_cdNext k d) cok set1 set1 ex) ,(snd (app '(!! abp_cdLt k d) cok set1 set1 ex)))))))
		(theorem F abp_cdWords ((P L X C class) (bound b w s k set))
			(str lc " -> A. b A. w A. s A. k (pr b w e. L -> pr b (pr s k) e. P -> paLT w u80000000)")
			`(!! iald b (!! iald w (!! iald s (!! iald k (exp (exp ,(snd (app '(!! abp_cdWord b w s k d) (hh 3 1) (hh 3 2) (hh 3 3))))))))))
		(theorem F abp_cdArgsE ((W R A N class) (bound i y k set))
			"abp_kArgs W R A N -> pNat N /\\ A. i A. y (pr i y e. A -> E. k (i = ms k /\\ paLT k N))"
			(with-dummies (i1 y1 k1 m1 m2) '(iand (Lsyl anl anl) (Lsyl anl anr))))
		(theorem F abp_cdArgs ((W R A N class) (bound i y set)) "abp_kArgs W R A N -> A. i A. y (pr i y e. A -> pNat i)"
			(let ((e '(!! abp_cdArgsE i y k)))
				`(!! iald i (!! iald y (exp (Lmpd (Lmpd anr (Lsyl (!! eal y) (Lsyl (!! eal i) (Lsyl anr (Lsyl ,e anl)))))
					,(cases '(k) (app '(!! abp_csMsLt i) '(Lsyl anl anr) '(Lsyl anr anr) `(Lsyl anl (Lsyl ,e (Lsyl anl anl)))))))))))

		# --The code `q` of `d` octets of each form of body, jb
		(define hsf "((abp_regs r /\\ (abp_cells k g t /\\ abp_mem (x_len X) k m)) /\\ elf_image k (x_len X) = X)")
		(define ctx (str "((" lc ") /\\ ((pr jb (pr t (pr q d)) e. C /\\ pNat (x_reg r x_rcx)) /\\ " hsf "))"))
		(define goal "abp_siteOk P L (x_len X) X C (elf_state q r k) (yb_state m g jb) q d")
		# the facts in the context CTX /\ FORM
		(define lay '(Lsyl anl (Lsyl anl anl)))
		(define cok '(Lsyl anr (Lsyl anl anl)))
		(define rest '(Lsyl anr anl))
		(define hs (snd rest))
		(define rcx (snd (fst rest)))
		(define info (app '(!! abp_cdAt jb t q d) cok (fst (fst rest))))
		(define tmap (fst (fst info)))
		(define cin (snd (fst info)))
		(define pq (fst (fst cin)))
		(define hw `(Lsyl abp_cdFile ,cok))
		(define feq '(Lsyl anl anr))
		(define form '(Lsyl anr anr))
		(define natS 'abpD_natSet)
		(theorem F abp_cdEnd ((L X Q D class)) "abp_cdIn L X Q D -> pNat (pAdd Q D)"
			'(sylc pAddNat (Lsyl anl anl) (Lsyl abp_cdPosNat (Lsyl anr anl))))
		(define qd-set `(Lsyl ,natS (Lsyl abp_cdEnd ,cin)))

		# read, write and mmap from their sites, as `abp_csLet` takes them
		(theorem F abp_cdRd ((P L N W C class) (bound q r k m g j t x f a n d set) (hr #"abp_readSiteOk P L N W C"))
			(str "E. d (pr j (pr (yb_set t x (yb_bv u40)) (pr (pAdd q (Tb1 u10)) d)) e. C /\\ paLT mz d) /\\ " (hwf "N" "W")
				" -> pNat q /\\ ((pNat x /\\ paLT x u1000) /\\ abp_kCall W q x f a n mz) -> (abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W -> "
				"abp_siteOk P L N W C (elf_state q r k) (yb_state m g (yb_let x (linux_amd64_read f a n) j)) q (Tb1 u10)")
			`(ax_mp hr ,(fold (λ (acc v) `(Lsyl (!! eal ,v) ,acc)) '(!! eal q) '(r k m g j t x f a n))))
		(theorem F abp_cdWr ((P L N W C class) (bound q r k m g j t x f a n d set) (hr #"abp_writeSiteOk P L N W C"))
			(str "E. d (pr j (pr (yb_set t x (yb_bv u40)) (pr (pAdd q (Tb1 u10)) d)) e. C /\\ paLT mz d) /\\ " (hwf "N" "W")
				" -> pNat q /\\ ((pNat x /\\ paLT x u1000) /\\ abp_kCall W q x f a n u1) -> (abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W -> "
				"abp_siteOk P L N W C (elf_state q r k) (yb_state m g (yb_let x (linux_amd64_write f a n) j)) q (Tb1 u10)")
			`(ax_mp hr ,(fold (λ (acc v) `(Lsyl (!! eal ,v) ,acc)) '(!! eal q) '(r k m g j t x f a n))))
		(define (sys-stmt vs f d code)
			(str (hwf "N" "W") " -> pNat q -> pNat x /\\ paLT x u1000 -> E. dd (pr j (pr (yb_set t x v) (pr (pAdd q d) dd)) e. C /\\ paLT mz dd) -> "
				"(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W -> jb = yb_let x f j -> "
				vs "(f = " f " /\\ ((d = " d " /\\ v = yb_bv u40) /\\ " code ")) -> abp_siteOk P L N W C (elf_state q r k) (yb_state m g jb) q d"))
		(define (sys-proof vs site)
			(let ((eqs '(Lsyl anl (Lsyl anr anr))) (c (λ (i) (L (hh 6 i) 1))))
				(exps 5 (cases vs
					`(mpbird (Lsyl abp_csSC (iand (mEqTrd ,(c 6) (Lsyl abp_csLetEq (Lsyl anl anr))) ,(fst eqs)))
						,(app site `(iand (mpbid (Lsyl abp_csNC (iand ,(snd eqs) ,(fst eqs))) ,(c 4)) ,(c 1))
							`(iand ,(c 2) (iand ,(c 3) (Lsyl anr (Lsyl anr anr)))) (c 5)))))))
		(theorem F abp_cdSysR ((P L N W C class) (v d jb f set) (bound q r k m g j t x ff aa nn dd set) (hr #"abp_readSiteOk P L N W C"))
			(sys-stmt "E. ff E. aa E. nn " "linux_amd64_read ff aa nn" "Tb1 u10" "abp_kCall W q x ff aa nn mz")
			(sys-proof '(ff aa nn) '(!! abp_cdRd q r k m g j t x ff aa nn dd hr)))
		(theorem F abp_cdSysW ((P L N W C class) (v d jb f set) (bound q r k m g j t x ff aa nn dd set) (hr #"abp_writeSiteOk P L N W C"))
			(sys-stmt "E. ff E. aa E. nn " "linux_amd64_write ff aa nn" "Tb1 u10" "abp_kCall W q x ff aa nn u1")
			(sys-proof '(ff aa nn) '(!! abp_cdWr q r k m g j t x ff aa nn dd hr)))
		(theorem F abp_cdSysM ((P L N W C class) (q r k m g j t x f v d jb set) (bound nn dd set))
			(sys-stmt "E. nn " "linux_amd64_mmap nn" "Tb1 (Tb0 (Tb1 u4))" "abp_kMmap W q x nn")
			(sys-proof '(nn) '(!! abp_mmapSite dd)))

		# --Each form
		(define (fstmt form) (str ctx " -> " form " -> " goal))
		(define (enext j t z) (str "E. dd pr " j " (pr " t " (pr " z " dd)) e. C"))
		(define let-form (str "jb = yb_let x f j /\\ (((pNat x /\\ paLT x u1000) /\\ abp_kOp P L X q x f t d v) /\\ " (enext "j" "(yb_set t x v)" "(pAdd q d)") ")"))
		(theorem F abp_cdLet ((P L X C class) (v set) (bound jb t q d r k m g x f j dd set)
				(hread #"abp_readSiteOk P L (x_len X) X C") (hwrite #"abp_writeSiteOk P L (x_len X) X C"))
			(fstmt let-form)
			(let* ((xb (fst (fst form)))
					(nx (app '(!! abp_cdNext j dd) cok '(La1i (abp_setSet xSetS (xSetP xSetS xSetS))) qd-set (snd form)))
					(sys (λ (p) (app p hw pq xb nx hs feq))))
				`(exp ,(app '(!! abp_csLet dd b w s kk ff aa nn) hw lay tmap pq xb `(Lsyl (!! abp_cdWords b w s kk) (Lsyl anl anl)) nx hs feq (snd (fst form))
					(sys '(!! abp_cdSysR q r k m g j t x ff aa nn dd hread)) (sys '(!! abp_cdSysW q r k m g j t x ff aa nn dd hwrite))
					(sys '(!! abp_cdSysM nn dd))))))
		(define do-form (str "jb = yb_do f j /\\ (abp_kOp P L X q mz f t d v /\\ " (enext "j" "t" "(pAdd q d)") ")"))
		(theorem F abp_cdDo ((P L X C class) (r k m g f v set) (bound jb t q d j dd set)) (fstmt do-form)
			`(exp ,(app '(!! abp_csDo dd) hw pq (app '(!! abp_cdNext j dd) cok set1 qd-set (snd form)) hs rcx feq (fst form))))

		(theorem F abp_cdSC ((P L N W C A B A2 B2 Q D D2 class))
			#"(A = A2 /\ B = B2) /\ D = D2 -> (abp_siteOk P L N W C A B Q D <-> abp_siteOk P L N W C A2 B2 Q D2)" (proof (by congr)))
		(theorem F abp_cdStC ((M G J J2 class)) #"J = J2 -> yb_state M G J = yb_state M G J2" (proof (by congr)))
		# the goal from the site at the form's body and length
		(define (at-form deq site) `(mpbird (Lsyl abp_csSC (iand ,feq ,deq)) ,site))

		(define d14 "(Tb0 (Tb1 (Tb1 u1)))")
		(define br-form (str "jb = yb_branch c i j /\\ ((d = " d14 " /\\ (abp_kCmpZ X q c /\\ abp_kJe X (pAdd q u8) n)) /\\ (paLT n u80000000 /\\ ("
			(enext "i" "t" "(pAdd q d)") " /\\ " (enext "j" "t" "(pAdd (pAdd q d) n)") ")))"))
		(theorem F abp_cdAddC ((Q D D2 class)) #"D = D2 -> pAdd Q D = pAdd Q D2" (proof (by congr)))
		(theorem F abp_cdAdd2C ((Q D D2 N class)) #"D = D2 -> pAdd (pAdd Q D) N = pAdd (pAdd Q D2) N" (proof (by congr)))
		(theorem F abp_cdBrNat ((Q N class)) (str "pNat Q -> pNat N -> pNat (pAdd Q " d14 ") /\\ pNat (pAdd (pAdd Q " d14 ") N)") (proof (by lia)))
		(theorem F abp_cdWrapLt ((Z class)) #"pNat Z /\ paLT Z u80000000 -> paLT Z word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F abp_cdBrOut ((Q N class)) (str "pNat Q -> pNat N -> ~ paLT (pAdd (pAdd Q " d14 ") N) (pAdd Q " d14 ")") (proof (by lia)))
		(theorem F abp_cdBr ((P L X C class) (r k m g c n set) (bound jb t q d i j dd set)) (fstmt br-form)
			(let* ((deq (fst (fst form))) (lt (fst (snd form))) (arms (snd (snd form)))
					(pn `(Lsyl abp_csLt31 ,lt)) (nats (app 'abp_cdBrNat pq pn))
					(s1 `(Lsyl ,natS ,(fst nats))) (s2 `(Lsyl ,natS ,(snd nats)))
					(e1 `(mpbid (Lsyl (!! abp_cdWC dd) (Lsyl abp_cdAddC ,deq)) ,(fst arms)))
					(e2 `(mpbid (Lsyl (!! abp_cdWC dd) (Lsyl abp_cdAdd2C ,deq)) ,(snd arms)))
					(tgt (app '(!! abp_cdLt j dd) cok set1 s2 e2))
					(wrap `(sylc bkM_wrapId ,(fst tgt) (Lsyl abp_cdWrapLt ,tgt)))
					(out `(mtd ,(app 'abp_cdBrOut pq pn) (La1i anr))))
				`(exp ,(at-form deq (app '(!! abp_branchSite dd)
					`(iand (iand ,(app '(!! abp_cdNext i dd) cok set1 s1 e1) ,(app '(!! abp_cdNext j dd) cok set1 s2 e2)) (iand ,pn ,hw))
					`(iand ,pq (iand ,(snd (fst form)) (iand ,lt (iand ,wrap ,out)))) hs)))))

		# the block's word is not within the code, at the length D2 that the site takes
		(theorem F abp_cdOutC ((Q W D D2 class)) #"D = D2 -> (~ (paLT Q W /\ paLT W (pAdd Q D)) <-> ~ (paLT Q W /\ paLT W (pAdd Q D2)))" (proof (by congr)))
		(define dj "(pAdd (pMul (Tb0 (Tb0 (Tb1 u1))) n) (Tb0 (Tb1 u1)))")
		(define dji "(pAdd (pMul (Tb0 (Tb0 (Tb1 u1))) n) (Tb1 (Tb1 u1)))")
		(define jump-code (str "(abp_kArgs X q a n /\\ (abp_kPush32 X (pAdd q (pMul (Tb0 (Tb0 (Tb1 u1))) n)) w /\\ "
			"abp_kRet X (pAdd (pAdd q (pMul (Tb0 (Tb0 (Tb1 u1))) n)) (Tb1 u2))))"))
		(define ind-code (str "(abp_kPush X q c /\\ (abp_kArgs X (pAdd q (Tb0 (Tb1 u1))) a n /\\ "
			"abp_kRet X (pAdd (pAdd q (Tb0 (Tb1 u1))) (pMul (Tb0 (Tb0 (Tb1 u1))) n))))"))
		(define out (snd (snd cin)))
		# a word of `L` whose block is not in `P` has no bound, but then the jump is undefined
		(theorem F abp_cdTyC ((B T T2 J J2 P class)) #"T = T2 /\ J = J2 -> (pr B (pr T J) e. P <-> pr B (pr T2 J2) e. P)" (proof (by congr)))
		(theorem F abp_cdNoBlock ((P L N W C A Q D class) (m g b a jb set) (bound s j set))
			#"jb = yb_jump b a -> ~ E. s E. j pr b (pr s j) e. P -> abp_siteOk P L N W C A (yb_state m g jb) Q D"
			`(exp (Lsyl (!! abp_siteStuck u) (mtd anr ,(cases '(u)
				`(Lmpd (Lsyl (!! abp_ybJumpE i) (sylc xElL (Lsyl xEq1 (Lsyl abp_cdStC (Lsyl anl anl))) anr)) (La1i (!! eex i
					(Lsyl (!! xPut s (ax_mp abp_sjSetArgs (!! abp_sjTypesC h)) (!! xPut j xSetS
						(mpbird (Lsyl abp_cdTyC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))) (Lsyl anr anr))))))))))
		# the bound names of a jump's site past those of its statement
		(define (fresh n) (map (λ (i) (string->symbol (str "z" (number->string i 10)))) (iota 1 1 (+ n 1))))
		(theorem F abp_cdJump ((P L X C class) (r k m g a n set) (bound jb t q d b w s j dd set))
			(fstmt (str "jb = yb_jump b a /\\ ((pr b w e. L /\\ d = " dj ") /\\ " jump-code ")"))
			(let* ((bw (fst (fst form))) (deq (snd (fst form))) (code (snd form)) (args `(Lsyl (!! abp_cdArgs i y) ,(fst code)))
					(lc1 '(Lsyl anl anl))
					(blocks `(!! iald s (!! iald j (exp ,(fst (app '(!! abp_cdWord b w s j dd) (L lc1 2) (L bw 2) 'anr))))))
					(lt31 (snd (app '(!! abp_cdWord b w s9 j9 dd) (L lc1 1) (L bw 1) 'anr)))
					(far `(mpbid (Lsyl abp_cdOutC ,deq) ,(app '(!! abp_cdOutE b w) out bw))))
				`(exp (casesd
					,(cases '(s9 j9) `(mpbird (Lsyl abp_csSC (iand ,(L feq 1) ,(L deq 1)))
						,(app `(!! abp_jumpSite s j dd z0 i y ,@(fresh 37)) `(iand ,(L hw 1) (iand ,blocks (iand ,lt31 ,(L far 1)))) `(iand ,(L pq 1) ,(L code 1)) (L hs 1) (L args 1))))
					(exp ,(app '(!! abp_cdNoBlock s9 j9) (L feq 1) 'anr))))))
		(theorem F abp_cdInd ((P L X C class) (r k m g c a n set) (bound jb t q d set))
			(fstmt (str "jb = yb_jumpInd c a /\\ (d = " dji " /\\ " ind-code ")"))
			(let* ((deq (fst form)) (code (snd form)) (args `(Lsyl (!! abp_cdArgs i y) ,(fst (snd code))))
					(word (app '(!! abp_cdWord b w s j dd) (L '(Lsyl anl anl) 2) '(Lsyl anr anl) 'anr))
					(far `(mpbid (Lsyl abp_cdOutC ,(L deq 2)) ,(app '(!! abp_cdOutE b w) (L out 2) '(Lsyl anr anl))))
					(blocks `(!! iald b (!! iald w (!! iald s (!! iald j (exp (exp (iand ,(fst word) (iand ,(snd word) ,far))))))))))
				`(exp ,(at-form deq (app `(!! abp_jumpIndSite b w s j dd z0 i y ,@(fresh 39)) `(iand ,hw ,blocks) `(iand ,pq ,code) hs args)))))
		(theorem F abp_cdExit ((P L X C class) (r k m g c set) (bound jb t q d set))
			(fstmt "jb = linux_amd64_exit c /\\ (d = Tb0 (Tb0 (Tb1 u1)) /\\ abp_kExit X q c)")
			`(exp ,(at-form (fst form) (app 'abp_exitSite hw `(iand ,pq ,(snd form)) hs))))

		# --Every body, and the 2 kinds of start
		(define (lf vs lem) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 ,lem) vs)))
		(theorem F abp_cdBody ((P L X C class) (bound r k m g jb t q d set)
				(hread #"abp_readSiteOk P L (x_len X) X C") (hwrite #"abp_writeSiteOk P L (x_len X) X C"))
			(str ctx " -> abp_kBody P L X C jb t q d -> " goal)
			`(eord
				(eord (eord ,(lf '(x f j v) '(!! abp_cdLet jb t q d r k m g x f j dd hread hwrite)) ,(lf '(f j v) '(!! abp_cdDo jb t q d j dd)))
					,(lf '(c i j n) '(!! abp_cdBr jb t q d i j dd)))
				(eord (eord ,(lf '(b a n w) '(!! abp_cdJump jb t q d b w s j dd)) ,(lf '(c a n) '(!! abp_cdInd jb t q d)))
					,(lf '(c) '(!! abp_cdExit jb t q d)))))
		(theorem F abp_cdRcx ((A class) (bound q r k set)) #"abp_rcx A -> A = elf_state q r k -> pNat (x_reg r x_rcx)"
			'(Lsyl (!! eal k) (Lsyl (!! eal r) (!! eal q))))
		(theorem F abp_cdStart ((P L X C class) (a b set) (bound q d set)
				(hread #"abp_readSiteOk P L (x_len X) X C") (hwrite #"abp_writeSiteOk P L (x_len X) X C"))
			(str "(" lc ") /\\ abp_rcx a -> abp_at (x_len X) X C a b q d -> abp_siteOk P L (x_len X) X C a b q d")
			(let* ((g '(Lsyl anl anl)) (st '(Lsyl anl (Lsyl anl anr))) (img '(Lsyl anl (Lsyl anr (Lsyl anl anr))))
					(ent '(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anr))))) (mem '(Lsyl anr anr))
					(rc (app '(!! abp_cdRcx q r k) '(Lsyl anr anl) (fst st))))
				(cases '(r k m g j t)
					`(mpbird (Lsyl abp_cdSC (iand ,st (La1i mEqId)))
						,(app '(!! abp_cdBody r k m g j t q d hread hwrite) `(iand ,g (iand (iand ,ent ,rc) (iand ,mem ,img)))
							(snd (app '(!! abp_cdAt j t q d) (snd g) ent)))))))
		(theorem F abp_cdPro ((P L X C class)) #"abp_codeOk P L X C -> abp_kPro X elf_entry"
			(with-dummies (b s k w d j t q y u v) '(Lsyl anr (Lsyl anl anl))))
		(theorem F abp_cdEntry ((Q class)) #"Q = elf_entry -> pNat Q" (proof (by lia)))
		(theorem F abp_cdProC ((W P P2 class)) #"P = P2 -> (abp_kPro W P <-> abp_kPro W P2)" (proof (by congr)))
		(theorem F abp_cdPreE ((N W C A B Q D class) (bound r k j e set))
			#"abp_pre N W C A B Q D -> (Q = elf_entry /\ D = Tb0 (Tb1 u2)) /\ E. r E. k E. j E. e (((A = elf_state Q r k /\ B = yb_state mz mz j) /\ (elf_image k N = W /\ pr j (pr mz (pr (pAdd Q D) e)) e. C)) /\ abp_mem N k mz)"
			'Lid)
		(theorem F abp_cdPre ((P L X C class) (a b q d set))
			(str lc " -> abp_pre (x_len X) X C a b q d -> abp_siteOk P L (x_len X) X C a b q d")
			(let* ((e '(Lsyl (!! abp_cdPreE r k j dd) anr)) (cok '(Lsyl anr (Lsyl anl anl))) (qeq (L (fst (fst e)) 1)) (deq (L (snd (fst e)) 1))
					(st (fst (fst 'anr))) (img (fst (snd (fst 'anr)))) (ent (snd (snd (fst 'anr)))) (mem (snd 'anr))
					(pq `(Lsyl abp_cdEntry ,qeq))
					(zs `(Lsyl ,natS (sylc pAddNat ,pq (La1i ,(bkM-nat 10)))))
					(nx (app '(!! abp_cdNext j dd) cok '(La1i abp_mzSet) zs
						`(mpbid (Lsyl (!! abp_cdWC dd) (Lsyl abp_cdAddC ,deq)) (Lsyl (!! iex dd) ,ent)))))
				`(exp ,(drop (snd e) '(r k j dd)
					`(mpbird (Lsyl abp_cdSC (iand ,st ,deq))
						,(app '(!! abp_proSite dd) `(iand ,nx (Lsyl anl (Lsyl abp_cdFile ,cok)))
							`(iand (iand ,pq (mpbird (Lsyl abp_cdProC ,qeq) (Lsyl abp_cdPro ,cok))) (iand ,mem ,img))))))))
		(theorem F pub abp_codeSites ((P L X C class)
				(hread #"abp_readSiteOk P L (x_len X) X C") (hwrite #"abp_writeSiteOk P L (x_len X) X C"))
			(str lc " -> abp_sitesOk P L (x_len X) X C")
			'(!! iald a (!! iald b (!! iald q (!! iald d (exp (Lmpd (Lsyl anl anr) (eord
				(Lsyl (!! abp_cdStart q d hread hwrite) (iand anl (Lsyl anr anr)))
				(Lsyl abp_cdPre anl)))))))))
		(theorem F pub abp_codeOp ((P L X C class)
				(hread #"abp_readSiteOk P L (x_len X) X C") (hwrite #"abp_writeSiteOk P L (x_len X) X C"))
			(str lc " -> abp_opOk P L (x_len X) X C")
			'(Lsyl abp_opSim (abp_codeSites hread hwrite)))))
