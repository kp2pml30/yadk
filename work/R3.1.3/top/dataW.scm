(define-library (R3.1.3 top dataW)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top dataD) F) R3.1.3/top/dataD:)
		(prefix (only (R3.1.3 top dataA) F) R3.1.3/top/dataA:)
		(prefix (only (R3.1.3 top heap) F) R3.1.3/top/heap:)
		(prefix (only (R3.1.3 stage R3.1.2 fe sim) F) R3.1.3/stage/R3.1.2/fe/sim:)
		(only (R3.1.3 fe mem) fem-app)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-unfold)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth))
	(export F r34w-nat r34w-set r34w-fl r34w-h r34w-isn r34w-ne r34w-range r34w-ms r34w-hn r34w-dn r34w-item r34w-heq r34w-put r34w-frame r34w-sat r34w-conj r34w-atPf r34w-bankPf r34w-cell r34w-cellPf r34w-hvZ r34w-lst r34w-nth r34w-els r34w-entC r34w-dc r34w-g r34w-rPK r34w-rH12 r34w-rWB r34w-rPN r34w-rFI r34w-rowPf r34w-rowZ)
	(begin
		(define F (unit "R3.1.3/top/dataW"))
		(import-unit F R3.1.3/top/dataD:F)
		(import-unit F R3.1.3/top/dataA:F)
		(import-unit F R3.1.3/top/heap:F)
		(import-unit F R3.1.3/stage/R3.1.2/fe/sim:F)
		# Value `x` at index `i`: `K` when `i` is in `A`, else `L`
		(def F r34w_sel ((A K L class) (i x set)) wff #"(i ec. A /\ x = K) \/ (~ i ec. A /\ x = L)")
		# Table over the naturals with values `r34w_sel A K L`
		(def F r34w_tab ((A K L class) (dummy i t v set)) class
			#"{t | E. i E. v (zOp i v t /\ finiteNat i /\ finiteNat v /\ r34w_sel A K L i v)}")
		(theorem F r34w_tabAt ((A K L class) (t set) (bound i v set))
			#"t ec. r34w_tab A K L <-> E. i E. v (zOp i v t /\ finiteNat i /\ finiteNat v /\ r34w_sel A K L i v)"
			'(!! mBeta aux1 @ !! exeqd i @ !! exeqd v @ aneq1d @ aneq1d @ aneq1d opOut))
		(theorem F r34w_selCong ((A K L class) (i j x v set))
			#"i =s j -> x =s v -> (r34w_sel A K L i x <-> r34w_sel A K L j v)"
			'(exp @ oreqd
				(aneqd (Lsyl (ibid ax_8b (Lsyl ax_8b eqcom)) anl) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))
				(aneqd (noteqd @ Lsyl (ibid ax_8b (Lsyl ax_8b eqcom)) anl)
					(Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))))
		(theorem F r34w_selFun ((A K L class) (i x v set))
			#"r34w_sel A K L i x -> r34w_sel A K L i v -> x =s v"
			'(eori (eord (exp @ sylib mSetEq @ mEqTrd anlr (Lsyl Teqcom anrr)) (exp @ sylc absurd anrl anll))
				(eord (exp @ sylc absurd anll anrl) (exp @ sylib mSetEq @ mEqTrd anlr (Lsyl Teqcom anrr)))))
		(theorem F r34w_tabBound
			((bound t set) (G (wff t)) (A K L class) (O P Q set) (o #"G -> zOmega O")
				(p #"G -> iPowerBound O P") (q #"G -> iPowerBound P Q"))
			#"G -> t ec. r34w_tab A K L -> t es. Q"
			'(syl5 (bi1i r34w_tabAt) @ Lcom12 @ !! eex i @ !! eex v @ Lcom12 @ exp @ Lmpd (Lsyl an3l anr)
				@ bsOp (Lsyl p anl) (Lsyl q anl)
				(mpbird (Lsyl (!! omegaFinite i) (Lsyl o anl)) (Lsyl anllr anr))
				(mpbird (Lsyl (!! omegaFinite v) (Lsyl o anl)) (Lsyl anlr anr))))
		(theorem F r34w_tabSet ((A K L class) (bound s set)) #"E. s s = r34w_tab A K L"
			'(!! eex O
				(!! eex P
					(!! eex Q (exp @ exp @ Lsyl (!! bsSep s t) @ !! iald t @ r34w_tabBound anr anlr anll)
						(!! powerBound Q)) (!! powerBound P)) (!! omegaExists O)))
		(theorem F r34w_tabIn ((A K L class) (s i u t set))
			#"s = r34w_tab A K L -> zOp i u t -> t es. s -> finiteNat u /\ r34w_sel A K L i u"
			'(exp @ exp @ Lmpd (Lsyl (bi1i r34w_tabAt) @ mpbid (Lsyl bCEval anll) (sylibr mMember anr)) @
				Lcom12 @ !! eex j @ !! eex w @ Lcom12 @ exp @ iand
				(mpbird (Lsyl finiteCEq @ Lsyl anr @ sylc opInject (Lsyl anlr anl) (Lsyl an3l anr))
					(Lsyl anlr anr))
				(mpbird
					(sylc r34w_selCong (Lsyl anl @ sylc opInject (Lsyl anlr anl) (Lsyl an3l anr))
						(Lsyl anr @ sylc opInject (Lsyl anlr anl) (Lsyl an3l anr))) (Lsyl anr anr))))
		(theorem F r34w_tabRead ((A K L class) (bound i x set) (s set))
			#"s = r34w_tab A K L -> finiteNat i -> finiteNat x -> r34w_sel A K L i x -> state_at s i x"
			'(exp @ exp @ exp @ iand
				(!! opsUse t (La1i orderedPairExists) @ Lsyl (!! iex t) @ iand anr @ sylib mMember @
					mpbird (Lsyl bCEval (Lsyl an3l anl)) @ sylibr r34w_tabAt @ Lsyl (!! iex i) @ Lsyl
					(!! iex x) @ iand (iand (iand anr (Lsyl anllr anl)) (Lsyl anlr anl)) (Lsyl anr anl))
				(!! iald u @ exp @ Lmpd anr @ Lcom12 @ !! eex t @ Lcom12 @ exp @ sylc r34w_selFun
					(Lsyl anr @ Lmpd anrr @ sylc r34w_tabIn (Lsyl (Lsyl an3l anl) anl) anrl)
					(Lsyl (Lsyl anr anl) anl))))
		(define (r34w-nat e)
			(mm1-lazy
				(let ((%m4 e))
					(cond
						((and (mm1-pair? %m4) (mm1-equal? (car %m4) 'mz) (mm1-null? (cdr %m4)))
							(tac-return 'pZeroNat))
						((and (mm1-pair? %m4) (mm1-equal? (car %m4) 'cz) (mm1-null? (cdr %m4)))
							(tac-return 'pZeroNat))
						((and (mm1-pair? %m4) (mm1-equal? (car %m4) 'ms) (mm1-pair? (cdr %m4))
								(mm1-null? (cdr (cdr %m4))))
							(let* ((a (car (cdr %m4))))
								(tac-bind (r34w-nat a) (lambda (%v6) (tac-return (list 'pSuccNat %v6))))))
						((and (mm1-pair? %m4) (mm1-equal? (car %m4) 'cS) (mm1-pair? (cdr %m4))
								(mm1-null? (cdr (cdr %m4))))
							(let* ((a (car (cdr %m4))))
								(tac-bind (r34w-nat a) (lambda (%v7) (tac-return (list 'pSuccNat %v7))))))
						(#true (tac-bind (ws-unfold e) (lambda (%v8) (r34w-nat %v8))))
						(else (mm1-error "match: no arm matches" %m4))))))
		(define (r34w-set e)
			(mm1-lazy
				(if (mm1-atom? e) (tac-return (list '! 'ir_setIsSet e))
					(let ((%m14 e))
						(cond
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'mz) (mm1-null? (cdr %m14)))
								(tac-return 'ir_czIsSet))
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'cz) (mm1-null? (cdr %m14)))
								(tac-return 'ir_czIsSet))
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'ms) (mm1-pair? (cdr %m14)) (mm1-null? (cdr (cdr %m14))))
								(tac-bind (r34w-nat e) (lambda (%v16) (tac-return (list 'ws_natSet %v16)))))
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'cS) (mm1-pair? (cdr %m14)) (mm1-null? (cdr (cdr %m14))))
								(tac-bind (r34w-nat e) (lambda (%v17) (tac-return (list 'ws_natSet %v17)))))
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'ir_pair) (mm1-pair? (cdr %m14)) (mm1-pair? (cdr (cdr %m14))) (mm1-null? (cdr (cdr (cdr %m14)))))
								(let* ((a (car (cdr %m14))) (b (car (cdr (cdr %m14))))) (tac-bind (r34w-set a) (lambda (%v18) (tac-bind (r34w-set b) (lambda (%v19) (tac-return (list 'ir_pairIsSet %v18 %v19))))))))
							(#true (tac-bind (ws-unfold e) (lambda (%v20) (r34w-set %v20))))
							(else (mm1-error "match: no arm matches" %m14)))))))
		(define (r34w-fl n) (if (= n 1) 'anl (list 'Lsyl 'anl (r34w-fl (- n 1)))))
		(define (r34w-h n k)
			(if (= k 1) (r34w-fl (- n 1)) (if (= k n) 'anr (list 'Lsyl 'anr (r34w-fl (- n k))))))
		(theorem F r34w_inAb ((y set) (bound z set) (p (wff z))) #"y ec. {z | p} <-> A. z (z =s y -> p)"
			'(bitr ax_clab (!! mEval w @ !! aleqd z @ imeq1d eqeq2)))
		(theorem F r34w_v64 ((P K class) (bound t x set) (h #"paLT K word_mod64"))
			#"t = ir_tWord ir_w64 -> finiteNat x -> x = K -> ir_val word_V P t x"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(exp @ exp @ orld @ orld @ orld @ orrd @ iand anll @ sylibr word_W64 @ iand anlr @ mpbird
					(Lsyl word_ltCongL anr) (La1i h))))
		# The end block `mz` is a block of every program `fe_prog M`
		(theorem F r34w_vEnd ((M class) (bound t x set))
			#"t = ir_tCode fe_S0 -> finiteNat x -> x = mz -> ir_val word_V (fe_prog M) t x"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind (r34w-set '(fe_S0))
						(lambda (%u21)
							(tac-return
								`(exp @ exp @ !! opsUse s (La1i ,%u21) @ orld @ orld @ orrd @ Lsyl (!! iex s) @ iand (mEqTrd an3l @ sylc ir_pairEq (La1i mEqId) (Lsyl Teqcom anr)) (Lmpd (Lsyl fev_blkSub @ Lsyl fev_subRoot @ orld @ orld @ orrd anlr) @ !! eximd b @ exp @ mpbid (sem_celA @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (Lsyl Teqcom (Lsyl anr anl)) (La1i mEqId)) anr))))))))
		(theorem F r34w_hv
			((P E A K L class) (bound t i x set) (hk #"pNat K") (hl #"pNat L")
				(vk #"t = E -> finiteNat x -> x = K -> ir_val word_V P t x")
				(vl #"t = E -> finiteNat x -> x = L -> ir_val word_V P t x"))
			#"t = E -> finiteNat i -> E. x (finiteNat x /\ r34w_sel A K L i x /\ ir_val word_V P t x)"
			'(exp @ casesda
				(Lmpd (La1i hk) @ !! eximd x @ exp @ iand
					(iand (Lsyl anl anr) (orld @ iand (Lsyl anr anl) (Lsyl anr anr)))
					(Lmpd (Lsyl anr anr) (sylc vk (Lsyl anll anl) (Lsyl anl anr))))
				(Lmpd (La1i hl) @ !! eximd x @ exp @ iand
					(iand (Lsyl anl anr) (orrd @ iand (Lsyl anr anl) (Lsyl anr anr)))
					(Lmpd (Lsyl anr anr) (sylc vl (Lsyl anll anl) (Lsyl anl anr))))))
		# Bank `d` holds table `m` at handle `H`
		(def F r34w_at ((d set) (H class) (m set) (dummy h set)) wff #"E. h (h = H /\ state_at d h m)")
		(theorem F r34w_cellsG
			((G wff) (P H E A K L class) (bound t i x m set) (g d w set)
				(hv
					#"G -> t = E -> finiteNat i -> E. x (finiteNat x /\ r34w_sel A K L i x /\ ir_val word_V P t x)"))
			#"G /\ zOp g d w -> r34w_at d H m -> m = r34w_tab A K L -> ir_isSet E -> fe_cells word_V P H E w"
			`(exp @ exp @ exp @ Lmpd (Lsyl anr anll) @ Lcom12 @ !! eex h @ Lcom12 @ exp @ !! opsUse t
				(Lsyl anr anl) @ Lsyl (!! iex h) @ Lsyl (!! iex t) @ iand (iand (Lsyl anrl anl) anr) @ !!
				iald i @ exp @ Lmpd
				(Lmpd (Lsyl anl (sylib word_W64 anr))
					(Lmpd (Lsyl anr anl) (Lsyl hv (Lsyl anl (Lsyl an3l ,(r34w-fl 3)))))) @ !! eximd x @
				exp @ iand
				(Lsyl (!! table_cellIntro m) @ iand
					(sylc table_bankFrom (Lsyl anr (Lsyl an3l ,(r34w-fl 4))) (Lsyl anrr ,(r34w-fl 3)))
					(Lmpd (Lsyl anlr anr) @ Lmpd (Lsyl anll anr) @ sylc r34w_tabRead
						(Lsyl anlr ,(r34w-fl 4)) (Lsyl anl (sylib word_W64 (Lsyl anr anl)))))
				(Lsyl anr anr)))
		# Indices below `B`
		(def F r34w_lt ((B class) (dummy y set)) class #"{y | paLT y B}")
		(theorem F r34w_hvZ64 ((P class) (bound t i x set))
			#"t = ir_tWord ir_w64 -> finiteNat i -> E. x (finiteNat x /\ r34w_sel (r34w_lt mz) mz mz i x /\ ir_val word_V P t x)"
			'(r34w_hv pZeroNat pZeroNat (r34w_v64 wasm_zeroLt64) (r34w_v64 wasm_zeroLt64)))
		(theorem F r34w_hvZC ((M class) (bound t i x set))
			#"t = ir_tCode fe_S0 -> finiteNat i -> E. x (finiteNat x /\ r34w_sel (r34w_lt mz) mz mz i x /\ ir_val word_V (fe_prog M) t x)"
			'(r34w_hv pZeroNat pZeroNat r34w_vEnd r34w_vEnd))
		(theorem F r34w_ltAt ((B class) (i set)) #"i ec. r34w_lt B <-> paLT i B"
			'(!! mBeta aux1 @ Lsyl word_ltCongL (bi2i mSetEq)))
		# The budget table: the 64-bit budget at cell 0, zero elsewhere
		(theorem F r34w_hvBT ((M B class) (bound t i x set))
			#"ws_w64 B -> t = ir_tWord ir_w64 -> finiteNat i -> E. x (finiteNat x /\ r34w_sel (r34w_lt (ms mz)) (fe_set B) mz i x /\ ir_val word_V (fe_prog M) t x)"
			(mm1-proof
				(let*
					((W64 '(mpbird (Lsyl r34v_w64Eq (Lsyl fg_setId (Lsyl ws_natSet (Lsyl anl an3l)))) an3l)))
					(refine
						`(exp
							(exp
								(casesda (Lmpd (Lsyl anl ,W64) (!! eximd x (exp (iand (iand (Lsyl anl anr) (orld (iand (sylibr r34w_ltAt (Lsyl anr anl)) (Lsyl anr anr)))) (mpbird (Lsyl bkS_valW64 (Lsyl anllr anl)) (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl anr (Lsyl ,W64 anl))))))))) (Lmpd (La1i pZeroNat) (!! eximd x (exp (iand (iand (Lsyl anl anr) (orrd (iand (mtd (Lsyl anr anl) (La1i (bi1i r34w_ltAt))) (Lsyl anr anr)))) (mpbird (Lsyl bkS_valW64 (Lsyl anllr anl)) (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i wasm_zeroLt64)))))))))))))))
		(theorem F r34w_budVal ((B class) (i x set))
			#"ws_w64 B -> finiteNat x /\ r34w_sel (r34w_lt (ms mz)) (fe_set B) mz i x -> i = cz -> wNum word_V c64 B x"
			(mm1-proof
				(let* ((XB '(mEqTrd anrr (Lsyl fg_setId (Lsyl ws_natSet (Lsyl anl an3l))))))
					(refine
						`(exp
							(exp
								(Lmpd (Lsyl anr anlr) (eord (exp (sylibr word_Num64 (iand (iand (Lsyl anl anllr) (mpbird (Lsyl word_ltCongL ,XB) (Lsyl anr an3l))) ,XB))) (exp (sylc absurd anrl (sylibr r34w_ltAt (mpbird (Lsyl word_ltCongL anlr) (La1i (ordLtSuccSelf pZeroNat))))))))))))))
		(theorem F r34w_budget ((B class) (bound b set) (g d w set))
			#"ws_w64 B -> zOp g d w -> r34w_at d fe_hBT b -> b = r34w_tab (r34w_lt (ms mz)) (fe_set B) mz -> fe_budget word_V B w"
			(with-dummies (aux1)
				`(exp @ exp @ exp @ Lmpd anlr @ Lcom12 @ !! eex h @ Lcom12 @ exp @ !! opsUse i
					(La1i ir_czIsSet) @ Lsyl (!! iex h) @ Lsyl (!! iex i) @ iand (iand (Lsyl anrl anl) anr) @
					!! iald x @ exp @ Lmpd anr @ Lcom12 @ !! eex u @ Lcom12 @ exp @ Lmpd
					(Lsyl anl @ mpbid
						(Lsyl state_atCongG @ sylc frameAtUnique
							(mpbid (Lsyl frameTabBank (Lsyl anllr ,(r34w-fl 4))) anrl)
							(Lsyl anrr ,(r34w-fl 3))) anrr) @ Lcom12 @ !! eex p @ Lcom12 @ exp @ Lmpd
					(Lsyl anr ,(r34w-fl 3)) @ Lmpd (Lmpd anrr @ sylc r34w_tabIn (Lsyl anr ,(r34w-fl 5)) anrl)
					@ Lsyl r34w_budVal (Lsyl an3l ,(r34w-fl 5)))))
		# The instance tables at their handles: stack `o`, budget `b`, all others `z`
		(def F r34w_bankP ((d z o b set)) wff
			#"r34w_at d fe_hOS o /\ r34w_at d fe_hK z /\ r34w_at d fe_hN z /\ r34w_at d fe_hB z /\ r34w_at d fe_hF z /\ r34w_at d fe_hU z /\ r34w_at d fe_hC1 z /\ r34w_at d fe_hC2 z /\ r34w_at d fe_hBT b")
		(def F r34w_bankE ((z o b set) (dummy d set)) wff #"E. d r34w_bankP d z o b")
		(theorem F r34w_neS ((A B class) (a b set)) #"~ A = B -> a = A -> b = B -> ~ a =s b"
			'(exp @ exp @ mtd anll @ exp @ mEqTrd (Lsyl Teqcom (Lsyl anlr anl)) @ mEqTrd (sylibr mSetEq anr)
				(Lsyl anr anl)))
		(define (r34w-isn k) (if (= k 0) 'ir_czIsSet (list 'ir_sIsSet (r34w-isn (- k 1)))))
		(define (r34w-ne i j)
			(if (< i j)
				(if (= i 0) 'ir_czNeS
					(list 'ir_sNe (r34w-isn (- i 1)) (r34w-isn (- j 1)) (r34w-ne (- i 1) (- j 1))))
				(list 'mt 'ir_eqcom (r34w-ne j i))))
		(define (r34w-range a b) (if (< a b) (cons a (r34w-range (+ a 1) b)) '()))
		(define r34w-ms '(o z z z z z z z b))
		(define (r34w-hn k) (string->symbol (string-append "wh" (mm1-string k))))
		(define (r34w-dn k) (string->symbol (string-append "wd" (mm1-string k))))
		(define (r34w-item k) (if (= k 19) 'anr (list 'Lsyl 'anr (r34w-fl (- 19 k)))))
		(define (r34w-heq k) (r34w-item (+ k 1)))
		(define (r34w-put n) (r34w-item (+ 10 n)))
		(define (r34w-frame k n acc)
			(if (> n 9) acc
				(r34w-frame k (+ n 1)
					(list 'mpbird
						(list 'sylc 'graph_putFrame (r34w-put n)
							(list 'sylc (list 'r34w_neS (r34w-ne k (- n 1))) (r34w-heq k) (r34w-heq (- n 1))))
						acc))))
		(define (r34w-sat k) (r34w-frame k (+ k 2) (list 'Lsyl 'graph_putAt (r34w-put (+ k 1)))))
		(define (r34w-conj l) (foldl (cdr l) (car l) (lambda (a x) (list 'iand a x))))
		(define (r34w-atPf k) (list 'Lsyl (list '!! 'iex (r34w-hn k)) (list 'iand (r34w-heq k) (r34w-sat k))))
		(define (r34w-bankPf)
			(define body (list 'Lsyl (list '!! 'iex (r34w-dn 9)) (r34w-conj (map r34w-atPf (r34w-range 0 9)))))
			(define puts
				(foldl (r34w-range 0 9) body
					(lambda (acc i)
						(begin (define n (- 9 i))
							(list '!! 'opsUse (r34w-dn n)
								(list 'La1i (list '! 'graph_putExists (r34w-dn (- n 1)) (r34w-hn (- n 1)) (nth (- n 1) r34w-ms) (r34w-dn n)))
								acc))))) (define d0 (list '!! 'opsUse (r34w-dn 0) '(La1i emptySet) puts))
			(list 'ax_mp 'tru
				(foldl (r34w-range 0 9) d0
					(lambda (acc i)
						(begin (define k (- 8 i)) (list '!! 'opsUse (r34w-hn k) (list 'La1i (r34w-isn k)) acc))))))
		(define (r34w-cell k) (if (= k 0) (r34w-fl 8) (if (= k 8) 'anr (list 'Lsyl 'anr (r34w-fl (- 8 k))))))
		(theorem F r34w_bank ((z o b set)) #"r34w_bankE z o b"
			(r34w-bankPf))
		(define (r34w-cellPf k hv E m)
			(mm1-lazy
				(tac-bind (tac-bind (r34w-set E) (lambda (%v25) (tac-return (list 'La1i %v25))))
					(lambda (%v26)
						(tac-return
							(list 'Lmpd %v26
								(list 'Lmpd m (list 'sylc (list 'r34w_cellsG hv) 'an4l (list 'Lsyl (r34w-cell k) 'an3lr)))))))))
		(define (r34w-hvZ th) (list 'La1i th))
		# The stack argument is a 64-bit word when the stack table holds it
		(theorem F r34w_argW64 ((M Args class) (i set))
			#"fg_stk (ws_params (fe_fn M mz)) Args /\ ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> finiteNat i -> paLT i (ws_len Args) -> ws_w64 (r34_arg M Args)"
			'(exp @ exp @ Lmpd
				(Lmpd (sylc r34_spCases (Lsyl anl anll) (Lsyl anr anll)) @ eord
					(exp @ sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anlr anl)))
						(mpbid (Lsyl ordLtCongR anr) (Lsyl anr anl))) (exp anr)) @ sylc r34_argW
				(Lsyl anl anll) (Lsyl anr anll)))
		(theorem F r34w_argNat ((M Args class) (i set))
			#"fg_stk (ws_params (fe_fn M mz)) Args /\ ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> finiteNat i -> paLT i (ws_len Args) -> pNat (r34_arg M Args)"
			'(exp @ exp @ Lsyl anl @ Lmpd anr @ Lmpd anlr @ Lsyl r34w_argW64 anll))
		(theorem F r34w_hvOS ((M Args class) (bound t i x set))
			#"fg_stk (ws_params (fe_fn M mz)) Args /\ ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> t = ir_tWord ir_w64 -> finiteNat i -> E. x (finiteNat x /\ r34w_sel (r34w_lt (ws_len Args)) (r34_arg M Args) mz i x /\ ir_val word_V (fe_prog M) t x)"
			(mm1-proof
				(let* ((W64 '(Lmpd anr (Lmpd anlr (Lsyl r34w_argW64 an3l)))))
					(refine
						`(exp
							(exp
								(casesda (Lmpd (Lsyl anl ,W64) (!! eximd x (exp (iand (iand (Lsyl anl anr) (orld (iand (sylibr r34w_ltAt (Lsyl anr anl)) (Lsyl anr anr)))) (mpbird (Lsyl bkS_valW64 (Lsyl anllr anl)) (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl anr (Lsyl ,W64 anl))))))))) (Lmpd (La1i pZeroNat) (!! eximd x (exp (iand (iand (Lsyl anl anr) (orrd (iand (mtd (Lsyl anr anl) (La1i (bi1i r34w_ltAt))) (Lsyl anr anr)))) (mpbird (Lsyl bkS_valW64 (Lsyl anllr anl)) (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (La1i wasm_zeroLt64)))))))))))))))
		(theorem F r34w_world
			((G wff) (M Args B class) (bound t i x z o b set) (g d w set)
				(hos
					#"G -> t = ir_tWord ir_w64 -> finiteNat i -> E. x (finiteNat x /\ r34w_sel (r34w_lt (ws_len Args)) (r34_arg M Args) mz i x /\ ir_val word_V (fe_prog M) t x)")
				(hbt
					#"G -> t = ir_tWord ir_w64 -> finiteNat i -> E. x (finiteNat x /\ r34w_sel (r34w_lt (ms mz)) (fe_set B) mz i x /\ ir_val word_V (fe_prog M) t x)")
				(hb #"G -> ws_w64 B"))
			#"G -> zOp g d w -> r34w_bankP d z o b -> z = r34w_tab (r34w_lt mz) mz mz -> o = r34w_tab (r34w_lt (ws_len Args)) (r34_arg M Args) mz -> b = r34w_tab (r34w_lt (ms mz)) (fe_set B) mz -> fe_world word_V (fe_prog M) B w"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
					(tac-bind (r34w-cellPf 0 'hos '(ir_tWord (ir_w64)) 'anlr)
						(lambda (%u27)
							(tac-bind (r34w-cellPf 1 (r34w-hvZ 'r34w_hvZ64) '(ir_tWord (ir_w64)) 'anllr)
								(lambda (%u28) (tac-bind (r34w-cellPf 2 (r34w-hvZ 'r34w_hvZ64) '(ir_tWord (ir_w64)) 'anllr) (lambda (%u29) (tac-bind (r34w-cellPf 3 (r34w-hvZ 'r34w_hvZ64) '(ir_tWord (ir_w64)) 'anllr) (lambda (%u30) (tac-bind (r34w-cellPf 4 (r34w-hvZ 'r34w_hvZ64) '(ir_tWord (ir_w64)) 'anllr) (lambda (%u31) (tac-bind (r34w-cellPf 5 (r34w-hvZ 'r34w_hvZ64) '(ir_tWord (ir_w64)) 'anllr) (lambda (%u32) (tac-bind (r34w-cellPf 6 (r34w-hvZ 'r34w_hvZC) '(ir_tCode (fe_S0)) 'anllr) (lambda (%u33) (tac-bind (r34w-cellPf 7 (r34w-hvZ 'r34w_hvZC) '(ir_tCode (fe_S0)) 'anllr) (lambda (%u34) (tac-bind (r34w-cellPf 8 'hbt '(ir_tWord (ir_w64)) 'anr) (lambda (%u35) (tac-return `(exp @ exp @ exp @ exp @ exp @ iand (iand (iand (iand (iand (iand (iand (iand (iand ,%u27 ,%u28) ,%u29) ,%u30) ,%u31) ,%u32) ,%u33) ,%u34) ,%u35) (Lmpd anr @ Lmpd (Lsyl ,(r34w-cell 8) an3lr) @ Lmpd (Lsyl anr an4l) @ Lsyl r34w_budget (Lsyl hb an5l)))))))))))))))))))))))))
		# A declared cell of a bank table is a cell of the world
		(theorem F r34w_tc2 ((H A K L class) (g d w h set) (bound m i x set))
			#"zOp g d w -> r34w_at d H m -> h = H -> m = r34w_tab A K L -> finiteNat i -> finiteNat x -> r34w_sel A K L i x -> table_cell w h i x"
			(let* ((D (lambda (k) (list 'Lsyl (r34w-h 7 k) 'anl))))
				`(exp
					(exp
						(exp
							(exp (exp (exp (Lmpd ,(r34w-h 7 2) (Lcom12 (!! eex h2 (Lcom12 (exp (Lsyl (!! table_cellIntro m) (iand (sylc table_bankFrom ,(D 1) (mpbid (Lsyl state_atCongH (sylib mSetEq (mEqTrd (Lsyl anl anr) (Lsyl Teqcom ,(D 3))))) (Lsyl anr anr))) (Lmpd ,(D 7) (Lmpd ,(D 6) (Lmpd ,(D 5) (Lsyl r34w_tabRead ,(D 4))))))))))))))))))))
		# Host entry: the argument is cell 0 of the stack table
		(theorem F r34w_entry ((M Args class) (bound o sp set) (g d w c set))
			#"fg_stk (ws_params (fe_fn M mz)) Args /\ ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> zOp g d w -> r34w_at d fe_hOS o -> o = r34w_tab (r34w_lt (ws_len Args)) (r34_arg M Args) mz -> sp = ws_len Args -> c = fe_cfg fe_aEntry sp mz mz mz w -> fe_entry M Args c w"
			(mm1-proof
				(let* ((E (lambda (n k) (r34w-h n k))))
					(let*
						((LTI
								`(mpbird (Lsyl word_ltCongL (Lsyl anr ,(E 10 9))) (mpbid (Lsyl ordLtCongR ,(E 10 5)) ,(E 10 7))))
							(LTI9
								`(mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (mpbid (Lsyl ordLtCongR ,(E 9 5)) ,(E 9 7)))))
						(let* ((W64 `(Lmpd ,LTI9 (Lmpd (Lsyl anl anr) (Lsyl r34w_argW64 ,(E 9 1))))))
							(tac-bind (r34w-set '(fe_hOS)) (lambda (%u37) (tac-return `(exp (exp (exp (exp (exp (Lsyl (!! iex sp) (iand anr (Lmpd (exp (Lmpd (La1i ,%u37) (!! eximd h (exp (Lmpd (La1i pZeroNat) (!! eximd i (exp (Lmpd (Lsyl anl ,W64) (!! eximd x (exp (iand (iand (iand ,(E 10 8) (Lsyl anr ,(E 10 9))) (Lsyl anr anr)) (Lmpd (orld (iand (sylibr r34w_ltAt ,LTI) (Lsyl anr anr))) (Lmpd (Lsyl anl anr) (Lmpd (Lsyl anl ,(E 10 9)) (Lmpd ,(E 10 4) (Lmpd ,(E 10 8) (sylc r34w_tc2 ,(E 10 2) ,(E 10 3)))))))))))))))))) (Lmpd ,(E 6 5) (sylc r34_stack (Lsyl anl ,(E 6 1)) (Lsyl anr ,(E 6 1))))))))))))))))))))
		# Case split below a successor
		(theorem F r34w_lt0 ((i set) (Q wff)) #"finiteNat i -> paLT i mz -> Q"
			'(exp @ sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr))
		(theorem F r34w_ltSucc
			((N class) (i set) (Q wff) (hn #"pNat N") (h1 #"i = N -> Q") (h2 #"finiteNat i -> paLT i N -> Q"))
			#"finiteNat i -> paLT i (ms N) -> Q"
			'(exp @ Lmpd (Lmpd anr @ sylc bkS_LltSucc (Lsyl indNatCv anl) (La1i hn))
				(eord (La1i h1) (Lsyl h2 anl))))
		(theorem F r34w_entI
			((L1 L2 J X class) (i set) (bound x set) (h1 #"bk_nth L1 J X") (h2 #"bk_nth L2 J X")
				(s #"ir_isSet X"))
			#"i = J -> E. x (bk_nth L1 i x /\ bk_nth L2 i x)"
			(mm1-proof
				(let*
					((C
							(lambda (h)
								`(mpbid (Lsyl bkS_LnthCongJ (Lsyl Teqcom anl)) (mpbid (Lsyl bkS_LnthCongX (Lsyl Teqcom anr)) (La1i ,h))))))
					(refine `(Lmpd (La1i s) (!! eximd x (exp (iand ,(C 'h1) ,(C 'h2)))))))))
		(define (r34w-lst els tail)
			(if (mm1-null? els) tail (list 'ir_pair (car els) (r34w-lst (cdr els) tail))))
		(define (r34w-nth els tail k)
			(mm1-lazy
				(if (= k 0)
					(tac-bind (r34w-set (car els))
						(lambda (%v44)
							(tac-bind (r34w-set (r34w-lst (cdr els) tail))
								(lambda (%v45) (tac-return (list 'r34t_nthHead %v44 %v45))))))
					(tac-bind (r34w-set (car els))
						(lambda (%v46)
							(tac-bind (r34w-set (r34w-lst (cdr els) tail))
								(lambda (%v47) (tac-bind (r34w-nth (cdr els) tail (- k 1)) (lambda (%v48) (tac-return (list 'r34t_nthCons %v46 %v47 %v48)))))))))))
		(define r34w-els '(sp (mz) (mz) (mz)))
		(define (r34w-entC k)
			(mm1-lazy
				(tac-bind (r34w-nth r34w-els '(cz) k)
					(lambda (%v52)
						(tac-bind (r34w-nth r34w-els '(ir_pair w (cz)) k)
							(lambda (%v53)
								(tac-bind (r34w-set (nth k r34w-els)) (lambda (%v54) (tac-return (list 'r34w_entI %v52 %v53 %v54))))))))))
		(define (r34w-dc X L N)
			(mm1-lazy
				(tac-bind
					(tac-bind (r34w-set L)
						(lambda (%v60)
							(tac-bind
								(tac-bind (r34w-set X) (lambda (%v59) (tac-return (list 'ax_mp %v59 'r34t_dropCons))))
								(lambda (%v61) (tac-return (list 'ax_mp %v60 %v61))))))
					(lambda (%v62) (tac-return (list 'ax_mp N %v62))))))
		(theorem F r34w_ent4 ((sp w set) (bound i x set))
			#"A. i (word_below (ms (ms (ms (ms mz)))) i -> E. x (bk_nth (ir_pair sp (ir_pair mz (ir_pair mz (ir_pair mz cz)))) i x /\ bk_nth (ir_pair sp (ir_pair mz (ir_pair mz (ir_pair mz (ir_pair w cz))))) i x))"
			(mm1-proof
				(tac-bind (r34w-entC 3)
					(lambda (%u63)
						(tac-bind (r34w-entC 2)
							(lambda (%u64) (tac-bind (r34w-entC 1) (lambda (%u65) (tac-bind (r34w-entC 0) (lambda (%u66) (tac-return `(ax_gen @ imp @ r34w_ltSucc (pSuccNat @ pSuccNat @ pSuccNat pZeroNat) ,%u63 @ r34w_ltSucc (pSuccNat @ pSuccNat pZeroNat) ,%u64 @ r34w_ltSucc (pSuccNat pZeroNat) ,%u65 @ r34w_ltSucc pZeroNat ,%u66 r34w_lt0))))))))))))
		(theorem F r34w_drop4 ((sp w set) (bound l n set))
			#"E. l E. n (bk_drop (ir_pair sp (ir_pair mz (ir_pair mz (ir_pair mz (ir_pair w cz))))) (ms (ms (ms (ms mz)))) l /\ (zOp w n l /\ zEmpty n))"
			(mm1-proof
				(tac-bind
					(tac-bind
						(r34w-dc 'sp '(ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (ir_pair w (cz)))))
							'(pSuccNat (pSuccNat (pSuccNat pZeroNat))))
						(lambda (%u68)
							(tac-bind
								(r34w-dc '(mz) '(ir_pair (mz) (ir_pair (mz) (ir_pair w (cz)))) '(pSuccNat (pSuccNat pZeroNat)))
								(lambda (%u69) (tac-bind (r34w-dc '(mz) '(ir_pair (mz) (ir_pair w (cz))) '(pSuccNat pZeroNat)) (lambda (%u70) (tac-bind (r34w-dc '(mz) '(ir_pair w (cz)) 'pZeroNat) (lambda (%u71) (tac-return `(bitr ,%u68 (bitr ,%u69 (bitr ,%u70 (bitr ,%u71 bkS_dropZero)))))))))))))
					(lambda (CH)
						(tac-bind (r34w-set '(ir_pair w (cz)))
							(lambda (%u72) (tac-return `(ax_mp ,%u72 (!! eximi l (Lmpd (La1i emptySet) (!! eximd n (exp (iand (Lsyl (bi2i ,CH) anl) (iand (sylibr ir_pairOp (mEqTrd anl (sylc ir_pairEq (La1i mEqId) (Lsyl Teqcom (Lsyl (bi1i ir_emptyCz) anr))))) anr))))))))))))))
		# The entry part of `bk_init`: block 0 at `fe_aEntry` with the entry `sp 0 0 0` then the world
		(theorem F r34w_ent ((M Args B K class) (sp c w set) (bound v e i x l n set))
			#"pNat K -> sp = ws_len Args -> finiteNat sp -> c = fe_cfg fe_aEntry sp mz mz mz w -> E. v E. e ((zOp v e c /\ v = bk_bv (r34_blocks M) mz) /\ (A. i (word_below (bk_k (r34_blocks M) mz) i -> E. x (bk_nth (bk_dp (r34_tabs M Args B K)) i x /\ bk_nth e i x)) /\ E. l E. n (bk_drop e (bk_k (r34_blocks M) mz) l /\ (zOp w n l /\ zEmpty n))))"
			(mm1-proof
				(let* ((B (lambda (k) (r34w-h 5 k))))
					(let*
						((DPEQ
								`(mEqTrd (sylc r34_dp ,(B 1) (mpbid (Lsyl bNatCong ,(B 2)) (Lsyl indNatCv ,(B 3)))) (sylc ir_pairEq (Lsyl Teqcom ,(B 2)) (La1i mEqId))))
							(EEQ '(Lsyl anlr anr)))
						(tac-bind
							(r34w-set '(ir_pair sp (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (ir_pair w (cz)))))))
							(lambda (%u74) (tac-bind (r34w-set '(fe_aEntry)) (lambda (%u75) (tac-return `(exp (exp (exp (Lmpd (Lsyl (ax_mp ,%u74 (ax_mp ,%u75 (!! ir_pairOpC v e))) anr) (!! eximd v (!! eximd e (exp (iand (iand (Lsyl anr anr) (mEqTrd (Lsyl anll anr) (La1i (Teqcom r34_bv0)))) (iand (!! iald i (exp (Lmpd (Lmpd (iand (Lsyl anl anr) (mpbid (La1i (ordLtCongR r34_k0)) (Lsyl anr anr))) (La1i (ax_mp r34w_ent4 eal))) (!! eximd x (exp (iand (mpbird (Lsyl bkS_LnthCongL (Lsyl ,DPEQ (Lsyl anl anl))) (Lsyl anl anr)) (mpbird (Lsyl bkS_LnthCongL (Lsyl ,EEQ (Lsyl anl anl))) (Lsyl anr anr)))))))) (Lmpd (La1i r34w_drop4) (!! eximd l (!! eximd n (exp (iand (mpbird (bitrd (Lsyl bkS_LdropCongL (Lsyl ,EEQ anl)) (La1i (bkS_LdropCongJ r34_k0))) (Lsyl anl anr)) (Lsyl anr anr))))))))))))))))))))))))
		# From `r34_sel` of the data to `r34w_sel` of the world
		(theorem F r34w_selOf ((T X Y class) (i x set)) #"r34_sel T X Y i x -> r34w_sel (r34w_lt T) X Y i x"
			'(eori (orld (iand (Lsyl (bi2i r34w_ltAt) anl) anr))
				(orrd (iand (Lsyl (con3 (bi1i r34w_ltAt)) anl) anr))))
		(theorem F r34w_selFin ((T X Y class) (i x set))
			#"(paLT i T -> pNat X) -> pNat Y -> r34_sel T X Y i x -> finiteNat x"
			'(exp @ exp @ Lsyl bkS_Tfin @ Lmpd anr @ eord
				(exp @ mpbird (Lsyl bNatCong (Lsyl anr anr)) (Lmpd (Lsyl anl anr) an3l))
				(exp @ mpbird (Lsyl bNatCong (Lsyl anr anr)) anllr)))
		# A declared cell of row `R` is a cell of the world when the bank holds the matching table
		(theorem F r34w_rowCell ((D R H E T X Y K class) (g d w h set) (bound m i x set))
			#"r34_rowIs D R H E T X Y K -> zOp g d w -> r34w_at d H m -> m = r34w_tab (r34w_lt T) X Y -> ir_isSet X -> ir_isSet Y -> pNat Y -> (paLT i T -> pNat X) -> finiteNat i -> h = bk_th D R -> bk_nth (bk_tc D R) i x -> table_cell w h i x"
			(mm1-proof
				(let* ((C (lambda (k) (r34w-h 11 k))))
					(let*
						((SEL
								`(Lmpd (mpbid (Lsyl bkS_LnthCongL (Lsyl anr ,(C 1))) ,(C 11)) (Lmpd (La1i pTheNat) (sylc r34_tabNth ,(C 5) ,(C 6))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							`(exp
								(exp (exp (exp (exp (exp (exp (exp (exp (exp (Lmpd (Lsyl r34w_selOf ,SEL) (Lmpd (Lmpd ,SEL (Lmpd ,(C 7) (Lsyl r34w_selFin ,(C 8)))) (Lmpd ,(C 9) (Lmpd ,(C 4) (Lmpd (mEqTrd ,(C 10) (Lsyl anll ,(C 1))) (sylc r34w_tc2 ,(C 2) ,(C 3))))))))))))))))))))))
		# The world context: hypotheses, `w = <g, d>`, the bank `d` of the tables `z o b`
		(def F local r34w_G ((M Args B K class) (g d w z o b set)) wff
			#"(((fg_stk (ws_params (fe_fn M mz)) Args /\ ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz)) /\ pNat K) /\ ws_w64 B) /\ zOp g d w /\ r34w_bankP d z o b /\ z = r34w_tab (r34w_lt mz) mz mz /\ o = r34w_tab (r34w_lt (ws_len Args)) (r34_arg M Args) mz /\ b = r34w_tab (r34w_lt (ms mz)) (fe_set B) mz")
		(define (r34w-g j) (list 'Lsyl (r34w-h 6 j) (r34w-h 5 2)))
		(define r34w-rPK (list 'Lsyl 'anlr (r34w-g 1)))
		(define r34w-rH12 (list 'Lsyl 'anll (r34w-g 1)))
		(define r34w-rWB (list 'Lsyl 'anr (r34w-g 1)))
		(define r34w-rPN (list 'Lsyl 'r34_spNat (list 'Lsyl 'anl r34w-rH12)))
		(define r34w-rFI (list 'Lsyl 'anl (r34w-h 5 3)))
		(define (r34w-rowPf k th meq px sx sy py)
			(define PX
				(if (mm1-equal? px 'stack) (list 'Lmpd r34w-rFI (list 'Lsyl 'r34w_argNat r34w-rH12))
					(if (mm1-equal? px 'budget)
						(list 'a1d
							(list 'mpbird
								(list 'Lsyl 'bNatCong (list 'Lsyl 'fg_setId (list 'Lsyl 'ws_natSet (list 'Lsyl 'anl r34w-rWB))))
								(list 'Lsyl 'anl r34w-rWB))) (list 'La1i (list 'La1i px)))))
			(define RI (list 'Lmpd (r34w-h 5 1) (list 'sylc th r34w-rPK r34w-rPN)))
			`(exp
				(exp
					(exp
						(exp
							(Lmpd ,(r34w-h 5 5)
								(Lmpd ,(r34w-h 5 4) (Lmpd ,r34w-rFI (Lmpd ,PX (Lmpd (La1i ,py) (Lmpd (La1i ,sy) (Lmpd (La1i ,sx) (Lmpd ,(r34w-g meq) (Lmpd (Lsyl ,(r34w-cell k) ,(r34w-g 3)) (Lmpd ,(r34w-g 2) (Lsyl r34w_rowCell ,RI))))))))))))))))
		(define (r34w-rowZ k th) (r34w-rowPf k th 4 'pZeroNat 'ir_czIsSet 'ir_czIsSet 'pZeroNat))
		# The nine declared tables of `r34_tabs` hold cells of the world
		(theorem F r34w_tabs ((M Args B K class) (g d w set) (bound z o b r i h x set))
			#"r34w_G M Args B K g d w z o b -> word_below (bk_nt (r34_tabs M Args B K)) r -> word_below (bk_ncell (r34_tabs M Args B K)) i -> h = bk_th (r34_tabs M Args B K) r -> bk_nth (bk_tc (r34_tabs M Args B K) r) i x -> table_cell w h i x"
			(mm1-proof
				(let* ((HH `(Lsyl ,(r34w-h 6 1) anl)))
					(refine
						`(exp
							(Lmpd anl
								(Lmpd (iand (Lsyl anl anr) (mpbid (Lsyl ordLtCongR (sylc r34_nt (Lsyl anlr ,HH) (Lsyl r34_spNat (Lsyl anl (Lsyl anll ,HH))))) (Lsyl anr anr))) (La1i (r34_rowsAll ,(r34w-rowPf 0 'r34_row0 5 'stack '(fev_setS) 'ir_czIsSet 'pZeroNat) ,(r34w-rowZ 1 'r34_row1) ,(r34w-rowZ 2 'r34_row2) ,(r34w-rowZ 3 'r34_row3) ,(r34w-rowZ 4 'r34_row4) ,(r34w-rowZ 5 'r34_row5) ,(r34w-rowZ 6 'r34_row6) ,(r34w-rowZ 7 'r34_row7) ,(r34w-rowPf 8 'r34_row8 6 'budget 'fev_setS 'ir_czIsSet 'pZeroNat))))))))))
		# The goal with its witnesses as dummies
		(def F local r34w_goal ((M Args B K class) (dummy c w set)) wff
			#"E. c E. w (((bk_init (r34_blocks M) (r34_tabs M Args B K) c w /\ fe_world word_V (fe_prog M) B w) /\ fe_entry M Args c w) /\ fe_hinit M w)")
		(theorem F r34w_goalT ((M Args B K class))
			#"fg_stk (ws_params (fe_fn M mz)) Args -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> pNat K -> ws_w64 B -> fem_oct M -> r34w_goal M Args B K"
			(mm1-proof
				(let* ((F% (lambda (k) (r34w-h 13 k))))
					(let*
						((GF
								`(iand (iand (iand (iand (iand ,(F% 1) ,(F% 11)) ,(F% 6)) ,(F% 3)) ,(F% 4)) ,(F% 5))))
						(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
							(tac-bind (r34w-set '(fe_cfg (fe_aEntry) sp (mz) (mz) (mz) w))
								(lambda (%u77) (tac-return `(exp (exp (exp (exp (!! opsUse z (La1i (! r34w_tabSet #"r34w_lt mz" #"mz" #"mz" z)) (!! opsUse o (La1i (! r34w_tabSet #"r34w_lt (ws_len Args)" #"r34_arg M Args" #"mz" o)) (!! opsUse b (La1i (! r34w_tabSet #"r34w_lt (ms mz)" #"fe_set B" #"mz" b)) (!! opsUse d (La1i (! r34w_bank z o b)) (!! opsUse m (Lsyl (! fem_tabSet m #"M") (Lsyl anr ,(r34w-fl 4))) (!! opsUse hp (La1i ir_czIsSet) (!! opsUse g0 (La1i emptySet) (!! opsUse g (La1i (! graph_putExists g0 hp m g)) (!! opsUse w (La1i (! orderedPairExists g d w)) (!! opsUseNat sp (Lsyl r34_spNat (Lsyl anl (Lsyl anll ,(r34w-fl 10)))) (!! opsUse c (La1i ,%u77) (Lsyl (!! iex c) (Lsyl (!! iex w) (iand (iand (iand (iand (Lmpd ,(F% 13) (Lmpd (Lsyl anl ,(F% 12)) (Lmpd (Lsyl anr ,(F% 12)) (Lsyl r34w_ent (Lsyl anlr ,(F% 1)))))) (!! iald r (!! iald i (!! iald h (!! iald x (Lsyl r34w_tabs ,GF)))))) (Lmpd ,(F% 5) (Lmpd ,(F% 4) (Lmpd ,(F% 3) (Lmpd ,(F% 6) (Lmpd ,(F% 11) (Lsyl (r34w_world (Lsyl r34w_hvOS anll) (Lsyl r34w_hvBT anr) anr) ,(F% 1)))))))) (Lmpd ,(F% 13) (Lmpd (Lsyl anr ,(F% 12)) (Lmpd ,(F% 4) (Lmpd (Lsyl ,(r34w-cell 0) ,(F% 6)) (Lmpd ,(F% 11) (Lsyl r34w_entry (Lsyl anll ,(F% 1))))))))) ,(fem-app 'fem_heapW (list (F% 11) (list 'Lsyl 'graph_putAt (F% 10)) (F% 8) (F% 7) (F% 2)))))))))))))))))))))))))))))
		# A start of the backend that is a host entry of the frontend, in a typed world with the module's initial memory
		(theorem F pub r34_start ((M Args B K class) (bound c w set))
			#"ws_valid M -> fg_stk (ws_params (fe_fn M mz)) Args -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> pNat K -> ws_w64 B -> E. c E. w ((p4c_init (r34_blocks M) (r34_data M Args B K) c w /\ fe_world word_V (fe_prog M) B w) /\ fe_mentry M Args c w)"
			'(exp @ exp @ exp @ exp @ Lmpd (Lmpd (Lsyl r34m_oct an4l) @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl r34w_goalT (Lsyl anr an3l)) @ !! eximd c @ !! eximd w @ exp @ iand
				(iand (Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anll (Lsyl anl anr)) @ bkS_Tsyl3 r34_initHeap (Lsyl an4l anl) (Lsyl anlr anl) (Lsyl r34_spNat (Lsyl anr (Lsyl an3l anl))))
					(Lsyl anlr (Lsyl anl anr))) (iand (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr))))))
