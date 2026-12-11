# Transpiled once from R3.1.1/fe/xworld.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 fe xworld)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 fe xprog) F) R3.1.1/fe/xprog:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-unfold)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth))
	(export F few-nat few-set fl few-isn few-ne few-range few-ms few-h few-d few-item few-heq few-put few-frame few-sat few-conj few-atPf few-bankPf few-cell few-cellPf)
	(begin
		(define F (unit "R3.1.1/fe/xworld"))
		(import-unit F R3.1.1/fe/xprog:F)
		# Value `x` at index `i`: `K` when `i` is in `A`, else `L`
		(def F few_sel ((A K L class) (i x set)) wff #"(i ec. A /\ x = K) \/ (~ i ec. A /\ x = L)")
		# Table over the naturals with values `few_sel A K L`
		(def F few_tab ((A K L class) (dummy i t v set)) class
			#"{t | E. i E. v (zOp i v t /\ finiteNat i /\ finiteNat v /\ few_sel A K L i v)}")
		(theorem F few_tabAt ((A K L class) (t set) (bound i v set))
			#"t ec. few_tab A K L <-> E. i E. v (zOp i v t /\ finiteNat i /\ finiteNat v /\ few_sel A K L i v)"
			(fresh '(mBeta @ !! exeqd i @ !! exeqd v @ aneq1d @ aneq1d @ aneq1d opOut)))
		(theorem F few_selCong ((A K L class) (i j x v set))
			#"i =s j -> x =s v -> (few_sel A K L i x <-> few_sel A K L j v)"
			'(exp @ oreqd
				(aneqd (Lsyl (ibid ax_8b (Lsyl ax_8b eqcom)) anl) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))
				(aneqd (noteqd @ Lsyl (ibid ax_8b (Lsyl ax_8b eqcom)) anl)
					(Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))))
		(theorem F few_selFun ((A K L class) (i x v set)) #"few_sel A K L i x -> few_sel A K L i v -> x =s v"
			'(eori (eord (exp @ sylib mSetEq @ mEqTrd anlr (Lsyl Teqcom anrr)) (exp @ sylc absurd anrl anll))
				(eord (exp @ sylc absurd anll anrl) (exp @ sylib mSetEq @ mEqTrd anlr (Lsyl Teqcom anrr)))))
		(theorem F few_tabBound
			((bound t set) (G (wff t)) (A K L class) (O P Q set) (o #"G -> zOmega O")
				(p #"G -> iPowerBound O P") (q #"G -> iPowerBound P Q"))
			#"G -> t ec. few_tab A K L -> t es. Q"
			(fresh
				'(syl5 (bi1i few_tabAt) @ Lcom12 @ !! eex i @ !! eex v @ Lcom12 @ exp @ Lmpd (Lsyl an3l anr) @
					bsOp (Lsyl p anl) (Lsyl q anl)
					(mpbird (Lsyl (!! omegaFinite i) (Lsyl o anl)) (Lsyl anllr anr))
					(mpbird (Lsyl (!! omegaFinite v) (Lsyl o anl)) (Lsyl anlr anr)))))
		(theorem F few_tabSet ((A K L class) (bound s set)) #"E. s s = few_tab A K L"
			(fresh
				'(!! eex O
					(!! eex P
						(!! eex Q (exp @ exp @ Lsyl (!! bsSep s t) @ !! iald t @ few_tabBound anr anlr anll)
							(!! powerBound Q)) (!! powerBound P)) (!! omegaExists O))))
		(theorem F few_tabIn ((A K L class) (s i u t set))
			#"s = few_tab A K L -> zOp i u t -> t es. s -> finiteNat u /\ few_sel A K L i u"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl (bi1i few_tabAt) @ mpbid (Lsyl bCEval anll) (sylibr mMember anr)) @
					Lcom12 @ !! eex j @ !! eex w @ Lcom12 @ exp @ iand
					(mpbird (Lsyl finiteCEq @ Lsyl anr @ sylc opInject (Lsyl anlr anl) (Lsyl an3l anr))
						(Lsyl anlr anr))
					(mpbird
						(sylc few_selCong (Lsyl anl @ sylc opInject (Lsyl anlr anl) (Lsyl an3l anr))
							(Lsyl anr @ sylc opInject (Lsyl anlr anl) (Lsyl an3l anr))) (Lsyl anr anr)))))
		(theorem F few_tabRead ((A K L class) (bound i x set) (s set))
			#"s = few_tab A K L -> finiteNat i -> finiteNat x -> few_sel A K L i x -> state_at s i x"
			(fresh
				'(exp @ exp @ exp @ iand
					(!! opsUse t (La1i orderedPairExists) @ Lsyl (!! iex t) @ iand anr @ sylib mMember @
						mpbird (Lsyl bCEval (Lsyl an3l anl)) @ sylibr few_tabAt @ Lsyl (!! iex i) @ Lsyl
						(!! iex x) @ iand (iand (iand anr (Lsyl anllr anl)) (Lsyl anlr anl)) (Lsyl anr anl))
					(!! iald u @ exp @ Lmpd anr @ Lcom12 @ !! eex t @ Lcom12 @ exp @ sylc few_selFun
						(Lsyl anr @ Lmpd anrr @ sylc few_tabIn (Lsyl (Lsyl an3l anl) anl) anrl)
						(Lsyl (Lsyl anr anl) anl)))))
		(define (few-nat e)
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
								(tac-bind (few-nat a) (lambda (%v6) (tac-return (list 'pSuccNat %v6))))))
						((and (mm1-pair? %m4) (mm1-equal? (car %m4) 'cS) (mm1-pair? (cdr %m4))
								(mm1-null? (cdr (cdr %m4))))
							(let* ((a (car (cdr %m4))))
								(tac-bind (few-nat a) (lambda (%v7) (tac-return (list 'pSuccNat %v7))))))
						(#true (tac-bind (ws-unfold e) (lambda (%v8) (few-nat %v8))))
						(else (mm1-error "match: no arm matches" %m4))))))
		# `ir_isSet e` for a closed term over pairs and numerals, set variables as atoms
		(define (few-set e)
			(mm1-lazy
				(if (mm1-atom? e) (tac-return (list '! 'ir_setIsSet e))
					(let ((%m14 e))
						(cond
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'mz) (mm1-null? (cdr %m14)))
								(tac-return 'ir_czIsSet))
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'cz) (mm1-null? (cdr %m14)))
								(tac-return 'ir_czIsSet))
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'ms) (mm1-pair? (cdr %m14)) (mm1-null? (cdr (cdr %m14))))
								(tac-bind (few-nat e) (lambda (%v16) (tac-return (list 'ws_natSet %v16)))))
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'cS) (mm1-pair? (cdr %m14)) (mm1-null? (cdr (cdr %m14))))
								(tac-bind (few-nat e) (lambda (%v17) (tac-return (list 'ws_natSet %v17)))))
							((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'ir_pair) (mm1-pair? (cdr %m14)) (mm1-pair? (cdr (cdr %m14))) (mm1-null? (cdr (cdr (cdr %m14)))))
								(let* ((a (car (cdr %m14))) (b (car (cdr (cdr %m14))))) (tac-bind (few-set a) (lambda (%v18) (tac-bind (few-set b) (lambda (%v19) (tac-return (list 'ir_pairIsSet %v18 %v19))))))))
							(#true (tac-bind (ws-unfold e) (lambda (%v20) (few-set %v20))))
							(else (mm1-error "match: no arm matches" %m14)))))))
		(define (fl n) (if (= n 1) 'anl (list 'Lsyl 'anl (fl (- n 1)))))
		(theorem F few_inAb ((y set) (bound z set) (p (wff z))) #"y ec. {z | p} <-> A. z (z =s y -> p)"
			(fresh '(bitr ax_clab (!! mEval w @ !! aleqd z @ imeq1d eqeq2))))
		(theorem F few_v64 ((P K class) (bound t x set) (h #"paLT K word_mod64"))
			#"t = ir_tWord ir_w64 -> finiteNat x -> x = K -> ir_val word_V P t x"
			(fresh
				'(exp @ exp @ orld @ orld @ orld @ orrd @ iand anll @ sylibr word_W64 @ iand anlr @ mpbird
					(Lsyl word_ltCongL anr) (La1i h))))
		(theorem F few_v1 ((P K class) (bound t x set) (h #"paLT K word_mod1"))
			#"t = ir_tWord ir_w1 -> finiteNat x -> x = K -> ir_val word_V P t x"
			(fresh
				'(exp @ exp @ orld @ orld @ orld @ orld @ orld @ iand anll @ sylibr word_W1 @ iand anlr @
					mpbird (Lsyl word_ltCongL anr) (La1i h))))
		(theorem F few_endIn ((bound x s b set))
			#"x = mz -> s = fe_S0 -> b = fe_tEnd -> ir_block x s b e. fe_xProg"
			(mm1-proof
				(tac-bind
					(tac-bind (few-set '(ir_block (mz) (fe_S0) (fe_tEnd)))
						(lambda (%u21)
							(tac-return
								`(exp @ exp @ !! opsUse y (La1i ,%u21) @ Lsyl (!! iex y) @ iand (mEqTrd anr @ Lsyl Teqcom @ sylc ir_pairEq an3l @ sylc ir_pairEq anllr anlr) (sylibr few_inAb @ iald @ exp @ orld @ orld @ orld @ orld @ orld @ orld @ orld @ orld @ orld @ orld @ orld @ orld @ orrd @ mEqTrd (sylibr mSetEq anr) (Lsyl anr anl))))))
					(lambda (%v22) (fresh %v22)))))
		(theorem F few_vEnd ((bound t x set))
			#"t = ir_tCode fe_S0 -> finiteNat x -> x = mz -> ir_val word_V fe_xProg t x"
			(mm1-proof
				(tac-bind
					(tac-bind (few-set '(fe_S0))
						(lambda (%u23)
							(tac-bind (few-set '(fe_tEnd))
								(lambda (%u24) (tac-return `(exp @ exp @ !! opsUse s (La1i ,%u23) @ !! opsUse b (La1i ,%u24) @ orld @ orld @ orrd @ Lsyl (!! iex s) @ iand (mEqTrd (Lsyl anl an3l) @ sylc ir_pairEq (La1i mEqId) (Lsyl Teqcom anlr)) (Lsyl (!! iex b) @ Lmpd anr @ sylc few_endIn anllr anlr)))))))
					(lambda (%v25) (fresh %v25)))))
		(theorem F few_hv
			((P E A K L class) (bound t i x set) (hk #"pNat K") (hl #"pNat L")
				(vk #"t = E -> finiteNat x -> x = K -> ir_val word_V P t x")
				(vl #"t = E -> finiteNat x -> x = L -> ir_val word_V P t x"))
			#"t = E -> finiteNat i -> E. x (finiteNat x /\ few_sel A K L i x /\ ir_val word_V P t x)"
			(fresh
				'(exp @ casesda
					(Lmpd (La1i hk) @ !! eximd x @ exp @ iand
						(iand (Lsyl anl anr) (orld @ iand (Lsyl anr anl) (Lsyl anr anr)))
						(Lmpd (Lsyl anr anr) (sylc vk (Lsyl anll anl) (Lsyl anl anr))))
					(Lmpd (La1i hl) @ !! eximd x @ exp @ iand
						(iand (Lsyl anl anr) (orrd @ iand (Lsyl anr anl) (Lsyl anr anr)))
						(Lmpd (Lsyl anr anr) (sylc vl (Lsyl anll anl) (Lsyl anl anr)))))))
		# Bank `d` holds table `m` at handle `H`
		(def F few_at ((d set) (H class) (m set) (dummy h set)) wff #"E. h (h = H /\ state_at d h m)")
		(theorem F few_cells
			((P H E A K L class) (bound t i x m set) (g d w set)
				(hv #"t = E -> finiteNat i -> E. x (finiteNat x /\ few_sel A K L i x /\ ir_val word_V P t x)"))
			#"zOp g d w -> few_at d H m -> m = few_tab A K L -> ir_isSet E -> fe_cells word_V P H E w"
			(fresh
				`(exp @ exp @ exp @ Lmpd (Lsyl anr anll) @ Lcom12 @ !! eex h @ Lcom12 @ exp @ !! opsUse t
					(Lsyl anr anl) @ Lsyl (!! iex h) @ Lsyl (!! iex t) @ iand (iand (Lsyl anrl anl) anr) @ !!
					iald i @ exp @ Lmpd (sylc hv (Lsyl anr anl) (Lsyl anl (sylib word_W64 anr))) @ !! eximd x
					@ exp @ iand
					(Lsyl (!! table_cellIntro m) @ iand
						(sylc table_bankFrom (Lsyl an3l ,(fl 4)) (Lsyl anrr ,(fl 3)))
						(Lmpd (Lsyl anlr anr) @ Lmpd (Lsyl anll anr) @ sylc few_tabRead (Lsyl anlr ,(fl 4))
							(Lsyl anl (sylib word_W64 (Lsyl anr anl))))) (Lsyl anr anr))))
		(theorem F few_x32Nat () #"pNat (pMul (ms mz) u100000000)"
			'(pMulNat (pSuccNat pZeroNat) tu100000000))
		(theorem F few_x32Lt () #"paLT (pMul (ms mz) u100000000) word_mod64"
			'(mpbir (word_ltCongL (Tmul11 tu100000000)) wasm_mod32Lt64))
		(theorem F few_hvZ64 ((bound t i x set))
			#"t = ir_tWord ir_w64 -> finiteNat i -> E. x (finiteNat x /\ few_sel cz mz mz i x /\ ir_val word_V fe_xProg t x)"
			'(few_hv pZeroNat pZeroNat (few_v64 wasm_zeroLt64) (few_v64 wasm_zeroLt64)))
		(theorem F few_hvZC ((bound t i x set))
			#"t = ir_tCode fe_S0 -> finiteNat i -> E. x (finiteNat x /\ few_sel cz mz mz i x /\ ir_val word_V fe_xProg t x)"
			'(few_hv pZeroNat pZeroNat few_vEnd few_vEnd))
		(theorem F few_hvOS ((bound t i x set))
			#"t = ir_tWord ir_w64 -> finiteNat i -> E. x (finiteNat x /\ few_sel (ms mz) (pMul (ms mz) u100000000) mz i x /\ ir_val word_V fe_xProg t x)"
			'(few_hv few_x32Nat pZeroNat (few_v64 few_x32Lt) (few_v64 wasm_zeroLt64)))
		# Indices below `B`
		(def F few_lt ((B class) (dummy y set)) class #"{y | paLT y B}")
		(theorem F few_hvBT ((B class) (bound t i x set))
			#"t = ir_tWord ir_w1 -> finiteNat i -> E. x (finiteNat x /\ few_sel (few_lt B) c1 cz i x /\ ir_val word_V fe_xProg t x)"
			(fresh '(few_hv word_tag1Nat word_tag0Nat (few_v1 word_bound1w1) (few_v1 word_bound0w1))))
		(theorem F few_ltAt ((B class) (i set)) #"i ec. few_lt B <-> paLT i B"
			(fresh '(mBeta @ Lsyl word_ltCongL (bi2i mSetEq))))
		(theorem F few_bitVal ((B class) (i x set))
			#"finiteNat x /\ few_sel (few_lt B) c1 cz i x -> (paLT i B -> wNum word_V c1 c1 x) /\ (~ paLT i B -> wNum word_V c1 cz x)"
			(fresh
				'(iand
					(exp @ Lmpd (Lsyl anr anl) @ eord
						(exp @ sylibr word_Num1 @ iand
							(iand (Lsyl anl anll) (mpbird (Lsyl word_ltCongL anrr) (La1i word_bound1w1))) anrr)
						(exp @ sylc absurd anrl (sylibr few_ltAt anlr)))
					(exp @ Lmpd (Lsyl anr anl) @ eord (exp @ sylc absurd anlr (sylib few_ltAt anrl))
						(exp @ sylibr word_Num1 @ iand
							(iand (Lsyl anl anll) (mpbird (Lsyl word_ltCongL anrr) (La1i word_bound0w1))) anrr)))))
		(theorem F few_bits ((B class) (bound b set) (g d w set))
			#"zOp g d w -> few_at d fe_hBT b -> b = few_tab (few_lt B) c1 cz -> fe_bits word_V B w"
			(fresh
				`(exp @ exp @ Lmpd anlr @ Lcom12 @ !! eex h @ Lcom12 @ exp @ Lsyl (!! iex h) @ iand anrl @ !!
					iald i @ !! iald x @ exp @ exp @ Lmpd anr @ Lcom12 @ !! eex u @ Lcom12 @ exp @ Lmpd
					(Lsyl anl @ mpbid
						(Lsyl state_atCongG @ sylc frameAtUnique
							(mpbid (Lsyl frameTabBank (Lsyl anll ,(fl 4))) anrl) (Lsyl anrr ,(fl 3))) anrr) @
					Lcom12 @ !! eex p @ Lcom12 @ exp @ Lsyl (few_bitVal) @ Lmpd anrr @ sylc few_tabIn
					(Lsyl anr ,(fl 5)) anrl)))
		# The instance tables at their handles: stack `o`, budget bits `b`, all others `z`
		(def F few_bankP ((d z o b set)) wff
			#"few_at d fe_hOS o /\ few_at d fe_hK z /\ few_at d fe_hN z /\ few_at d fe_hB z /\ few_at d fe_hF z /\ few_at d fe_hU z /\ few_at d fe_hC1 z /\ few_at d fe_hC2 z /\ few_at d fe_hBT b")
		(def F few_bankE ((z o b set) (dummy d set)) wff #"E. d few_bankP d z o b")
		(theorem F few_neS ((A B class) (a b set)) #"~ A = B -> a = A -> b = B -> ~ a =s b"
			'(exp @ exp @ mtd anll @ exp @ mEqTrd (Lsyl Teqcom (Lsyl anlr anl)) @ mEqTrd (sylibr mSetEq anr)
				(Lsyl anr anl)))
		(define (few-isn k) (if (= k 0) 'ir_czIsSet (list 'ir_sIsSet (few-isn (- k 1)))))
		# `~ ir_nI = ir_nJ`, `cz` as 0
		(define (few-ne i j)
			(if (< i j)
				(if (= i 0) 'ir_czNeS
					(list 'ir_sNe (few-isn (- i 1)) (few-isn (- j 1)) (few-ne (- i 1) (- j 1))))
				(list 'mt 'ir_eqcom (few-ne j i))))
		(define (few-range a b) (if (< a b) (cons a (few-range (+ a 1) b)) '()))
		(define few-ms '(o z z z z z z z b))
		(define (few-h k) (string->symbol (string-append "fh" (mm1-string k))))
		(define (few-d k) (string->symbol (string-append "fd" (mm1-string k))))
		(define (few-item k) (if (= k 19) 'anr (list 'Lsyl 'anr (fl (- 19 k)))))
		(define (few-heq k) (few-item (+ k 1)))
		(define (few-put n) (few-item (+ 10 n)))
		(define (few-frame k n acc)
			(if (> n 9) acc
				(few-frame k (+ n 1)
					(list 'mpbird
						(list 'sylc 'graph_putFrame (few-put n)
							(list 'sylc (list 'few_neS (few-ne k (- n 1))) (few-heq k) (few-heq (- n 1)))) acc))))
		(define (few-sat k) (few-frame k (+ k 2) (list 'Lsyl 'graph_putAt (few-put (+ k 1)))))
		(define (few-conj l) (foldl (cdr l) (car l) (lambda (a x) (list 'iand a x))))
		(define (few-atPf k) (list 'Lsyl (list '!! 'iex (few-h k)) (list 'iand (few-heq k) (few-sat k))))
		(define (few-bankPf)
			(define body (list 'Lsyl (list '!! 'iex (few-d 9)) (few-conj (map few-atPf (few-range 0 9)))))
			(define puts
				(foldl (few-range 0 9) body
					(lambda (acc i)
						(begin (define n (- 9 i))
							(list '!! 'opsUse (few-d n)
								(list 'La1i (list '! 'graph_putExists (few-d (- n 1)) (few-h (- n 1)) (nth (- n 1) few-ms) (few-d n)))
								acc))))) (define d0 (list '!! 'opsUse (few-d 0) '(La1i emptySet) puts))
			(list 'ax_mp 'tru
				(foldl (few-range 0 9) d0
					(lambda (acc i)
						(begin (define k (- 8 i)) (list '!! 'opsUse (few-h k) (list 'La1i (few-isn k)) acc))))))
		(define (few-cell k) (if (= k 0) (fl 8) (if (= k 8) 'anr (list 'Lsyl 'anr (fl (- 8 k))))))
		(theorem F few_bank ((z o b set)) #"few_bankE z o b"
			(fresh (few-bankPf)))
		(define (few-cellPf k hv E m)
			(mm1-lazy
				(tac-bind (tac-bind (few-set E) (lambda (%v28) (tac-return (list 'La1i %v28))))
					(lambda (%v29)
						(tac-return
							(list 'Lmpd %v29
								(list 'Lmpd m (list 'sylc (list 'few_cells hv) 'an4l (list 'Lsyl (few-cell k) 'an3lr)))))))))
		(theorem F few_world ((B class) (bound z o b set) (g d w set))
			#"zOp g d w -> few_bankP d z o b -> z = few_tab cz mz mz -> o = few_tab (ms mz) (pMul (ms mz) u100000000) mz -> b = few_tab (few_lt B) c1 cz -> fe_world word_V fe_xProg B w"
			(mm1-proof
				(tac-bind
					(tac-bind (few-cellPf 0 'few_hvOS '(ir_tWord (ir_w64)) 'anlr)
						(lambda (%u30)
							(tac-bind (few-cellPf 1 'few_hvZ64 '(ir_tWord (ir_w64)) 'anllr)
								(lambda (%u31) (tac-bind (few-cellPf 2 'few_hvZ64 '(ir_tWord (ir_w64)) 'anllr) (lambda (%u32) (tac-bind (few-cellPf 3 'few_hvZ64 '(ir_tWord (ir_w64)) 'anllr) (lambda (%u33) (tac-bind (few-cellPf 4 'few_hvZ64 '(ir_tWord (ir_w64)) 'anllr) (lambda (%u34) (tac-bind (few-cellPf 5 'few_hvZ64 '(ir_tWord (ir_w64)) 'anllr) (lambda (%u35) (tac-bind (few-cellPf 6 'few_hvZC '(ir_tCode (fe_S0)) 'anllr) (lambda (%u36) (tac-bind (few-cellPf 7 'few_hvZC '(ir_tCode (fe_S0)) 'anllr) (lambda (%u37) (tac-bind (few-cellPf 8 'few_hvBT '(ir_tWord (ir_w1)) 'anr) (lambda (%u38) (tac-return `(exp @ exp @ exp @ exp @ iand (iand (iand (iand (iand (iand (iand (iand (iand ,%u30 ,%u31) ,%u32) ,%u33) ,%u34) ,%u35) ,%u36) ,%u37) ,%u38) (Lmpd anr @ sylc few_bits an4l (Lsyl ,(few-cell 8) an3lr))))))))))))))))))))))
					(lambda (%v39) (fresh %v39)))))
		(theorem F few_params () #"ws_params (fe_fn ws_xMod mz) = ws_xI32"
			'(mEqTr (ws_fstEq ws_xModF) ws_getParams))
		(theorem F few_atT () #"ws_at (ws_params (fe_fn ws_xMod mz)) mz = mz"
			'(mEqTr (ws_atEq few_params mEqId) (ws_atCons0 (ws_natSet pZeroNat) (! seq_emptySeq seq_univ))))
		(theorem F few_atK () #"ws_at ws_xArgs mz = ms mz"
			'(ws_atCons0 (ws_natSet (pSuccNat pZeroNat)) (! seq_emptySeq seq_univ)))
		(theorem F few_eqT ()
			#"ws_params (fe_fn ws_xMod mz) = seq_cons (ws_at (ws_params (fe_fn ws_xMod mz)) mz) bytes_empty"
			'(Teqtr few_params (Teqcom (ws_consEq2 few_atT mEqId))))
		(theorem F few_eqK () #"ws_xArgs = seq_cons (ws_at ws_xArgs mz) bytes_empty"
			'(Teqcom (ws_consEq2 few_atK mEqId)))
		(theorem F few_inOne ((z set)) #"z = mz -> z ec. ms mz"
			(fresh '(Lsyl (bi2i few_inAb) @ iald @ exp @ orrd @ mEqTrd (sylibr mSetEq anr) anl)))
		# Some entry configuration of `w`
		(def F few_entE ((w set) (dummy c set)) wff #"E. c fe_entry ws_xMod ws_xArgs c w")
		(theorem F few_entry ((bound o set) (g d w set))
			#"zOp g d w -> few_at d fe_hOS o -> o = few_tab (ms mz) (pMul (ms mz) u100000000) mz -> few_entE w"
			(mm1-proof
				(tac-bind
					(tac-bind (few-set '(fe_cfg (fe_aEntry) sp (mz) (mz) (mz) w))
						(lambda (%u40)
							(tac-return
								`(exp @ exp @ Lmpd anlr @ Lcom12 @ !! eex h @ Lcom12 @ exp @ !! opsUseNat sp (La1i (pSuccNat pZeroNat)) @ !! opsUseNat z (La1i pZeroNat) @ !! opsUseNat x (La1i few_x32Nat) @ !! opsUse c (La1i ,%u40) @ Lsyl (!! iex c) @ Lsyl (!! iex sp) @ iand anr @ orrd @ Lsyl (!! iex h) @ Lsyl (!! iex z) @ Lsyl (!! iex x) @ iand (iand (iand (iand (iand (iand (Lsyl anrl ,(fl 4)) (Lsyl anrr ,(fl 2))) (La1i few_eqT)) (La1i few_eqK)) (Lsyl anrr ,(fl 3))) (Lsyl (!! table_cellIntro o) @ iand (sylc table_bankFrom (Lsyl anll ,(fl 5)) (Lsyl anrr ,(fl 4))) (Lmpd (orld @ iand (Lsyl few_inOne (Lsyl anrr ,(fl 2))) (Lsyl anrr anl)) @ Lmpd (Lsyl anrl anl) @ sylc few_tabRead (Lsyl anr ,(fl 5)) (Lsyl anrl ,(fl 2))))) (orld @ iand (La1i few_atT) @ mEqTrd (Lsyl anrr anl) (La1i (Teqcom (Tmuleq1 few_atK))))))))
					(lambda (%v41) (fresh %v41)))))
		# The goal with its witnesses as dummies
		(def F few_goal ((B class) (dummy c w set)) wff
			#"E. c E. w (fe_world word_V fe_xProg B w /\ fe_entry ws_xMod ws_xArgs c w)")
		(theorem F few_goalT ((B class)) #"few_goal B"
			(fresh
				`(ax_mp tru @ !! opsUse z (La1i (! few_tabSet #"cz" #"mz" #"mz" z)) @ !! opsUse o
					(La1i (! few_tabSet #"ms mz" #"pMul (ms mz) u100000000" #"mz" o)) @ !! opsUse b
					(La1i (! few_tabSet #"few_lt B" #"c1" #"cz" b)) @ !! opsUse d (La1i (! few_bank z o b)) @
					!! opsUse g (La1i emptySet) @ !! opsUse w (La1i (! orderedPairExists g d w)) @ Lmpd
					(Lmpd (Lsyl anr ,(fl 4)) @ sylc few_entry anr (Lsyl ,(few-cell 0) (Lsyl anr anll))) @
					Lcom12 @ !! eex c @ Lcom12 @ exp @ Lsyl (!! iex c) @ Lsyl (!! iex w) @ iand
					(Lsyl
						(Lmpd (Lsyl anr ,(fl 3)) @ Lmpd (Lsyl anr ,(fl 4)) @ Lmpd (Lsyl anr ,(fl 5)) @ sylc
							few_world anr (Lsyl anr anll)) anl) anr)))
		(theorem F pub fe_xWorld ((bound c w set) (B class))
			#"E. c E. w (fe_world word_V fe_xProg B w /\ fe_entry ws_xMod ws_xArgs c w)"
			'(few_goalT))))
