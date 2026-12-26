# The places of the ELF that wait for the address of a block, and the words of the blocks, which start their chains
(define-library (backend baseline proof labels)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs tr sym)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) offset)
		(backend object proof tac)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof relate) marks)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof items) F) backend/baseline/proof/items:)
		(prefix (only (backend baseline proof relate) F) backend/baseline/proof/relate:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/labels"))
		(import-unit F backend/baseline/proof/items:F)
		(import-unit F backend/baseline/proof/relate:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		(def F blt_four ((V P X class) (dummy a b c d set)) wff
			(flat #"E. a E. b E. c E. d ((X = blo_four a b c d /\ ((paLT a u100 /\ paLT b u100) /\ (paLT c u100 /\ paLT d u100))) /\
			((abs_ob V P a /\ abs_ob V (pAdd P u1) b) /\ (abs_ob V (pAdd P u2) c /\ abs_ob V (pAdd P (Tb1 u1)) d)))"))
		(def F blt_address ((Ls B X class) (dummy m n set)) wff
			#"E. m E. n (((sx_isNat m /\ natv m = B) /\ ((sx_isNat n /\ natv n = X) /\ paLT X u100000000)) /\ ab_quad_at Ls m = ab_quad n)")
		(def F blt_means ((V Ls Z P B F class) (dummy x w set)) wff
			(flat #"E. x E. w ((blt_address Ls B x /\ blt_four V P w) /\
			(F = mz /\ w = x \/ F = u1 /\ (pAdd w (pAdd (pAdd Z P) u4) = x \/ pAdd w (pAdd (pAdd Z P) u4) = pAdd x u100000000)))"))
		(def F blt_inHole ((K J class) (dummy p u set)) wff #"E. p E. u (pr p u e. K /\ (~ paLT J p /\ paLT J (pAdd p u4)))")
		(define alone #"(pr p u e. K /\ pr q w e. K) -> ((p = q /\ u = w) \/ (~ paLT p (pAdd q u4) \/ ~ paLT q (pAdd p u4)))")
		(def F blt_alone ((K class) (dummy p u q w set)) wff (str "A. p A. u A. q A. w (" alone ")"))
		(def F blt_owed ((V W Ls Z K I class) (dummy j b p u l f set)) wff
			(flat #"(A. j A. b ((pNat j /\ ~ blt_inHole K j) -> (abs_ob V j b <-> abs_ob W j b)) /\ (~ paLT I blc_head_size /\ blt_alone K)) /\
			A. p A. u (pr p u e. K -> ((pNat p /\ ~ paLT p blc_head_size) /\ ~ paLT I (pAdd p u4)) /\ E. l E. f (u = pr l f /\ blt_means W Ls Z p l f))"))
		(define chain-rows (flat #"y = pr mz mz \/ E. p E. q E. f E. d (((pr q d e. i /\ ((pNat p /\ pNat q) /\ (~ p = mz /\ ~ paLT p (pAdd q u4)))) /\
			((blt_four V p (pAdd f (pMul u2 q)) /\ (f = mz \/ f = u1)) /\ pr p (pr B f) e. K)) /\ y = pr p (yb_set d p f))"))
		(def F blt_chainRule ((V K B class) (dummy i y p q f d set)) class (str "relationClass i y (" chain-rows ")"))
		(def F blt_chain ((V K B P D class)) wff "sx_ind (blt_chainRule V K B) (pr P D)")
		(def F blt_entry ((V Ls Z K B E class) (dummy x p d q f set)) wff
			(flat #"E. x (blt_address Ls B x /\ E = pAdd u1 (pMul u2 x)) /\ A. q A. f ~ pr q (pr B f) e. K \/
			E. p E. d (((pNat p /\ E = pMul u2 p) /\ blt_chain V K B p d) /\ A. q A. f (pr q f e. d <-> pr q (pr B f) e. K))"))
		(define (word l) (str "(pAdd (pAdd A blc_size_arena) (pMul u8 " l "))"))
		(define (each-word what) (str #"A. l ((pNat l /\ paLT l N) -> " what ")"))
		(define low-place #"pr p (pr l f) e. K -> (pNat l /\ paLT l N)")
		(def F blt_lows ((K N class) (dummy p l f set)) wff (str "A. p A. l A. f (" low-place ")"))
		(def F blt_table ((M A N V Ls Z K class) (dummy l e set)) wff (str (each-word (str "E. e (mem_raw_loadRel M " (word "l") #" u8 e /\ blt_entry V Ls Z K l e)")) #" /\ blt_lows K N"))
		(def F blt_writes ((A B C S class)) class "blm_and (bls_writes A C S) (blm_span (pAdd A blc_size_arena) B)")

		# --Nothing waits
		(theorem F blt_noEl ((X class) (Q wff) (bound u set)) "X e. mz -> Q" '(Lsyl (!! eex u (sylc absurd (La1i mNoBits) anr)) (bi1i (!! df_clel u))))
		(theorem F blt_inC ((D E X class)) "D = E -> (X e. D <-> X e. E)" (proof (by congr)))
		(theorem F blt_noIff ((D X Y class) (bound u set)) "D = mz -> (X e. D <-> Y e. mz)"
			'(ibid (exp (Lsyl (!! blt_noEl u) (mpbid (Lsyl blt_inC anl) anr))) (exp (Lsyl (!! blt_noEl u) anr))))
		(theorem F blt_aloneAll ((K class) (bound p u q w set)) (str "A. p A. u A. q A. w (" alone ") -> blt_alone K") (named 'Lid))
		(theorem F blt_aloneAt ((K class) (bound p u q w set)) (str "blt_alone K -> " alone) (named '(Lsyl (!! eal w) (Lsyl (!! eal q) (Lsyl (!! eal u) (!! eal p))))))
		(theorem F blt_aloneNone ((Q wff) (bound p u q w v set)) "Q -> blt_alone mz"
			'(Lsyl (!! blt_aloneAll p u q w) (!! iald p (!! iald u (!! iald q (!! iald w (exp (Lsyl (!! blt_noEl v) (Lsyl anl anr)))))))))
		(theorem F blt_lowsAll ((K N class) (bound p l f set)) (str "A. p A. l A. f (" low-place ") -> blt_lows K N") (named 'Lid))
		(theorem F blt_lowsAt ((K N class) (bound p l f set)) (str "blt_lows K N -> " low-place) (named '(Lsyl (!! eal f) (Lsyl (!! eal l) (!! eal p)))))
		(theorem F blt_lowsNone ((N class) (Q wff) (bound p l f v set)) "Q -> blt_lows mz N" '(Lsyl (!! blt_lowsAll p l f) (!! iald p (!! iald l (!! iald f (La1i (!! blt_noEl v)))))))
		(theorem F pub blt_owedNone ((V Ls Z I class)) "~ paLT I blc_head_size -> blt_owed V V Ls Z mz I"
			(named '(iand (iand (!! iald j (!! iald b (La1i (a1i biid)))) (iand Lid (!! blt_aloneNone u2 u3 u4 u5 u6))) (!! iald p (!! iald u (La1i (!! blt_noEl u1)))))))
		(def F local blt_chainRow ((V K B class) (i y set) (dummy p q f d set)) wff chain-rows)
		(theorem F blt_chainRowC ((V K B class) (i y j z set)) #"i = j /\ y = z -> (blt_chainRow V K B i y <-> blt_chainRow V K B j z)" (proof (by congr)))
		(theorem F blt_chainAt ((V K B class) (i y set)) #"iterEdge i y (blt_chainRule V K B) <-> blt_chainRow V K B i y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt i1 y1 @ exp @ Lsyl blt_chainRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F blt_chainNoneRow ((V K B class) (i y set)) "y = pr mz mz -> blt_chainRow V K B i y" (named 'orl))
		(theorem F blt_chainNone ((V K B class) (p d set)) #"p = mz /\ d = mz -> blt_chain V K B p d"
			`(Lmpd (La1i (xSetP xSetS xSetS)) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i blt_chainAt) (Lsyl blt_chainNoneRow
				,(tr 'anr '(sylc xPairEq (Lsyl anl anl) (Lsyl anr anl))))))))))
		(theorem F blt_twice () "pMul u2 mz = mz" (proof (by lia)))
		(theorem F blt_twice0 ((E P class)) #"E = mz /\ P = mz -> pNat P /\ E = pMul u2 P"
			`(iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat)) ,(tr 'anl (sym (tr '(sylc pMulEq (La1i mEqId) anr) '(La1i blt_twice))))))
		(theorem F blt_entryWaits ((V Ls Z K B class) (e set) (bound p d q f set))
			#"((pNat p /\ e = pMul u2 p) /\ blt_chain V K B p d) /\ A. q A. f (pr q f e. d <-> pr q (pr B f) e. K) -> blt_entry V Ls Z K B e" (named `(orrd ,(ex '(p d) 'Lid))))
		(theorem F blt_entryNone ((V Ls Z B class) (e set) (bound p d q f u set)) "e = mz -> blt_entry V Ls Z mz B e"
			(wits `((p ,(num 0)) (d ,(num 0)))
				`(Lsyl (!! blt_entryWaits p d q f) (iand (iand (Lsyl blt_twice0 (iand ,(up 2) ,(at 2 1))) (Lsyl blt_chainNone (iand ,(at 2 1) ,(at 2 2))))
					(!! iald q (!! iald f (Lsyl (!! blt_noIff u) ,(at 2 2))))))))
		(def F blt_clear ((M A N class) (dummy l set)) wff (each-word (str "mem_raw_loadRel M " (word "l") " u8 mz")))
		(theorem F blt_loadC ((M Q X Y class)) "X = Y -> (mem_raw_loadRel M Q u8 X <-> mem_raw_loadRel M Q u8 Y)" (proof (by congr)))
		(def F local blt_wordHas ((M Q V Ls Z K B class) (dummy e set)) wff #"E. e (mem_raw_loadRel M Q u8 e /\ blt_entry V Ls Z K B e)")
		(theorem F blt_wordIs ((M Q V Ls Z K B class) (bound e set)) #"mem_raw_loadRel M Q u8 e /\ blt_entry V Ls Z K B e -> blt_wordHas M Q V Ls Z K B" '(!! iex e))
		(theorem F blt_wordNone ((M Q V Ls Z B class) (bound e p d q f u set)) "mem_raw_loadRel M Q u8 mz -> blt_wordHas M Q V Ls Z mz B"
			(wits `((e ,(num 0))) `(Lsyl (!! blt_wordIs e) (iand (mpbird (Lsyl blt_loadC anr) anl) (Lsyl (!! blt_entryNone p d q f u) anr)))))
		(theorem F pub blt_tableNone ((M A N V Ls Z class)) "blt_clear M A N -> blt_table M A N V Ls Z mz"
			(named '(iand (!! alimi l (Limim2 (!! blt_wordNone e p d q f u))) (!! blt_lowsNone p1 l1 f1 u1))))

		# --What keeps the words of the blocks
		(define order "bls_order A B C O S")
		(theorem F bls_natB ((A B C O S class)) (str order " -> pNat B") (on 'anl 'anl 'anr))
		(theorem F bls_upB ((A B C O S class)) (str order " -> ~ paLT C B") (on 'anr 'anl 'anr))
		(define writes (list '("pos" "out-end") '("head-frame" "args") '("change" "changes-end") '("held" "order") '("head" "spare") '("places" "known") '(C End)))
		(theorem F blt_farTable ((A B C O S class)) (str order " -> blm_far (bls_writes A C S) (blm_span (pAdd A blc_size_arena) B)") (region-far 'Lid writes '(("arena" B))))
		(define arena (number-text (offset "blc_size_arena")))
		(define (near text) (str #"((pNat A /\ pNat B) /\ (pNat N /\ pNat L)) /\ (~ paLT B (pAdd (pAdd A " arena #") (pMul u8 N)) /\ paLT L N) -> " text))
		(define here (str "(pAdd (pAdd A " arena ") (pMul u8 L))"))
		(theorem F blt_wordEnds ((A B N L class)) (near (str "~ paLT B (pAdd " here " u8)")) (proof (by lia :cert ((1 8) (0 1)))))
		(theorem F blt_wordNat ((A B N L class)) (near (str "pNat " here)) (proof (by lia)))
		(theorem F blt_wordFrom ((A B N L class)) (near (str "~ paLT " here " (pAdd A " arena ")")) (proof (by lia)))
		(define size #"(pNat N /\ ~ paLT B (pAdd (pAdd A blc_size_arena) (pMul u8 N)))")
		(theorem F blt_wordStays ((M W A B C O S Sx N class) (l e set))
			(str "((" order #" /\ (blm_far Sx (blm_span (pAdd A blc_size_arena) B) /\ blm_same Sx M W)) /\ " size #") /\ (pNat l /\ paLT l N) -> mem_raw_loadRel M " (word "l") " u8 e -> mem_raw_loadRel W " (word "l") " u8 e")
			(let* ((order (on 'anl 'anl 'anl))
					(near `(iand (iand (iand (Lsyl bls_natA ,order) (Lsyl bls_natB ,order)) (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl))) (iand ,(on 'anl 'anr 'anr) ,(on 'anr 'anr))))
					(nat `(Lsyl blt_wordNat ,near)))
				`(Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(on 'anl 'anl 'anr 'anr) (iand ,nat (Lsyl blm_farClear (iand ,(on 'anl 'anl 'anr 'anl) (iand ,nat
					(Lsyl blm_underEnds (iand (iand (iand ,nat (sylc pAddNat ,nat (La1i ,(bkM-nat 8)))) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,order) (La1i ,(bkM-nat (offset "blc_size_arena"))))) (Lsyl bls_natB ,order)))
						(iand (Lsyl blt_wordFrom ,near) (Lsyl blt_wordEnds ,near))))))))))))
		(theorem F blt_tableStays ((M W A B C O S Sx N V Ls Z K class))
			(str "(" order #" /\ (blm_far Sx (blm_span (pAdd A blc_size_arena) B) /\ blm_same Sx M W)) /\ " size " -> blt_table M A N V Ls Z K -> blt_table W A N V Ls Z K")
			(named '(anim1d (!! alimd l (Lsyl ax_2 (exp (!! eximd e (anim1d blt_wordStays))))))))
		(theorem F pub blt_tableKeep ((M W A B C O S N V Ls Z K class))
			(str "((" order #" /\ blm_same (bls_writes A C S) M W) /\ " size #") /\ blt_table M A N V Ls Z K -> blt_table W A N V Ls Z K")
			`(Lmpd anr (Lsyl blt_tableStays (iand (iand ,(on 'anl 'anl 'anl) (iand (Lsyl blt_farTable ,(on 'anl 'anl 'anl)) ,(on 'anl 'anl 'anr))) ,(on 'anl 'anr)))))
	))
