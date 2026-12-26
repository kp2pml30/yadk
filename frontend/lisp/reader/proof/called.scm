# What the procedures and loops of the second loop's names say, and what their changes leave as it was
(define-library (frontend lisp reader proof called)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (frontend sx text terms) open)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof walk) le)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof orders) between)
		(only (frontend lisp reader proof frees) joined far-of free slot)
		(only (frontend lisp reader proof lifts) lifted)
		(prefix (only (frontend lisp reader proof levels) F) frontend/lisp/reader/proof/levels:)
		(prefix (only (frontend lisp reader proof constant) F) frontend/lisp/reader/proof/constant:))
	(export F keep-word symbol-keyed)
	(begin
		(define F (unit "frontend/lisp/reader/proof/called"))
		(import-unit F frontend/lisp/reader/proof/levels:F)
		(import-unit F frontend/lisp/reader/proof/constant:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))

		# -- What the contracts say
		(def F lrl_refuses ((P L R A Q K class) (b set) (dummy m w n set)) wff
			#"A. m A. w ((E. n lrc_ready P L m A Q n /\ yb_bits u40 w) -> blp_ok P L R lrc_unreadable m (sxd_from1 (cgr_w A (cgr_w w mz))) b K)")
		(def F lrl_symbols ((M A Q Y class) (dummy v w set)) wff
			#"lrc_words Y /\ ((lrc_field M A blf_reader_symbols (lrc_symbols A Q) /\ lrc_field M A blf_reader_undone_end (lrc_todos A Q)) /\ A. v A. w (pr v w e. Y -> lrc_isSymbol A Q w))")
		(def F lrl_scopeIs ((M A Q Y H E N T class) (dummy w d k set)) wff
			(str #"((lrc_field M A blf_reader_level E /\ lrc_field M A blf_reader_scope N) /\ ((pNat E /\ pNat N) /\ (~ paLT N E /\ ~ paLT H N))) /\ "
				#"A. w A. d A. k (lrn_symbol Y w d /\ lrn_slot M (lrc_symbols A Q) w u2 k -> (pNat k /\ ~ paLT N k) /\ (d e. T -> k = N))"))
		(def F lrl_binding ((M A Q Y H B U K E N W class) (dummy j set)) wff
			(str #"(lrc_field M A blf_reader_undone U /\ ((pNat B /\ ~ paLT B (lrc_undones A Q)) /\ ~ paLT (lrc_todos A Q) U)) /\ "
				#"(E. j ((j = lrl_levels M (lrc_symbols A Q) Y /\ lrl_hidden M Y B K U j) /\ lrl_after j K E W) /\ lrl_scopeIs M A Q Y H E N (lt_names W))"))
		(define (field-span b e) (str "(blm_span (pAdd A blf_reader_" (mm0-name b) ") (pAdd A blf_reader_" (mm0-name e) "))"))
		(define (in-symbols b e) (str "(lrc_inSymbols A Q blf_symbol_" b " blf_symbol_" e ")"))
		(def F lrl_bindWrites ((A Q U class)) class (str "blm_and " (field-span "undone" "undone-end") " (blm_and (blm_span U (lrc_todos A Q)) " (in-symbols "level" "slot") ")"))
		(def F lrl_backWrites ((A Q class)) class (str "blm_and " (field-span "undone" "undone-end") " (blm_and " (field-span "level" "scope") " " (in-symbols "level" "scope") ")"))
		(def F lrl_takesWrites ((A Q class)) class (str "blm_and " (field-span "scope" "slots") " " (in-symbols "scope" "slot")))
		(define kept '(("symbols" "symbol-count") ("undone-end" "todo")))
		(def F lrl_mild ((W A Q class) (dummy z set)) wff
			(str #"A. z (pNat z /\ ~ paLT z (lrc_out A Q) -> blm_less W (lrc_free A Q z)) /\ blm_far W (blm_and " (field-span "symbols" "symbol-count") " " (field-span "undone-end" "todo") ")"))

		# -- Which changes are mild
		(define names (between F "lrl_names" '((U undones todos) (Z out #false))))
		(define F (car names)) (define ordered (cadr names)) (define by-ends (caddr names))
		(theorem F lrlPartLia ((B W C D K E x y class))
			#"((pNat B /\ pNat W) /\ ((pNat C /\ pNat D) /\ (pNat K /\ pNat E))) /\ ((~ paLT C K /\ ~ paLT E D) /\ (x = pAdd (pAdd B (pMul u20 W)) C /\ y = pAdd (pAdd B (pMul u20 W)) D)) -> ((pNat x /\ pNat y) /\ (pNat (pAdd (pAdd B (pMul u20 W)) K) /\ pNat (pAdd (pAdd B (pMul u20 W)) E))) /\ (~ paLT x (pAdd (pAdd B (pMul u20 W)) K) /\ ~ paLT (pAdd (pAdd B (pMul u20 W)) E) y)"
			(proof (by lia :cert (#false (((0 -1) (2 1)) ((1 1) (3 1)))))))
		(theorem F lrlPartLess ((A Q C D K E class) (hC "pNat C") (hD "pNat D") (hK "pNat K") (hE "pNat E") (hl "~ paLT C K") (hr "~ paLT E D"))
			#"pNat A /\ pNat Q -> blm_less (lrc_inSymbols A Q C D) (lrc_inSymbols A Q K E)"
			(named `(!! iald x (!! iald y (exp (Lmpd (Lsyl (!! lrc_inSymbolsOf w) anr) (!! opsElim w (exp
				(Lsyl blm_underAt (iand (Lsyl (!! lrc_inSymbolsAt w) anrl) (Lsyl lrlPartLia (iand
					(iand (iand (Lsyl lrc_nat_symbols ,(on 'anl 'anl)) ,(on 'anr 'anl 'anl)) (La1i (iani (iani hC hD) (iani hK hE)))) (iand (La1i (iani hl hr)) anrr)))))))))))))
		(theorem F lrlLessRight ((S T R class)) "blm_less S R -> blm_less S (blm_and T R)"
			(named '(!! iald x (!! iald y (exp (Lsyl blm_underRight (imp (Lsyl (!! eal y) (!! eal x)))))))))
		# SPANS and the octets from C to D of all symbols are within the free ones, and far from KEPT
		(define free-spans (append free '((Z Z))))
		(define (within-free spans c d)
			(joined 'blm_lessAnd (append (map (λ (s) ((by-ends 'less) 'Lid (list s) free-spans)) spans)
				(list (fold (λ (p _) `(Lsyl lrlLessRight ,p))
					`(Lsyl (lrlPartLess ,(bkM-nat c) ,(bkM-nat d) ,(bkM-nat 0) ,(bkM-nat slot) ,(le 0 c) ,(le d slot)) anl) free)))))
		(define given-u #"(pNat A /\ pNat Q) /\ ((pNat U /\ ~ paLT U (lrc_undones A Q)) /\ ~ paLT (lrc_todos A Q) U)")
		(theorem F lrlBindLess ((A Q U Z class)) (str ordered " -> blm_less (lrl_bindWrites A Q U) (lrc_free A Q Z)") (within-free '(("undone" "undone-end") (U todos)) 0 slot))
		(theorem F lrlBackLess ((A Q U Z class)) (str ordered " -> blm_less (lrl_backWrites A Q) (lrc_free A Q Z)") (within-free '(("undone" "undone-end") ("level" "scope")) 0 16))
		(theorem F lrlTakesLess ((A Q U Z class)) (str ordered " -> blm_less (lrl_takesWrites A Q) (lrc_free A Q Z)") (within-free '(("scope" "slots")) 16 slot))
		(theorem F lrlBindFar ((A Q U Z class)) (str ordered " -> blm_far (lrl_bindWrites A Q U) (blm_and " (field-span "symbols" "symbol-count") " " (field-span "undone-end" "todo") ")")
			(far-of by-ends '(("undone" "undone-end") (U todos)) (list 0 slot) kept))
		(theorem F lrlBackFar ((A Q U Z class)) (str ordered " -> blm_far (lrl_backWrites A Q) (blm_and " (field-span "symbols" "symbol-count") " " (field-span "undone-end" "todo") ")")
			(far-of by-ends '(("undone" "undone-end") ("level" "scope")) (list 0 16) kept))
		(theorem F lrlTakesFar ((A Q U Z class)) (str ordered " -> blm_far (lrl_takesWrites A Q) (blm_and " (field-span "symbols" "symbol-count") " " (field-span "undone-end" "todo") ")")
			(far-of by-ends '(("scope" "slots")) (list 16 slot) kept))
		(theorem F lrlAnyU ((A Q class)) #"pNat A /\ pNat Q -> (pNat A /\ pNat Q) /\ ((pNat (lrc_undones A Q) /\ ~ paLT (lrc_undones A Q) (lrc_undones A Q)) /\ ~ paLT (lrc_todos A Q) (lrc_undones A Q))"
			'(iand Lid (iand (iand lrc_nat_undones (Lsyl ordIrrefl lrc_nat_undones)) lrc_undones_to_todos)))
		(theorem F lrlOrdered ((A Q U Z class)) (str "(" given-u #") /\ (pNat Z /\ ~ paLT Z (lrc_out A Q)) -> " ordered) '(iand anll (iand anlr anr)))
		(theorem F lrlAnyOrder ((A Q class)) #"pNat A /\ pNat Q -> (pNat A /\ pNat Q) /\ (((pNat (lrc_undones A Q) /\ ~ paLT (lrc_undones A Q) (lrc_undones A Q)) /\ ~ paLT (lrc_todos A Q) (lrc_undones A Q)) /\ (pNat (lrc_out A Q) /\ ~ paLT (lrc_out A Q) (lrc_out A Q)))"
			'(Lsyl lrlOrdered (iand lrlAnyU (iand lrc_nat_out (Lsyl ordIrrefl lrc_nat_out)))))
		(define (mild less far from)
			(named `(iand (!! iald z (exp (Lsyl ,less (Lsyl lrlOrdered (iand (Lsyl ,from anl) anr)))))
				(Lsyl ,far (Lsyl lrlOrdered (iand ,from (Lsyl (iand lrc_nat_out (Lsyl ordIrrefl lrc_nat_out)) (Lsyl anl ,from))))))))
		(theorem F pub lrl_mildBind ((A Q U class)) (str given-u " -> lrl_mild (lrl_bindWrites A Q U) A Q") (mild 'lrlBindLess 'lrlBindFar 'Lid))
		(theorem F pub lrl_mildBack ((A Q class)) #"pNat A /\ pNat Q -> lrl_mild (lrl_backWrites A Q) A Q" (mild 'lrlBackLess 'lrlBackFar 'lrlAnyU))
		(theorem F pub lrl_mildTakes ((A Q class)) #"pNat A /\ pNat Q -> lrl_mild (lrl_takesWrites A Q) A Q" (mild 'lrlTakesLess 'lrlTakesFar 'lrlAnyU))
		# and the words of the frames from SPAN on
		(define (frame-less span) ((by-ends 'less) 'Lid (list span) free-spans))
		(define kept-text (str " (blm_and " (field-span "symbols" "symbol-count") " " (field-span "undone-end" "todo") ")"))
		(define shape-frame '("shape-frame" "variable-frame")) (define bind-frame '("bind-frame" "takes-frame"))
		(theorem F lrlShapeLess ((A Q U Z class)) (str ordered " -> blm_less " (apply field-span shape-frame) " (lrc_free A Q Z)") (frame-less shape-frame))
		(theorem F lrlShapeFar ((A Q U Z class)) (str ordered " -> blm_far " (apply field-span shape-frame) kept-text) (far-of by-ends (list shape-frame) #false kept))
		(theorem F lrl_mildShape ((A Q class)) (str #"pNat A /\ pNat Q -> lrl_mild " (apply field-span shape-frame) " A Q") (mild 'lrlShapeLess 'lrlShapeFar 'lrlAnyU))
		(theorem F lrlFrameLess ((A Q U Z class)) (str ordered " -> blm_less " (apply field-span bind-frame) " (lrc_free A Q Z)") (frame-less bind-frame))
		(theorem F lrlFrameFar ((A Q U Z class)) (str ordered " -> blm_far " (apply field-span bind-frame) kept-text) (far-of by-ends (list bind-frame) #false kept))
		(theorem F lrl_mildFrame ((A Q class)) (str #"pNat A /\ pNat Q -> lrl_mild " (apply field-span bind-frame) " A Q") (mild 'lrlFrameLess 'lrlFrameFar 'lrlAnyU))

		# -- A mild change keeps the arena ready, the nodes and the symbols
		# the word at the offset C that OLD has in the memory before, where SAME is `blm_same W M N`, FAR says that W is far from SPANS, and BASE is the order that BY needs
		(define (keep-word by base old same far c spans)
			`(Lmpd ,old (Lsyl (!! blr_wordStays x9 blm_addSet) (iand ,same (iand ,((by 'nat) base c) ,((by 'far-word) base c far spans))))))
		(define mild-given #"(lrc_ready P L M A Q K /\ (blm_same W M N /\ lrl_mild W A Q))")
		(theorem F lrlMildFree ((W M N A Q class) (bound z set)) #"(blm_same W M N /\ lrl_mild W A Q) /\ lrc_ends M A Q z -> blm_same (lrc_free A Q z) M N"
			(named `(Lsyl blm_sameLess (iand (Lmpd ,(on 'anr 'anr) (Lsyl (!! eal z) ,(on 'anl 'anr 'anl))) ,(on 'anl 'anl)))))
		(theorem F lrl_mildReady ((W P L M N A Q K class) (hA "xSet A")) (str mild-given " -> lrc_ready P L N A Q K")
			(named `(Lmpd ,(on 'anl 'anr) (!! opsElim z (exp (Lsyl (lrc_freeReady hA) (iand ,(on 'anl 'anl) (iand anrl (Lsyl lrlMildFree (iand anlr anrl))))))))))
		(define (node-text m) (str "lrn_is " m " (lrc_nodes A Q) R X E D"))
		(theorem F lrl_mildIs ((W P L M N A Q K R X E D class) (hX "xSet X") (hE "xSet E") (hD "xSet D"))
			(str mild-given #" /\ (" (node-text "M") #" /\ ~ paLT (pAdd (pMul u2 Q) u2) E) -> " (node-text "N"))
			(named `(Lmpd ,(on 'anl 'anl 'anr) (!! opsElim z (exp (Lsyl (lrc_freeIs hX hE hD) (iand (iand ,(on 'anl 'anl 'anl) (iand anrl (Lsyl lrlMildFree (iand ,(on 'anl 'anl 'anr) anrl)))) anlr)))))))
		(theorem F pub lrl_mildKeeps ((W P L M N A Q K Y class) (hA "xSet A"))
			#"(lrc_ready P L M A Q K /\ lrl_symbols M A Q Y) /\ (blm_same W M N /\ lrl_mild W A Q) -> lrc_ready P L N A Q K /\ lrl_symbols N A Q Y"
			(let ((keep (λ (old c) (keep-word by-ends '(Lsyl lrlAnyOrder (Lsyl lrc_readyNats anll)) old 'anrl (on 'anr 'anr 'anr) c kept))))
				(named `(iand (Lsyl (lrl_mildReady hA) (iand anll anr))
					(iand ,(on 'anl 'anr 'anl) (iand (iand ,(keep (on 'anl 'anr 'anr 'anl 'anl) "symbols") ,(keep (on 'anl 'anr 'anr 'anl 'anr) "undone-end")) ,(on 'anl 'anr 'anr 'anr)))))))

		# -- The symbol with the number V: room for it, and its fields as the ways have them
		(def F local lrlSymbolAt ((A Q Y X W class)) wff "pr X W e. Y -> lrc_isSymbol A Q W")
		(theorem F lrlSymbolAtC ((A Q Y X W Z V class)) #"X = Z /\ W = V -> (lrlSymbolAt A Q Y X W <-> lrlSymbolAt A Q Y Z V)" (proof (by congr)))
		(def F local lrlSymbolsAll ((A Q Y class) (dummy v w set)) wff "A. v A. w (pr v w e. Y -> lrc_isSymbol A Q w)")
		(theorem F lrlSymbolsUse ((A Q Y class) (x w set)) "lrlSymbolsAll A Q Y -> lrlSymbolAt A Q Y x w" (use-all '(x1 w1) '(x w) 'lrlSymbolAtC))
		(theorem F lrlSymbolOf ((M A Q Y class) (x w set)) "lrl_symbols M A Q Y -> lrlSymbolAt A Q Y x w" (named `(Lsyl lrlSymbolsUse ,(on 'anr 'anr))))
		(theorem F lrlSymbolSet ((M A Q Y class) (v d set)) #"lrl_symbols M A Q Y /\ lrn_symbol Y v d -> lrc_isSymbol A Q v"
			(named (open 'anr (list '(w l) `(Lmpd ,(on 'anr 'anl 'anl) (Lsyl lrlSymbolOf anll))))))
		(define F
			(lifted F 'lrl_symbolIs '(M A Q Y) '() '((v V) (d D)) (λ (v d) (str #"lrl_symbols M A Q Y /\ lrn_symbol Y " v " " d " -> lrc_isSymbol A Q " v)) 'lrlSymbolSet))
		(define E "(lrn_at (lrc_symbols A Q) V)")
		(theorem F lrlSymbolLia ((A B W U O class))
			#"((pNat A /\ pNat B) /\ (pNat W /\ (pNat U /\ pNat O))) /\ ((~ paLT B (pAdd A mz) /\ ~ paLT O U) /\ ~ paLT U (pAdd B (pMul u20 (ms W)))) -> pNat (pAdd B (pMul u20 W)) /\ (~ paLT (pAdd B (pMul u20 W)) A /\ ~ paLT O (pAdd (pAdd B (pMul u20 W)) u20))"
			(proof (by lia :cert (#false (((0 1)) ((1 1) (2 1)))))))
		(define nats '(Lsyl lrc_readyNats anl))
		(define nats-u `(Lsyl lrlAnyOrder ,nats))
		(theorem F lrl_symbolArea ((P L M A Q K V class)) (str #"lrc_ready P L M A Q K /\ lrc_isSymbol A Q V -> blm_area M " E " u20")
			(let ((lia `(Lsyl lrlSymbolLia (iand (iand (iand (Lsyl anl ,nats) (Lsyl lrc_nat_symbols ,nats)) (iand anrl (iand (Lsyl lrc_nat_undones ,nats) (Lsyl lrc_nat_out ,nats))))
						(iand (iand ,((by-ends 'order) nats-u 0 'symbols) (Lsyl lrc_undones_to_out ,nats)) anrr)))))
				`(Lsyl lrc_areaOf (iand anl (iand (iand (Lsyl anl ,lia) ,(n 32)) (Lsyl anr ,lia))))))
		(theorem F lrl_symbolsArea ((P L M A Q K class)) "lrc_ready P L M A Q K -> blm_area M (lrc_symbols A Q) mz"
			(let ((s '(Lsyl lrc_nat_symbols lrc_readyNats)))
				`(Lsyl lrc_areaOf (iand Lid (iand (iand ,s ,(n 0)) (iand
					(mpbid (noteqd ,(congr 'congr_paLT same '(opsSym (Lsyl blm_zero (Lsyl anl lrc_readyNats))))) ,((by-ends 'order) '(Lsyl lrlAnyOrder lrc_readyNats) 0 'symbols))
					(mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl blm_zero ,s))) (Lsyl lrc_symbols_to_out lrc_readyNats))))))))
		(define small (number-text (expt 2 58)))
		(theorem F lrlSmallLia ((B W class)) (str #"(pNat B /\ pNat W) /\ ~ paLT u800000000000 (pAdd (pAdd B (pMul u20 W)) u20) -> pNat W /\ paLT W " small) (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrlSumLia ((B W class)) #"pNat B /\ pNat W -> pAdd B (pAdd mz (pMul u20 W)) = pAdd B (pMul u20 W)" (proof (by lia)))
		(theorem F lrl_symbolSmall ((P L M A Q K V class)) (str #"lrc_ready P L M A Q K /\ lrc_isSymbol A Q V -> (pNat V /\ paLT V " small #") /\ cgr_sum (lrc_symbols A Q) (pAdd mz (pMul u20 V)) " E)
			(let ((two `(iand (Lsyl lrc_nat_symbols ,nats) anrl)))
				`(iand (Lsyl lrlSmallLia (iand ,two (Lsyl anr (Lsyl anl lrl_symbolArea)))) (iand (Lsyl lrlSumLia ,two) (Lsyl blm_baseBits lrl_symbolArea)))))
		(theorem F lrlSymbolsHas ((M A Q Y class)) #"lrl_symbols M A Q Y -> lrc_field M A blf_reader_symbols (lrc_symbols A Q) /\ lrc_field M A blf_reader_undone_end (lrc_todos A Q)" (named '(Lsyl anl anr)))
		# the items of the symbol V in a way with S for the symbols, from proofs of `lrc_ready`, `lrl_symbols` and `lrc_isSymbol`
		(define (symbol-keyed ready symbols is)
			(let ((small `(Lsyl lrl_symbolSmall (iand ,ready ,is))))
				`(((below V) . (Lsyl anl ,small)) ((base S) . (Lsyl lrl_symbolsArea ,ready)) ((base E) . (Lsyl lrl_symbolArea (iand ,ready ,is)))
					((load A "reader_symbols") . (Lsyl anl (Lsyl lrlSymbolsHas ,symbols))) ((fact (add (at S 0) (lin 0 (32 V)))) . (Lsyl anr ,small)))))
))
