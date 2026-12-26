# The octets of a string as places in the text, which is at H: they are read from O on, behind the quote at the index q. And the symbol `utf8`
(define-library (frontend lisp reader proof strings)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) mps congr)
		(only (frontend sx text terms) num-set)
		(only (frontend sx source tac) tset)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof owns) letters turned)
		(prefix (only (frontend lisp reader proof octetlist) F) frontend/lisp/reader/proof/octetlist:)
		(prefix (only (frontend lisp reader proof textloads) F) frontend/lisp/reader/proof/textloads:)
		(prefix (only (frontend lisp reader proof texts) F) frontend/lisp/reader/proof/texts:)
		(prefix (only (frontend lisp reader proof quoted) F) frontend/lisp/reader/proof/quoted:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/strings"))
		(import-unit F frontend/lisp/reader/proof/octetlist:F)
		(import-unit F frontend/lisp/reader/proof/textloads:F)
		(import-unit F frontend/lisp/reader/proof/texts:F)
		(import-unit F frontend/lisp/reader/proof/quoted:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))

		(theorem F pub lrc_symbolUtf8 ((Y class)) "lrc_knows Y -> lrn_symbol Y mz ln_utf8"
			(let* ((text (string->list "utf8")) (back (reverse text)))
				`(Lsyl (lrnOwnSymbol ,(tset (letters back))) (iand ,(on 'anl 'anl 'anl 'anl)
					(Lsyl (lrnNamedPut ,(tset (letters text))) (La1i (iani lrcPlain0 (iani ,(turned back '()) mEqId))))))))

		# -- The places from O on
		(def F lrc_from ((O class) (dummy i x set)) class #"relationClass i x (pNat i /\ x = pAdd O i)")
		(theorem F lrcFromPlaceC ((O I J X Y class)) #"I = J /\ X = Y -> (pNat I /\ X = pAdd O I <-> pNat J /\ Y = pAdd O J)" (proof (by congr)))
		(theorem F lrcFromAt ((O class) (i x set)) #"pr i x e. lrc_from O <-> pNat i /\ x = pAdd O i"
			'(bitr (bicom xEdge) (!! relationAt j y (exp (Lsyl lrcFromPlaceC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(define F
			(lifted F 'lrc_fromPut '(O) '() `((i I ,(on 'anl)) (x X)) (λ (i x) (str "pNat " i #" /\ " x " = pAdd O " i " -> pr " i " " x " e. lrc_from O")) '(bi2i lrcFromAt)))

		# -- The place behind the quote, as the text ends below 2^47
		(define most "u800000000000")
		(define low "u10000000000000000")
		(theorem F lrcNoWrap ((X Y class)) (str #"(pNat X /\ paLT X " low #") /\ (paRem X (pow2 u40) Y /\ yb_bits u40 Y) -> Y = X")
			(mps 'word_remUnique (n (expt 2 64)) (on 'anr 'anr 'anr 'anl) (on 'anl 'anl)
				`(mpbid ,(congr 'congr_paRem same '(La1i abp_pow64) same) ,(on 'anr 'anl)) (mps 'word_remSmall (n (expt 2 64)) (on 'anl 'anl) (on 'anl 'anr))))
		(define in-text (str #"((pNat H /\ pNat Q) /\ ~ paLT " most #" (pAdd H Q)) /\ (pNat K /\ paLT (ms K) Q)"))
		(theorem F lrcQuoteLow ((H Q K class)) (str in-text #" -> pNat (pAdd H K) /\ paLT (pAdd H K) " low) (proof (by lia :cert (#false ((1 1) (0 1))))))
		(theorem F lrcBehindLow ((H Q K E class)) (str "(" in-text #") /\ E = pAdd H K -> pNat (pAdd E u1) /\ paLT (pAdd E u1) " low) (proof (by lia :cert (#false ((0 1) (2 1) (1 1))))))
		(theorem F lrcBehindIs ((H Q K E O class)) (str "(" in-text #") /\ (E = pAdd H K /\ O = pAdd E u1) -> O = pAdd H (ms K)") (proof (by lia :cert ((0 1) (1 1)))))
		(define sums #"((paRem (pAdd H K) (pow2 u40) E /\ yb_bits u40 E) /\ (paRem (pAdd E u1) (pow2 u40) O /\ yb_bits u40 O))")
		(theorem F lrcBehindQuote ((H Q K E O class)) (str "(" in-text #") /\ " sums " -> O = pAdd H (ms K)")
			(let ((first `(Lsyl lrcNoWrap (iand (Lsyl lrcQuoteLow anl) ,(on 'anr 'anl)))))
				`(Lsyl lrcBehindIs (iand anl (iand ,first (Lsyl lrcNoWrap (iand (Lsyl lrcBehindLow (iand anl ,first)) ,(on 'anr 'anr))))))))

		# -- An index of the text is below Q, and a string has no more octets than the text
		(theorem F lrcTextIndex ((M X Q T class) (bound i c b set)) #"lrc_octets M X Q T /\ pr i c e. T -> pNat i /\ paLT i Q"
			`(!! opsUse b (La1i blm_addSet) (Lsyl anl (Lsyl (!! lrcTextAt i c b) (iand anl anr)))))
		(define F (lifted F 'lrc_textIn '(M X Q T) '() '((i I) (c C)) (λ (i c) (str #"lrc_octets M X Q T /\ pr " i " " c " e. T -> pNat " i #" /\ paLT " i " Q")) '(!! lrcTextIndex i c b)))
		(define copied #"(lrc_octets M H Q T /\ lrc_copied T (ms q) v s)")
		(theorem F lrc_stringIn ((M H Q T class) (q v s i set) (bound c set)) (str copied #" /\ paLT i v -> pNat (pAdd (ms q) i) /\ paLT (pAdd (ms q) i) Q")
			`(Lmpd (Lsyl (!! lrc_copiedAt c) (iand ,(on 'anl 'anr) anr)) (!! opsElim c (exp (Lsyl (lrc_textIn blm_addSet xSetS) (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl 'anl)))))))
		(theorem F lrcPastEnd ((K Q I class)) #"((pNat K /\ pNat Q) /\ I = Q) /\ paLT (pAdd (ms K) I) Q -> paLT mz mz" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lrc_stringShort ((M H Q T class) (q v s set) (bound i c set)) (str copied #" /\ (pNat q /\ pNat Q) -> ~ paLT Q v")
			`(Lmpd (La1i em) (eord
				(exp (!! opsUseNat i ,(on 'anl 'anr 'anr) (sylc absurd (La1i (ordIrrefl ,(bkM-nat 0))) (Lsyl lrcPastEnd (iand (iand ,(on 'anl 'anl 'anr) ,(on 'anr 'anr))
					(Lsyl anr (Lsyl (!! lrc_stringIn c) (iand ,(on 'anl 'anl 'anl) (mpbird (Lsyl word_ltCongL ,(on 'anr 'anr)) ,(on 'anl 'anr))))))))))
				(exp anr))))

		(theorem F lrc_stringFits ((M A Q T class) (q v s set)) #"(lrc_text M A Q T /\ lrc_copied T (ms q) v s) /\ (pNat q /\ pNat Q) -> ~ paLT Q v"
			(named `(Lmpd ,(on 'anl 'anl) (!! opsElim x (!! opsElim z (exp (Lsyl (!! lrc_stringShort i c) (iand (iand ,(on 'anr 'anr 'anr) ,(on 'anl 'anl 'anr)) ,(on 'anl 'anr)))))))))

		# -- The octets as a source for a copy that changes S, which is far from the text
		(theorem F lrcFirstIndex ((K I Q class)) #"(pNat K /\ pNat I) /\ (pNat Q /\ paLT (pAdd (ms K) I) Q) -> paLT (ms K) Q" (proof (by lia :cert ((0 1)))))
		(theorem F lrcPlaceSum ((H K I O X class)) #"((pNat H /\ pNat K) /\ pNat I) /\ (O = pAdd H (ms K) /\ X = pAdd O I) -> X = pAdd H (pAdd (ms K) I)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrcPlaceSpan ((H Q J X class)) (str #"((pNat H /\ pNat Q) /\ (pNat J /\ paLT J Q)) /\ X = pAdd H J -> "
			#"((pNat X /\ pNat (pAdd X u1)) /\ (pNat H /\ pNat (pAdd H Q))) /\ (~ paLT X H /\ ~ paLT (pAdd H Q) (pAdd X u1))") (proof (by lia :cert (#false (((0 -1)) ((0 1) (1 1)))))))
		(theorem F lrcPlaceBehind ((O I X Y class)) #"(pNat O /\ pNat I) /\ (X = pAdd O I /\ Y = pAdd X u1) -> pNat (pAdd u1 I) /\ Y = pAdd O (pAdd u1 I)" (proof (by lia :cert (#false ((0 1) (1 1))))))
		(define given (str #"(((blm_area M H Q /\ lrc_octets M H Q T) /\ blm_far S (blm_span H (pAdd H Q))) /\ ((pNat q /\ pNat v) /\ lrc_copied T (ms q) v s)) /\ "
			#"((paRem (pAdd H q) (pow2 u40) E /\ yb_bits u40 E) /\ (paRem (pAdd E u1) (pow2 u40) O /\ yb_bits u40 O))"))
		# for the octet c with the index i, at x
		(define one (str "((" given #") /\ (paLT i v /\ (pNat i /\ x = pAdd O i))) /\ (lrn_textAt T (ms q) i c /\ bytes_at s i c)"))
		(define g (on 'anl 'anl)) (define (in . steps) (apply pth (cons g steps))) (define at-i (on 'anl 'anr)) (define nat-i (pth at-i 'anr 'anl))
		(define area (in 'anl 'anl 'anl 'anl)) (define octets (in 'anl 'anl 'anl 'anr)) (define nat-q (in 'anl 'anr 'anl 'anl))
		(define read #"((blm_area M x u1 /\ mem_raw_loadRel M x u1 c) /\ blm_far S (blm_span x (pAdd x u1)))")
		(theorem F lrcStringOne ((M H Q T S E O class) (q v s i x c set)) (str one " -> " read)
			(let* ((pair (on 'anr 'anl 'anl)) (index `(Lsyl (lrc_textIn blm_addSet xSetS) (iand ,octets ,pair))) (nats (pth area 'anl 'anl)) (high (pth area 'anl 'anr))
					(first `(Lsyl lrcFirstIndex (iand (iand ,nat-q ,nat-i) (iand ,(snd nats) ,(snd index)))))
					(start `(Lsyl lrcBehindQuote (iand (iand (iand ,nats ,high) (iand ,nat-q ,first)) ,(in 'anr))))
					(place `(Lsyl lrcPlaceSum (iand (iand (iand ,(fst nats) ,nat-q) ,nat-i) (iand ,start ,(pth at-i 'anr 'anr)))))
					(there `(Lsyl (lrc_textLoad blm_addSet xSetS) (iand (iand ,area ,octets) ,pair))))
				`(iand (iand (mpbird ,(congr 'congr_blm_area same place same) ,(fst there)) (mpbird ,(congr 'congr_mem_raw_loadRel same place same same) ,(snd there)))
					(Lsyl blm_farLess (iand ,(in 'anl 'anl 'anr) (Lsyl blm_lessSpan (Lsyl blm_underEnds (Lsyl lrcPlaceSpan (iand (iand ,nats ,index) ,place)))))))))
		(theorem F lrc_stringSource ((M H Q T S E O class) (q v s set) (bound i x c y set)) (str given " -> lrc_source M S v mz (lrc_from O) s")
			(let* ((at '(Lsyl (bi1i lrcFromAt) (Lsyl anr anr))) (nat-o (on 'anl 'anl 'anr 'anr 'anr 'anr 'anl)) (old (λ (p) `(Lsyl ,p anl))))
				`(!! iald i (!! iald x (exp (Lmpd (Lsyl (!! lrc_copiedAt c) (iand ,(on 'anl 'anl 'anr 'anr) ,(on 'anr 'anl))) (!! eximd c (exp (!! xPut y blm_addSet
					,(let* ((one `(Lsyl lrcStringOne (iand (iand ,(on 'anl 'anl 'anl) (iand ,(on 'anl 'anl 'anr 'anl) ,(old (old at)))) ,(on 'anl 'anr)))))
						`(iand ,(on 'anl 'anr 'anr) (iand (orld (iand (La1i mEqId) (iand ,(fst one) (iand ,(snd one) anr))))
							(Lsyl (lrc_fromPut xSetS) (Lsyl lrcPlaceBehind (iand (iand ,(old nat-o) ,(old (old (fst at)))) (iand ,(old (old (snd at))) anr))))))))))))))))

		# -- The arena up to its end Z is far from the text, and a datum writes only there
		(theorem F lrc_textFar ((A Z H Q class)) #"((pNat A /\ pNat Z) /\ (pNat H /\ pNat (pAdd H Q))) /\ (~ paLT A (pAdd H Q) \/ ~ paLT H Z) -> blm_far (blm_span A Z) (blm_span H (pAdd H Q))"
			'(Lsyl blm_farSpan (iand anl (Lmpd anr (eord (exp (orrd anr)) (exp (orld anr)))))))
		(theorem F lrc_writesIn ((P L M A Q K U I Z class) (hZ "xSet Z")) #"(lrc_ready P L M A Q K /\ lrc_placed A Q U I) /\ lrc_ends M A Q Z -> blm_less (lrc_writes A Q I) (blm_span A Z)"
			(let ((e (λ steps (apply pth (cons 'lrcPlacedEnds steps)))))
				`(Lsyl (lrc_writesLess hZ) (iand ,(e 'anl) (iand (iand (iand ,(e 'anr 'anr 'anl 'anl 'anl) (Lsyl lrcPlacedLow lrcPlacedEnds)) ,(e 'anr 'anr 'anl 'anr)) ,(e 'anr 'anr 'anr))))))
))
