# While `octets-slot` writes its list: what is changed since the call, the words that it relies on, and which of its octets are there
(define-library (frontend lisp reader proof octetstate)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (backend baseline proof common) offset)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof arena) by-parts)
		(only (frontend lisp reader proof adds) ordered)
		(only (frontend lisp reader proof constway) most)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp reader proof octetlist) by-list list-end)
		(prefix (only (frontend lisp reader proof slotof) F) frontend/lisp/reader/proof/slotof:)
		(prefix (only (frontend lisp reader proof octetlist) F) frontend/lisp/reader/proof/octetlist:))
	(export F first-octet octets-end)
	(begin
		(define F (unit "frontend/lisp/reader/proof/octetstate"))
		(import-unit F frontend/lisp/reader/proof/slotof:F)
		(import-unit F frontend/lisp/reader/proof/octetlist:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define first-octet "(pAdd U u40)")
		(define octets-end "(pAdd (pAdd U u40) F)")

		# -- The places in the record at U
		(define nums #"((pNat U /\ pNat E) /\ ((pNat F /\ pNat B) /\ pAdd F B = pMul u8 E))")
		(define (span-in F name from size)
			(add-theorem F name '((U E F B class)) (str nums " -> (pNat " from #" /\ pNat " size #") /\ (~ paLT " from #" U /\ ~ paLT " list-end " (pAdd " from " " size "))")
				(if (member name '(lrcSpanOctets lrcSpanPads)) '(:steps (by lia :cert (#false (#false ((0 1)))))) '(:steps (by lia)))))
		(define F (span-in F 'lrcSpanRecord "U" "u40"))
		(define F (span-in F 'lrcSpanList first-octet "(pMul u8 E)"))
		(define F (span-in F 'lrcSpanOctets first-octet "F"))
		(define F (span-in F 'lrcSpanPads octets-end "B"))
		(define F (span-in F 'lrcSpanFirst first-octet "mz"))
		(define F (span-in F 'lrcSpanEnd list-end "mz"))
		(theorem F lrcSpanNats ((U E F B class)) (str nums " -> ((pNat " first-octet #" /\ pNat " octets-end #") /\ (pNat " list-end " /\\ pNat (pAdd " octets-end #" B))) /\ (~ paLT " octets-end " " first-octet #" /\ ~ paLT " list-end " U)") (proof (by lia)))
		(theorem F lrcOctArea ((P L M A Q K U C D T class))
			#"(lrc_ready P L M A Q K /\ ((pNat U /\ ~ paLT U A) /\ (pNat T /\ ~ paLT (lrc_out A Q) T))) /\ ((pNat C /\ pNat D) /\ (~ paLT C U /\ ~ paLT T (pAdd C D))) -> blm_area M C D"
			(let* ((ready (on 'anl 'anl)) (sized `(Lsyl lrc_readyNats ,ready)) (nat-u (on 'anl 'anr 'anl 'anl)) (nat-t (on 'anl 'anr 'anr 'anl)) (nats (on 'anr 'anl)))
				`(Lsyl lrc_areaOf (iand ,ready (iand ,nats (iand
					(Lsyl lrcPartsUpTo (iand (iand (iand ,(fst sized) ,nat-u) ,(fst nats)) (iand ,(on 'anl 'anr 'anl 'anr) ,(on 'anr 'anr 'anl))))
					(Lsyl lrcPartsUpTo (iand (iand (iand (sylc pAddNat ,(fst nats) ,(snd nats)) ,nat-t) (Lsyl lrc_nat_out ,sized)) (iand ,(on 'anr 'anr 'anr) ,(on 'anl 'anr 'anr 'anr))))))))))

		# -- The order of a part of the list from V to W
		(define (listing v w e)
			(str #"((pNat A /\ pNat Q) /\ ((pNat U /\ ~ paLT U (lrc_consts_at A Q)) /\ ((pNat " v #" /\ ~ paLT " v #" U) /\ ((pNat " w #" /\ ~ paLT " w " " v #") /\ (((pNat " e #" /\ ~ paLT " e " " w #") /\ ~ paLT (lrc_out A Q) " e #") /\ (pNat Z /\ ~ paLT Z (lrc_out A Q)))))))"))
		(theorem F lrcListOrder ((A Q U V W E Z class))
			(str "(" ordered #") /\ ((pNat V /\ ~ paLT V U) /\ ((pNat W /\ ~ paLT W V) /\ ~ paLT E W)) -> " (listing "V" "W" "E"))
			(let ((end (on 'anl 'anr 'anr 'anl)))
				`(iand ,(on 'anl 'anl) (iand ,(on 'anl 'anr 'anl) (iand ,(on 'anr 'anl) (iand ,(on 'anr 'anr 'anl)
					(iand (iand (iand ,(pth end 'anl 'anl) ,(on 'anr 'anr 'anr)) ,(pth end 'anr)) ,(on 'anl 'anr 'anr 'anr))))))))
		(define (part-in F name v w)
			(add-theorem F name '((U E F B class)) (str nums " -> (pNat " v #" /\ ~ paLT " v #" U) /\ ((pNat " w #" /\ ~ paLT " w " " v #") /\ ~ paLT " list-end " " w ")") (if (eq? name 'lrcPartOctets) '(:steps (by lia :cert (#false (#false ((0 1)))))) '(:steps (by lia)))))
		(define F (part-in F 'lrcPartRecord "(pAdd U mz)" first-octet))
		(define F (part-in F 'lrcPartNone first-octet first-octet))
		(define F (part-in F 'lrcPartOctets first-octet octets-end))
		(define F (part-in F 'lrcPartAll first-octet list-end))

		# -- What stays while the octets are written
		(def F local lrcWriting ((L M A Q U E F S C X H V O class)) wff
			(str "((blm_same (lrc_gets A Q) M O /\\ blm_same (lrc_adds A U " list-end #") M O) /\ lrc_listed L A U E F S C X H V O)"))
		(theorem F lrcLessThen ((S T R class) (bound x y set)) #"blm_less S T /\ blm_less T R -> blm_less S R"
			(named `(!! iald x (!! iald y (exp (Lsyl blm_underLess (iand (Lsyl (!! blm_lessAt1 x y) (iand anll anr)) anlr)))))))
		(theorem F lrcPartGets ((A Q U V W E Z class) (bound x y set)) (str (listing "V" "W" "E") " -> blm_less (blm_span V W) (lrc_gets A Q)")
			(named '(Lsyl (!! lrcLessThen x y) (iand lrc_partTakes (Lsyl lrc_takesGets anl)))))
		(theorem F lrcWritingMoves ((L M A Q U E F S C X H V O N W Z class) (bound x set) (hU "xSet U"))
			(str (listing first-octet "W" list-end) #" /\ (lrcWriting L M A Q U E F S C X H V O /\ blm_same (blm_span " first-octet " W) O N) -> lrcWriting L M A Q U E F S C X H V N")
			(let* ((old (on 'anr 'anl)) (step (on 'anr 'anr)) (more (λ (before less) `(Lsyl blm_sameThen (iand ,before (Lsyl blm_sameLess (iand (Lsyl ,less anl) ,step)))))))
				(named `(iand (iand ,(more (pth old 'anl 'anl) 'lrcPartGets) ,(more (pth old 'anl 'anr) 'lrc_partAdds))
					(Lsyl (!! lrc_listedStays x hU) (iand (iand (iand (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr 'anl 'anl)) ,((by-list 'order) 'anl (offset "blc_size_reader") 'U)) ,step) ,(snd old)))))))
		(theorem F lrcFillStill ((M N Q S I class) (bound x y u v w set)) #"(blm_same mz M N /\ (bytes_seq S I /\ (pNat Q /\ pNat I))) /\ lrc_fill M Q S I -> lrc_fill N Q S I"
			(let ((nat-q (on 'anl 'anr 'anr 'anl)) (zero `(La1i ,(bkM-nat 0))))
				(named `(Lsyl (!! lrc_fillStays x y u) (iand (iand (iand (Lsyl (!! lrcSameNone x y u) ,(on 'anl 'anl))
					(Lsyl blm_farSpan (iand (iand (iand ,zero ,zero) (iand ,nat-q (sylc pAddNat ,nat-q ,(on 'anl 'anr 'anr 'anr)))) (orld (Lsyl lrcNoneBelow ,nat-q))))) ,(on 'anl 'anr)) anr)))))

		# -- The loops from their first turn
		(theorem F lrcNoWords ((Q class)) "pNat Q -> mz = pMul u8 mz" (proof (by lia)))
		(theorem F lrcFillC ((M Q S I J class)) "I = J -> (lrc_fill M Q S I <-> lrc_fill M Q S J)" (proof (by congr)))
		(define F
			(lifted F 'lrcZeroThenFrom '(P L R M A D E S I K) '((b set)) '((m O))
				(λ (m) (str #"lrcZeroThen P L R M A D E S I K b /\ lrc_zeroed M D E I " m " -> blp_ok P L R bln_constant_no_words_31 " m " (sxd_from1 (cgr_w I (cgr_w A (cgr_w E (cgr_w D (cgr_w S mz)))))) b K"))
				'(!! lrcZeroThenAt m)))
		(define F
			(lifted F 'lrcCopyThenFrom '(P L R M A E H S Q W Z I K) '((b set)) `((m O) (x X ,(on 'anr 'anr 'anr 'anr 'anl)))
				(λ (m x) (str #"lrcCopyThen P L R M A E H S Q W Z I K b /\ lrc_copying M Q E W Z I " x " " m " -> blp_ok P L R bln_copy_octets " m " (sxd_from1 (cgr_w I (cgr_w " x " (cgr_w E (cgr_w H (cgr_w A (cgr_w S (cgr_w Q mz)))))))) b K"))
				'(!! lrcCopyThenAt m x)))
		(define F (lifted F 'lrc_failsWith '(P L R M A Q N) '((b set) (bound m set)) '((w W))
			(λ (w) (str #"lrc_fails P L R M A Q N b /\ (blm_same (lrc_gets A Q) M m /\ yb_bits u40 " w ") -> blp_ok P L R lrc_unreadable m (lrc_two A " w ") b N")) '(!! lrc_failsAt m w)))

		# -- The numbers behind the list
		(theorem F lrcListCount ((C J E class)) #"((pNat C /\ pNat J) /\ pNat E) -> pAdd u1 (pAdd (pAdd C J) E) = pAdd C (pAdd J (ms E))" (proof (by lia)))
		(theorem F lrcListMany ((C J E class)) (str #"((pNat C /\ pNat J) /\ pNat E) /\ ~ paLT " (number-text most) #" (pAdd u1 (pAdd (pAdd C J) E)) -> (pNat C /\ pNat (pAdd J (ms E))) /\ ~ paLT blv_most (pAdd C (pAdd J (ms E)))") (proof (by lia :cert (#false ((0 1))))))
		(theorem F lrcListSlot ((S J E class)) #"((pNat S /\ pNat J) /\ ~ paLT J S) /\ pNat E -> pNat (pAdd J (ms E)) /\ ~ paLT (pAdd J (ms E)) (ms S)" (proof (by lia :cert (#false ((0 1))))))
))
