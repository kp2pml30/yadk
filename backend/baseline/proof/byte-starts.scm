# What `octets` of the start means: its items are the term of the pass for a constant of octets, 8 of them in each word of its list
(define-library (backend baseline proof byte-starts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend lisp push letters) mp* is-nat value digits)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof terms) str)
		(only (backend baseline proof means) sets-to const set-of nothing item-of item-set before before-set tag)
		(only (backend baseline proof startings) constant kept inside number-of tag-term put-term x y)
		(prefix (only (backend baseline proof startings) F) backend/baseline/proof/startings:)
		(prefix (only (backend baseline proof stores) F) backend/baseline/proof/stores:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/byte-starts"))
		(import-unit F backend/baseline/proof/startings:F)
		(import-unit F backend/baseline/proof/stores:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (nat k) `(La1i ,(is-nat k)))
		(define (val k) `(La1i ,(value k)))
		(define many "u8000000")
		(define size-text "(pAdd u8 (pMul u8 Ev))")
		(define len "(natv (list_len Ls))")

		# --The room of the object: a word for the head and 1 for each of the list
		(define few (str #"pNat E /\ paLT E " many))
		(theorem F blz_byteRoom ((E class)) (str few " -> paLT (pAdd u8 (pMul u8 E)) " (number-text (expt 2 40))) (proof (by lia :cert ((0 8)))))
		(theorem F blz_byteLess ((E class)) (str few " -> paLT (pAdd u8 (pMul u8 E)) " (number-text (expt 2 64))) (proof (by lia :cert ((0 8)))))
		(theorem F blz_byteSize ((E class)) "pNat E -> pNat (pAdd u8 (pMul u8 E))" (proof (by lia)))
		(theorem F blz_byteHead ((E class)) "pNat E -> ~ paLT (pAdd u8 (pMul u8 E)) u8" (proof (by lia)))
		(theorem F blz_byteEights ((E class)) "pNat E -> pAdd u8 (pMul u8 E) = pMul u8 (pAdd u1 E)" (proof (by lia)))
		(theorem F blz_byteFits ((N E class)) #"(pNat N /\ pNat E) /\ paLT N (pMul u8 E) -> paLT (pAdd u8 N) (pAdd u8 (pMul u8 E))" (proof (by lia :cert ((0 1)))))
		(theorem F blz_byteOnlyC ((L V E D class)) "E = D -> (lz_onlyAt L V E <-> lz_onlyAt L V D)" (proof (by congr)))

		# --What is known: the words Xl, Ev of them, have the octets of the list Ls
		(define more (str #"((blz_storeTurns Rr /\ (pNat Ev /\ paLT Ev " many #")) /\ (blz_octets sx_Z sx_Z Ev Xl Ls /\ sx_isList abs_byte Ls))"))
		(define turns (λ (p) (pth p 'anl 'anl)))
		(define few-words (λ (p) (pth p 'anl 'anr)))
		(define octets (λ (p) (pth p 'anr 'anl)))
		(define bytes (λ (p) (pth p 'anr 'anr)))
		(define (nats p) (fst `(Lsyl abs_octSeq ,(bytes p))))
		(define facts
			(str "((Ec = lp_bytes (sxd_bytes Ls) /\\ (paLT " len " " many " /\\ (natv Wn = lz_isBytes " len #" /\ yb_bits u40 (natv Wn)))) /\ (natv On = " size-text " /\\ paLT " len " (pMul u8 Ev)))"))

		# --The items from the block on: the word, the octets, and the slot
		(define eight (const 8))
		(define none (const 0))
		(define stored
			(let ((item (item-of "op-put-words" nothing nothing nothing nothing nothing eight)) (count (cons "Ev" 'hEv)) (list-of (cons "Xl" 'hXl)) (given (on 'anl 'anl 'anr 'anr 'anr 'anr)))
				(list
					`(mpbid (Lsyl blz_storeC (iand ,(val 8) ,same))
						(Lsyl (blz_storeShows hDn ,(list-ref kept 3) ,(cadr kept) xSetS xSetS ,(set-of none) ,(set-of none) ,(set-of eight) hEv hXl hLs)
							(iand (iand ,(turns given) ,(car kept))
								(iand ,(octets given) (iand ,(nat 8) (mpbird (Lsyl blz_storeRoomC ,(val 8)) (Lsyl blz_byteRoom ,(few-words given))))))))
					(sets-to 's_lz_octetsSet 'hLs (set-of eight) (set-of none) (set-of none) (cadr kept))
					(before item count list-of kept) (before-set item count list-of kept))))
		(define (octets-term k more)
			(list (str "(s_lz_octets Ls " (digits 8) " sx_Z sx_Z " (car k) ")") (mp* 's_lz_octetsTy (nats more) (nat 8) (nat 0) (nat 0) (cadr k)) same))

		(define (size-is facts) (pth facts 'anr 'anl))
		(define (size-fits facts more)
			(let* ((e (few-words more)) (low `(mtbird (Lsyl word_ltCongL ,(size-is facts)) (Lsyl blz_byteHead ,(fst e)))))
				(cons `(mpbird (Lsyl lzqBitsC ,(size-is facts)) (Lsyl skxBits (iand (Lsyl blz_byteSize ,(fst e)) (Lsyl blz_byteLess ,e)))) `(Lsyl lzqNotNone ,low))))
		(define (made next facts number k more)
			(let* ((word (pth facts 'anl 'anr)) (e (few-words more)) (fits (size-fits facts more)) (slot (put-term 2 (number 'Vn) 1 k)) (seq `(Lsyl abs_octSeq ,(bytes more)))
					(len-nat `(Lsyl natvNat (sylc list_lenTy ,(nats more) (La1i sxt_NatSized)))) (at (snd next)))
				`(Lsyl (lz_madeBytes sxd_natvSet sxd_trSet sxd_trSet sxd_spSet sxd_natvSet sxd_natvSet)
					(iand (iand ,(fst next) (iand ,(fst at) (iand ,(pth at 'anr 'anl) (mpbid (Lsyl blz_byteOnlyC ,(pth facts 'anl 'anl)) ,(pth at 'anr 'anr)))))
						(iand
							(iand (iand ,word ,(snd seq))
								(iand (Lsyl natvNat ,(cadr (number 'On))) (mtbird (Lsyl word_ltCongL ,(size-is facts)) (Lsyl blz_byteHead ,(fst e)))))
							(mpbid (Lsyl lzqPourC ,(caddr slot))
								(Lsyl lz_octetsPour (iand
									(iand (iand ,(bytes more) ,(cadr slot)) (Lsyl x_seqView (Lsyl lzxLeSeq (iand (La1i ,(bkM-nat 8)) (Lsyl natvNat ,(cadr (number 'Wn)))))))
									(iand
										(iand (sylc pAddNat (La1i ,(bkM-nat 1)) ,(fst e)) (mEqTrd ,(size-is facts) (Lsyl blz_byteEights ,(fst e))))
										(iand ,(pth (car fits) 'anr 'anr)
											(mpbird (Lsyl ordLtCongR ,(size-is facts)) (Lsyl blz_byteFits (iand (iand ,len-nat ,(fst e)) ,(pth facts 'anr 'anr))))))))))))))

		(define F (constant F "octets" '(Wn On) 0
			(tag inside stored (number-of 'Wn 'anr 'anr 'anl) x y)
			(λ (number k more) (tag-term (number 'Wn) (octets-term (put-term 2 (number 'Vn) 1 k) more)))
			facts '() made
			(list (cons 'size (number-of 'On 'anr 'anr 'anr 'anl)) (cons 'more more) (cons 'extra '(Ev Xl Ls)) (cons 'classes '(Rr)) (cons 'size-fits size-fits))))
	))
