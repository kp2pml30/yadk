# The arena and the memory of the collector as 1 memory, where a collection is asked for
(define-library (backend collector proof united)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:)
		(prefix (only (backend collector proof done) F) backend/collector/proof/done:)
		(prefix (only (backend collector proof room) F) backend/collector/proof/room:)
		(prefix (only (backend collector proof cells) F) backend/collector/proof/cells:)
		(prefix (only (backend collector proof parted) F) backend/collector/proof/parted:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/united"))
		(import-unit F backend/collector/proof/state:F)
		(import-unit F backend/collector/proof/done:F)
		(import-unit F backend/collector/proof/room:F)
		(import-unit F backend/collector/proof/cells:F)
		(import-unit F backend/collector/proof/parted:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(define one `(La1i ,(bkM-nat 1)))
		(define page-size `(La1i ,(bkM-nat #x10000)))
		(define (uses names p body) `(Lmpd ,p ,(elim names body)))

		# --A window can be read if each place of it can
		(define first-index `(iand anrl (mpbird (Lsyl congr_paLT (iand anrr ,same)) (La1i ,(bkM-lt 0 1)))))
		(theorem F cgo_atC1 ((M class) (a c b set)) "a = c -> (pr a b e. M <-> pr c b e. M)" (proof (by congr)))
		(theorem F cgo_atC ((M class) (a c b set)) "a = c -> (bytes_at M a b <-> bytes_at M c b)" '(bitrd (La1i xEdge) (bitrd cgo_atC1 (La1i (bicom xEdge)))))
		(theorem F cgo_ix1 ((W class) (i z b set) (bound j set)) #"pNat i /\ (finiteNat z /\ z = mz) -> (bytes_at (bytes_slice W i u1) z b <-> bytes_at W i b)"
			`(!! opsUse j (La1i ,V) (bitrd (Lsyl bytes_sliceIndex (mEqTrd (Lsyl (mEqTrd (Lsyl Taddeq2 anrr) (Lsyl pAdd0 anl)) anl) (opsSym anr)))
				(bitrd (Lsyl bian1 (Lsyl ,first-index anl)) (Lsyl cgo_atC anr)))))
		(theorem F cgo_ix ((W class) (i z b set)) #"pNat i /\ (finiteNat z /\ z = mz) -> (bytes_at (bytes_slice W i u1) z b <-> bytes_at W i b)" '(!! cgo_ix1 j))
		(define at-place #"pNat i /\ mem_raw_readable W i u1")
		(theorem F cgo_some ((W class) (bound i b z set)) (str at-place " -> E. b bytes_at W i b")
			`(!! opsUseNat z (La1i pZeroNat) (Lmpd (sylc (!! bytes_total z b) (Lsyl anr anl) ,first-index) (!! eximd b (bi1d (Lsyl cgo_ix (iand (Lsyl anl anl) anr)))))))
		(theorem F cgo_bound ((W class) (bound i b z set)) (str at-place " -> bytes_at W i b -> word_below word_mod8 b")
			`(exp (!! opsUseNat z (La1i pZeroNat) (Lsyl anr (sylc (!! bytes_bound z b) (Lsyl anr anll) (mpbird (Lsyl cgo_ix (iand (Lsyl anl anll) anr)) anlr))))))
		(theorem F cgo_only ((W class) (bound i b c z set)) (str at-place " -> bytes_at W i b -> bytes_at W i c -> b =s c")
			(let ((ix `(Lsyl cgo_ix (iand (Lsyl anl ,(up 3)) anr))))
				`(exp (exp (!! opsUseNat z (La1i pZeroNat) (Lmpd (mpbird ,ix ,(at 3 2)) (sylc (!! bytes_unique z b c) (Lsyl anr ,(up 3)) (mpbird ,ix ,(at 3 1)))))))))
		(def F local cgo_all ((W A K class) (dummy i set)) wff #"A. i (seq_win A K i -> mem_raw_readable W i u1)")
		(theorem F cgo_allAt ((W A K class) (bound i set)) #"cgo_all W A K -> seq_win A K i -> mem_raw_readable W i u1" (inst '(i)))
		(theorem F cgo_allI ((W A K class) (bound i set)) #"A. i (seq_win A K i -> mem_raw_readable W i u1) -> cgo_all W A K" 'Lid)
		(theorem F cgo_winI ((A K class) (j set) (bound k set)) #"word_below K k /\ pAdd A k = j -> seq_win A K j" (named '(!! iex k)))
		(define window #"((pNat A /\ pNat K) /\ cgo_all W A K)")
		(theorem F cgo_placeAt ((W A K class) (bound k j set)) (str window #" /\ (word_below K k /\ pAdd A k = j) -> pNat j /\ mem_raw_readable W j u1")
			`(iand (mpbid (Lsyl obl_natC anrr) (sylc pAddNat ,(pth 'anl 'anl 'anl) (word_belowNat anrl))) ,(mps '(!! cgo_allAt j) (pth 'anl 'anr) '(Lsyl (!! cgo_winI k) anr))))
		(theorem F cgo_readAll1 ((W A K class) (bound t k b c j set)) (str window " -> mem_raw_readable W A K")
			(let* ((a-nat (λ (d) (pth (up d) 'anl 'anl))) (in (λ (d i) `(Lsyl (bi1i (!! bytes_sliceAt j)) ,(at d i)))))
				(named `(iand (iand (iand (iand ,(pth 'anl 'anr) (La1i (!! ax_gen t bytes_cleanRel)))
						,(all '(k) `(exp (!! opsUseNat j (sylc pAddNat ,(a-nat 1) (word_belowNat anr))
							(Lmpd (Lsyl (!! cgo_some j b) (Lsyl (!! cgo_placeAt k j) (iand ,(up 2) (iand ,(at 2 1) (opsSym anrr)))))
								(!! eximd b (bi2d (abp_ix ,(at 2 1) (opsSym anrr)))))))))
						,(all '(k b) `(exp (iand ,(fst (in 1 1)) ,(uses '(j) (snd (in 1 1))
							(mps '(!! cgo_bound j b) `(Lsyl (!! cgo_placeAt k j) (iand ,(up 2) (iand ,(fst (in 2 1)) anrl))) 'anrr))))))
					,(all '(k b c) `(exp (exp ,(uses '(j) (snd (in 2 1))
						(mps '(!! cgo_only j b c) `(Lsyl (!! cgo_placeAt k j) (iand ,(up 3) (iand ,(fst (in 3 1)) anrl))) 'anrr
							`(mpbid (abp_ix ,(fst (in 3 1)) anrl) ,(at 3 2)))))))))))
		(theorem F cgo_readAll ((W A K class)) (str window " -> mem_raw_readable W A K") (named 'cgo_readAll1))

		# --The places where `M` has something, and what `N` has at the others
		(def F local cgo_has ((M class) (dummy i b set)) class "{i | E. b bytes_at M i b}")
		(theorem F cgo_hasC ((M class) (a c set) (bound b set)) "a = c -> (E. b bytes_at M a b <-> E. b bytes_at M c b)" '(!! exeqd b cgo_atC))
		(theorem F cgo_hasAt ((M class) (i set) (bound b set)) "i e. cgo_has M <-> E. b bytes_at M i b"
			(named `(ibii (!! sx_abE q1 q2 cgo_hasC) (sylc (!! sx_abI q1 q2 cgo_hasC) (La1i ,V) Lid))))
		(def F local cgo_own ((N M class)) class "cgd_part N (cgd_rest (cgo_has M))")
		(theorem F cgo_ownSet ((M class) (n set)) "xSet (cgo_own n M)" `(cgd_partSet ,V))
		(theorem F cgo_ownAt ((N M class) (i set) (bound b set)) #"bytes_at (cgo_own N M) i b <-> bytes_at N i b /\ ~ E. b bytes_at M i b"
			'(bitr cgd_partAt (aneq2i (bitr cgd_restAt (ax_mp tru (noteqd (La1i (!! cgo_hasAt b))))))))

		# 1 octet: `n`, `a`, `p` and `e` say that of the program's side, the arena, `M` and `E`; `x`, `y`, `z`, `w` that there is any
		(define given (str #"(((m <-> n \/ a) /\ (n <-> p \/ e)) /\ ((~ (x /\ y) /\ ~ (z /\ w)) /\ "
			#"(((z -> x) /\ (p -> z)) /\ ((a -> y) /\ (e -> w)))))"))
		(define (m-is d) (pth (up d) 'anl 'anl))
		(define (n-is d) (pth (up d) 'anl 'anr))
		(define (no-xy d) (pth (up d) 'anr 'anl 'anl))
		(define (no-zw d) (pth (up d) 'anr 'anl 'anr))
		(define (then d . path) (apply pth (cons (up d) (cons 'anr (cons 'anr path)))))
		(theorem F cgo_wff1 ((m n a p e x y z w wff)) (str given #" -> (m <-> p \/ m /\ ~ z)")
			`(ibid
				(exp (casesd
					(exp (orld (Lmpd (mpbid ,(m-is 2) ,(at 2 1)) (eord
						(exp (Lmpd (mpbid ,(n-is 3) anr) (eord idd (exp (sylc absurd ,(no-zw 4) (iand ,(at 4 2) (Lmpd anr ,(then 4 'anr 'anr))))))))
						(exp (sylc absurd ,(no-xy 3) (iand (Lmpd ,(at 3 2) ,(then 3 'anl 'anl)) (Lmpd anr ,(then 3 'anr 'anl)))))))))
					(exp (orrd (iand ,(at 2 1) anr)))))
				(eord (exp (mpbird ,(m-is 1) (orld (mpbird ,(n-is 1) (orld anr))))) (La1i anl))))
		(theorem F cgo_wff2 ((m n a p e x y z w wff)) (str given #" -> (m /\ ~ z <-> e \/ a)")
			`(ibid
				(exp (Lmpd (mpbid ,(m-is 1) anrl) (eord
					(exp (Lmpd (mpbid ,(n-is 2) anr) (eord (exp (sylc absurd (Lsyl anr ,(at 3 1)) (Lmpd anr ,(then 3 'anl 'anr)))) (exp (orld anr)))))
					(exp (orrd anr)))))
				(eord
					(exp (iand (mpbird ,(m-is 1) (orld (mpbird ,(n-is 1) (orrd anr)))) (mtd ,(no-zw 1) (exp (iand anr (Lmpd ,(at 2 1) ,(then 2 'anr 'anr)))))))
					(exp (iand (mpbird ,(m-is 1) (orrd anr)) (mtd ,(no-xy 1) (exp (iand (Lmpd anr ,(then 2 'anl 'anl)) (Lmpd ,(at 2 1) ,(then 2 'anr 'anl))))))))))

		(theorem F cgo_anyIn ((N M W class) (bound i b set)) "obl_split N M W -> E. b bytes_at M i b -> E. b bytes_at N i b"
			'(!! eximd b (exp (mpbird (Lsyl anl (Lsyl (!! obl_at i b) anl)) (orld anr)))))
		(define splits #"obl_split N J A /\ obl_split J M E")
		(define (split-at p) `(Lsyl (!! obl_at i b) ,p))
		(theorem F cgo_given ((N J A M E class) (bound i b set))
			(str splits #" -> ((bytes_at N i b <-> bytes_at J i b \/ bytes_at A i b) /\ (bytes_at J i b <-> bytes_at M i b \/ bytes_at E i b)) /\ "
				#"((~ (E. b bytes_at J i b /\ E. b bytes_at A i b) /\ ~ (E. b bytes_at M i b /\ E. b bytes_at E i b)) /\ "
					#"(((E. b bytes_at M i b -> E. b bytes_at J i b) /\ (bytes_at M i b -> E. b bytes_at M i b)) /\ ((bytes_at A i b -> E. b bytes_at A i b) /\ (bytes_at E i b -> E. b bytes_at E i b))))")
			`(iand (iand (Lsyl anl ,(split-at 'anl)) (Lsyl anl ,(split-at 'anr))) (iand (iand (Lsyl anr ,(split-at 'anl)) (Lsyl anr ,(split-at 'anr)))
				(iand (iand (Lsyl cgo_anyIn anr) (La1i (!! iex b))) (iand (La1i (!! iex b)) (La1i (!! iex b)))))))
		(theorem F cgo_split1 ((N J A M E class) (bound i b set)) (str splits " -> obl_split N M (cgo_own N M)")
			(named (all '(i) `(iand ,(all '(b) '(bitrd (Lsyl cgo_wff1 (!! cgo_given i b)) (La1i (oreqi Lbiid (bicom (!! cgo_ownAt b))))))
				(mtd (La1i (notnot1 tru)) (exp (sylc absurd (Lsyl (bi1i cgd_restAt) (Lsyl (!! cgd_hasIn b) anrr)) (Lsyl (bi2i (!! cgo_hasAt b)) anrl))))))))
		(theorem F cgo_split2 ((N J A M E class) (bound i b set)) (str splits " -> obl_split (cgo_own N M) E A")
			(named (all '(i) `(iand ,(all '(b) '(bitrd (La1i (!! cgo_ownAt b)) (Lsyl cgo_wff2 (!! cgo_given i b))))
				(mtd (Lsyl anr ,(split-at 'anl)) (exp (iand ,(mps '(!! cgo_anyIn i b) '(Lsyl obl_splitSym (Lsyl anr anl)) 'anrl) anrr)))))))
		(theorem F cgo_splitC ((N M E A Y class) (w set)) #"w = Y -> (obl_split N M w /\ obl_split w E A <-> obl_split N M Y /\ obl_split Y E A)" (proof (by congr)))
		(theorem F cgo_splitSome ((J A M E class) (n set) (bound w i b set)) #"obl_split n J A /\ obl_split J M E -> E. w (obl_split n M w /\ obl_split w E A)"
			'(!! xPut w cgo_ownSet (mpbird (Lsyl cgo_splitC anr) (iand (Lsyl (!! cgo_split1 i b) anl) (Lsyl (!! cgo_split2 i b) anl)))))

		# --What the larger memory has of its parts
		(theorem F cgo_under1 ((N M W class) (bound i b set)) #"obl_split N M W /\ (obl_under M /\ obl_under W) -> A. i (E. b bytes_at N i b -> paLT i u800000000000)"
			(all '(i) `(!! opsElim b (exp (Lmpd (mpbid (Lsyl anl (Lsyl (!! obl_at i b) (Lsyl anl anl))) anr) (eord
				(exp ,(mps '(!! obl_underOf i b) (pth (up 2) 'anr 'anl) '(Lsyl (!! iex b) anr)))
				(exp ,(mps '(!! obl_underOf i b) (pth (up 2) 'anr 'anr) '(Lsyl (!! iex b) anr)))))))))
		(theorem F cgo_under ((N M W class)) #"obl_split N M W /\ (obl_under M /\ obl_under W) -> obl_under N" (named 'cgo_under1))
		(theorem F cgo_word ((N M W Q X class)) #"obl_split N M W /\ pNat Q -> cgc_word M Q X -> cgc_word N Q X"
			`(exp ,(mps 'obl_loaded '(Lsyl obl_splitSym anll) '(iand anlr anr))))
		(theorem F cgo_space ((N M W P K class)) "obl_split N M W -> obl_space M P K -> obl_space N P K"
			(let ((at `(iand anl ,(pth 'anr 'anl 'anl))) (read (pth 'anr 'anr 'anl)))
				`(exp (iand (Lsyl anl anr) (iand ,(mps 'obl_readable at read) (mEqTrd ,(mps 'obl_sliceIn at read) ,(pth 'anr 'anr 'anr)))))))
		(theorem F cgo_headUp ((N M W Y H class) (bound q set)) #"obl_split N M W /\ (pNat Y /\ ~ Y = mz) -> cgc_headAt M Y H -> cgc_headAt N Y H"
			(let ((q-nat (mps 'pAddNatL `(mpbird (noteqd (Lsyl Teqeq1 anrl)) ,(pth (up 2) 'anr 'anr)) eight `(mpbird (Lsyl bNatCong anrl) ,(pth (up 2) 'anr 'anl)))))
				`(exp ,(uses '(q) '(Lsyl (!! cgs_headE q) anr) `(Lsyl cgs_headI (iand ,q-nat (iand anrl ,(mps 'cgo_word `(iand ,(pth (up 2) 'anl) ,q-nat) 'anrr))))))))
		(define slots-at #"E. y (obl_any L A x y /\ mem_raw_loadRel W q u8 y)")
		(theorem F cgo_slotsAt ((W L A Y R S class) (bound i x q y set)) (str "obl_slots W L A Y R S -> paLT i R -> pr i x e. S -> obl_slotAt Y i q -> " slots-at) (inst '(i x q)))
		(theorem F cgo_slotsI ((W L A Y R S class) (bound i x q y set)) (str "A. i A. x A. q (paLT i R -> pr i x e. S -> obl_slotAt Y i q -> " slots-at ") -> obl_slots W L A Y R S") 'Lid)
		(theorem F cgo_heldE ((W Y R B class) (bound u n set)) #"obl_held W Y R B -> E. u E. n (obl_region Y R B u n /\ (mem_raw_readable W u (pMul u8 R) /\ mem_raw_readable W Y B))" 'Lid)
		(theorem F cgo_heldI ((W Y R B class) (bound u n set)) #"obl_region Y R B u n /\ (mem_raw_readable W u (pMul u8 R) /\ mem_raw_readable W Y B) -> obl_held W Y R B" (ex '(u n) 'Lid))
		(theorem F cgo_body ((N M W L A Y R B S D class) (bound u n i x q y set)) "obl_split N M W -> obl_body M L A Y R B S D -> obl_body N L A Y R B S D"
			(let* ((split (λ (d) (pth (up d) 'anl))) (held (snd 'anr)) (y-at `(iand ,(split 1) ,(pth 'anr 'anl 'anl 'anl 'anl))) (read (pth held 'anr)))
				`(exp ,(uses '(u n) `(Lsyl (!! cgo_heldE u n) (Lsyl anl anr)) `(iand
					(Lsyl (!! cgo_heldI u n) (iand anrl (iand ,(mps 'obl_readable `(iand ,(split 1) (Lsyl anl (Lsyl obl_regionNat anrl))) (pth held 'anl)) ,(mps 'obl_readable y-at read))))
					(iand
						(Lsyl (!! cgo_slotsI i x q y) ,(all '(i x q) `(exp (exp (exp (Lmpd
							,(mps '(!! cgo_slotsAt i x q y) (pth (up 4) 'anr 'anr 'anl) (at 3 1) (at 3 2) (at 3 3))
							(!! eximd y (anim2d (exp ,(mps 'obl_loaded `(Lsyl obl_splitSym ,(split 5)) `(iand ,(pth (at 4 3) 'anl 'anr) anr)))))))))))
						(mEqTrd ,(mps 'obl_sliceIn y-at read) ,(pth (up 1) 'anr 'anr 'anr))))))))

		# --The objects: their slots and octets are in the arena `Y`, their counts in `E`
		(define object-set (pS V V V V V))
		(theorem F cgo_hasObj ((I class) (v k r b s d set) (bound e set)) "yo_has I v k r b s d -> E. e pr v e e. I" `(!! xPut e ,object-set (sylc xElL (Lsyl xEq2 (opsSym anr)) anl)))
		(theorem F cgo_bodyOf ((W L A I P K class) (bound v r b s d k e o set)) #"obl_heap W L A I P K /\ cgc_addrs I A -> cgc_obj I v r b s d -> obl_body W L A v r b s d"
			(let ((has `(Lsyl (!! cgi_objHas k) ,(at 3 1))) (as-o (λ (p) `(sylc xElL (Lsyl xEq1 (opsSym ,(at 3 3))) ,p))))
				`(exp ,(uses '(k) '(Lsyl anr (Lsyl (!! cgi_objHas k) anr)) `(!! opsUse o (La1i ,V) ,(fst
					(mps '(!! obl_heapBody o k r b s d v) `(iand ,(pth (up 3) 'anl) ,(as-o (at 3 2)))
						`(iand ,(as-o (mps '(!! cgc_addrsSelf e) (pth (up 3) 'anr) `(Lsyl (!! cgo_hasObj e) ,(at 3 2)))) (mpbird (noteqd (Lsyl Teqeq1 ,(at 3 3))) ,(fst has))))))))))
		(define obj "cgc_obj I v r b s d")
		(define of '(v r b s d))
		(theorem F cgo_countHead ((E I O P class) (bound v r b s d h i set)) (str "cgm_counts E I O P -> " obj #" -> E. h (cgc_headAt E v h /\ cgc_head r b h)")
			(named `(Lsyl ,(inst of) anl)))
		(theorem F cgo_countPlace ((E I O P class) (bound v r b s d h i set)) (str #"cgm_counts E I O P -> pNat i /\ (~ paLT i O /\ paLT i P) -> mem_raw_readable E i u1 \/ cgm_used I i")
			(named `(Lsyl ,(inst '(i)) anr)))
		(theorem F cgo_usedE ((I class) (i set) (bound v r b s d q n set)) (str "cgm_used I i -> E. v E. r E. b E. s E. d E. q E. n ((" obj #" /\ obl_region v r b q n) /\ seq_win q n i)") 'Lid)
		(theorem F cgo_oldsI ((U L A I F class) (bound v r b s d h n set))
			(str "A. v A. r A. b A. s A. d (" obj #" -> obl_body U L A v r b s d /\ E. h (cgc_headAt U v h /\ (pr v h e. F \/ ~ E. n pr v n e. F /\ cgc_head r b h))) -> cgc_olds U L A I F") 'Lid)
		(define counted #"((obl_split W E Y /\ cgm_counts E I O P) /\ (obl_heap Y L A I P K /\ cgc_addrs I A))")
		(theorem F cgo_olds ((W E Y L A I O P K class) (bound v r b s d h n k e o i u m x q y set)) (str counted " -> cgc_olds W L A I cgc_none")
			(let ((body (mps '(!! cgo_bodyOf v r b s d k e o) (pth (up 1) 'anr) 'anr)) (split (λ (d) (pth (up d) 'anl 'anl))))
				`(Lsyl (!! cgo_oldsI v r b s d h n) ,(all of `(exp (Lmpd ,body (exp (iand
					,(mps '(!! cgo_body u m i x q y) `(Lsyl obl_splitSym ,(split 2)) 'anr)
					(Lmpd ,(mps '(!! cgo_countHead v r b s d h i) (pth (up 2) 'anl 'anr) (at 2 1)) (!! eximd h (exp (iand
						,(mps '(!! cgo_headUp q) `(iand ,(split 3) (iand (Lsyl anl (Lsyl obl_bodyNat ,(at 3 2))) (Lsyl anl (Lsyl (!! cgi_objHas k) ,(at 3 1))))) 'anrl)
						(orrd (iand (mtd (La1i (notnot1 tru)) (!! opsElim n (exp (Lsyl cgc_noneCopy (iand anr ,(at 4 1)))))) anrr))))))))))))))

		# --Each place of an object is in its slots, its counts or its octets
		(theorem F cgo_next_ ((X I class)) #"(pNat X /\ pNat I) /\ paLT I X -> ~ paLT X (pAdd I u1)" (proof (by lia :cert ((0 1)))))
		(theorem F cgo_slots_ ((Y R B U N T M I class)) #"(obl_region Y R B U N /\ obl_region Y R B T M) /\ (pNat I /\ ~ paLT I U) -> ~ paLT I T" (proof (by lia :cert ((2 1) (0 -1) (4 1)))))
		(theorem F cgo_counts_ ((Y R B T M Q I class)) #"(obl_region Y R B T M /\ (pNat Q /\ pAdd Q u8 = Y)) /\ (pNat I /\ ~ paLT I (pAdd T (pMul u8 R))) -> ~ paLT I Q" (proof (by lia :cert ((2 1) (0 -1) (3 1)))))
		(theorem F cgo_before_ ((Q Y I class)) #"((pNat Y /\ pNat Q) /\ pAdd Q u8 = Y) /\ (pNat I /\ paLT I Y) -> ~ paLT (pAdd Q u8) (pAdd I u1)" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgo_octets_ ((Y R B U N I class)) #"obl_region Y R B U N /\ (pNat I /\ paLT I (pAdd U N)) -> ~ paLT (pAdd Y B) (pAdd I u1)" (proof (by lia :cert ((2 1) (1 1)))))
		(theorem F cgo_objRead ((W Y R B Q N H class) (i set) (bound u n q set))
			#"((obl_held W Y R B /\ cgc_headAt W Y H) /\ (obl_region Y R B Q N /\ ~ Y = mz)) /\ seq_win Q N i -> mem_raw_readable W i u1"
			(let* ((base (λ (d . path) (apply pth (cons (up d) path)))) (reg (λ (d) (base d 'anl 'anr 'anl))) (region (λ (d) (fst (at d 1)))) (y-nat (λ (d) (pth (reg d) 'anl 'anl 'anl)))
					(in (λ (d) `(Lsyl cgr_winNat (iand (Lsyl anl (Lsyl obl_regionNat ,(reg d))) ,(base d 'anr))))) (i-nat (λ (d) (fst (in d))))
					(word (at 4 4)) (q-is (fst word))
					(q-nat (mps 'pAddNatL `(mpbird (noteqd (Lsyl Teqeq1 ,q-is)) ,(base 4 'anl 'anr 'anr)) eight `(mpbird (Lsyl bNatCong ,q-is) ,(y-nat 4))))
					(slots-end (λ (d) `(sylc pAddNat (Lsyl anl (Lsyl obl_regionNat ,(region d))) (sylc pMulNat ,eight ,(pth (region d) 'anl 'anl 'anr))))))
				(uses '(u n) `(Lsyl (!! cgo_heldE u n) ,(pth 'anl 'anl 'anl)) `(casesd
					(exp ,(mps 'abp_winRead `(Lsyl anl (Lsyl obl_regionNat ,(region 2))) (i-nat 2) one
						`(Lsyl cgo_slots_ (iand (iand ,(reg 2) ,(region 2)) (iand ,(i-nat 2) ,(pth (in 2) 'anr 'anl))))
						`(Lsyl cgo_next_ (iand (iand ,(slots-end 2) ,(i-nat 2)) anr)) (pth (at 2 1) 'anr 'anl)))
					(exp (casesd
						(exp ,(uses '(q) `(Lsyl (!! cgs_headE q) ,(base 3 'anl 'anl 'anr)) (mps 'abp_winRead q-nat (i-nat 4) one
							`(Lsyl cgo_counts_ (iand (iand ,(region 4) (iand ,q-nat ,q-is)) (iand ,(i-nat 4) ,(at 4 2))))
							`(Lsyl cgo_before_ (iand (iand (iand ,(y-nat 4) ,q-nat) ,q-is) (iand ,(i-nat 4) ,(at 4 3)))) `(Lsyl anr (Lsyl anl ,(snd word))))))
						(exp ,(mps 'abp_winRead (y-nat 3) (i-nat 3) one 'anr `(Lsyl cgo_octets_ (iand ,(reg 3) (iand ,(i-nat 3) ,(pth (in 3) 'anr 'anr)))) (pth (at 3 1) 'anr 'anr)))))))))
		(theorem F cgo_placeRead ((W E Y L A I O P class) (bound i v r b s d q n h u m o set))
			#"obl_split W E Y /\ (cgm_counts E I O P /\ cgc_olds W L A I cgc_none) -> pNat i /\ (~ paLT i O /\ paLT i P) -> mem_raw_readable W i u1"
			(let ((old (mps '(!! cgi_oldAt v r b s d h n) (pth (up 3) 'anr 'anr) (pth (at 3 3) 'anl 'anl))))
				`(exp (Lmpd ,(mps '(!! cgo_countPlace v r b s d h i) (pth 'anl 'anr 'anl) 'anr) (eord
					(exp ,(mps 'obl_readable `(iand ,(pth (up 2) 'anl) (Lsyl anl ,(at 2 1))) 'anr))
					(exp ,(uses '(v r b s d q n) '(Lsyl (!! cgo_usedE v r b s d q n) anr) (uses '(h) (snd old)
						`(Lsyl (!! cgo_objRead u m o) (iand (iand (iand (Lsyl anl (Lsyl ,(fst old) anl)) anrl) (iand ,(pth (at 4 3) 'anl 'anr) (Lsyl anl (Lsyl (!! cgi_objHas o) ,(pth (at 4 3) 'anl 'anl)))))
							,(snd (at 4 3))))))))))))
		(theorem F cgo_halfC ((W O K P class) (k set)) #"k = K -> (mem_raw_readable W O k /\ pAdd O k = P <-> mem_raw_readable W O K /\ pAdd O K = P)" (proof (by congr)))
		(theorem F cgo_halfRead ((W E Y L A I O P K class) (bound k i v r b s d q n h u m o l set))
			#"(obl_split W E Y /\ (cgm_counts E I O P /\ cgc_olds W L A I cgc_none)) /\ ((pNat O /\ pNat K) /\ pAdd O K = P) -> E. k (mem_raw_readable W O k /\ pAdd O k = P)"
			(let ((in '(Lsyl cgr_winNat (iand (Lsyl anl (Lsyl anl (Lsyl anr anl))) anr))))
				`(!! opsUseNat l ,(pth 'anr 'anl 'anr) (!! xPut k ,V (mpbird (Lsyl cgo_halfC (mEqTrd anr ,(snd (at 2 1)))) (Lsyl (iand (Lsyl cgo_readAll (iand (Lsyl anl anr) (Lsyl (!! cgo_allI i) ,(all '(i) `(exp
					,(mps '(!! cgo_placeRead i v r b s d q n h u m o) (pth (up 1) 'anl) `(iand ,(fst in) (iand ,(pth in 'anr 'anl) (mpbid (Lsyl ordLtCongR ,(pth (up 1) 'anr 'anr)) ,(pth in 'anr 'anr))))))))))
					(Lsyl anr anr)) ,(up 2)))))))

		# --All of it
		(theorem F cgo_storeE ((N M H L A P Q class) (bound w k set))
			#"obl_store N M H L A P Q -> E. w E. k ((obl_split N M w /\ obl_under w) /\ (obl_heap w L A H P k /\ (pAdd P k = Q /\ ~ paLT u800000000000 Q)))" 'Lid)
		(define halves #"(((pNat B /\ pNat S) /\ (~ paLT B C /\ ~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S))))) /\ ((O = pAdd B u10000 /\ T = pAdd O S) \/ (T = pAdd B u10000 /\ O = pAdd T S)))")
		(theorem F cgo_halvesE ((C S B O P Q T class) (bound j set)) (str "cgm_halves C S B O P Q T -> " halves #" /\ (E. j (pNat j /\ pAdd O (pMul u8 j) = P) /\ ~ paLT (pAdd O S) (pAdd Q u8))") 'Lid)
		(define page-body #"(mem_raw_readable E B u10000 /\ (cgc_word E B O /\ cgc_word E Q B)) /\ (E. n (obl_space E (pAdd Q u8) n /\ pAdd (pAdd Q u8) n = pAdd O S) /\ obl_space E T S)")
		(theorem F cgo_pageE ((E S B O Q T class) (bound n set)) (str "cgm_page E S B O Q T -> " page-body) 'Lid)
		(theorem F cgo_pageI ((E S B O Q T class) (bound n set)) (str page-body " -> cgm_page E S B O Q T") 'Lid)
		(theorem F cgo_page ((N E W S B O Q T class) (bound n set)) #"obl_split N E W /\ (pNat B /\ pNat Q) -> cgm_page E S B O Q T -> cgm_page N S B O Q T"
			(let* ((page (λ path (apply pth (cons '(Lsyl (!! cgo_pageE n) anr) path)))) (b-at '(iand (Lsyl anl anl) (Lsyl anl (Lsyl anr anl)))) (q-at '(iand (Lsyl anl anl) (Lsyl anr (Lsyl anr anl)))))
				`(exp (Lsyl (!! cgo_pageI n) (iand (iand ,(mps 'obl_readable b-at (page 'anl 'anl)) (iand ,(mps 'cgo_word b-at (page 'anl 'anr 'anl)) ,(mps 'cgo_word q-at (page 'anl 'anr 'anr))))
					(iand (Lmpd ,(page 'anr 'anl) (!! eximd n (anim1d (Lsyl cgo_space (Lsyl anl anl))))) ,(mps 'cgo_space '(Lsyl anl anl) (page 'anr 'anr))))))))
		(theorem F cgo_startNat ((C S B O T class)) (str halves " -> pNat O")
			(let ((b-nat (λ (d) (pth (up d) 'anl 'anl 'anl))))
				`(Lmpd anr (eord (exp (mpbird (Lsyl obl_natC anrl) (sylc pAddNat ,(b-nat 1) ,page-size)))
					(exp (mpbird (Lsyl obl_natC anrr) (sylc pAddNat (mpbird (Lsyl obl_natC anrl) (sylc pAddNat ,(b-nat 1) ,page-size)) ,(pth (up 1) 'anl 'anl 'anr))))))))
		(theorem F cgo_past_ ((P K Q class)) #"(pNat P /\ pNat K) /\ pAdd P K = Q -> ~ paLT Q P" (proof (by lia :cert ((0 1)))))
		(theorem F cgo_extraE ((E L C S A I P Q class) (bound b o t set))
			(str #"cgm_extra E L C S A I P Q -> ((cgc_low L I C /\ (cgc_addrs I A /\ cgc_sound I)) /\ obl_under E) /\ (((P = mz /\ Q = mz) /\ cgc_apart I mz mz) \/ "
				#"E. b E. o E. t ((cgm_halves C S b o P Q t /\ cgm_page E S b o Q t) /\ (cgm_counts E I o P /\ cgc_apart I o P)))") 'Lid)
		(theorem F cgo_restI ((U L C A I O P class))
			#"((cgc_low L I C /\ (cgc_addrs I A /\ cgc_sound I)) /\ (cgc_apart I O P /\ obl_under U)) /\ cgc_olds U L A I cgc_none -> cgc_rest U L C A I O P" 'Lid)
		(define asked #"((cgm_extra E L C S A I P Q /\ ~ Q = mz) /\ (obl_store m n I L A P Q /\ obl_split n M E))")
		(define start (str #"(((obl_split m M w /\ cgm_halves C S b o P Q t) /\ ((pNat Q /\ ~ paLT Q P) /\ E. k (mem_raw_readable w o k /\ pAdd o k = P))) /\ "
			#"(cgm_page w S b o Q t /\ cgc_rest w L C A I o P)) /\ E. k (obl_space w P k /\ pAdd P k = Q)"))
		(theorem F cgo_spaceC ((U G E class) (c k set)) #"k = c -> (obl_space U G k /\ pAdd G k = E <-> obl_space U G c /\ pAdd G c = E)" (proof (by congr)))
		(theorem F cgo_spaceSome ((U G E class) (c set) (bound k set)) #"obl_space U G c /\ pAdd G c = E -> E. k (obl_space U G k /\ pAdd G k = E)"
			`(!! xPut k ,V (mpbird (Lsyl cgo_spaceC anr) anl)))
		(define store-body #"((obl_split m n a /\ obl_under a) /\ (obl_heap a L A I P c /\ (pAdd P c = Q /\ ~ paLT u800000000000 Q)))")
		(theorem F cgo_unitedAt ((M E L C S A I P Q class) (m n a c w b o t set) (bound j k set))
			(str "((" asked #" /\ " store-body #") /\ (obl_split m M w /\ obl_split w E a)) /\ ((cgm_halves C S b o P Q t /\ cgm_page E S b o Q t) /\ (cgm_counts E I o P /\ cgc_apart I o P)) -> " start)
			(let* ((base (λ (d . path) (apply pth (cons (up d) (append '(anl anl anl) path))))) (stored (λ (d . path) (apply pth (cons (up d) (append '(anl anl anr) path)))))
					(split (λ (d) (pth (up d) 'anl 'anr 'anr))) (met (λ (d . path) (apply pth (cons (up d) (cons 'anr path)))))
					(extra (λ (d . path) (apply pth (cons `(Lsyl (!! cgo_extraE b3 o3 t3) ,(base d 'anl 'anl)) (cons 'anl path)))))
					(halves (λ (d . path) (apply pth (cons `(Lsyl (!! cgo_halvesE j) ,(met d 'anl 'anl)) path))))
					(heap (λ (d) (stored d 'anr 'anl))) (free (λ (d) (pth (heap d) 'anl 'anl 'anl))) (sum (λ (d) (stored d 'anr 'anr 'anl)))
					(q-nat (λ (d) `(mpbid (Lsyl obl_natC ,(sum d)) (sylc pAddNat ,(fst (free d)) ,(snd (free d)))))))
				`(Lmpd (Lsyl (!! cgo_olds v3 r3 b3 s3 d3 h3 n3 k3 e3 o3 i3 w3 m3 x3 q3 y3) (iand (iand ,(split 0) ,(met 0 'anr 'anl)) (iand ,(heap 0) ,(extra 0 'anl 'anr 'anl)))) (exp ,(uses '(j) (halves 1 'anr 'anl)
					`(iand (iand
						(iand (iand ,(pth (up 2) 'anl 'anr 'anl) ,(met 2 'anl 'anl)) (iand (iand ,(q-nat 2) (Lsyl cgo_past_ (iand ,(free 2) ,(sum 2))))
							(Lsyl (!! cgo_halfRead k i3 v3 r3 b3 s3 d3 q3 n3 h3 w3 m3 o3 l3) (iand (iand ,(split 2) (iand ,(met 2 'anr 'anl) ,(at 2 1)))
								(iand (iand (Lsyl cgo_startNat ,(halves 2 'anl)) (sylc pMulNat ,eight anrl)) anrr)))))
						(iand ,(mps '(!! cgo_page n3) `(iand ,(split 2) (iand ,(halves 2 'anl 'anl 'anl 'anl) ,(q-nat 2))) (met 2 'anl 'anr))
							(Lsyl cgo_restI (iand (iand ,(extra 2 'anl) (iand ,(met 2 'anr 'anr) (Lsyl cgo_under (iand ,(split 2) (iand ,(extra 2 'anr) ,(stored 2 'anl 'anr)))))) ,(at 2 1)))))
						(Lsyl (!! cgo_spaceSome k) (iand ,(mps 'cgo_space `(Lsyl obl_splitSym ,(split 2)) (pth (heap 2) 'anl 'anl)) ,(sum 2)))))))))
		(theorem F cgo_united1 ((M E L C S A I P Q class) (m n set) (bound w b o t k a c i e j set)) (str asked " -> E. w E. b E. o E. t (" start ")")
			(uses '(a c) '(Lsyl (!! cgo_storeE a c) (Lsyl anl anr)) `(Lmpd ,(mps '(!! cgo_splitSome w i e) `(iand ,(pth 'anr 'anl 'anl) ,(pth 'anl 'anr 'anr)))
				(!! eximd w (exp (Lmpd (Lsyl anr (Lsyl (!! cgo_extraE b o t) ,(pth (up 1) 'anl 'anl 'anl))) (eord
					(exp (sylc absurd ,(pth (up 1) 'anl 'anl 'anl 'anr) ,(pth 'anr 'anl 'anr)))
					(!! eximd b (!! eximd o (!! eximd t (exp (!! cgo_unitedAt j k))))))))))))
		(theorem F pub cgo_united ((M E L C S A I P Q class) (m n set) (bound w b o t k set)) (str asked " -> E. w E. b E. o E. t (" start ")") (named 'cgo_united1))
	))
