# From octet 40 of the input on, in each memory that has it, no record of rank 2 opens a body while one is to end
(define-library (backend baseline proof topfirst)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend object proof simtac) mps)
		(only (backend baseline proof terms) str)
		(only (backend baseline proof aheads) on S same)
		(prefix (only (backend baseline proof topmost) F) backend/baseline/proof/topmost:)
		(prefix (only (backend baseline proof aheads-lisp) F) backend/baseline/proof/aheads-lisp:)
		(prefix (only (backend baseline proof onlynext) F) backend/baseline/proof/onlynext:)
		(prefix (only (backend baseline proof elfwhole) F) backend/baseline/proof/elfwhole:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/topfirst"))
		(import-unit F backend/baseline/proof/topmost:F)
		(import-unit F backend/baseline/proof/aheads-lisp:F)
		(import-unit F backend/baseline/proof/onlynext:F)
		(import-unit F backend/baseline/proof/elfwhole:F)
		(define (n k) `(La1i ,(bkM-nat k)))

		# --An octet of the input, which lies apart from S
		(theorem F blt_notUnder ((I J class)) #"pNat I /\ pNat J -> ~ paLT (pAdd I J) I" (proof (by lia)))
		(theorem F blt_notOver ((I J N class)) #"((pNat I /\ pNat N) /\ pNat J) /\ paLT J N -> ~ paLT (pAdd I N) (pAdd (pAdd I J) u1)" (proof (by lia :cert ((0 1)))))
		(theorem F blt_inputFree ((S I N J class) (hI "xSet I"))
			#"blm_far S (blm_span I (pAdd I N)) /\ ((pNat I /\ pNat N) /\ (pNat J /\ paLT J N)) -> pNat (pAdd I J) /\ blm_free (pAdd I J) S"
			(let* ((i (on 'anr 'anl 'anl)) (j (on 'anr 'anr 'anl)) (sum `(sylc pAddNat ,i ,j)))
				(named `(iand ,sum (Lsyl blr_farFree (iand anl (iand ,sum (Lsyl (blm_underSpan hI blm_addSet) (iand
					(iand (iand ,sum (sylc pAddNat ,sum ,(n 1))) (iand ,i (sylc pAddNat ,i ,(on 'anr 'anl 'anr))))
					(iand (Lsyl blt_notUnder (iand ,i ,j)) (Lsyl blt_notOver (iand (iand ,(on 'anr 'anl) ,j) ,(on 'anr 'anr 'anr)))))))))))))
		(theorem F blt_octetsC ((O V class) (i b set)) "O = V -> (bytes_at O i b <-> bytes_at V i b)" (proof (by congr)))
		(theorem F blt_octetsSeqC ((O V N class)) "O = V -> (bytes_seq O N <-> bytes_seq V N)" (proof (by congr)))
		(theorem F blt_freeC ((J K S class)) #"J = K -> ((pNat J /\ blm_free J S) <-> (pNat K /\ blm_free K S))" (proof (by congr)))
		(define kept #"(blm_same S O M /\ blm_far S (blm_span I (pAdd I N))) /\ ((pNat I /\ bytes_seq V N) /\ bytes_slice O I N = V)")
		(theorem F blt_inputOctet ((S O M I N V class) (bound i b j set) (hI "xSet I")) (str "(" kept #") /\ bytes_at V i b -> bytes_at (bytes_slice M I N) i b")
			(let* ((nat-i (on 'anl 'anr 'anl 'anl)) (seq (on 'anl 'anr 'anl 'anr)) (below (fst (mps 'bytes_bound seq 'anr)))
					(free `(Lsyl (blt_inputFree hI) (iand ,(on 'anl 'anl 'anr) (iand (iand ,nat-i (Lsyl ble_seqNat ,seq)) (iand (Lsyl indNatCv ,(fst below)) ,(snd below)))))))
				(named `(Lsyl (bi2i (!! bytes_sliceAt j)) (iand ,below
					(Lmpd ,(snd `(Lsyl (bi1i (!! bytes_sliceAt j)) (mpbird (Lsyl blt_octetsC ,(on 'anl 'anr 'anr)) anr)))
						(!! eximd j (exp (iand ,(on 'anr 'anl) (Lmpd ,(on 'anr 'anr) (Lsyl (!! blm_sameOctet j b)
							(iand ,(on 'anl 'anl 'anl 'anl) (mpbird (Lsyl blt_freeC ,(on 'anr 'anl)) (Lsyl ,free anl))))))))))))))
		(theorem F blt_inputSlice ((S O M I N V class) (bound i b c j set) (hI "xSet I") (hN "xSet N")) (str kept " -> bytes_slice M I N = V")
			(let ((seq (on 'anr 'anl 'anr)))
				(named `(Lsyl (!! blr_sliceIs i b c) (iand
					(iand (Lmpd (mpbird (Lsyl blt_octetsSeqC ,(on 'anr 'anr)) ,seq) (Lsyl (blm_sameRead hI hN) ,(on 'anl 'anl))) ,seq)
					(Lsyl (!! blr_octetsInIs i b) (!! iald i (!! iald b (exp (!! blt_inputOctet i b j hI))))))))))
		(theorem F pub blt_inputStays ((S O M U I N V class) (hI "xSet I") (hN "xSet N"))
			#"ble_input O U I N V /\ (blm_same S O M /\ blm_far S (blm_span I (pAdd I N))) -> ble_input M U I N V"
			(named `(iand ,(on 'anl 'anl) (iand (Lsyl (!! blt_inputSlice i b c j hI hN) (iand anr (iand ,(on 'anl 'anl) ,(on 'anl 'anr 'anl)))) ,(on 'anl 'anr 'anr)))))

		# --The lists of items from each place
		(define (coming p r) (str "(pNat " p #" /\ blt_comes M T U B (pAdd I N) Dp B (pAdd I " p ") " r ")"))
		(def F local blt_comingPairs ((M T U B I N Dp class) (dummy p r set)) class (str "relationClass p r " (coming "p" "r")))
		(theorem F blt_comingPairsC ((M T U B I N Dp class) (p r q s set)) (str #"p = q /\ r = s -> (" (coming "p" "r") " <-> " (coming "q" "s") ")") (proof (by congr)))
		(theorem F blt_comingPairsAt ((M T U B I N Dp class) (p r set)) (str "iterEdge p r (blt_comingPairs M T U B I N Dp) <-> " (coming "p" "r"))
			(named `(!! relationAt i1 y1 @ exp @ Lsyl blt_comingPairsC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F blt_comingPairsAre ((M T U B I N Dp class)) "blp_isComings M T U B I N Dp (blt_comingPairs M T U B I N Dp)"
			(named '(!! ax_gen p (!! ax_gen r (ax_mp blt_comingPairsAt (ax_mp xEdge bitr3))))))
		(theorem F blt_nextsFollow ((O N Fs class) (bound s set)) #"blp_nexts O N Fs -> blt_follows O Fs /\ A. s (pr N s e. Fs -> s = mz)" (named 'Lid))

		(theorem F pub blt_topStart ((A S Dp O W I N V P class) (hI "xSet I") (hN "xSet N"))
			(str #"(ble_input O (blr_outside A S) I N V /\ blm_far (blm_span A (pAdd A W)) (blm_span I (pAdd I N))) /\ blv_spellsLisp V N P -> "
				"blt_topPlace A S (pAdd I N) Dp O W (pAdd I u40)")
			(let ((input `(Lsyl (blt_inputStays hI hN) (iand ,(on 'anl 'anl 'anl) (iand ,(on 'anr 'anl) ,(on 'anl 'anl 'anr))))))
				(named `(!! iald m (!! iald r (exp (Lsyl (!! blt_lispOnTop s hN ,S) (iand
					(iand ,(on 'anl 'anr) (Lsyl (!! blt_nextsFollow s) (Lsyl (blp_nextsAre blm_addSet) (iand (La1i blt_comingPairsAre) ,input))))
					(mpbird (La1i (ax_mp blt_comingPairsAre (blj_inPlace (ax_mp ,(bkM-nat 40) abl_natSet)))) (iand ,(n 40) ,(on 'anr 'anr)))))))))))
	))
