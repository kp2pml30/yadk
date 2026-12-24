# A memory in 2 parts, by a class of places
(define-library (backend collector proof parted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof outside) F) backend/collector/proof/outside:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/parted"))
		(import-unit F backend/collector/proof/outside:F)
		(define str string-append)

		(def F cgd_part ((W K class) (dummy i b set)) class #"relationClass i b (bytes_at W i b /\ i e. K)")
		(def F cgd_rest ((K class) (dummy i set)) class "{i | ~ i e. K}")
		(define F (congr-lemmas F '((cgd_part 2 #f))))
		(theorem F cgd_partC1 ((W K class) (a b i c set)) #"a = i /\ b = c -> (pr a b e. W /\ a e. K <-> pr i c e. W /\ i e. K)" (proof (by congr)))
		(theorem F cgd_partC ((W K class) (a b i c set)) #"a = i /\ b = c -> (bytes_at W a b /\ a e. K <-> bytes_at W i c /\ i e. K)"
			'(bitrd (La1i (aneq1i xEdge)) (bitrd cgd_partC1 (La1i (bicom (aneq1i xEdge))))))
		(theorem F pub cgd_partAt ((W K class) (i b set)) #"bytes_at (cgd_part W K) i b <-> bytes_at W i b /\ i e. K"
			(named '(!! relationAt q1 q2 (exp (Lsyl cgd_partC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F cgd_restC ((K class) (a b set)) #"a = b -> (~ a e. K <-> ~ b e. K)" (proof (by congr)))
		(theorem F pub cgd_restAt ((K class) (i set)) #"i e. cgd_rest K <-> ~ i e. K"
			(named `(ibii (!! sx_abE q1 q2 cgd_restC) (sylc (!! sx_abI q1 q2 cgd_restC) (La1i ,V) Lid))))

		# --It is a set
		(theorem F cgd_partIn ((w set) (K class) (bound t a b set)) #"t ec. cgd_part w K -> t es. w"
			'(Lsyl (!! eex a (!! eex b (Lsyl (bi1i mMember) (sylc bsAtMember anl (Lsyl anl anr))))) (bi1i relationBit)))
		(theorem F cgd_partSet1 ((w set) (K class) (bound s t a b set)) #"T. -> E. s s = cgd_part w K"
			'(Lsyl (!! bsSep s t) (La1i (!! ax_gen t (!! cgd_partIn t a b)))))
		(theorem F pub cgd_partSet ((W K class) (hW "xSet W")) "xSet (cgd_part W K)"
			(of-names '((i hW)) '(ex x (= x (cgd_part i K))) '(ax_mp tru (!! cgd_partSet1 x a b c))))

		# --The splits. `K` has only places of the arena `W`
		(def F cgd_over ((K W class) (dummy i b set)) wff #"A. i (i e. K -> E. b bytes_at W i b)")
		(theorem F cgd_overAt ((K W class) (bound i b set)) #"cgd_over K W -> i e. K -> E. b bytes_at W i b" (inst '(i)))
		(theorem F cgd_hasIn ((W K class) (i set) (bound b set)) #"E. b bytes_at (cgd_part W K) i b -> i e. K" '(!! eex b (Lsyl anr (bi1i cgd_partAt))))
		(theorem F cgd_hasOld ((W K class) (i set) (bound b set)) #"E. b bytes_at (cgd_part W K) i b -> E. b bytes_at W i b" '(!! eximi b (Lsyl anl (bi1i cgd_partAt))))
		(define split #"obl_split N M W /\ cgd_over K W")
		(theorem F cgd_off ((N M W K class) (bound i b set)) (str split #" -> bytes_at M i b -> ~ i e. K")
			`(exp (mtd (Lsyl anr (Lsyl (!! obl_at i b) anll)) (exp (iand (Lsyl (!! iex b) anlr) ,(mps '(!! cgd_overAt i b) (snd (up 2)) 'anr))))))
		(theorem F cgd_orRest ((n m w k wff)) #"(n <-> m \/ w) /\ (m -> ~ k) -> (n /\ ~ k <-> m \/ w /\ ~ k)"
			'(ibid
				(exp (Lmpd (mpbid anll anrl) (eord (exp (orld anr)) (exp (orrd (iand anr (Lsyl anrr anl)))))))
				(eord (exp (iand (mpbird anll (orld anr)) (Lmpd anr anlr))) (exp (iand (mpbird anll (orrd anrl)) anrr)))))
		(theorem F cgd_orPart ((n m w k wff)) #"(n <-> m \/ w) /\ (m -> ~ k) -> (n <-> n /\ ~ k \/ w /\ k)"
			'(ibid
				(exp (casesd
					(exp (orrd (iand (Lmpd (mpbid (Lsyl anll anl) anlr) (eord (exp (sylc absurd (Lmpd anr (Lsyl anlr (Lsyl anl anl))) anlr)) idd)) anr)))
					(exp (orld (iand anlr anr)))))
				(eord (La1i anl) (exp (mpbird anll (orrd anrl))))))
		(theorem F cgd_no ((k wff)) #"~ (k /\ ~ k)" '(ax_mp tru (mtd (La1i (notnot1 tru)) (exp (sylc absurd anrr anrl)))))
		(theorem F cgd_partsOff ((N W K class) (i set) (bound b set)) #"~ (E. b bytes_at (cgd_part N (cgd_rest K)) i b /\ E. b bytes_at (cgd_part W K) i b)"
			'(ax_mp tru (mtd (La1i cgd_no) (exp (iand (Lsyl cgd_hasIn anrr) (Lsyl (bi1i cgd_restAt) (Lsyl cgd_hasIn anrl)))))))
		(define rest-at '(bitr cgd_partAt (aneq2i cgd_restAt)))
		(theorem F pub cgd_splitPart ((N M W K class)) (str split #" -> obl_split N (cgd_part N (cgd_rest K)) (cgd_part W K)")
			(named `(!! iald i (iand
				(!! iald b (bitrd (Lsyl cgd_orPart (iand (Lsyl anl (Lsyl (!! obl_at i b) anl)) (!! cgd_off i b))) (La1i (bicom (oreqi ,rest-at cgd_partAt)))))
				(La1i cgd_partsOff)))))
		(theorem F pub cgd_splitRest ((N M W K class)) (str split #" -> obl_split (cgd_part N (cgd_rest K)) M (cgd_part W (cgd_rest K))")
			(named `(!! iald i (iand
				(!! iald b (bitrd (La1i ,rest-at) (bitrd (Lsyl cgd_orRest (iand (Lsyl anl (Lsyl (!! obl_at i b) anl)) (!! cgd_off i b))) (La1i (oreqi Lbiid (bicom ,rest-at))))))
				(mtd (Lsyl anr (Lsyl (!! obl_at i b) anl)) (exp (iand anrl (Lsyl cgd_hasOld anrr))))))))

		# --Windows in `K`
		(def F cgd_within ((Q N K class) (dummy i set)) wff #"A. i (seq_win Q N i -> i e. K)")
		(theorem F cgd_withinAt ((Q N K class) (bound i set)) #"cgd_within Q N K -> seq_win Q N i -> i e. K" (inst '(i)))
		(theorem F cgd_same1 ((W Q N K class) (bound i b set)) #"cgd_within Q N K -> cgu_same (cgd_part W K) W Q N"
			(named (all '(i b) '(exp (bitrd (La1i cgd_partAt) (ibid (La1i anl) (exp (iand anr (Lsyl (imp (!! cgd_withinAt i)) anl)))))))))
		(theorem F pub cgd_partSlice ((W Q N K class)) #"cgd_within Q N K -> bytes_slice (cgd_part W K) Q N = bytes_slice W Q N" (named '(Lsyl cgu_sliceSame cgd_same1)))
		(theorem F pub cgd_partUnder ((W K class)) #"obl_under W -> obl_under (cgd_part W K)"
			(named '(!! iald i (syl5 (!! eximi b (Lsyl anl (bi1i cgd_partAt))) (!! eal i)))))
	))
