# What a state of the reader (read.scm, `ReadState`) says of the rest of the text: with it, the whole is the list D. Each rule
# of the grammar keeps that
(define-library (frontend sx text states)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend sx text digits) F) frontend/sx/text/digits:)
		(prefix (only (frontend sx text waiting) F) frontend/sx/text/waiting:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/states"))
		(import-unit F frontend/sx/text/digits:F)
		(import-unit F frontend/sx/text/waiting:F)

		(define any '(La1i xSetS))
		(define (list* a d) `(sylc sx_dPair_eq ,a ,d))
		(define (set p) `(Lsyl sx_indSet ,p))
		(define nil '(La1i (ax_mp sx_dNil_set Lid)))

		# The datums from I on, or X and them, complete what is open, A before them
		(def F local sxzNext ((D A K I class) (dummy e j set)) wff #"E. e E. j (sxt_datums I e j /\ sxwDone D A K e j)")
		(theorem F sxzNextAt ((bound e j set) (D A K I class)) #"sxzNext D A K I <-> E. e E. j (sxt_datums I e j /\ sxwDone D A K e j)" 'biid)
		(def F local sxzThen ((D A K X I class) (dummy e j set)) wff #"E. e E. j (sxt_datums I e j /\ sxwDone D A K (sx_dPair X e) j)")
		(theorem F sxzThenAt ((bound e j set) (D A K X I class))
			#"sxzThen D A K X I <-> E. e E. j (sxt_datums I e j /\ sxwDone D A K (sx_dPair X e) j)" 'biid)
		(theorem F sxzNextC ((D A K I B L J class)) #"(A = B /\ K = L) /\ I = J -> (sxzNext D A K I <-> sxzNext D B L J)"
			(all '(e j) `(aneqd (Lsyl sx_indCong ,(pair 'anr refl)) (Lsyl sx_indCong ,(pair (pair (fst 'anl) (snd 'anl)) refl)))))
		(theorem F sxzThenC ((D A K X I Y J class)) #"X = Y /\ I = J -> (sxzThen D A K X I <-> sxzThen D A K Y J)"
			(all '(e j) `(aneqd (Lsyl sx_indCong ,(pair 'anr refl)) (Lsyl sx_indCong ,(pair refl (pair (list* 'anl refl) refl))))))

		# G -> .. from P : G -> `sxzNext` or `sxzThen`, by BODY of the proofs of the reading and of what it completes, 1 fact behind G
		(define (use at p body) (open `(Lsyl (bi1i (!! ,at e1 j1)) ,p) (list '(e1 j1) (body (fst 'anr) (snd 'anr)))))
		(define (next names datums done) `(Lsyl (bi2i (!! sxzNextAt ,@names)) ,(ex names `(iand ,datums ,done))))

		(theorem F sxzBlank ((D A K C I class))
			#"(xSet C /\ sxrSeq I) /\ (C = sxt_tab \/ (C = sxt_space \/ sxt_lineEnd C)) -> sxzNext D A K I -> sxzNext D A K (seq_cons C I)"
			`(exp ,(use 'sxzNextAt 'anr (λ (datums done)
				(next '(e1 j1) `(sxrBlank ,(fst (fst (up 2))) ,(snd (fst (up 2))) ,any ,any ,(snd (up 2)) ,datums) done)))))
		(theorem F sxzComment ((D A K J I class)) #"(sxrSeq J /\ sxt_note J I) /\ xSet I -> sxzNext D A K I -> sxzNext D A K (seq_cons sxt_hash J)"
			`(exp ,(use 'sxzNextAt 'anr (λ (datums done)
				(next '(e1 j1) `(sxrComment ,(fst (fst (up 2))) ,(snd (up 2)) ,any ,any ,(snd (fst (up 2))) ,datums) done)))))
		(theorem F sxzAtom ((D A K X J I class))
			#"((xSet J /\ xSet X) /\ xSet I) /\ sxt_atom J X I -> sxzThen D A K X I -> sxzNext D A K J"
			(lets ((sets (fst (up 2))))
				`(exp ,(use 'sxzThenAt 'anr (λ (datums done)
					`(!! opsUse f1 (sylc sx_dPair_set ,(snd (fst sets)) ,any)
						,(next '(f1 j1)
							`(mpbird (Lsyl sx_indCong ,(pair refl (pair 'anr refl)))
								(sxrAtom ,(down (fst (fst sets))) ,(down (snd (fst sets))) ,(down (snd sets)) ,any ,any ,(down (snd (up 2))) ,(down datums)))
							`(mpbird (Lsyl sx_indCong ,(pair refl (pair 'anr refl))) ,(down done)))))))))
		(theorem F sxzRevNil ((E class)) #"xSet E -> rd_rev sx_dNil E = E"
			(tr '(Lsyl sxsRev (iand (La1i (ax_mp sx_isDatum_dNil sx_isDatumSized)) (iand (La1i sx_dNil_set) Lid)))
				`(La1i (ax_mp (mtbir (ax_mp sx_headNode Teqeq1) sym_dNil_ne_dPair) ws_ifF))))
		(theorem F sxzOpen ((D A K I class)) #"(xSet A /\ xSet K) /\ sxrSeq I -> sxzNext D sx_dNil (sx_oList A K) I -> sxzNext D A K (seq_cons sxt_open I)"
			`(exp ,(use 'sxzNextAt 'anr (λ (datums done)
				(open `(Lsyl (bi1i (!! sxwListOfAt i1 f1 j2)) (Lsyl sxwListInv ,done))
					(list '(i1 f1 j2)
						(let ((h 'anr))
							`(!! opsUse g1 (sylc sx_dPair_set ,any ,any)
								,(next '(g1 j2)
									`(mpbird (Lsyl sx_indCong ,(pair refl (pair 'anr refl)))
										(sxrList ,(snd (up 4)) ,any ,any ,any ,any
											(mpbid (Lsyl sx_indCong ,(pair refl (pair refl (snd (at 2 1))))) ,(fst (at 3 1))) ,(snd (fst (at 2 1)))))
									`(mpbid (Lsyl sx_indCong ,(pair refl (pair (tr (list* `(La1i (ax_mp xSetS sxzRevNil)) refl) (sym 'anr)) refl)))
										,(fst (fst (at 2 1)))))))))))))
		(theorem F sxzClose ((D A B K I class))
			#"((xSet A /\ xSet B) /\ xSet K) /\ sxrSeq I -> sxzThen D B K (rd_rev A sx_dNil) I -> sxzNext D A (sx_oList B K) (seq_cons sxt_close I)"
			(let ((sets (fst (up 2))))
				`(exp ,(use 'sxzThenAt 'anr (λ (datums done)
					(lets ((seq `(sylc sxrSeqCons (La1i ,(num-set 41)) ,(snd (up 2)))) (is-n (at 2 1)) (is-j 'anr))
						`(!! opsUse n1 ,nil (!! opsUse j2 (Lsyl sxrSeqSet ,(down seq))
							,(next '(n1 j2)
								`(mpbird (Lsyl sx_indCong ,(pair refl (pair is-n is-j))) (sxrNone ,(downs 2 seq)))
								`(mpbird (Lsyl sx_indCong ,(pair refl (pair is-n is-j)))
									(sxwList ,(downs 2 (fst (fst sets))) ,(downs 2 (snd (fst sets))) ,(downs 2 (snd sets)) ,nil ,(downs 2 (snd (up 2))) ,any ,any
										,(downs 2 datums) ,(downs 2 done))))))))))))
		(theorem F sxzMark ((D A W K C I class))
			#"(xSet C /\ sxrSeq I) /\ (xSet W /\ sxt_mark C (sx_dName W)) -> sxzNext D A (sx_oMark W K) I -> sxzNext D A K (seq_cons C I)"
			`(exp ,(use 'sxzNextAt 'anr (λ (datums done)
				(open `(Lsyl (bi1i (!! sxwMarkOfAt x1 f1)) (Lsyl sxwMarkInv ,done))
					(list '(x1 f1)
						(lets ((h (up 3)) (w `(Lsyl sx_dName_set ,(fst (snd h)))))
							`(!! opsUse g1 (sylc sx_dPair_set (sylc sx_dPair_set ,w (sylc sx_dPair_set ,any ,nil)) ,any)
								,(next '(g1 j1)
									`(mpbird (Lsyl sx_indCong ,(pair refl (pair 'anr refl)))
										(sxrMark ,(down (fst (fst h))) ,(down w) ,(down (snd (fst h))) ,any ,any ,any ,(down (snd (snd h)))
											(mpbid (Lsyl sx_indCong ,(pair refl (pair (snd (at 2 1)) refl))) ,(fst (at 3 1)))))
									`(mpbird (Lsyl sx_indCong ,(pair refl (pair 'anr refl))) ,(fst (at 2 1))))))))))))
		(theorem F sxzGive ((D X A K I class))
			#"(sx_isDatum X /\ sx_isDatum A) /\ sx_isOpen K -> sxzNext D (sx_arg2 (rd_give X A K)) (sx_arg3 (rd_give X A K)) I -> sxzThen D A K X I"
			`(exp ,(use 'sxzNextAt 'anr (λ (datums done)
				`(Lsyl (bi2i (!! sxzThenAt e1 j1)) ,(ex '(e1 j1) `(iand ,datums (Lmpd ,done ,(snd `(Lsyl (!! sxwGive e1 j1) ,(up 2)))))))))))

		# -- The digits from I on, behind those of the number N, give a name, or a numeral, that completes what is open

		(def F local sxzName ((D A K B N I class) (dummy x j set)) wff
			#"E. x E. j (sx_isNat x /\ (sxt_run B N I (natv x) j /\ sxzThen D A K (sx_dName x) j))")
		(theorem F sxzNameAt ((bound x j set) (D A K B N I class))
			#"sxzName D A K B N I <-> E. x E. j (sx_isNat x /\ (sxt_run B N I (natv x) j /\ sxzThen D A K (sx_dName x) j))" 'biid)
		(def F local sxzNumber ((D A K B N I class) (dummy x j set)) wff
			#"E. x E. j (sx_isNat x /\ (sxt_run B N I (natv x) j /\ sxzThen D A K (sx_dNumber x) j))")
		(theorem F sxzNumberAt ((bound x j set) (D A K B N I class))
			#"sxzNumber D A K B N I <-> E. x E. j (sx_isNat x /\ (sxt_run B N I (natv x) j /\ sxzThen D A K (sx_dNumber x) j))" 'biid)
		(define (digits at p body) (open `(Lsyl (bi1i (!! ,at x1 j1)) ,p) (list '(x1 j1) (body (fst 'anr) (fst (snd 'anr)) (snd (snd 'anr))))))
		(theorem F sxzNatSet ((X class)) #"sx_isNat X -> xSet (natv X)" `(!! opsUseNat m natvNat (Lsyl (!! iex m) ,(snd 'anr))))
		(define (nat-set p) `(Lsyl sxzNatSet ,p))
		(define (more at)
			`(exp ,(digits at 'anr (λ (nat run then)
				(lets ((h (up 2)) (sets (fst h)))
					`(Lsyl (bi2i (!! ,at x1 j1)) ,(ex '(x1 j1) `(iand ,nat (iand
						(sxrMore ,(fst (fst sets)) ,(snd (fst sets)) ,(fst (snd sets)) ,(snd (snd sets)) ,(fst (fst (snd h))) ,(nat-set nat) ,any
							,(snd (fst (snd h))) ,(snd (snd h)) ,run) ,then)))))))))
		(define more-says "((xSet B /\\ xSet N) /\\ (xSet C /\\ xSet V)) /\\ ((sxrSeq I /\\ pAdd (pMul B N) V = L) /\\ sxt_digit B C V) -> ")
		(theorem F sxzNameMore ((D A K B N C V L I class)) (string-append more-says "sxzName D A K B L I -> sxzName D A K B N (seq_cons C I)") (more 'sxzNameAt))
		(theorem F sxzNumberMore ((D A K B N C V L I class)) (string-append more-says "sxzNumber D A K B L I -> sxzNumber D A K B N (seq_cons C I)")
			(more 'sxzNumberAt))
		(define (stop says name-eq)
			(lets ((h (up 3)) (x (at 3 2)) (base (fst (fst h))) (nat (snd (fst h))) (seq (fst (snd h))) (stop (snd (snd h))))
				`(exp (!! opsUse x1 ,(set (snd (fst (up 1)))) (!! opsUse j1 (Lsyl sxrSeqSet ,(fst (snd (up 2))))
					(Lsyl (bi2i (!! ,says x1 j1)) ,(ex '(x1 j1) `(iand (mpbird (Lsyl sxrNatC ,x) ,nat) (iand
						(mpbird (Lsyl sx_indCong ,(pair* refl refl `(Lsyl natvEq ,x) 'anr))
							(!! sxrStop c k ,base ,(nat-set nat) ,seq (Lsyl (bi1i (!! sxuStopAt c k)) ,stop)))
						(mpbird (Lsyl sxzThenC (iand (Lsyl ,name-eq ,x) anr)) ,(at 3 1)))))))))))
		(define stop-says "(xSet B /\\ sx_isNat X) /\\ (sxrSeq I /\\ sxuStop I) -> ")
		(theorem F sxzNameStop ((D A K B X I class)) (string-append stop-says "sxzThen D A K (sx_dName X) I -> sxzName D A K B (natv X) I")
			(stop 'sxzNameAt 'sx_dName_eq))
		(theorem F sxzNumberStop ((D A K B X I class)) (string-append stop-says "sxzThen D A K (sx_dNumber X) I -> sxzNumber D A K B (natv X) I")
			(stop 'sxzNumberAt 'sx_dNumber_eq))

		# a name or a numeral from its start: ATOM of the proofs that x is a number of SX, of its other facts, and of the run
		(define (start at ctor-set text-set atom)
			`(exp ,(digits at 'anr (λ (nat run then)
				`(Lmpd ,then (Lsyl sxzAtom (iand (iand (iand ,(text-set (up 2)) (Lsyl ,ctor-set ,(set nat))) ,any)
					,(atom (up 2) `(iand ,nat ,refl) (nat-set nat) (set nat) run))))))))
		(define (text-set h) `(sylc sxrSetCons ,(fst (fst h)) ,(snd (fst h))))
		(theorem F sxzNameStart ((D A K C I class)) #"(xSet C /\ sxrSeq I) /\ sxt_letter C -> sxzName D A K u100 C I -> sxzNext D A K (seq_cons C I)"
			(start 'sxzNameAt 'sx_dName_set text-set (λ (h is-x n-set x-set run)
				`(sxrAtomName ,(fst (fst h)) (Lsyl sxrSeqSet ,(snd (fst h))) ,n-set ,x-set ,(snd h) ,is-x ,run))))
		(theorem F sxzDecimalStart ((D A K C V I class))
			#"(xSet C /\ sxrSeq I) /\ ((xSet V /\ sxt_digit (Tb0 (Tb1 (Tb0 u1))) C V) /\ sxt_decimal C) -> sxzNumber D A K (Tb0 (Tb1 (Tb0 u1))) V I -> sxzNext D A K (seq_cons C I)"
			(start 'sxzNumberAt 'sx_dNumber_set text-set (λ (h is-x n-set x-set run)
				`(sxrAtomDecimal ,(fst (fst h)) (Lsyl sxrSeqSet ,(snd (fst h))) ,(fst (fst (snd h))) ,n-set ,x-set ,(snd (fst (snd h))) ,(snd (snd h))
					,is-x ,run))))
		(define (behind c p) `(sylc sxrSeqCons (La1i ,(num-set c)) ,p))
		(theorem F sxzHexStart ((D A K C V I class))
			#"(xSet C /\ sxrSeq I) /\ (xSet V /\ sxt_digit u10 C V) -> sxzNumber D A K u10 V I -> sxzNext D A K (seq_cons sxt_hash (seq_cons sxt_x (seq_cons C I)))"
			(start 'sxzNumberAt 'sx_dNumber_set
				(λ (h) `(Lsyl sxrSeqSet ,(behind 35 (behind 120 `(sylc sxrSeqCons ,(fst (fst h)) ,(snd (fst h)))))))
				(λ (h is-x n-set x-set run)
					`(sxrAtomHex ,(fst (fst h)) (Lsyl sxrSeqSet ,(snd (fst h))) ,(fst (snd h)) ,n-set ,x-set ,(snd (snd h)) ,is-x ,run))))
))
