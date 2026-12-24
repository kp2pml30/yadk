# A program with the blocks of a list from a number on
(define-library (frontend lisp lower proof from)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) at gets refl sym fst snd open downs)
		(only (frontend sx baseline proof queue-lists) by-list equal-of step-in all-in)
		(prefix (only (frontend lisp lower proof append) F) frontend/lisp/lower/proof/append:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/from"))
		(import-unit F frontend/lisp/lower/proof/append:F)

		(def F lz_blocksFrom ((P K S class) (dummy i b set)) wff #"A. i A. b (pr i b e. yod_prog S -> skv_is P (pAdd K i) b)")

		(define any '(La1i xSetS))
		(theorem F lzfNatC ((N M class)) #"N = M -> (pNat N <-> pNat M)" (proof (by congr)))
		(theorem F lzfPairC ((N M V W G class)) #"N = M /\ V = W -> (pr N V e. G <-> pr M W e. G)" (proof (by congr)))
		(theorem F lzfThereC ((P K N M V W class)) #"N = M /\ V = W -> (skv_is P (pAdd K N) V <-> skv_is P (pAdd K M) W)" (proof (by congr)))
		(theorem F lzfAdd0 ((K class)) #"pNat K -> pAdd K mz = K" (proof (by lia)))
		(theorem F lzfAddS ((K N class)) #"pNat K -> pNat N -> pAdd K (ms N) = pAdd (ms K) N" (proof (by lia)))
		(theorem F lzfAddA ((K L N class)) #"pNat K -> pNat L -> pNat N -> pAdd K (pAdd L N) = pAdd (pAdd K L) N" (proof (by lia)))
		(define (is n v p) `(Lmpd ,p (Lsyl skv_isEq (iand (iand ,refl ,n) ,v))))

		# -- A number has 1 block at most

		(def F local lzfKnown ((M class) (dummy i b set)) wff #"A. i A. b (pr i b e. M -> pNat i /\ skv_is M i b)")
		(theorem F lzfKnownC ((M N class)) #"M = N -> (lzfKnown M <-> lzfKnown N)" (proof (by congr)))
		(theorem F lzfKnownAt ((M class) (bound i b set)) #"lzfKnown M -> pr i b e. M -> pNat i /\ skv_is M i b" '(Lsyl (!! eal b) (!! eal i)))
		(theorem F lzfKnownCons ((M W class)) #"lzfKnown M -> lzfKnown (sxd_cons W M)"
			(let ((known `(Lmpd (Lsyl anr anr) (Lsyl (!! lzfKnownAt j b) (Lsyl anl anl)))))
				`(!! iald i (!! iald b (exp ,(open '(Lsyl (bi1i (!! sxd_consAt j)) anr)
					(list '() `(iand (mpbird (Lsyl lzfNatC ,(fst 'anr)) (La1i pZeroNat))
						,(is (sym (fst 'anr)) (sym (snd 'anr)) `(Lsyl skv_cons0 (sylc sxb_setEq ,(snd 'anr) ,any)))))
					(list '(j) `(iand (mpbird (Lsyl lzfNatC ,(fst 'anr)) (Lsyl pSuccNat ,(fst known)))
						,(is (sym (fst 'anr)) refl `(Lsyl skv_consS ,(snd known)))))))))))
		(define (p-known x) (str "lzfKnown (yod_prog " x ")"))
		(theorem F lzfProgC ((X Y class)) (equal-of p-known) (proof (by congr)))
		(theorem F lzfProgZ () (p-known "sx_Nil") '(!! ax_gen i (!! ax_gen b (Lsyl xNone (iand (La1i yod_progNil) Lid)))))
		(theorem F lzfProgS ((X L class)) (step-in "sxt_OBlock" p-known)
			`(mpbird (Lsyl lzfKnownC (sylc yod_progCons (Lsyl sx_isOBlock_elE (Lsyl anl anl)) (Lsyl anr anl))) (Lsyl lzfKnownCons anr)))
		(theorem F lzfProg ((X class)) (all-in "sxt_OBlock" p-known) (by-list 'lzfProgC 'lzfProgZ 'lzfProgS))

		# -- The blocks of the list by their numbers in it

		(theorem F lzfAt ((P K S class) (bound i b set)) #"lz_blocksFrom P K S -> pr i b e. yod_prog S -> skv_is P (pAdd K i) b" '(Lsyl (!! eal b) (!! eal i)))
		(theorem F pub lz_fromIs ((P K S N V class)) #"lz_blocksFrom P K S /\ skv_is (yod_prog S) N V -> skv_is P (pAdd K N) V"
			(gets 0 '((i (Lsyl skv_name anr)) (b (Lsyl skv_set anr)))
				(let ((same `(iand ,(at 2 1) ,(at 2 2))))
					`(mpbid (Lsyl lzfThereC ,same) (Lmpd (mpbird (Lsyl lzfPairC ,same) ,(downs 2 '(Lsyl skv_val anr))) (Lsyl (!! lzfAt i b) ,(downs 2 'anl)))))))
		# for all blocks of S, typed by TY: P of 1, whose facts are its number and that it is there
		(define (each ty p)
			`(!! iald i (!! iald b (exp (Lmpd (Lmpd anr (Lsyl (!! lzfKnownAt i b) (Lsyl lzfProg ,(downs 1 ty)))) (exp ,p))))))

		(define o '(Lsyl anl (Lsyl anl anl)))
		(define s '(Lsyl anr (Lsyl anl anl)))
		(define k '(Lsyl anr anl))
		(define (consed d) (sym `(sylc yod_progCons ,(downs d o) ,(downs d s))))
		(theorem F lzfHead ((P K O S class))
			#"((sx_isOBlock O /\ sx_isList sxt_OBlock S) /\ pNat K) /\ lz_blocksFrom P K (sx_Cons O S) -> skv_is P K (yod_block O)"
			(is `(Lsyl lzfAdd0 ,k) refl `(Lsyl lz_fromIs (iand anr (Lmpd (La1i (ax_mp yod_blockSet skv_cons0)) (Lsyl skv_isEq (iand (iand ,(consed 0) ,refl) ,refl)))))))
		(theorem F lzfTail ((P K O S class))
			#"((sx_isOBlock O /\ sx_isList sxt_OBlock S) /\ pNat K) /\ lz_blocksFrom P K (sx_Cons O S) -> lz_blocksFrom P (ms K) S"
			(each s (is `(sylc lzfAddS ,(downs 2 k) ,(fst 'anr)) refl
				`(Lsyl lz_fromIs (iand ,(downs 2 'anr) (Lmpd (Lsyl skv_consS ,(snd 'anr)) (Lsyl skv_isEq (iand (iand ,(consed 2) ,refl) ,refl))))))))
		(theorem F pub lz_fromCons ((P K O S class))
			#"((sx_isOBlock O /\ sx_isList sxt_OBlock S) /\ pNat K) /\ lz_blocksFrom P K (sx_Cons O S) -> skv_is P K (yod_block O) /\ lz_blocksFrom P (ms K) S"
			'(iand lzfHead lzfTail))

		(define typed '(Lsyl anl anl))
		(define len `(Lsyl natvNat (sylc list_lenTy ,(downs 2 '(Lsyl anl (Lsyl anl anl))) (La1i sxt_OBlockSized))))
		(theorem F lzfLeft ((P K A B class))
			#"((sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B) /\ pNat K) /\ lz_blocksFrom P K (list_append A B) -> lz_blocksFrom P K A"
			(each '(Lsyl anl (Lsyl anl anl)) `(Lsyl lz_fromIs (iand ,(downs 2 'anr) (Lsyl lz_progLeft (iand ,(downs 2 typed) ,(snd 'anr)))))))
		(theorem F lzfRight ((P K A B class))
			#"((sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B) /\ pNat K) /\ lz_blocksFrom P K (list_append A B) -> lz_blocksFrom P (pAdd K (natv (list_len A))) B"
			(each s (is `(Lmpd ,(fst 'anr) (sylc lzfAddA ,(downs 2 k) ,len)) refl
				`(Lsyl lz_fromIs (iand ,(downs 2 'anr) (Lsyl lz_progRight (iand ,(downs 2 typed) anr)))))))
		(theorem F pub lz_fromAppend ((P K A B class))
			#"((sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B) /\ pNat K) /\ lz_blocksFrom P K (list_append A B) -> lz_blocksFrom P K A /\ lz_blocksFrom P (pAdd K (natv (list_len A))) B"
			'(iand lzfLeft lzfRight))
		(theorem F pub lz_fromBehind ((A B class))
			#"sx_isList sxt_OBlock A /\ sx_isList sxt_OBlock B -> lz_blocksFrom (yod_prog (list_append A B)) (natv (list_len A)) B"
			(each 'anr `(Lsyl lz_progRight (iand ,(downs 2 'Lid) anr))))
))
