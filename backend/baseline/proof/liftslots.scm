# The pairs of the rows of rank 2 that fill a slot of the runtime have their lifts with `blp_lo`: `word`, `two` and `octets`; and those of `enter`, `body`, `rest` and `program`
(define-library (backend baseline proof liftslots)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx text terms) open)
		(backend object proof tac)
		(only (backend baseline proof made) on)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof liftlo) lo-lift cnd base work was plain with-set counted-label)
		(prefix (only (backend baseline proof liftlo) F) backend/baseline/proof/liftlo:)
		(prefix (only (backend baseline proof lispslots) F) backend/baseline/proof/lispslots:)
		(prefix (only (backend baseline proof lispstarts) F) backend/baseline/proof/lispstarts:)
		(prefix (only (backend baseline proof slotlo) F) backend/baseline/proof/slotlo:)
		(prefix (only (backend baseline proof stagelo) F) backend/baseline/proof/stagelo:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/liftslots"))
		(import-unit F backend/baseline/proof/liftlo:F)
		(import-unit F backend/baseline/proof/lispslots:F)
		(import-unit F backend/baseline/proof/lispstarts:F)
		(import-unit F backend/baseline/proof/slotlo:F)
		(import-unit F backend/baseline/proof/stagelo:F)
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define free 'blm_addSet)
		(define grows "(blr_lispGrows A)")
		(define later "(blr_later A)")
		(define item-sets '(hFn hAx hBx hCx hDx hFv hE hX))
		(define words-e (list "E" 'hE same))
		(define names-now (on 'anr 'anr 'anr 'anr 'anl))
		(define split (list (cons 'Bc free) (cons 'Lv V)))

		# --The slots: with N parts of the condition, whose last one is the label
		(define (slot F name lift bound op-name n own from-lo given)
			(let ((c (cnd n)))
				(lo-lift F name lift bound op-name grows plain words-e (append own split) '(end slots) names-now
					`(iand ,(given (λ (i . steps) (apply c (cons 2 (cons i steps)))))
						(exp (Lsyl (,from-lo hM ,free hUn hIs ,@item-sets ,V)
							(iand (iand (iand ,(base 3 'anl) (iand ,(c 3 (- n 1) 'anl) (iand ,(counted-label op-name plain words-e 3 (work 2 3) (c 3 (- n 1))) ,(was 2 3 0)))) ,(fst (was 2 3 1)))
								,(work 2 3))))))))
		(define F (slot F "Word" 'bpl_liftWord '() "op-word" 2 '() 'blp_wordSlots (λ (c) (c 0))))
		(define F (slot F "Two" 'bpl_liftTwo '() "op-two" 3 '() 'blp_twoSlots (λ (c) `(iand ,(c 0) ,(c 1)))))
		(define F
			(slot F "Octets" 'bpl_liftOctets '(l1 p1 q0) "op-octets" 5 (list (cons 'Hv V) (cons 'Wv V)) 'blp_octetsSlots (λ (c) `(iand (iand ,(c 1) (iand ,(c 0) ,(c 2))) ,(c 3)))))

		# --The entry
		(define F
			(lo-lift F "Enter" 'bpl_liftEnter '(n1 x1 m1 k1 z2) "op-enter" grows plain words-e (list (cons 'Bc V)) '(count slots) names-now
				`(exp (Lsyl (blp_entersAny hM ,free hUn hIs ,V ,@item-sets) (iand (iand ,(base 3 'anl) (iand ,(was 2 3 0) ,(fst (was 2 3 1)))) ,(work 2 3))))))

		# --The start of a body, which names the block `Bx` with the names NX of the types TX: what this pushes behind has the set BEHIND
		(define (begins op-name js nx tx entry room goes)
			`(exp ,(open `(Lsyl (!! bpl_entryAll s1) ,(entry 2)) (list '(s1)
				`(Lsyl (blp_namesOn hM ,free hUn ,(with-set op-name plain words-e) hIs ,js ,nx ,tx ,V (xSetP ,(num 1) (xSetP ,nx ,tx)))
					(iand (iand (iand ,(base 3 'anl) (Lsyl ,goes anr)) (iand (orrd (iand ,same ,(room 3))) ,(was 1 3 0))) ,(work 1 3)))))))
		(define (put op-name words e x) `(xSetP ,(apply pS (cons (num (offset (string-append "blc_" op-name))) words)) (xSetP ,e ,x)))
		(define zero (num 0))
		(define block (put "any-block" (list zero zero 'hBx zero zero zero) (num 3) 'blr_anySet))
		(define F
			(let ((c (cnd 2)))
				(lo-lift F "Body" 'bpl_liftBody '(n1 x1) "op-body" later plain words-e (list (cons 'Bc V)) '(count) names-now
					(begins "op-body" `(xSetP ,block (xSetP ,(put "any-to-any" (list zero (num 4) (num 1) zero zero zero) zero zero) hIs)) (num 2) 'blr_anySet (λ (D) (c D 1))
						(λ (D) `(Lsyl blz_roomFew (La1i (iani ,(bkM-nat 2) ,(bkM-lt 2 3))))) `(blp_bodyGoes hIs ,@item-sets ,V blr_anySet ,V (xSetP ,(num 2) blr_anySet))))))

		(define three "(pAdd E (Tb1 u1))")
		(define F (add-theorem F 'bpl_restSums '((E class)) (string-append "pNat E -> (pNat " three #" /\ pNat E) /\ (pNat (pAdd E u2) /\ pAdd (pAdd E u2) u1 = " three ")") '(:steps (by lia))))
		(define words-set '(!! blr_restsNumbers t1 a1 c2 i1 v1 o2 p1 q0 s2))
		(define F
			(let* ((c (cnd 4)) (sums (λ (D) `(Lsyl bpl_restSums ,(pth (up D) 'anr 'anl)))))
				(lo-lift F "Rest" 'bpl_liftRest '(n1 x1) "op-rest" later plain words-e (list (cons 'Nv free) (cons 'Nm free) (cons 'Bc V)) '(count) names-now
					`(iand (iand ,(fst (sums 1)) (iand (iand ,(c 1 1) (iand ,same ,(snd (sums 1)))) ,(c 1 2)))
						,(begins "op-rest" `(xSetP ,block (xSetP ,(put "op-load-names" (list zero zero zero zero free (num 1)) free words-set) hIs)) free 'blr_anySet (λ (D) (c D 3))
							(λ (D) `(Lsyl blz_roomRest (iand ,(fst (sums D)) (iand ,(c D 1) ,same))))
							`(blp_restGoes hIs ,@item-sets ,V ,free ,free ,words-set blr_anySet ,V (xSetP ,free blr_anySet)))))))

		# --The program, whose own block and the next one have no names
		(define F
			(let* ((c (cnd 6)) (only (λ (set i) `(Lsyl (bpl_onlyNone ,set) (iand ,(base 2 'anr 'anr) ,(c 2 i))))))
				(lo-lift F "Program" 'bpl_liftProgram '(n1 x1) "op-program" later plain words-e split '(end) names-now
					`(iand (iand ,(c 1 0) ,(c 1 1)) (exp (Lsyl (blp_splitsRun hM ,free hUn hIs ,V ,@item-sets)
						(iand (iand (iand ,(base 2 'anl) (iand (iand ,(c 2 3) ,(c 2 2 'anl)) (iand ,(only 'hBx 4) ,(only V 5))))
							(iand ,(counted-label "op-program" plain words-e 2 (work 1 2) (c 2 2)) ,(was 1 2 0))) ,(work 1 2))))))))
	))
