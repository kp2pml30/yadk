# The ops on an object, in the ghost
(define-library (backend collector proof objects)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym meet any-set)
		(only (backend collector proof pure) ref-kind apart elim-in)
		(prefix (only (backend collector proof pure) F) backend/collector/proof/pure:))
	(export F parts)
	(begin
		(define F (unit "backend/collector/proof/objects"))
		(import-unit F backend/collector/proof/pure:F)
		(define F (congr-lemmas F '((cgf_sim 3 #t) (cgf_slots 3 #t))))
		(define str string-append)
		(define obj (pS V V V V V))
		(define set-at `(obl_setAt ,V ,V))
		(define word (pS (num 0) (num 64)))

		# --A name in a store
		(theorem F cgf_domPut ((H U class) (a o set) (bound e set) (hU #"xSet U")) #"a = o -> E. e pr a e e. yb_set H o U"
			`(!! xPut e hU (mpbird (La1i ,set-at) (orld Lid))))
		(theorem F cgf_domSet ((H U class) (a o set) (bound e set) (hU #"xSet U")) #"E. e pr a e e. H -> E. e pr a e e. yb_set H o U"
			`(casesd (La1i (!! cgf_domPut e hU)) (Lcom12 (!! eximd e (exp (mpbird (La1i ,set-at) (orrd Lid)))))))
		(theorem F cgf_domOf ((H U class) (a o set) (bound e set)) #"E. e pr o e e. H -> E. e pr a e e. yb_set H o U -> E. e pr a e e. H"
			`(casesd (Lcom12 (syl6 (exp anl) (!! eximd e (Lsyl xElL (Lsyl xEq1 ,(sym 'Lid)))))) (La1i (!! eximd e (exp (Lmpd (Lsyl (bi1i ,set-at) anr) (eord (exp (sylc absurd anll ,(fst 'anr))) (La1i anr))))))))
		(theorem F cgf_inSet ((A H I U W class) (o u set) (hU #"xSet U") (hW #"xSet W")) #"cgf_in A H I -> cgf_in A (yb_set H o U) (yb_set I u W)"
			(all '(a c) `(exp (Lmpd ,(mps '(!! cgf_inAt a c e) 'anl 'anr)
				(La1i (iand (Lsyl (!! cgf_domSet e hU) anl) (Lsyl (!! cgf_domSet e hW) anr)))))))

		# --A write
		(define (names-at t p) (of-names `((p ,V) (q ,V) (r ,V)) t p))
		(theorem F cgf_funAt ((A class) (o v w set)) #"cgf_names A -> pr o v e. A -> pr o w e. A -> v = w"
			(names-at '(imp (cgf_names A) (imp (wcel (pr p q) A) (imp (wcel (pr p r) A) (= q r)))) '(!! cgf_namesFun p q r)))
		(theorem F cgf_injAt ((A class) (o p1 v set)) #"cgf_names A -> pr o v e. A -> pr p1 v e. A -> o = p1"
			(names-at '(imp (cgf_names A) (imp (wcel (pr p r) A) (imp (wcel (pr q r) A) (= p q)))) '(!! cgf_namesInj p q r)))
		(theorem F cgf_objAt ((G wff) (A class) (o u set) (h #"G -> pr o u e. A")) #"G -> cgf_any A (yo_ofObj o) (yo_ofObj u)"
			(with-names `((p ,V) (q ,V)) (λ (lf eq) `(Lsyl (!! cgf_anyObj p q) (iand ,(lf '(wcel (pr p q) A) 'h) (iand ,(eq #f '(yo_ofObj p)) ,(eq #f '(yo_ofObj q))))))))
		# from P, the equality of 2 objects, those of their parts
		(define (parts p)
			(let loop ((n 5) (p p))
				(if (= n 1) (list p)
					(let* ((rest (apply pS (map (λ (_) V) (iota 1 1 n)))) (q `(xInjD ,V ,rest ,V ,rest ,p)))
						(cons (fst q) (loop (- n 1) (snd q)))))))
		(theorem F cgf_toSet ((A H I class) (o u k r b s z d set))
			#"(cgf_names A /\ cgf_to A H I) /\ (pr o u e. A /\ cgf_slots A s z) -> cgf_to A (yb_set H o (yo_object k r b s d)) (yb_set I u (yo_object k r b z d))"
			(let* ((names (λ (d) (pth (up d) 'anl 'anl))) (named-u (λ (d) (pth (up d) 'anr 'anl))) (named-c (λ (d) (at d 1))) (in (λ (p) `(mpbird (La1i (obl_setAt ,V ,obj)) ,p)))
					(eqs (parts '(Lsyl anr anlr))))
				(all '(a c k1 r1 b1 s1 d1) `(exp (exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,obj)) anr) (eord
					(exp (!! xPut t ,V (iand
						(mpbird ,(congr 'congr_cgf_slots same (list-ref eqs 3) 'anr) ,(pth (up 4) 'anr 'anr))
						,(in `(orld (iand
							,(mps 'cgf_funAt (names 4) `(sylc xElL (Lsyl xEq1 (Lsyl anl anlr)) ,(named-c 4)) (named-u 4))
							,(congr 'congr_yo_object (list-ref eqs 0) (list-ref eqs 1) (list-ref eqs 2) 'anr (list-ref eqs 4))))))))
					(exp (Lmpd ,(mps '(!! cgf_toAt a c k1 r1 b1 s1 d1 t) (pth (up 3) 'anl 'anr) (named-c 3) (snd 'anr)) (!! eximd t (anim2d (exp
						,(in `(orrd (iand (mtd ,(fst 'anlr)
							(exp ,(mps 'cgf_injAt (names 5) `(sylc xElL (Lsyl xEq2 anr) ,(named-c 5)) (named-u 5)))) anr)))))))))))))))
		(theorem F pub cgf_simSet ((A H I class) (o u k r b s z d set))
			#"cgf_sim A H I /\ (pr o u e. A /\ cgf_slots A s z) -> cgf_sim A (yb_set H o (yo_object k r b s d)) (yb_set I u (yo_object k r b z d))"
			`(iand (iand (Lsyl anll anl) (Lsyl (cgf_inSet ,obj ,obj) (Lsyl anlr anl))) (iand
				(Lsyl cgf_toSet (iand (iand (Lsyl anll anl) (Lsyl anrl anl)) anr))
				(Lsyl cgf_toSet (iand (iand (Lsyl cgf_namesTurn (Lsyl anll anl)) (Lsyl anrr anl))
					(iand (Lsyl (bi2i cgf_turnAt) anrl) (Lsyl (bi1i cgf_slotsTurn) anrr)))))))

		# --The ops of the machine. H and G are the store and the environment, S the slots, U the store after a write
		(define (base h g o s) (str "(yb_at " g " a yo_any (yo_ofObj " o ") /\\ yo_has " h " " o " k r b " s " d)"))
		(define (reads g s v)
			(str "f = yo_numSlots a /\\ " v " = pr (yb_bv u40) r \\/ f = yo_numOctets a /\\ " v " = pr (yb_bv u40) b \\/ E. q E. p E. x (yb_at " g
				" q (yb_bv u40) p /\\ (f = yo_readSlot a q /\\ ((paLT p r /\\ pr p x e. " s ") /\\ " v
				" = pr yo_any x) \\/ E. n (f = yo_readOctets n a q /\\ (mem_raw_loadRel d p n x /\\ " v " = pr (yb_bv (pMul u8 n)) x))))"))
		(define (writes h g o s u)
			(str "E. q E. p E. c E. x (yb_at " g " q (yb_bv u40) p /\\ (f = yo_writeSlot a q c /\\ ((paLT p r /\\ yb_at " g " c yo_any x) /\\ " u " = yb_set " h " " o
				" (yo_object k r b (yb_set " s " p x) d)) \\/ E. n E. e (f = yo_writeOctets n a q c /\\ ((yb_at " g
				" c (yb_bv (pMul u8 n)) x /\\ mem_raw_storeRel d p n x e) /\\ " u " = yb_set " h " " o " (yo_object k r b " s " e)))))"))
		(define (may what h o) (str "yo_" what "able " h " (yo_ofObj " o ")"))
		(theorem F cgf_objectE ((h f g v m set) (bound a o k r b s d q p c x n e set))
			(str "yo_objectOp h f g v m -> E. a E. o E. k E. r E. b E. s E. d (" (base "h" "g" "o" "s") " /\\ ((" (may "read" "h" "o") " /\\ m = h) /\\ ("
				(reads "g" "s" "v") ") \\/ (" (may "writ" "h" "o") " /\\ v = mz) /\\ " (writes "h" "g" "o" "s" "m") "))") 'Lid)
		(define (object-op p) (named (dis 1 3 `(iand ,(ex '(a o k r b s d) `(iand anl ,p)) (iand ,same ,same)))))
		(theorem F cgf_opRead ((P N W class) (f i t set) (bound a o k r b s d q p x n set))
			(str (base "i" "t" "o" "s") " /\\ (" (may "read" "i" "o") " /\\ (" (reads "t" "s" "W") ")) -> yo_op P f i N t W i N mz")
			(object-op `(orld (iand (iand ,(fst 'anr) ,same) ,(snd 'anr)))))
		(theorem F cgf_opWrite ((P N J class) (f i t set) (bound a o k r b s d q p c x n e set))
			(str (base "i" "t" "o" "s") " /\\ (" (may "writ" "i" "o") " /\\ " (writes "i" "t" "o" "s" "J") ") -> yo_op P f i N t mz J N mz")
			(object-op `(orrd (iand (iand ,(fst 'anr) ,same) ,(snd 'anr)))))

		# --The object of the ghost
		(theorem F cgf_baseSim ((A class) (h i g t a set) (bound o k r b s d u z set))
			(str "cgf_sim A h i /\\ cgf_env A g t -> " (base "h" "g" "o" "s") " -> E. u E. z ((pr o u e. A /\\ cgf_slots A s z) /\\ " (base "i" "t" "u" "z") ")")
			(let ((sub (λ (eq p) `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,eq)) ,p))))
				`(exp (!! opsUse x (La1i ,(pS (num 1) V)) (Lmpd
					,(mps '(!! cgf_envAny y) (pth (up 2) 'anr) (sub (sym 'anr) (pth 'anl 'anr 'anl))) ,(elim '(y) `(Lmpd
					,(mps '(!! cgf_anyObjIs u) (fst 'anr) 'anlr) (!! eximd u (exp (Lmpd
					,(mps '(!! cgf_toAt o u k r b s d z) (pth (up 4) 'anl 'anr 'anl) (fst 'anr) (pth (up 3) 'anr 'anr)) (!! eximd z (exp
						,(let ((u-is (at 2 1)))
							`(iand (iand ,(fst u-is) ,(fst 'anr)) (iand ,(sub (snd u-is) (snd (at 3 1))) ,(snd 'anr))))))))))))))))
		(theorem F cgf_objRef ((A H I class) (o u set)) #"cgf_sim A H I /\ pr o u e. A -> yo_kind H (yo_ofObj o) yo_refKind -> yo_kind I (yo_ofObj u) yo_refKind"
			`(Lsyl ,(of-names `((x ,(pS (num 1) V)) (y ,(pS (num 1) V)))
				'(imp (and (cgf_sim A H I) (cgf_any A x y)) (imp (yo_kind H x (yo_refKind)) (yo_kind I y (yo_refKind)))) 'cgf_kindRef)
				(iand anl (cgf_objAt anr))))

		# --Values, 1 whose number of bits is only known to be a number
		(theorem F cgf_valSelf ((A V U X class) (hU #"xSet U") (hX #"xSet X")) #"~ U = yo_any -> V = pr U X -> cgf_val A V V"
			`(exp (mpbird ,(congr 'congr_cgf_val same same 'anr) (imp (cgf_valIs hU hX)))))
		(define (sized eq) (congr 'congr_yb_at same same `(sylc xPairEq ,same ,eq) same))
		(theorem F cgf_valBits ((A V N X class) (hX #"xSet X")) #"yb_bits N X -> V = pr (yb_bv N) X -> cgf_val A V V"
			`(exp (!! opsUseNat n ,(pth 'anl 'anl 'anl 'anl) (sylc (cgf_valSelf ,(pS (num 0) V) hX) (La1i (cgf_bvNe ,V))
				(mEqTrd ,(snd 'anl) (sylc xPairEq (sylc xPairEq ,same ,(sym (snd 'anr))) ,same))))))
		(theorem F cgf_envNat ((A G T N X class) (a set) (hX #"xSet X")) #"pNat N /\ cgf_env A G T -> yb_at G a (yb_bv N) X -> yb_at T a (yb_bv N) X"
			`(exp (!! opsUseNat n ,(pth 'anl 'anl) (mpbid ,(sized (snd 'anr))
				,(mps `(cgf_envWord ,V hX) (pth 'anl 'anl 'anr) `(mpbird ,(sized (snd 'anr)) ,(snd 'anl)))))))
		(theorem F cgf_valNull ((A V class)) #"V = mz -> cgf_val A V mz"
			`(Lsyl (!! cgf_valSame x) (iand (casesd (exp (sylc absurd
				(Lsyl (!! eex x (mpbird (noteqd Teqeq1) (La1i (xPairNe ,any-set)))) anr) anl)) (La1i Lid)) ,(sym 'Lid))))

		# --The ops. An outcome W with the store J in the ghost
		(theorem F cgf_outStore ((G wff) (A P N W J class) (f i t v m set) (bound w j set) (hW #"xSet W") (hJ #"xSet J")
				(val #"G -> cgf_val A v W") (sim #"G -> cgf_sim A m J") (op #"G -> yo_op P f i N t W J N mz"))
			#"G -> E. w E. j ((cgf_val A v w /\ cgf_sim A m j) /\ yo_op P f i N t w j N mz)"
			`(!! xPut w hW (!! xPut j hJ (iand
				(iand (mpbird ,(congr 'congr_cgf_val same same 'anlr) (Lsyl val anll)) (mpbird ,(congr 'congr_cgf_sim same same 'anr) (Lsyl sim anll)))
				(mpbird ,(congr 'congr_yo_op same same same same same 'anlr 'anr same same) (Lsyl op anll))))))
		# the context has the object, then that of the ghost, then what the op does: at the depth D, with the facts after these
		(define (sim d) (fst (up d)))
		(define (env d) (snd (up d)))
		(define (ours d) (fst (at d 2)))
		(define (theirs d) (snd (at d 2)))
		(define (allowed d) (mps 'cgf_objRef `(iand ,(sim d) ,(fst (ours d))) (fst (at d 3))))
		# X is the name of the content or the number that is read or written
		(define (read-out d x w-set val what)
			`(!! cgf_outStore w j ,w-set ,V ,val (mpbird ,(congr 'congr_cgf_sim same (snd (at d 3)) same) ,(sim d))
				(Lsyl (!! cgf_opRead a u k r b z d q p ,x n) (iand ,(theirs d) (iand ,(allowed d) ,what)))))
		(define (count d i) `(exp ,(read-out 4 'x V `(sylc (cgf_valSelf ,word ,V) (La1i (cgf_bvNe ,(num 64))) ,(snd 'anr)) (dis i 3 'anr))))
		(define (index d use x) (dis 2 3 (ex `(q p ,x) `(iand ,(mps `(cgf_envWord ,(num 64) ,V) (env d) (at d 4)) ,use))))
		(define reading
			`(eord (eord ,(count 4 0) ,(count 4 1)) ,(elim-in '(q p x) `(eord
				(exp (Lmpd ,(mps '(!! cgf_slotsTo p x y) (snd (ours 5)) (pth 'anr 'anr 'anl 'anr)) ,(elim '(y)
					(let ((it (at 3 1)))
						`(!! opsUse l (La1i ,(pS any-set V)) ,(read-out 7 'y V
							`(mpbird ,(congr 'congr_cgf_val same same 'anr) ,(mps `(cgf_valAs ,V ,V) (pth it 'anr 'anr) (fst 'anlr)))
							(index 7 `(orld (iand ,(fst it) (iand (iand ,(pth it 'anr 'anl 'anl) ,(snd 'anlr)) anr))) 'y)))))))
				,(elim '(n) (read-out 5 'x V (mps `(cgf_valBits ,V) (pth 'anr 'anr 'anl 'anr 'anl) (pth 'anr 'anr 'anr)) (index 5 `(orrd ,(ex '(n) 'anr)) 'x)))))))
		(define (write-out d x store-set after what)
			`(!! opsUse l (La1i ,store-set) (!! cgf_outStore w j ,(num 0) ,V (Lsyl cgf_valNull ,(snd (at d 3)))
				(mpbird ,(congr 'congr_cgf_sim same (pth (at d 5) 'anr 'anr) 'anr) ,after)
				(Lsyl (!! cgf_opWrite a u k r b z d q p c ,x n e) (iand ,(theirs d) (iand ,(allowed d) ,what))))))
		(define (operands d use x) (ex `(q p c ,x) `(iand ,(mps `(cgf_envWord ,(num 64) ,V) (env d) (at d 4)) ,use)))
		(define (store-of s d) `(abp_setSet ,V (xSetP ,V ,(pS V V V s d))))
		(define slot-set `(abp_setSet ,V ,(pS V V)))
		(define writing
			(elim-in '(q p c x) `(eord
				(exp (Lmpd ,(mps '(!! cgf_envAny y) (env 5) (pth 'anr 'anr 'anl 'anr)) ,(elim '(y)
					(let ((it (at 3 1)))
						(write-out 7 'y (store-of slot-set V)
							`(Lsyl ,(of-names `((s1 ,slot-set) (z1 ,slot-set))
								'(imp (and (cgf_sim A h i) (and (wcel (pr o u) A) (cgf_slots A s1 z1)))
									(cgf_sim A (yb_set h o (yo_object k r b s1 d)) (yb_set i u (yo_object k r b z1 d)))) 'cgf_simSet)
								(iand ,(sim 7) (iand ,(fst (ours 7)) (Lsyl cgf_slotsSet (iand ,(snd (ours 7)) ,(fst 'anlr))))))
							(operands 7 `(orld (iand ,(fst it) (iand (iand ,(pth it 'anr 'anl 'anl) ,(snd 'anlr)) anr))) 'y))))))
				,(elim '(n e)
					(let* ((it 'anlr) (bits (pth it 'anr 'anl 'anr 'anr 'anl)))
						(write-out 6 'x (store-of V V) `(Lsyl cgf_simSet (iand ,(sim 6) ,(ours 6)))
							(operands 6 `(orrd ,(ex '(n e) `(iand ,(fst it) (iand
								(iand ,(mps `(cgf_envNat ,V) `(iand ,(pth bits 'anl 'anl 'anl) ,(env 6)) (pth it 'anr 'anl 'anl)) ,(pth it 'anr 'anl 'anr)) anr)))) 'x)))))))
		(theorem F pub cgf_objectSim ((A P N class) (h i f g t v m set) (bound w j set))
			#"cgf_sim A h i /\ cgf_env A g t -> yo_objectOp h f g v m -> E. w E. j ((cgf_val A v w /\ cgf_sim A m j) /\ yo_op P f i N t w j N mz)"
			`(syl5 (!! cgf_objectE a o k r b s d q p c x n e) ,(elim-in '(a o k r b s d)
				`(Lmpd ,(mps '(!! cgf_baseSim o k r b s d u z) 'anl 'anr) ,(elim '(u z) `(eord ,(apart reading) ,(apart writing)))))))

		# --The names of the store
		(theorem F cgf_hasDom ((H class) (o k r b s d set) (bound e set)) #"yo_has H o k r b s d -> E. e pr o e e. H"
			(put-names '() `((e ,obj)) (λ (lf eq) (lf '(wcel (pr o e) H) 'Lid))))
		(theorem F pub cgf_objectDom ((h f g v m j set) (bound e set)) #"yo_objectOp h f g v m -> E. e pr j e e. m -> E. e pr j e e. h"
			(let* ((same-dom (λ (eq) `(!! eximd e (Lsyl xElR ,eq))))
					(written `(syld ,(same-dom (pth 'anr 'anr 'anr)) (Lsyl (!! cgf_domOf e) (Lsyl (!! cgf_hasDom e) ,(snd (up 3)))))))
				`(Lsyl (!! eex a (!! eex o (!! eex k (!! eex r (!! eex b (!! eex s (!! eex d (imp (eord
					(exp ,(same-dom (pth 'anr 'anl 'anr)))
					,(apart (elim-in '(q p c x) `(eord (exp ,written) ,(elim '(n e1) written))))))))))))) (!! cgf_objectE a o k r b s d q p c x n e1))))))
