# The types that the lowering keeps by the bits of a block's number
(define-library (backend collector proof typed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(only (backend collector proof output) by-list tr)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:)
		(prefix (only (backend collector proof output) F) backend/collector/proof/output:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/typed"))
		(import-unit F backend/collector/proof/state:F)
		(import-unit F backend/collector/proof/output:F)
		(define str string-append)
		(define Z (num 0))
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define nat-z '(La1i sx_isNat_Z))
		(define nil-set '(La1i sx_Nil_set))
		(define none-set '(La1i sx_sNone_set))

		# -- What the 2 functions are, by the form of a number

		(generate F (λ (env mutation)
			(let* ((none '(sx_sNone)) (node '(sx_sNode T A B)) (b0 '(sx_B0 X)) (b1 '(sx_B1 X)) (sets (λ (xs) (map (λ (x) (list 'ws_isSet x)) xs)))
					# for the tree M with the parts PARTS and the number N with the rest XS; the test of N is as it is in the opened function
					(types (λ (name m parts n xs)
						(equation env (list name (append parts xs) (append (sets parts) (cons `(sx_isNat (ws_snd (ws_pr ,m ,n))) (sets xs))) (list 'cg_types m n)))))
					(put (λ (name m parts n xs) (let ((vars (cons 'U parts)))
						(equation env (list name (append vars xs) (append (sets vars) (cons `(sx_isNat (ws_fst (ws_snd (ws_pr ,m (ws_pr ,n U))))) (sets xs))) (list 'cg_put_types m n 'U)))))))
				(list
					(types 'cgp_typesNone none '() 'X '(X)) (types 'cgp_typesZ node '(T A B) '(sx_Z) '())
					(types 'cgp_types0 node '(T A B) b0 '(X)) (types 'cgp_types1 node '(T A B) b1 '(X))
					(put 'cgp_putNoneZ none '() '(sx_Z) '()) (put 'cgp_putNone0 none '() b0 '(X)) (put 'cgp_putNone1 none '() b1 '(X))
					(put 'cgp_putZ node '(T A B) '(sx_Z) '()) (put 'cgp_put0 node '(T A B) b0 '(X)) (put 'cgp_put1 node '(T A B) b1 '(X))))))
		# the use of one, by the proofs of the sets PS, that N is a number and the sets XS
		(define (guarded lemma p) `(mpbird (La1i (ax_mp ,lemma sx_indCong)) ,p))
		(define (types-by f ps nat) (apply mps (append (list f) ps (list (guarded 'ws_sndPr (car nat))) (cdr nat))))
		(define (put-by f ps nat) (apply mps (append (list f) ps (list (guarded '(Teqtr (ax_mp ws_sndPr ws_fstEq) ws_fstPr) (car nat))) (cdr nat))))
		(define (none-by p) (types-by 'cgp_typesNone '() (list p `(Lsyl sx_indSet ,p))))

		# -- The forms of a number and of a tree

		(def F local cgp_natForm ((N class) (dummy x set)) wff
			#"(N = sx_Z \/ E. x ((sx_isNat (sx_B0 x) /\ sx_isNat x) /\ N = sx_B0 x)) \/ E. x ((sx_isNat (sx_B1 x) /\ sx_isNat x) /\ N = sx_B1 x)")
		(def F local cgp_sigsForm ((M class) (dummy t a b set)) wff
			#"M = sx_sNone \/ E. t E. a E. b ((sx_isList sxt_OTy t /\ (sx_isSigs a /\ sx_isSigs b)) /\ M = sx_sNode t a b)")
		(define F (congr-lemmas F '((sx_isList 2 #t) (sx_isSigs 1 #t) (cgp_natForm 1 #t) (cgp_sigsForm 1 #t) (sx_B0 1 #f) (sx_B1 1 #f) (sx_sNode 3 #f))))
		(theorem F cgp_natFormZ () "cgp_natForm sx_Z" (named '(orl (orl mEqId))))
		(theorem F cgp_sigsFormNone () "cgp_sigsForm sx_sNone" (named '(orl mEqId)))
		(theorem F cgp_natForm0 ((y set)) #"sx_isNat y /\ ~ y = sx_Z -> cgp_natForm (sx_B0 y)"
			(named `(orld (orrd (!! xPut x1 ,V (iand (iand (mpbird (Lsyl sx_indCong (Lsyl sx_B0_eq anr)) (Lsyl (sylc sx_isNat_B0 anl anr) anl))
				(mpbird (Lsyl sx_indCong anr) anll)) (Lsyl sx_B0_eq (opsSym anr))))))))
		(theorem F cgp_natForm1 ((y set)) #"sx_isNat y -> cgp_natForm (sx_B1 y)"
			(named `(orrd (!! xPut x1 ,V (iand (iand (mpbird (Lsyl sx_indCong (Lsyl sx_B1_eq anr)) (Lsyl sx_isNat_B1 anl))
				(mpbird (Lsyl sx_indCong anr) anl)) (Lsyl sx_B1_eq (opsSym anr)))))))
		(theorem F cgp_natFormOf ((N class) (bound y u v set)) "sx_isNat N -> cgp_natForm N"
			`(Lsyl (!! sx_abE u v congr_cgp_natForm) (!! sx_isNatInd y (ax_mp cgp_natFormZ (ax_mp sx_Z_set (!! sx_abI u v congr_cgp_natForm)))
				(exp (exp (sylc (!! sx_abI u v congr_cgp_natForm) (La1i (ax_mp ws_setSet sx_B0_set)) (Lsyl cgp_natForm0 (iand anll anr)))))
				(exp (sylc (!! sx_abI u v congr_cgp_natForm) (La1i (ax_mp ws_setSet sx_B1_set)) (Lsyl cgp_natForm1 anl))))))
		(theorem F cgp_sigsForm1 ((t a b set)) #"sx_isList sxt_OTy t /\ (sx_isSigs a /\ sx_isSigs b) -> cgp_sigsForm (sx_sNode t a b)"
			(named `(orrd ,(put-names '() `((t1 ,V) (a1 ,V) (b1 ,V)) (λ (lf eq)
				(lf '(and (and (sx_isList (sxt_OTy) t1) (and (sx_isSigs a1) (sx_isSigs b1))) (= (sx_sNode t a b) (sx_sNode t1 a1 b1))) `(iand Lid ,same)))))))
		(theorem F cgp_sigsFormOf ((M class) (bound t a b u v set)) "sx_isSigs M -> cgp_sigsForm M"
			`(Lsyl (!! sx_abE u v congr_cgp_sigsForm) (!! sx_isSigsInd t a b (ax_mp cgp_sigsFormNone (ax_mp sx_sNone_set (!! sx_abI u v congr_cgp_sigsForm)))
				(exp (exp (exp (exp (sylc (!! sx_abI u v congr_cgp_sigsForm) (La1i (ax_mp ws_setSet (ax_mp ws_setSet (ax_mp ws_setSet sx_sNode_set))))
					(Lsyl cgp_sigsForm1 (iand (Lsyl anl (Lsyl anl anll)) (iand (Lsyl anr (Lsyl anl anll)) anlr)))))))))))
		# a proof by the form of the number, the name X1 for its rest: each case has 1 fact more
		(define (by-form p z s0 s1) `(Lmpd (Lsyl (!! cgp_natFormOf x1) ,p) (eord (eord (exp ,z) (!! opsElim x1 (exp ,s0))) (!! opsElim x1 (exp ,s1)))))

		# -- An empty tree is a node with empty parts

		(define bare "(sx_sNode sx_Nil sx_sNone sx_sNone)")
		(define bare-sets (list nil-set none-set none-set))
		(theorem F cgp_typesBare ((N class) (bound x1 set)) (str "sx_isNat N -> cg_types sx_sNone N = cg_types " bare " N")
			(let* ((n (λ (y) `(sylc cg_typesEq ,same ,y))) (x-facts (list (pth 'anr 'anl 'anl) '(La1i ws_setSet)))
					(deep (λ (f) (tr (none-by 'anl) (sym (none-by (pth 'anr 'anl 'anr))) (sym (types-by f bare-sets x-facts)) (sym (n '(Lsyl anr anr)))))))
				(named (by-form 'Lid (tr (none-by 'anl) (sym (types-by 'cgp_typesZ bare-sets (list nat-z))) (sym (n 'anr))) (deep 'cgp_types0) (deep 'cgp_types1)))))
		(theorem F cgp_putBare ((N U class) (bound x1 set)) (str #"sx_isNat N /\ ws_isSet U -> cg_put_types sx_sNone N U = cg_put_types " bare " N U")
			(let* ((n (λ (y) (mps 'cg_put_typesEq same y same))) (u '(Lsyl anr anl)) (x-facts (list (pth 'anr 'anl 'anl) '(La1i ws_setSet)))
					(both (λ (f g is nat) (tr (n is) (put-by f (list u) nat) (sym (put-by g (cons u bare-sets) nat)) (sym (n is)))))
					(deep (λ (f g) (both f g '(Lsyl anr anr) x-facts))))
				(named (by-form 'anl (both 'cgp_putNoneZ 'cgp_putZ 'anr (list nat-z)) (deep 'cgp_putNone0 'cgp_put0) (deep 'cgp_putNone1 'cgp_put1)))))

		# -- After U is put at I, the types P at N are U if N is I, else the Q that were there

		(def F local cgp_put ((I N P Q U class)) wff #"(N = I /\ P = U) \/ (~ N = I /\ P = Q)")
		(def F local cgp_puts ((U I M class) (dummy n set)) wff "A. n (sx_isNat n -> cgp_put I n (cg_types (cg_put_types M I U) n) (cg_types M n) U)")
		(define F (congr-lemmas F '((cgp_put 5 #t) (cg_types 2 #f) (cg_put_types 3 #f) (cgp_puts 3 #t))))
		(theorem F cgp_putsAt ((U I M N class) (bound n set)) "cgp_puts U I M -> sx_isNat N -> cgp_put I N (cg_types (cg_put_types M I U) N) (cg_types M N) U"
			(named `(exp (!! opsUse n (Lsyl sx_indSet anr)
				(mpbid (Lsyl congr_cgp_put (iand ,same (iand anr (iand (Lsyl congr_cg_types (iand ,same anr)) (iand (Lsyl congr_cg_types (iand ,same anr)) ,same)))))
					(Lmpd (mpbird (Lsyl sx_indCong anr) anlr) (Lsyl (!! eal n) (Lsyl anl anl))))))))
		(theorem F cgp_ne01 ((X Y class)) "~ sx_B0 X = sx_B1 Y"
			'(mt (mEqTrd (La1i (ax_mp sx_headNode Teqcom)) (mEqTrd sx_headEq (La1i sx_headNode))) sym_B0_ne_B1))
		# from the sets of U, T, A and B, and the number I
		(define parts #"((ws_isSet U /\ ws_isSet T) /\ (ws_isSet A /\ ws_isSet B))")
		(define (given d) (map (λ (path) (apply pth (cons (up d) (cons 'anl path)))) '((anl anl) (anl anr) (anr anl) (anr anr))))
		(define (types-at k ps nat) (types-by (cond ((eq? k 'z) 'cgp_typesZ) ((= k 0) 'cgp_types0) (else 'cgp_types1)) ps nat))
		# that at N, whose form is K with IS and NAT of its rest, the output of `put` with the parts NEW and OLD are
		(define (at-form put-is k is nat new old)
			(list (tr `(sylc cg_typesEq ,put-is ,is) (types-at k new nat)) (sym (tr `(sylc cg_typesEq ,same ,is) (types-at k old nat)))))
		(theorem F cgp_putsZ ((U T A B class) (bound n x1 set)) (str parts #" /\ T. -> cgp_puts U sx_Z (sx_sNode T A B)")
			(let* ((ps (λ (d) (given d))) (new (λ (d) (cons (car (ps d)) (cddr (ps d))))) (old (λ (d) (cdr (ps d)))) (put (λ (d) (put-by 'cgp_putZ (ps d) (list nat-z))))
					(nat (list (pth 'anr 'anl 'anl) '(La1i ws_setSet))) (deep (λ (k ne) (let ((both (at-form (put 2) k '(Lsyl anr anr) nat (new 2) (old 2))))
						`(orrd (iand (mpbird (noteqd (Lsyl Teqeq1 (Lsyl anr anr))) (La1i ,ne)) (mEqTrd ,(car both) ,(cadr both))))))))
				(named `(!! iald n (exp ,(by-form 'anr `(orld (iand anr ,(car (at-form (put 2) 'z 'anr (list nat-z) (new 2) (old 2))))) (deep 0 'sxb_b0nz) (deep 1 'sxb_b1nz)))))))
		# the number is `B0 X` or `B1 X`: K says which, NES that the 2 other forms are not it, INJ that the same one is only for X
		(define (put-deep k f nes inj eq)
			(let* ((ps (λ (d) (given d))) (x (λ (d) (list (pth (up d) 'anr 'anl 'anl) `(Lsyl sx_indSet ,(pth (up d) 'anr 'anl 'anr)))))
					(side (λ (d a) (mps 'cg_put_typesSet a (cadr (x d)) (car (ps d)))))
					(old (λ (d) (cdr (ps d))))
					(new (λ (d) (let ((o (old d))) (if (= k 0) (list (car o) (side d (cadr o)) (caddr o)) (list (car o) (cadr o) (side d (caddr o)))))))
					(put (λ (d) (put-by f (ps d) (x d)))) (nat (λ (g) (list (pth g 'anl 'anl) '(La1i ws_setSet))))
					(far (λ (n-form is nat ne) (let ((both (at-form (put 2) n-form is nat (new 2) (old 2))))
						`(orrd (iand (mpbird (noteqd (Lsyl Teqeq1 ,is)) (La1i ,ne)) (mEqTrd ,(car both) ,(cadr both)))))))
					(near (let* ((both (at-form (put 3) k '(Lsyl (Lsyl anr anr) anl) (nat '(Lsyl anr anl)) (new 3) (old 3))) (is '(Lsyl (Lsyl anr anr) anl)))
						`(Lmpd (Lmpd ,(pth 'anr 'anl 'anr) (Lsyl cgp_putsAt ,(pth (up 2) 'anr 'anr))) (eord
							(exp (orld (iand (mEqTrd ,is (Lsyl ,eq (Lsyl anl anr))) (mEqTrd ,(car both) (Lsyl anr anr)))))
							(exp (orrd (iand (mpbird (noteqd (Lsyl Teqeq1 ,is)) (mtbird (La1i ,inj) (Lsyl anl anr))) ,(tr (car both) '(Lsyl anr anr) (cadr both)))))))))
					(same-side near) (is '(Lsyl anr anr)))
				(named `(!! iald n (exp ,(by-form 'anr (far 'z 'anr (list nat-z) (car nes))
					(if (= k 0) same-side (far 0 is (nat 'anr) (cadr nes))) (if (= k 0) (far 1 is (nat 'anr) (cadr nes)) same-side)))))))
		(theorem F cgp_same0 ((X Y class)) "sx_B0 Y = sx_B0 X <-> Y = X" '(ibii sx_B0_inj1 sx_B0_eq))
		(theorem F cgp_same1 ((X Y class)) "sx_B1 Y = sx_B1 X <-> Y = X" '(ibii sx_B1_inj1 sx_B1_eq))
		(theorem F cgp_puts0 ((U T A B X class) (bound n x1 set))
			(str parts #" /\ ((sx_isNat (sx_B0 X) /\ sx_isNat X) /\ cgp_puts U X A) -> cgp_puts U (sx_B0 X) (sx_sNode T A B)")
			(put-deep 0 'cgp_put0 '((mt Teqcom sxb_b0nz) (mt Teqcom cgp_ne01)) 'cgp_same0 'sx_B0_eq))
		(theorem F cgp_puts1 ((U T A B X class) (bound n x1 set))
			(str parts #" /\ ((sx_isNat (sx_B1 X) /\ sx_isNat X) /\ cgp_puts U X B) -> cgp_puts U (sx_B1 X) (sx_sNode T A B)")
			(put-deep 1 'cgp_put1 '((mt Teqcom sxb_b1nz) cgp_ne01) 'cgp_same1 'sx_B1_eq))

		# -- So it is for all trees, by an induction on the number

		(def F local cgp_putAll ((U I class) (dummy m set)) wff "ws_isSet U -> A. m (sx_isSigs m -> cgp_puts U I m)")
		(theorem F cgp_putAllCg ((U I J class)) "I = J -> (cgp_putAll U I <-> cgp_putAll U J)" '(:steps (by congr)))
		(theorem F cgp_putAllAt ((U I M class) (bound m set)) #"(cgp_putAll U I /\ ws_isSet U) /\ sx_isSigs M -> cgp_puts U I M"
			(named `(!! opsUse m (Lsyl sx_indSet anr) (mpbid (Lsyl congr_cgp_puts (iand ,same (iand ,same anr)))
				(Lmpd (mpbird (Lsyl sx_indCong anr) anlr) (Lsyl (!! eal m) (Lmpd ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anl 'anl))))))))
		(theorem F cgp_putsBare ((U I class) (bound n set)) (str #"(sx_isNat I /\ ws_isSet U) /\ cgp_puts U I " bare " -> cgp_puts U I sx_sNone")
			(named `(!! iald n (exp (mpbird (Lsyl congr_cgp_put (iand ,same (iand ,same (iand
					,(tr `(sylc cg_typesEq (Lsyl cgp_putBare (Lsyl anl anl)) ,same) same) (iand (Lsyl cgp_typesBare anr) ,same)))))
				(Lmpd anr (Lsyl (!! eal n) (Lsyl anr anl))))))))
		# by the form of the tree, DEEP the case of a node by the proofs of the sets of its parts and what is known of these
		(define (by-tree nat use)
			(let* ((u (λ (d) (snd (up d)))) (parts-of (λ (g ps) `(iand (iand ,g ,(car ps)) (iand ,(cadr ps) ,(caddr ps))))))
				`(exp (!! iald m (exp (Lmpd (Lsyl (!! cgp_sigsFormOf t a b) anr) (eord
					(exp (mpbird (Lsyl congr_cgp_puts (iand ,same (iand ,same anr)))
						(Lsyl cgp_putsBare (iand (iand ,(nat 3) ,(u 2)) ,(use 3 (parts-of (u 2) (list nil-set none-set none-set)) '(La1i sx_isSigs_sNone) '(La1i sx_isSigs_sNone))))))
					(!! opsElim t (!! opsElim a (!! opsElim b (exp (mpbird (Lsyl congr_cgp_puts (iand ,same (iand ,same (Lsyl anr anr))))
						,(use 3 (parts-of (u 2) (list '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet))) (pth 'anr 'anl 'anr 'anl) (pth 'anr 'anl 'anr 'anr))))))))))))))
		(theorem F cgp_putAllZ1 ((U class) (bound m t a b n x1 set)) "T. -> cgp_putAll U sx_Z"
			(named (by-tree (λ (d) '(La1i sx_isNat_Z)) (λ (d ps a b) `(Lsyl (!! cgp_putsZ n x1) (iand ,ps (La1i tru)))))))
		(define (putall-deep f side) (named (by-tree (λ (d) (pth (up d) 'anl 'anl)) (λ (d ps a b)
			`(Lsyl (!! ,f n x1) (iand ,ps (iand ,(fst (up d)) (Lsyl cgp_putAllAt (iand (iand ,(snd (up d)) ,(snd (up (- d 1)))) ,(if (eq? side 'a) a b))))))))))
		(theorem F cgp_putAll0 ((U class) (x set) (bound m t a b n x1 set))
			#"(sx_isNat (sx_B0 x) /\ sx_isNat x) /\ cgp_putAll U x -> cgp_putAll U (sx_B0 x)" (putall-deep 'cgp_puts0 'a))
		(theorem F cgp_putAll1 ((U class) (x set) (bound m t a b n x1 set))
			#"(sx_isNat (sx_B1 x) /\ sx_isNat x) /\ cgp_putAll U x -> cgp_putAll U (sx_B1 x)" (putall-deep 'cgp_puts1 'b))
		(theorem F cgp_putAllOf ((U I class) (bound y u v m t a b n x1 set)) "sx_isNat I -> cgp_putAll U I"
			(let ((known '(Lsyl (!! sx_abE u v cgp_putAllCg) (Lsyl sx_elOf anlr))) (known1 '(Lsyl (!! sx_abE u v cgp_putAllCg) (Lsyl sx_elOf anr))))
				`(Lsyl (!! sx_abE u v cgp_putAllCg) (!! sx_isNatInd y (ax_mp (ax_mp tru (!! cgp_putAllZ1 m t a b n x1)) (ax_mp sx_Z_set (!! sx_abI u v cgp_putAllCg)))
					(exp (exp (sylc (!! sx_abI u v cgp_putAllCg) (La1i (ax_mp ws_setSet sx_B0_set))
						(Lsyl (!! cgp_putAll0 m t a b n x1) (iand (iand (sylc sx_isNat_B0 anll anr) anll) ,known)))))
					(exp (sylc (!! sx_abI u v cgp_putAllCg) (La1i (ax_mp ws_setSet sx_B1_set))
						(Lsyl (!! cgp_putAll1 m t a b n x1) (iand (iand (Lsyl sx_isNat_B1 anl) anl) ,known1))))))))
		(theorem F cgp_putIs ((U I M N class))
			#"(sx_isNat I /\ sx_isNat N) /\ (ws_isSet U /\ sx_isSigs M) -> cgp_put I N (cg_types (cg_put_types M I U) N) (cg_types M N) U"
			(named (mps '(!! cgp_putsAt n1) '(Lsyl (!! cgp_putAllAt m1) (iand (iand (Lsyl (!! cgp_putAllOf y1 u1 v1 m1 t1 a1 b1 n1 x1) (Lsyl anl anl)) (Lsyl anl anr)) (Lsyl anr anr)))
				'(Lsyl anr anl))))
		(theorem F cgp_putHit ((I N P Q U class)) #"cgp_put I N P Q U /\ N = I -> P = U"
			'(Lmpd anl (eord (exp (Lsyl anr anr)) (exp (sylc absurd (Lsyl anl anr) (Lsyl anr anl))))))
		(theorem F cgp_putMiss ((I N P Q U class)) #"cgp_put I N P Q U /\ ~ N = I -> P = Q"
			'(Lmpd anl (eord (exp (sylc absurd (Lsyl anr anl) (Lsyl anl anr))) (exp (Lsyl anr anr)))))

		# -- The blocks L from number I on, when M has those before

		(generate F (λ (env mutation) (list
			(equation env '(cgp_sigsNil (I M) ((ws_isSet I) (ws_isSet M) (sx_sized (sx_Nil))) (cg_sigs (sx_Nil) I M)))
			(equation env '(cgp_sigsCons (S T L I M) ((sx_isList (sxt_OBlock) (sx_Cons (sx_oBlock S T) L)) (ws_isSet I) (ws_isSet M))
				(cg_sigs (sx_Cons (sx_oBlock S T) L) I M)) 'nat_inc 'cg_put_types))))
		(def F local cgp_sigsAt ((L I M class) (dummy n j w s k set)) wff (str
			#"A. n (sx_isNat n /\ paLT (natv n) (natv I) -> cg_types (cg_sigs L I M) n = cg_types M n) /\ "
			#"A. n A. j A. w A. s A. k ((sx_isNat n /\ natv n = pAdd (natv I) j) /\ (pNat j /\ (sx_isList__OTy s /\ w = pr (sxd_from1 (yod_ty s)) k)) -> "
				"pr j w e. yod_prog L -> cg_types (cg_sigs L I M) n = s)"))
		(def F local cgp_sigsOf ((L class) (dummy i m set)) wff #"A. i A. m (sx_isNat i /\ sx_isSigs m -> cgp_sigsAt L i m)")
		(define F (congr-lemmas F '((cgp_sigsAt 3 #t) (cgp_sigsOf 1 #t))))
		(theorem F cgp_sigsUse ((L I M class)) #"cgp_sigsOf L /\ (sx_isNat I /\ sx_isSigs M) -> cgp_sigsAt L I M"
			(named `(!! opsUse i (Lsyl sx_indSet ,(pth 'anr 'anl)) (!! opsUse m (Lsyl sx_indSet ,(pth 'anl 'anr 'anr))
				(mpbid (Lsyl congr_cgp_sigsAt (iand ,same (iand anlr anr)))
					(Lmpd (iand (mpbird (Lsyl sx_indCong anlr) ,(pth (up 2) 'anr 'anl)) (mpbird (Lsyl sx_indCong anr) ,(pth (up 2) 'anr 'anr)))
						(Lsyl ,(inst '(i m)) ,(pth (up 2) 'anl))))))))
		(theorem F cgp_lessUp ((A B C class)) #"(pNat A /\ pNat B) /\ (C = ms B /\ paLT A B) -> paLT A C" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgp_lessNe ((A B class)) #"(pNat A /\ pNat B) /\ paLT A B -> ~ A = B" (proof (by lia :cert (lt ((0 1))))))
		(theorem F cgp_hereUp ((A B C class)) #"pNat B /\ (C = ms B /\ A = B) -> paLT A C" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgp_nextUp ((B C J N class)) #"(pNat B /\ pNat J) /\ (C = ms B /\ N = pAdd B (ms J)) -> N = pAdd C J" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgp_addZero ((N class)) "pNat N -> pAdd N mz = N" (proof (by lia)))
		(define cons-hyp (str #"((((sx_isList__OTy S /\ sx_isOTerm T) /\ sx_isList sxt_OBlock L) /\ (sx_isNat I /\ sx_isSigs M)) /\ "
			"cgp_sigsAt L (nat_inc I) (cg_put_types M I S))"))
		(define cons-sigs "cg_types (cg_sigs (sx_Cons (sx_oBlock S T) L) I M) n")
		(define (cons-fact . path) (λ (d) (apply pth (cons (up d) path))))
		(define s-ty (cons-fact 'anl 'anl 'anl 'anl 'anl))
		(define t-ty (cons-fact 'anl 'anl 'anl 'anl 'anr))
		(define l-ty (cons-fact 'anl 'anl 'anl 'anr))
		(define i-ty (cons-fact 'anl 'anl 'anr 'anl))
		(define m-ty (cons-fact 'anl 'anl 'anr 'anr))
		(define rest (cons-fact 'anl 'anr))
		(define (block d) `(sylc sx_isOBlock_oBlock (Lsyl sx_isList__OTyInst ,(s-ty d)) ,(t-ty d)))
		(define (i-nat d) `(Lsyl natvNat ,(i-ty d)))
		(define (next-is d) `(Lsyl sxa_incV ,(i-ty d)))
		(define (one-more d) `(sylc cg_typesEq ,(mps 'cgp_sigsCons `(sylc sx_isList_Cons (Lsyl sx_isOBlock_el ,(block d)) ,(l-ty d)) `(Lsyl sx_indSet ,(i-ty d)) `(Lsyl sx_indSet ,(m-ty d))) ,same))
		(define (put-at d n) `(Lsyl cgp_putIs (iand (iand ,(i-ty d) ,n) (iand (Lsyl sx_indSet (Lsyl sx_isList__OTyInst ,(s-ty d))) ,(m-ty d)))))
		(define (first-of d n less) `(Lmpd (iand ,n ,less) (Lsyl (!! eal n) ,(fst (rest d)))))
		(theorem F cgp_sigsBelow ((S T L I M class) (bound n set)) (str cons-hyp #" /\ (sx_isNat n /\ paLT (natv n) (natv I)) -> " cons-sigs " = cg_types M n")
			(let* ((n '(Lsyl anl anr)) (nats `(iand (Lsyl natvNat ,n) ,(i-nat 0))))
				(named (tr (one-more 0) (first-of 0 n `(Lsyl cgp_lessUp (iand ,nats (iand ,(next-is 0) (Lsyl anr anr)))))
					`(Lsyl cgp_putMiss (iand ,(put-at 0 n) (Lsyl (con3 natvEq) (Lsyl cgp_lessNe (iand ,nats (Lsyl anr anr))))))))))
		(theorem F cgp_sigsHere ((S T L I M class) (bound n set)) (str cons-hyp #" /\ (sx_isNat n /\ natv n = natv I) -> " cons-sigs " = S")
			(let ((n '(Lsyl anl anr)))
				(named (tr (one-more 0) (first-of 0 n `(Lsyl cgp_hereUp (iand ,(i-nat 0) (iand ,(next-is 0) (Lsyl anr anr)))))
					`(Lsyl cgp_putHit (iand ,(put-at 0 n) ,(mps 'natvInj n (i-ty 0) '(Lsyl anr anr))))))))
		(theorem F cgp_sigsLater ((S T L I M class) (bound n j w s k j1 set))
			(str cons-hyp #" /\ ((sx_isNat n /\ natv n = pAdd (natv I) j) /\ (pNat j /\ (sx_isList__OTy s /\ w = pr (sxd_from1 (yod_ty s)) k))) -> "
				"pr j w e. yod_prog (sx_Cons (sx_oBlock S T) L) -> " cons-sigs " = s")
			(let* ((given (λ (d . path) (apply pth (cons (up d) (cons 'anr path))))) (n (λ (d) (given d 'anl 'anl))) (n-is (λ (d) (given d 'anl 'anr)))
					(source (tr (mps 'yod_progCons (block 1) (l-ty 1)) `(sylc sxd_consEq (La1i yod_blockBlock) ,same))))
				(named `(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j1)) (mpbid (Lsyl obl_elR ,source) anr)) (eord
					(exp (mEqTrd (Lsyl cgp_sigsHere (iand ,(pth (up 2) 'anl) (iand ,(n 2) (mEqTrd ,(n-is 2) (mEqTrd (Lsyl Taddeq2 ,(pth 'anr 'anl)) (Lsyl cgp_addZero ,(i-nat 2)))))))
						(Lsyl obl_from1Inj (iand (iand ,(s-ty 2) ,(given 2 'anr 'anr 'anl))
							,(sym (fst `(xInjD ,from-set ,V ,from-set sxd_trSet(mEqTrd ,(sym (given 2 'anr 'anr 'anr)) ,(pth 'anr 'anr)))))))))
					(!! opsElim j1 (exp ,(let ((j1-nat `(Lsyl obl_msNat (mpbid (Lsyl obl_natC ,(pth 'anr 'anl)) ,(given 2 'anr 'anl)))))
						(tr (one-more 2) `(Lmpd ,(pth 'anr 'anr) (Lmpd (iand (iand ,(n 2) (Lsyl cgp_nextUp (iand (iand ,(i-nat 2) ,j1-nat)
								(iand ,(next-is 2) (mEqTrd ,(n-is 2) (Lsyl Taddeq2 ,(pth 'anr 'anl)))))))
							(iand ,j1-nat ,(given 2 'anr 'anr))) (Lsyl ,(inst '(n j1 w s k)) ,(snd (rest 2)))))))))))))))
		(theorem F cgp_sigsBoth ((S T L I M class) (bound n j w s k j1 set)) (str cons-hyp " -> cgp_sigsAt (sx_Cons (sx_oBlock S T) L) I M")
			(named `(iand (!! iald n (exp cgp_sigsBelow)) ,(all '(n j w s k) '(exp (!! cgp_sigsLater n j w s k j1))))))
		(theorem F cgp_sigsStep ((h l set) (bound s1 t1 i m n j w s k j1 set)) #"(sx_isOBlock h /\ sx_isList sxt_OBlock l) /\ cgp_sigsOf l -> cgp_sigsOf (sx_Cons h l)"
			(let* ((st (λ (d) (pth (up d) 'anr 'anl))) (i-ty (λ (d) (pth (up d) 'anr 'anl))) (m-ty (λ (d) (pth (up d) 'anr 'anr)))
					(put `(iand (iand (iand ,(st 1) ,(pth (up 2) 'anl 'anr)) anr)
						(Lsyl cgp_sigsUse (iand ,(pth (up 2) 'anr) (iand (Lsyl nat_incTy ,(i-ty 0)) ,(mps 'cg_put_typesTy (m-ty 0) (i-ty 0) `(Lsyl sx_isList__OTyInst (Lsyl anl ,(st 1))))))))))
				(named `(Lmpd (Lsyl (!! obl_blockForm s1 t1) anll) (!! opsElim s1 (!! opsElim t1 (exp (mpbird (Lsyl congr_cgp_sigsOf (sylc sx_Cons_eq anrr ,same))
					(!! iald i (!! iald m (exp (Lsyl (!! cgp_sigsBoth n j w s k j1) ,put))))))))))))
		(theorem F cgp_sigsBase ((bound i m n j w s k set)) "cgp_sigsOf sx_Nil"
			(let ((is (λ (d) `(sylc cg_typesEq ,(mps 'cgp_sigsNil '(La1i ws_setSet) '(La1i ws_setSet) '(La1i (ax_mp sx_isList_Nil (ax_mp obl_blocksSized sx_isListSized)))) ,same))))
				(named `(ax_mp tru ,(all '(i m) `(exp (iand (!! iald n (exp ,(is 2))) ,(all '(n j w s k) '(exp (exp (Lsyl xNone (iand (La1i yod_progNil) anr))))))))))))
		(theorem F cgp_sigsAll ((X class) (bound h l u v s1 t1 i m n j w s k j1 set)) "sx_isList sxt_OBlock X -> cgp_sigsOf X"
			(by-list 'congr_cgp_sigsOf '(!! cgp_sigsBase i m n j w s k) 'sx_isOBlock_elE '(!! cgp_sigsStep s1 t1 i m n j w s k j1)))
		(theorem F cgp_arg2 ((P class)) "sx_arg2 (cgp_info P) = cg_program_ss P" 'sx_arg2Node)
		(theorem F cgp_zeroAdd ((N class)) "pNat N -> pAdd mz N = N" (proof (by lia)))
		(theorem F cgp_natZ ((N class)) "pNat N -> N = pAdd (natv sx_Z) N" '(mEqTrd (opsSym (Lsyl cgp_zeroAdd Lid)) (La1i (ax_mp (ax_mp natv_Z Teqcom) Taddeq1))))
		(theorem F pub cgp_typedIs ((P class)) "sx_isList sxt_OBlock P -> cgm_typed P (cgp_info P)"
			(named `(!! iald n1 (!! iald s1 (!! iald k1 (exp (exp (!! opsUse j1 (La1i sxd_natvSet) (!! opsUse w1 (La1i (xSetP ,from-set ,V))
				(mEqTrd (sylc cg_typesEq (La1i cgp_arg2) ,same)
					(Lmpd (sylc xElL (sylc xPairEq (opsSym anlr) (opsSym anr)) (Lsyl anlr anl))
						(Lmpd (iand (iand ,(pth (up 3) 'anr 'anl) (mEqTrd (Lsyl cgp_natZ (Lsyl natvNat ,(pth (up 3) 'anr 'anl))) (Lsyl Taddeq2 (opsSym anlr))))
								(iand (mpbird (Lsyl obl_natC anlr) (Lsyl natvNat ,(pth (up 3) 'anr 'anl))) (iand ,(pth (up 3) 'anr 'anr) anr)))
							(Lsyl ,(inst '(n1 j1 w1 s1 k1)) (Lsyl anr (Lsyl cgp_sigsUse (iand (Lsyl cgp_sigsAll ,(up 4)) (La1i (iani sx_isNat_Z sx_isSigs_sNone))))))))))))))))))
		))
