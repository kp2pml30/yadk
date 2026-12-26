# Decoders from the SX values of the bottom subset (model yair bottom syntax) to the programs of machine.mm0
(define-library (backend amd64-bootstrap proof sx dec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (bootstrap sx-compiler decode tree) F) bootstrap/sx-compiler/decode/tree:)
		(prefix (only (backend amd64-bootstrap proof export syntax) F) backend/amd64-bootstrap/proof/export/syntax:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/dec"))
		(import-unit F bootstrap/sx-compiler/decode/tree:F)
		(import-unit F backend/amd64-bootstrap/proof/export/syntax:F)
		(import-unit F model/yair/bottom/example:F)
		# a class abstraction over a functional graph is a set: its value or nothing
		(theorem F sxd_supSet ((bound z n m set) (P (wff n)) (Q (wff m)) (h #"Q -> {z | E. n (P /\ z es. n)} = m") (r #"P -> E. m Q"))
			#"ws_isSet {z | E. n (P /\ z es. n)}"
			'(cases (!! eex m @ sylc sxb_setEq (Lsyl Teqcom h) (La1i ws_setSet))
				(sylc sxb_setEq
					(opsSym @ !! mAbsCond z @ ibid (exp @ sylc absurd anl (Lsyl (!! eex n r) (Lsyl (!! eximi n anl) anr))) (exp @ sylc absurd anr (La1i eqid)))
					(La1i sx_nilSet))))
		(define ren '(!! put m @ Lsyl Lbi1 @ Lsyl sx_indCong @ sylc ws_prEq (La1i mEqId) (Lsyl (bi2i mSetEq) eqcom)))
		(theorem F pub sxd_natvSet ((X class)) #"ws_isSet (natv X)" `(!! sxd_supSet z n m sxv_at ,ren))
		(theorem F pub sxd_trSet ((R1 R2 C S0 N X class)) #"ws_isSet (sxb_tr R1 R2 C S0 N X)"
			`(!! sxd_supSet z n m (ax_mp ws_setSet sxb_trVal) ,ren))
		(theorem F pub sxd_spSet ((R C S0 N X class)) #"ws_isSet (sxb_sp R C S0 N X)"
			`(!! sxd_supSet z n m (ax_mp ws_setSet sxb_spVal) ,ren))
		(theorem F pub sxd_prSet ((A B class)) #"ws_isSet A -> ws_isSet B -> ws_isSet (pr A B)"
			'(exp @ !! opsUse a anl @ !! opsUse b anlr @ sylc sxb_setEq (sylc xPairEq anlr anr) (La1i (xSetP (! xSetS a) (! xSetS b)))))
		# a class below a set is a set
		(theorem F sxd_subSet ((A class) (x set) (bound s z set)) #"A. z (z ec. A -> z es. x) -> ws_isSet A"
			'(Lmpd (La1i (! separate x s z #"z ec. A")) @ !! eximd s @ Lcom12 @ syl6 (bi2i (!! df_cleq z)) @ !! al2imi z
				@ exp @ syl5bb mMember @ bitrd anl (ibid (La1i anr) (exp @ iand (Lmpd anr (Lsyl anr anl)) anr))))
		# maps: `sxd_cons V M` is `0 |-> V` and `j + 1 |-> M at j`, `sxd_from1 M` only the latter
		(def F sxd_from1 ((M class) (dummy i w j set)) class #"relationClass i w (E. j (i = ms j /\ pr j w e. M))")
		(def F sxd_cons ((V M class) (dummy i w j set)) class #"relationClass i w (i = mz /\ w = V \/ E. j (i = ms j /\ pr j w e. M))")
		(theorem F sxd_ren ((bound j2 w2 set) (y j w set)) #"y = pr j w -> E. j2 E. w2 y = pr j2 w2"
			'(!! put j2 @ exp @ !! put w2 @ exp @ mEqTrd (Lsyl anr anr)
				(sylc xPairEq (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr))) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl)))))
		(theorem F sxd_ren2 ((bound c v set) (y z j w set))
			#"y = pr j w /\ z = pr (ms j) w -> E. c E. v (y = pr c v /\ z = pr (ms c) v)"
			(lets ((cj '(Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr)))) (vw '(Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))
				`(!! put c @ exp @ !! put v @ exp @ iand
					(mEqTrd (Lsyl anl (Lsyl anr anr)) (sylc xPairEq ,cj ,vw))
					(mEqTrd (Lsyl anr (Lsyl anr anr)) (sylc xPairEq (Tsuceqd ,cj) ,vw)))))
		(theorem F sxd_shiftFun ((bound x y z c v set))
			#"A. y E. x A. z (E. c E. v (y = pr c v /\ z = pr (ms c) v) -> z =s x)"
			(lets ((inj '(Lsyl xInj (sylc Teqtr3 anrl anll)))
					(zx `(mEqTrd anrr (mEqTrd (sylc xPairEq (Tsuceqd (Lsyl (bi2i mSetEq) (Lsyl anl ,inj))) (Lsyl (bi2i mSetEq) (Lsyl anr ,inj)))
						(opsSym anlr))))
					(xs '(xSetP (ax_mp (! successorExists j2 s) (!! eximi s mSuccBridge)) (! xSetS w2)))
					(all (λ (body) `(!! iald z @ Lcom12 @ !! eex c @ !! eex v @ Lcom12 @ exp ,body))))
				`(!! ax_gen y @ cases
					(!! eex j2 @ !! eex w2 @ Lmpd (La1i ,xs) @ !! eximd x @ exp ,(all `(Lsyl (bi1i mSetEq) ,zx)))
					(Lmpd (La1i (! ax_6 x y)) @ !! eximd x @ exp ,(all '(sylc absurd anll (Lsyl (!! sxd_ren j2 w2) anrl)))))))
		(theorem F sxd_from1Img ((M class) (m z set) (bound y c v set))
			#"m = M -> z ec. sxd_from1 M -> E. y (y es. m /\ E. c E. v (y = pr c v /\ z = pr (ms c) v))"
			(lets ((ym '(mpbird (syl5bb (bicom mMember) (Lsyl bCEval (Lsyl anr anl))) anrr))
					(peq '(mEqTrd (Lsyl (bi1i xOp) (Lsyl anl anll)) (sylc xPairEq (Lsyl anl (Lsyl anr anll)) (La1i mEqId)))))
				`(Lcom12 @ Lsyl (!! eex i @ !! eex w @ imp @ Lcom12 @ !! eex j @ Lcom12 @ exp @ exp
						@ Lmpd (Lsyl (bi1i (!! df_clel y)) (Lsyl anrr anl)) @ !! eximd y @ exp @ iand ,ym
						@ Lsyl (!! sxd_ren2 c v) @ iand anrl ,peq)
					(bi1i relationBit))))
		(theorem F pub sxd_from1Set ((M class)) #"ws_isSet M -> ws_isSet (sxd_from1 M)"
			'(!! opsUse m Lid @ Lsyl (!! eex x (!! sxd_subSet t z)) @ Lmpd (La1i (ax_mp (!! sxd_shiftFun x y z c v) (! ax_rep x y z m _)))
				@ !! eximd x @ !! alimd z @ exp @ exp @ mpbird anlr (sylc (!! sxd_from1Img y c v) (Lsyl anr anll) anr)))
		(theorem F sxd_consEl ((V M class) (p set))
			#"ws_isSet V -> (p ec. sxd_cons V M <-> p ec. sxd_from1 M \/ p = pr mz V)"
			(with-dummies (j) (lets ((zop '(Lsyl (bi2i xOp) @ mEqTrd (Lsyl anr anll) (sylc xPairEq (opsSym anlr) (opsSym anr))))
					(pr `(ibid (La1i @ !! eex i @ !! eex w @ mEqTrd (Lsyl (bi1i xOp) anl) (sylc xPairEq anrl anrr))
						(exp @ Lmpd (La1i sx_nilSet) @ !! eximd i @ exp @ Lmpd anll @ !! eximd w @ exp @ iand ,zop (iand anlr anr)))))
				`(syl5bb relationBit @ syl5bb (!! exeqi i @ !! exeqi w andi) @ syl5bb (!! exeqi i exor) @ syl5bb exor @ syl6bb orcomb
					@ oreqd ,pr (La1i (bicom relationBit))))))
		(theorem F pub sxd_consSet ((V M class)) #"ws_isSet V -> ws_isSet M -> ws_isSet (sxd_cons V M)"
			'(exp @ !! opsUse a (Lsyl sxd_from1Set anr) @ !! opsUse k (sylc sxd_prSet (La1i sx_nilSet) anll)
				@ !! opsUse b (La1i (! insertExists a k b)) @ Lsyl (!! iex b) @ Lsyl (bi2i (!! df_cleq p)) @ !! iald p
				@ bitrd (La1i mMember) @ bitrd (Lsyl insertAt anr)
				@ bitr4d (oreqd (syl5bb (bicom mMember) (Lsyl bCEval anllr)) (syl5bb (bicom mSetEq) (Lsyl Teqeq2 anlr)))
					(Lsyl sxd_consEl (Lsyl anl (Lsyl anl (Lsyl anl anl))))))
		(define (eqv h) `(Lsyl (bi2i mSetEq) ,h))
		(theorem F pub sxd_consAt ((V M class) (i w set) (bound j set)) #"pr i w e. sxd_cons V M <-> i = mz /\ w = V \/ E. j (i = ms j /\ pr j w e. M)"
			`(ax_mp (!! relationAt a b @ exp @ oreqd (aneqd (Lsyl Teqeq1 ,(eqv 'anl)) (Lsyl Teqeq1 ,(eqv 'anr)))
					(!! exeqd j @ aneqd (Lsyl Teqeq1 ,(eqv 'anl)) (Lsyl sxb_elEq (Lsyl xEq2 ,(eqv 'anr)))))
				(ax_mp (ax_mp xEdge bicom) bitr)))
		(theorem F pub sxd_from1At ((M class) (i w set) (bound j set)) #"pr i w e. sxd_from1 M <-> E. j (i = ms j /\ pr j w e. M)"
			`(ax_mp (!! relationAt a b @ exp @ !! exeqd j @ aneqd (Lsyl Teqeq1 ,(eqv 'anl)) (Lsyl sxb_elEq (Lsyl xEq2 ,(eqv 'anr))))
				(ax_mp (ax_mp xEdge bicom) bitr)))
		(theorem F pub sxd_from1Z () #"sxd_from1 mz = mz"
			'(ax_mp tru @ !! mAbsCond p @ ibid (La1i @ !! eex i @ !! eex w @ Lsyl (!! eex j @ Lsyl xNone @ iand (La1i mEqId) anr) anr)
				(La1i @ ax_mp eqid (Lcom12 absurd))))
		(theorem F sxd_elEq2 ((A B C class) (bound x set)) #"A = B -> (C e. A <-> C e. B)"
			'(syl5bb (!! df_clel x) @ syl6bb (ax_mp (!! df_clel x) bicom) @ !! exeqd x @ aneq2d bCEval))
		(theorem F pub sxd_from1Eq ((M N class)) #"M = N -> sxd_from1 M = sxd_from1 N"
			'(!! mAbsCond p @ !! exeqd i @ !! exeqd w @ aneq2d @ !! exeqd j @ aneq2d (!! sxd_elEq2 x)))
		(theorem F pub sxd_consEq ((V M W N class)) #"V = W -> M = N -> sxd_cons V M = sxd_cons W N"
			'(exp @ !! mAbsCond p @ !! exeqd i @ !! exeqd w @ aneq2d @ oreqd (aneq2d (Lsyl Teqeq2 anl)) (!! exeqd j @ aneq2d (Lsyl (!! sxd_elEq2 x) anr))))
		(theorem F sxd_ifSet ((p wff) (A B class)) #"ws_isSet A -> ws_isSet B -> ws_isSet (ws_if p A B)"
			'(exp @ casesd (exp @ sylc sxb_setEq (Lsyl Teqcom (Lsyl ws_ifT anr)) anll) (exp @ sylc sxb_setEq (Lsyl Teqcom (Lsyl ws_ifF anr)) anlr)))
		(theorem F sxd_esEl ((a i set) (bound x set)) #"a es. i -> a e. i"
			'(Lsyl (bi2i (!! df_clel x)) @ put @ exp @ iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mMember) (sylc ax_8 (Lsyl eqcom anl) anr))))
		# the model's values as pairs over their holes 1, 2, ..: congruence and sethood from those of the holes
		(define skels
			'((yb_bv (pr mz 1)) (yb_code (pr u1 1))
				(yb_const (pr mz (pr mz (pr 1 2)))) (yb_addr (pr mz (pr u1 1)))
				(yb_add (pr u1 (pr mz (pr 1 2)))) (yb_sub (pr u1 (pr u1 (pr 1 2)))) (yb_eq (pr u1 (pr u2 (pr 1 2))))
				(yb_ltu (pr u1 (pr (Tb1 u1) (pr 1 2)))) (yb_zext (pr u1 (pr u4 (pr 1 2)))) (yb_trunc (pr u1 (pr (Tb1 u2) (pr 1 2))))
				(yb_shl (pr u1 (pr (Tb0 (Tb1 u1)) (pr 1 2)))) (yb_lshr (pr u1 (pr (Tb1 (Tb1 u1)) (pr 1 2))))
				(yb_mul (pr u1 (pr u8 (pr 1 2)))) (yb_divu (pr u1 (pr (Tb1 u4) (pr 1 2)))) (yb_remu (pr u1 (pr (Tb0 (Tb1 u2)) (pr 1 2))))
				(yb_and (pr u1 (pr (Tb1 (Tb1 u2)) (pr 1 2)))) (yb_or (pr u1 (pr (Tb0 (Tb0 (Tb1 u1))) (pr 1 2))))
				(yb_xor (pr u1 (pr (Tb1 (Tb0 (Tb1 u1))) (pr 1 2)))) (yb_shlBy (pr u1 (pr (Tb0 (Tb1 (Tb1 u1))) (pr 1 2))))
				(yb_lshrBy (pr u1 (pr (Tb1 (Tb1 (Tb1 u1))) (pr 1 2)))) (yb_ashrBy (pr u1 (pr u10 (pr 1 2))))
				(yb_ashr (pr u1 (pr (Tb0 (Tb0 (Tb1 u2))) (pr 1 2)))) (yb_lts (pr u1 (pr (Tb1 u8) (pr 1 2))))
				(yb_sext (pr u1 (pr (Tb1 (Tb0 (Tb1 u2))) (pr 1 2)))) (yb_divs (pr u1 (pr (Tb0 (Tb1 u4)) (pr 1 2))))
				(yb_rems (pr u1 (pr (Tb1 (Tb1 u4)) (pr 1 2))))
				(code_ptr_word (pr (Tb1 u1) (pr mz 1))) (code_ptr_code (pr (Tb1 u1) (pr u1 (pr 1 2))))
				(mem_raw_load (pr u2 (pr mz (pr 1 2)))) (mem_raw_store (pr u2 (pr u1 (pr 1 (pr 2 3))))) (mem_raw_forget (pr u2 (pr u2 (pr 1 2))))
				(linux_amd64_read (pr u4 (pr mz (pr 1 (pr 2 3))))) (linux_amd64_write (pr u4 (pr u1 (pr 1 (pr 2 3)))))
				(wasip1_read (pr u10 (pr mz (pr 1 (pr 2 3))))) (wasip1_write (pr u10 (pr u1 (pr 1 (pr 2 3)))))
				(linux_amd64_mmap (pr u4 (pr u2 1))) (linux_amd64_exit (pr u4 (pr (Tb1 u1) 1)))
				(linux_amd64_ask (pr u4 (pr u4 (pr 1 (pr 2 (pr 3 (pr 4 5))))))) (linux_amd64_list (pr u4 (pr (Tb1 u2) (pr 1 (pr 2 3)))))
				(yb_let (pr (Tb1 u2) (pr 1 (pr 2 3)))) (yb_do (pr (Tb0 (Tb1 u1)) (pr 1 2))) (yb_branch (pr (Tb1 (Tb1 u1)) (pr 1 (pr 2 3))))
				(yb_jump (pr u8 (pr 1 2))) (yb_jumpInd (pr (Tb1 u4) (pr 1 2)))))
		(define (num-nat t)
			(cond ((assq t '((mz . pZeroNat) (u1 . tu1) (u2 . tu2) (u4 . tu4) (u8 . tu8) (u10 . tu10))) => cdr)
				((eq? (car t) 'Tb0) `(gd0 ,(num-nat (cadr t))))
				(else `(gd1 ,(num-nat (cadr t))))))
		(define (skel-walk name hole pair const)
			(let walk ((t (cadr (assq name skels))))
				(cond ((integer? t) (hole t)) ((and (pair? t) (eq? (car t) 'pr)) (pair (walk (cadr t)) (walk (caddr t)))) (else (const t)))))
		(define refl '(La1i mEqId))
		(define (skel-cong name ps) (skel-walk name (λ (k) (list-ref ps (- k 1))) (λ (a b) `(sylc xPairEq ,a ,b)) (λ (t) refl)))
		(define (skel-set name ss)
			(skel-walk name (λ (k) (list-ref ss (- k 1))) (λ (a b) `(sylc sxd_prSet ,a ,b)) (λ (t) `(La1i (ax_mp ,(num-nat t) ws_natSet)))))
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (anrs k) (Ll (rep 'anr k)))
		# `G -> sx_argJ X = sx_argJ Y` from `h: G -> X = Y`; `sx_argJ Y = A` from `ye: G -> Y = sx_node S (ws_pr ..)`; `sx_head Y = S`
		(define (aq j h) (let loop ((k (- j 1)) (p `(Lsyl sx_argsEq ,h))) (if (= k 0) `(Lsyl ws_fstEq ,p) (loop (- k 1) `(Lsyl ws_sndEq ,p)))))
		(define (sxd-arg j ye) `(mEqTrd ,(aq j ye) (La1i ,(list-ref '(sx_arg1Node sx_arg2Node sx_arg3Node sx_arg4Node sx_arg5Node) (- j 1)))))
		(define (hd ye) `(mEqTrd (Lsyl sx_headEq ,ye) (La1i sx_headNode)))
		# `ws_if (sx_head Y = S1) A1 (ws_if .. D) = V` at head K: clauses ((S . proof of A = V) ..), `dflt` the proof of D = V
		(define (sxd-case ye k clauses dflt)
			(cond
				((null? clauses) dflt)
				((eq? (caar clauses) k) `(mEqTrd (Lsyl ws_ifT ,(hd ye)) ,(cdar clauses)))
				(else `(mEqTrd (Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,(hd ye)) (La1i ,(sx-sym-ne k (caar clauses)))))
					,(sxd-case ye k (cdr clauses) dflt)))))
		(define (ifq c a b) `(sxn_syl3 ws_ifEq ,c ,a ,b))
		(define (hq h) `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))
		# Decoders by `sxb_tr` over a rule, its cases (bound variables, components of the conjunction before `y = ..`: `m` a
		# child in `i`, `k` else, head, R1 and R2: `nil` or (argument . component)). `g` names the decoder's lemmas
		(define (g-ref g k) (cdr (assq k g)))
		(define (comp-path j) (Ll (cons 'anl (rep 'anr (+ j 1)))))
		(define (tree-at cases)
			(lets ((eqy '(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)) (memi '(Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl))
					(cg (λ (cs) (let loop ((cs cs)) (cond ((null? cs) eqy) ((eq? (car cs) 'm) `(aneqd ,memi ,(loop (cdr cs)))) (else `(aneq2d ,(loop (cdr cs))))))))
					(ps (map (λ (c) (fold (λ (p v) `(!! exeqd ,v ,p)) (cg (cadr c)) (reverse (car c)))) cases)))
				`(!! relationAt p q @ exp ,(fold (λ (acc p) `(oreqd ,acc ,p)) (car ps) (cdr ps)))))
		(define (tree-hT g k)
			(define (body c)
				(lets ((ye (anrs (+ 1 (length (cadr c))))) (K (caddr c)) (v (list-ref c (+ 2 k)))
						(at (g-ref g (if (= k 1) 'at1 'at2)))
						(cl (map (λ (s) (cons (car s) (sxd-arg (cdr s) ye))) (g-ref g (if (= k 1) 'r1 'r2))))
						(ev (sxd-case ye K cl refl))
						(vs (if (eq? v 'nil) '(La1i sx_Nil_set) '(La1i ws_setSet)))
						(eq (tr `(sylc ,at (La1i ws_setSet) (sylc sxb_setEq ,(sym ev) ,vs)) ev)))
					(cond
						((eq? K 'Nil) `(sylc absurd ,(L 'anr 'anl) ,(hd ye)))
						((eq? v 'nil) `(Lsyl orr (iand (sylc sxb_setEq ,(sym eq) (La1i sx_Nil_set)) (mEqTrd (Lsyl sx_headEq ,eq) (La1i sx_headNode)))))
						(else `(Lsyl orl (mpbird (Lsyl sxb_elEq ,eq) (Lsyl (!! sxd_esEl x) ,(comp-path (cdr v)))))))))
			(define (wrap c)
				(if (null? (car c)) `(exp ,(body c))
					`(Lcom12 @ ,@(apply append (map (λ (v) `(!! eex ,v @)) (car c))) Lcom12 @ exp ,(body c))))
			(let ((bs (map wrap (g-ref g 'cases))))
				`(exp @ Lmpd (Lsyl (bi1i (!! ,(g-ref g 'at) ,@(g-ref g 'vars))) anl) @ ,@(fold (λ (acc b) `(eord ,acc ,b)) (car bs) (cdr bs)))))
		(define (tree-obl g) `((!! ,(g-ref g 't1) ,@(g-ref g 'vars) x) (!! ,(g-ref g 't2) ,@(g-ref g 'vars) x) ,(g-ref g 's) sx_nilSet))
		# a constructor equation, context `G`: `ind` the rule typing of `X = sx_K ..`, `sX` its sethood, the children
		# (argument . typing) of R1 and R2 or `nil`, `leaf` the proof `ws_if .. leaf = result` at the end
		(define (tree-eq g K ind sX c1 c2 leaf)
			(lets ((child (λ (c clauses at)
						(lets ((ev (sxd-case refl K (map (λ (s) (cons (car s) (sxd-arg (cdr s) refl))) clauses) refl))
								(vs (if (eq? c 'nil) '(La1i sx_Nil_set) `(Lsyl sx_indSet ,(cdr c))))
								(rx (tr `(sylc ,at ,sX (sylc sxb_setEq ,(sym ev) ,vs)) ev)))
							(if (eq? c 'nil) (list (tr `(Lsyl sxb_trEq ,rx) `(La1i ,(g-ref g 'nil))) '(La1i sx_nilSet))
								(list `(Lsyl sxb_trEq ,rx) '(La1i sxd_trSet))))))
					(r1 (child c1 (g-ref g 'r1) (g-ref g 'at1)))
					(r2 (child c2 (g-ref g 'r2) (g-ref g 'at2)))
					(fs (λ (pr s) `(sylc sxb_setEq (La1i (ax_mp ,pr Teqcom)) ,s)))
					(cv `(sylc ,(g-ref g 'cvset) ,(fs 'ws_fstPr (cadr r1)) ,(fs 'ws_sndPr (cadr r2))))
					(nhd `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne K 'Nil)))))
				(tr `(sylc ,(g-ref g 'step) ,ind ,nhd)
					`(sylc sxb_apEq ,refl (sylc ws_prEq ,refl (sylc ws_prEq ,(car r1) ,(car r2))))
					`(sxn_syl3 ,(g-ref g 'cat) ,sX (sylc ws_prSet ,(cadr r1) ,(cadr r2)) ,cv)
					(sxd-case refl K (map (λ (s) (cons s leaf)) (g-ref g 'heads)) leaf))))
		(define f1 '(La1i ws_fstPr))
		(define s1 '(La1i ws_sndPr))
		(define (nv j) `(Lsyl natvEq ,(sxd-arg j refl)))
		# BTy and its list: R1 the list of `bCodeOf`, the head of `Cons`; R2 the tail of `Cons`
		(def F sxd_tyR1v ((Y class)) class #"ws_if (sx_head Y = sym_bCodeOf) (sx_arg1 Y) (ws_if (sx_head Y = sym_Cons) (sx_arg1 Y) sx_Nil)")
		(def F sxd_tyR2v ((Y class)) class #"ws_if (sx_head Y = sym_Cons) (sx_arg2 Y) sx_Nil")
		(def F sxd_tyCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_bBv) (yb_bv (natv (sx_arg1 Y))) (ws_if (sx_head Y = sym_bCodeOf) (yb_code (sxd_from1 (ws_fst D))) (sxd_cons (ws_fst D) (ws_snd D)))")
		(def F sxd_tyR1 ((dummy y set)) class #"sxb_fn y (sxd_tyR1v y)")
		(def F sxd_tyR2 ((dummy y set)) class #"sxb_fn y (sxd_tyR2v y)")
		(def F sxd_tyC ((dummy y d set)) class #"sxb_fn2 y d (sxd_tyCv y d)")
		(def F sxd_ty ((X class)) class #"sxb_tr sxd_tyR1 sxd_tyR2 sxd_tyC sym_Nil mz X")
		(theorem F sxd_tyR1vEq ((X Y class)) #"X = Y -> sxd_tyR1v X = sxd_tyR1v Y" (ifq (hq 'Lid) (aq 1 'Lid) (ifq (hq 'Lid) (aq 1 'Lid) refl)))
		(theorem F sxd_tyR2vEq ((X Y class)) #"X = Y -> sxd_tyR2v X = sxd_tyR2v Y" (ifq (hq 'Lid) (aq 2 'Lid) refl))
		(theorem F sxd_tyCvEq ((X Y D E class)) #"X = Y -> D = E -> sxd_tyCv X D = sxd_tyCv Y E"
			(let ((h (hq 'anl)) (f '(Lsyl ws_fstEq anr)))
				`(exp ,(ifq h (skel-cong 'yb_bv (list `(Lsyl natvEq ,(aq 1 'anl))))
					(ifq h (skel-cong 'yb_code (list `(Lsyl sxd_from1Eq ,f))) `(sylc sxd_consEq ,f (Lsyl ws_sndEq anr)))))))
		(theorem F sxd_tyR1At ((X class)) #"ws_isSet X -> ws_isSet (sxd_tyR1v X) -> sxb_ap sxd_tyR1 X = sxd_tyR1v X"
			(with-dummies (y) '(sxb_apFn sxd_tyR1vEq)))
		(theorem F sxd_tyR2At ((X class)) #"ws_isSet X -> ws_isSet (sxd_tyR2v X) -> sxb_ap sxd_tyR2 X = sxd_tyR2v X"
			(with-dummies (y) '(sxb_apFn sxd_tyR2vEq)))
		(theorem F sxd_tyCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (sxd_tyCv X D) -> sxb_ap sxd_tyC (ws_pr X D) = sxd_tyCv X D"
			(with-dummies (y d) '(sxb_apFn2 sxd_tyCvEq)))
		(theorem F sxd_tyCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (sxd_tyCv Y D)"
			(let ((i (λ (a b) `(sylc sxd_ifSet ,a ,b))))
				`(exp ,(i (skel-set 'yb_bv '((La1i sxd_natvSet)))
					(i (skel-set 'yb_code '((Lsyl sxd_from1Set anl))) '(sylc sxd_consSet anl anr))))))
		(define (tree-cs cvset cat)
			(let ((cv `(ax_mp (ax_mp ws_setSet (ax_mp (ax_mp ws_sndPr Teqcom) sxb_setEq)) (ax_mp (ax_mp ws_setSet (ax_mp (ax_mp ws_fstPr Teqcom) sxb_setEq)) ,cvset)))
					(prs '(ax_mp ws_setSet (ax_mp ws_setSet ws_prSet))))
				`(ax_mp ,cv (ax_mp (ax_mp (ax_mp ,cv (ax_mp ,prs (ax_mp ws_setSet ,cat))) Teqcom) sxb_setEq))))
		(theorem F sxd_tyCs ((y b c set)) #"ws_isSet (sxb_ap sxd_tyC (ws_pr y (ws_pr b c)))" (tree-cs 'sxd_tyCvSet 'sxd_tyCAt))
		(theorem F sxd_tyS ((i y b c set)) #"iterEdge i y sxr_BTy -> ~ sx_head y = sym_Nil -> ws_isSet (sxb_ap sxd_tyC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i sxd_tyCs)))
		(define ty-cases
			'(((a) (k) bBv nil nil)
				((a) (m k) bCodeOf (1 . 0) nil)
				(() () Nil nil nil)
				((a b) (m k m k) Cons (1 . 0) (2 . 2))))
		(theorem F sxd_tyAt ((i y set) (bound a b set))
			#"iterEdge i y sxr_BTy <-> E. a (sx_isNat a /\ y = sx_bBv a) \/ E. a (a es. i /\ ((sx_head a = sym_Cons \/ sx_head a = sym_Nil) /\ y = sx_bCodeOf a)) \/ y = sx_Nil \/ E. a E. b (a es. i /\ ((sx_head a = sym_bBv \/ sx_head a = sym_bCodeOf) /\ (b es. i /\ ((sx_head b = sym_Cons \/ sx_head b = sym_Nil) /\ y = sx_Cons a b))))"
			(tree-at ty-cases))
		(define ty-g
			`((cases . ,ty-cases) (vars a b) (at . sxd_tyAt) (at1 . sxd_tyR1At) (at2 . sxd_tyR2At) (r1 (bCodeOf . 1) (Cons . 1)) (r2 (Cons . 2))
				(t1 . sxd_tyT1) (t2 . sxd_tyT2) (s . sxd_tyS) (nil . sxd_tyNil) (step . sxd_tyStep) (cat . sxd_tyCAt) (cvset . sxd_tyCvSet)
				(heads bBv bCodeOf)))
		(theorem F sxd_tyT1 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_BTy -> ~ sx_head y = sym_Nil -> sxb_ap sxd_tyR1 y e. i \/ (ws_isSet (sxb_ap sxd_tyR1 y) /\ sx_head (sxb_ap sxd_tyR1 y) = sym_Nil)"
			(tree-hT ty-g 1))
		(theorem F sxd_tyT2 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_BTy -> ~ sx_head y = sym_Nil -> sxb_ap sxd_tyR2 y e. i \/ (ws_isSet (sxb_ap sxd_tyR2 y) /\ sx_head (sxb_ap sxd_tyR2 y) = sym_Nil)"
			(tree-hT ty-g 2))
		(theorem F pub sxd_tyNil () #"sxd_ty sx_Nil = mz" '(ax_mp sx_headNode (ax_mp sx_nilSet (ax_mp sx_Nil_set sxb_trZ))))
		(theorem F sxd_tyStep ((X class))
			#"sx_ind sxr_BTy X -> ~ sx_head X = sym_Nil -> sxd_ty X = sxb_ap sxd_tyC (ws_pr X (ws_pr (sxd_ty (sxb_ap sxd_tyR1 X)) (sxd_ty (sxb_ap sxd_tyR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl ty-g)))
		(theorem F pub sxd_tyBv ((N class)) #"sx_isNat N -> sxd_ty (sx_bBv N) = yb_bv (natv N)"
			(tree-eq ty-g 'bBv '(Lsyl anl sx_isBTy_bBv) '(Lsyl sx_bBv_set sx_indSet) 'nil 'nil (skel-cong 'yb_bv (list (nv 1)))))
		(theorem F pub sxd_tyCodeOf ((S class)) #"sx_isList__BTy S -> sxd_ty (sx_bCodeOf S) = yb_code (sxd_from1 (sxd_ty S))"
			(tree-eq ty-g 'bCodeOf '(Lsyl anl sx_isBTy_bCodeOf) '(Lsyl sx_bCodeOf_set (Lsyl sx_indSet anl)) '(1 . anl) 'nil
				(skel-cong 'yb_code (list `(Lsyl sxd_from1Eq ,f1)))))
		(theorem F pub sxd_tyCons ((H T class)) #"sx_isBTy H -> sx_isList__BTy T -> sxd_ty (sx_Cons H T) = sxd_cons (sxd_ty H) (sxd_ty T)"
			`(exp ,(tree-eq ty-g 'Cons '(Lsyl anl (sylc sx_isList__BTy_Cons anl anr)) '(sylc sx_Cons_set (Lsyl sx_indSet (Lsyl anl anl)) (Lsyl sx_indSet (Lsyl anl anr)))
				'(1 . (Lsyl anl anl)) '(2 . (Lsyl anl anr)) `(sylc sxd_consEq ,f1 ,s1))))
		# BOp, a case per form: the model's op over the operands it takes, `s` the parameter types of `bCode`, else `natv`
		(define ops
			'((bConst yb_const 2 1 2) (bAddr yb_addr 1 1) (bAdd yb_add 3 2 3) (bSub yb_sub 3 2 3) (bEq yb_eq 2 1 2) (bLtu yb_ltu 2 1 2)
				(bZext yb_zext 2 1 2) (bTrunc yb_trunc 2 1 2) (bShl yb_shl 3 2 3) (bLshr yb_lshr 2 1 2)
				(bMul yb_mul 3 2 3) (bDivu yb_divu 2 1 2) (bRemu yb_remu 2 1 2)
				(bAnd yb_and 2 1 2) (bOr yb_or 2 1 2) (bXor yb_xor 2 1 2) (bShlBy yb_shlBy 3 2 3) (bLshrBy yb_lshrBy 3 2 3)
				(bAshrBy yb_ashrBy 3 2 3) (bAshr yb_ashr 3 2 3) (bLts yb_lts 3 2 3) (bSext yb_sext 2 1 2) (bDivs yb_divs 3 2 3)
				(bRems yb_rems 3 2 3) (bWord code_ptr_word 1 1)
				(bCode code_ptr_code 2 s 2) (bLoad mem_raw_load 2 1 2) (bStore mem_raw_store 3 1 2 3) (bForget mem_raw_forget 2 1 2)
				(bRead linux_amd64_read 3 1 2 3) (bWrite linux_amd64_write 3 1 2 3) (bFdRead wasip1_read 3 1 2 3)
				(bFdWrite wasip1_write 3 1 2 3) (bMmap linux_amd64_mmap 1 1)
				(bAsk linux_amd64_ask 5 1 2 3 4 5) (bList linux_amd64_list 3 1 2 3)))
		(define (str . xs) (apply string-append (map (λ (x) (cond ((symbol? x) (symbol->string x)) ((number? x) (number->string x)) (else x))) xs)))
		(define (join sep l) (if (null? (cdr l)) (car l) (str (car l) sep (join sep (cdr l)))))
		(define (op-leaf o x)
			(join " " (cons (symbol->string (cadr o))
				(map (λ (a) (if (eq? a 's) (str "(sxd_from1 (sxd_ty (sx_arg1 " x ")))") (str "(natv (sx_arg" a " " x "))"))) (cdddr o)))))
		(define (op-chain x)
			(let loop ((l ops))
				(if (null? (cdr l)) (op-leaf (car l) x)
					(str "ws_if (sx_head " x " = sym_" (caar l) ") (" (op-leaf (car l) x) ") (" (loop (cdr l)) ")"))))
		(def F sxd_op ((X class)) class (op-chain "X"))
		(define (op-args o f) (map f (cdddr o)))
		(theorem F pub sxd_opCong ((X Y class)) #"X = Y -> sxd_op X = sxd_op Y"
			(let loop ((l ops))
				(let ((leaf (skel-cong (cadar l) (op-args (car l) (λ (a) (if (eq? a 's) `(Lsyl sxd_from1Eq (Lsyl sxb_trEq ,(aq 1 'Lid))) `(Lsyl natvEq ,(aq a 'Lid))))))))
					(if (null? (cdr l)) leaf (ifq (hq 'Lid) leaf (loop (cdr l)))))))
		(theorem F pub sxd_opSet ((X class)) #"ws_isSet (sxd_op X)"
			`(ax_mp tru ,(let loop ((l ops))
				(let ((leaf (skel-set (cadar l) (op-args (car l) (λ (a) (if (eq? a 's) '(Lsyl sxd_from1Set (La1i sxd_trSet)) '(La1i sxd_natvSet)))))))
					(if (null? (cdr l)) leaf `(sylc sxd_ifSet ,leaf ,(loop (cdr l))))))))
		(define (op-of form) (assq form ops))
		(define (op-stmt form)
			(lets ((o (op-of form)) (xs (map (λ (k) (str "X" k)) (iota 1 1 (+ (caddr o) 1)))))
				(str "sxd_op (sx_" form " " (join " " xs) ") = "
					(join " " (cons (symbol->string (cadr o)) (map (λ (a) (if (eq? a 's) "(sxd_from1 (sxd_ty X1))" (str "(natv X" a ")"))) (cdddr o)))))))
		(define (op-proof form)
			(lets ((o (op-of form)) (leaf (skel-cong (cadr o) (op-args o (λ (a) (if (eq? a 's) `(Lsyl sxd_from1Eq (Lsyl sxb_trEq ,(sxd-arg 1 refl))) (nv a)))))))
				`(ax_mp tru ,(sxd-case refl form (map (λ (p) (cons (car p) leaf)) (reverse (cdr (reverse ops)))) leaf))))
		(theorem F pub sxd_opConst ((X1 X2 class)) (op-stmt 'bConst) (op-proof 'bConst))
		(theorem F pub sxd_opAddr ((X1 class)) (op-stmt 'bAddr) (op-proof 'bAddr))
		(theorem F pub sxd_opAdd ((X1 X2 X3 class)) (op-stmt 'bAdd) (op-proof 'bAdd))
		(theorem F pub sxd_opSub ((X1 X2 X3 class)) (op-stmt 'bSub) (op-proof 'bSub))
		(theorem F pub sxd_opEq ((X1 X2 class)) (op-stmt 'bEq) (op-proof 'bEq))
		(theorem F pub sxd_opLtu ((X1 X2 class)) (op-stmt 'bLtu) (op-proof 'bLtu))
		(theorem F pub sxd_opZext ((X1 X2 class)) (op-stmt 'bZext) (op-proof 'bZext))
		(theorem F pub sxd_opTrunc ((X1 X2 class)) (op-stmt 'bTrunc) (op-proof 'bTrunc))
		(theorem F pub sxd_opShl ((X1 X2 X3 class)) (op-stmt 'bShl) (op-proof 'bShl))
		(theorem F pub sxd_opLshr ((X1 X2 class)) (op-stmt 'bLshr) (op-proof 'bLshr))
		(theorem F pub sxd_opMul ((X1 X2 X3 class)) (op-stmt 'bMul) (op-proof 'bMul))
		(theorem F pub sxd_opDivu ((X1 X2 class)) (op-stmt 'bDivu) (op-proof 'bDivu))
		(theorem F pub sxd_opRemu ((X1 X2 class)) (op-stmt 'bRemu) (op-proof 'bRemu))
		(theorem F pub sxd_opAnd ((X1 X2 class)) (op-stmt 'bAnd) (op-proof 'bAnd))
		(theorem F pub sxd_opOr ((X1 X2 class)) (op-stmt 'bOr) (op-proof 'bOr))
		(theorem F pub sxd_opXor ((X1 X2 class)) (op-stmt 'bXor) (op-proof 'bXor))
		(theorem F pub sxd_opShlBy ((X1 X2 X3 class)) (op-stmt 'bShlBy) (op-proof 'bShlBy))
		(theorem F pub sxd_opLshrBy ((X1 X2 X3 class)) (op-stmt 'bLshrBy) (op-proof 'bLshrBy))
		(theorem F pub sxd_opAshrBy ((X1 X2 X3 class)) (op-stmt 'bAshrBy) (op-proof 'bAshrBy))
		(theorem F pub sxd_opAshr ((X1 X2 X3 class)) (op-stmt 'bAshr) (op-proof 'bAshr))
		(theorem F pub sxd_opLts ((X1 X2 X3 class)) (op-stmt 'bLts) (op-proof 'bLts))
		(theorem F pub sxd_opSext ((X1 X2 class)) (op-stmt 'bSext) (op-proof 'bSext))
		(theorem F pub sxd_opDivs ((X1 X2 X3 class)) (op-stmt 'bDivs) (op-proof 'bDivs))
		(theorem F pub sxd_opRems ((X1 X2 X3 class)) (op-stmt 'bRems) (op-proof 'bRems))
		(theorem F pub sxd_opWord ((X1 class)) (op-stmt 'bWord) (op-proof 'bWord))
		(theorem F pub sxd_opCode ((X1 X2 class)) (op-stmt 'bCode) (op-proof 'bCode))
		(theorem F pub sxd_opLoad ((X1 X2 class)) (op-stmt 'bLoad) (op-proof 'bLoad))
		(theorem F pub sxd_opStore ((X1 X2 X3 class)) (op-stmt 'bStore) (op-proof 'bStore))
		(theorem F pub sxd_opForget ((X1 X2 class)) (op-stmt 'bForget) (op-proof 'bForget))
		(theorem F pub sxd_opRead ((X1 X2 X3 class)) (op-stmt 'bRead) (op-proof 'bRead))
		(theorem F pub sxd_opWrite ((X1 X2 X3 class)) (op-stmt 'bWrite) (op-proof 'bWrite))
		(theorem F pub sxd_opFdRead ((X1 X2 X3 class)) (op-stmt 'bFdRead) (op-proof 'bFdRead))
		(theorem F pub sxd_opFdWrite ((X1 X2 X3 class)) (op-stmt 'bFdWrite) (op-proof 'bFdWrite))
		(theorem F pub sxd_opMmap ((X1 class)) (op-stmt 'bMmap) (op-proof 'bMmap))
		(theorem F pub sxd_opAsk ((X1 X2 X3 X4 X5 class)) (op-stmt 'bAsk) (op-proof 'bAsk))
		(theorem F pub sxd_opList ((X1 X2 X3 class)) (op-stmt 'bList) (op-proof 'bList))
		# lists: `Nil` to `mz`, `Cons` to `sxd_cons`
		(def F sxd_consK ((dummy a d set)) class #"sxb_fn2 a d (sxd_cons a d)")
		(theorem F sxd_consKAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap sxd_consK (ws_pr A D) = sxd_cons A D"
			(with-dummies (a d) '(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc sxd_consEq anl anr)) anl anr (sylc sxd_consSet anl anr))))
		(theorem F sxd_consKs ((bound a d set)) #"ws_isSet (sxb_ap sxd_consK (ws_pr a d))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc sxd_consKAt Lid (La1i ws_setSet))) (sylc sxd_consSet Lid (La1i ws_setSet))))
		# the `Cons` equation of a list decoder: elements by `E` (`eAt`, `eS` the head's value a set, `es` at a set), `hel`
		# the head's typing, `k` the lemmas (At, values set, congruence) of `K`
		(define consK '(sxd_consKAt sxd_consKs sxd_consEq))
		(define (lst-cons eAt eS es hel k)
			(let ((hset '(Lsyl sx_indSet anl)))
				`(exp ,(tr `(Lmpd anr (Lmpd ,hel (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet))
							(La1i (!! sxb_lstCons i y z b a c d (La1i ,es) ,(cadr k) sx_nilSet))))))
					`(sylc ,(car k) (sylc sxb_setEq (Lsyl Teqcom (Lsyl ,eAt ,hset)) ,eS) (La1i sxd_spSet))
					`(sylc ,(caddr k) (Lsyl ,eAt ,hset) ,refl)))))
		(def F sxd_natE ((dummy x set)) class #"sxb_fn x (natv x)")
		(def F sxd_nats ((X class)) class #"sxb_lst sym_Nil sxd_natE sxd_consK mz X")
		(theorem F sxd_natEAt ((X class)) #"ws_isSet X -> sxb_ap sxd_natE X = natv X"
			(with-dummies (x) '(sylc (sxb_apFn natvEq) Lid (La1i sxd_natvSet))))
		(theorem F sxd_natEs ((bound a set)) #"ws_isSet (sxb_ap sxd_natE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom sxd_natEAt) (La1i sxd_natvSet))))
		(theorem F pub sxd_natsNil () #"sxd_nats sx_Nil = mz" '(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxd_natsCons ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> sxd_nats (sx_Cons H L) = sxd_cons (natv H) (sxd_nats L)"
			(lst-cons 'sxd_natEAt '(La1i sxd_natvSet) 'sxd_natEs '(Lsyl sx_isNat_el anl) consK))
		# BTerm: R1 the body after `bLet` and `bDo`, the 1st branch; R2 the 2nd branch
		(def F sxd_termR1v ((Y class)) class
			#"ws_if (sx_head Y = sym_bLet) (sx_arg3 Y) (ws_if (sx_head Y = sym_bDo) (sx_arg2 Y) (ws_if (sx_head Y = sym_bBranch) (sx_arg2 Y) sx_Nil))")
		(def F sxd_termR2v ((Y class)) class #"ws_if (sx_head Y = sym_bBranch) (sx_arg3 Y) sx_Nil")
		(def F sxd_termCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_bLet) (yb_let (natv (sx_arg1 Y)) (sxd_op (sx_arg2 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_bDo) (yb_do (sxd_op (sx_arg1 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_bBranch) (yb_branch (natv (sx_arg1 Y)) (ws_fst D) (ws_snd D)) (ws_if (sx_head Y = sym_bJump) (yb_jump (natv (sx_arg1 Y)) (sxd_from1 (sxd_nats (sx_arg2 Y)))) (ws_if (sx_head Y = sym_bJumpInd) (yb_jumpInd (natv (sx_arg1 Y)) (sxd_from1 (sxd_nats (sx_arg2 Y)))) (linux_amd64_exit (natv (sx_arg1 Y)))))))")
		(def F sxd_termR1 ((dummy y set)) class #"sxb_fn y (sxd_termR1v y)")
		(def F sxd_termR2 ((dummy y set)) class #"sxb_fn y (sxd_termR2v y)")
		(def F sxd_termC ((dummy y d set)) class #"sxb_fn2 y d (sxd_termCv y d)")
		(def F sxd_term ((X class)) class #"sxb_tr sxd_termR1 sxd_termR2 sxd_termC sym_Nil mz X")
		(theorem F sxd_termR1vEq ((X Y class)) #"X = Y -> sxd_termR1v X = sxd_termR1v Y"
			(ifq (hq 'Lid) (aq 3 'Lid) (ifq (hq 'Lid) (aq 2 'Lid) (ifq (hq 'Lid) (aq 2 'Lid) refl))))
		(theorem F sxd_termR2vEq ((X Y class)) #"X = Y -> sxd_termR2v X = sxd_termR2v Y" (ifq (hq 'Lid) (aq 3 'Lid) refl))
		(theorem F sxd_termCvEq ((X Y D E class)) #"X = Y -> D = E -> sxd_termCv X D = sxd_termCv Y E"
			(lets ((h (hq 'anl)) (n (λ (j) `(Lsyl natvEq ,(aq j 'anl)))) (o (λ (j) `(Lsyl sxd_opCong ,(aq j 'anl))))
					(f '(Lsyl ws_fstEq anr)) (s '(Lsyl ws_sndEq anr)) (a `(Lsyl sxd_from1Eq (Lsyl sxb_spEq ,(aq 2 'anl)))))
				`(exp ,(ifq h (skel-cong 'yb_let (list (n 1) (o 2) f)) (ifq h (skel-cong 'yb_do (list (o 1) f))
					(ifq h (skel-cong 'yb_branch (list (n 1) f s)) (ifq h (skel-cong 'yb_jump (list (n 1) a))
						(ifq h (skel-cong 'yb_jumpInd (list (n 1) a)) (skel-cong 'linux_amd64_exit (list (n 1)))))))))))
		(theorem F sxd_termR1At ((X class)) #"ws_isSet X -> ws_isSet (sxd_termR1v X) -> sxb_ap sxd_termR1 X = sxd_termR1v X"
			(with-dummies (y) '(sxb_apFn sxd_termR1vEq)))
		(theorem F sxd_termR2At ((X class)) #"ws_isSet X -> ws_isSet (sxd_termR2v X) -> sxb_ap sxd_termR2 X = sxd_termR2v X"
			(with-dummies (y) '(sxb_apFn sxd_termR2vEq)))
		(theorem F sxd_termCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (sxd_termCv X D) -> sxb_ap sxd_termC (ws_pr X D) = sxd_termCv X D"
			(with-dummies (y d) '(sxb_apFn2 sxd_termCvEq)))
		(theorem F sxd_termCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (sxd_termCv Y D)"
			(lets ((i (λ (a b) `(sylc sxd_ifSet ,a ,b))) (n '(La1i sxd_natvSet)) (o '(La1i sxd_opSet)) (a '(Lsyl sxd_from1Set (La1i sxd_spSet))))
				`(exp ,(i (skel-set 'yb_let (list n o 'anl)) (i (skel-set 'yb_do (list o 'anl)) (i (skel-set 'yb_branch (list n 'anl 'anr))
					(i (skel-set 'yb_jump (list n a)) (i (skel-set 'yb_jumpInd (list n a)) (skel-set 'linux_amd64_exit (list n))))))))))
		(theorem F sxd_termCs ((y b c set)) #"ws_isSet (sxb_ap sxd_termC (ws_pr y (ws_pr b c)))" (tree-cs 'sxd_termCvSet 'sxd_termCAt))
		(theorem F sxd_termS ((i y b c set)) #"iterEdge i y sxr_BTerm -> ~ sx_head y = sym_Nil -> ws_isSet (sxb_ap sxd_termC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i sxd_termCs)))
		(define term-cases
			'(((a b c) (k k m) bLet (3 . 2) nil)
				((a b) (k m) bDo (2 . 1) nil)
				((a b c) (k m m) bBranch (2 . 1) (3 . 2))
				((a b) (k k) bJump nil nil)
				((a b) (k k) bJumpInd nil nil)
				((a) (k) bExit nil nil)))
		(theorem F sxd_termAt ((i y set) (bound a b c set))
			#"iterEdge i y sxr_BTerm <-> E. a E. b E. c (sx_isNat a /\ (sx_isBOp b /\ (c es. i /\ y = sx_bLet a b c))) \/ E. a E. b (sx_isBOp a /\ (b es. i /\ y = sx_bDo a b)) \/ E. a E. b E. c (sx_isNat a /\ (b es. i /\ (c es. i /\ y = sx_bBranch a b c))) \/ E. a E. b (sx_isNat a /\ (sx_isList sxt_Nat b /\ y = sx_bJump a b)) \/ E. a E. b (sx_isNat a /\ (sx_isList sxt_Nat b /\ y = sx_bJumpInd a b)) \/ E. a (sx_isNat a /\ y = sx_bExit a)"
			(tree-at term-cases))
		(define term-g
			`((cases . ,term-cases) (vars a b c) (at . sxd_termAt) (at1 . sxd_termR1At) (at2 . sxd_termR2At)
				(r1 (bLet . 3) (bDo . 2) (bBranch . 2)) (r2 (bBranch . 3))
				(t1 . sxd_termT1) (t2 . sxd_termT2) (s . sxd_termS) (nil . sxd_termNil) (step . sxd_termStep) (cat . sxd_termCAt) (cvset . sxd_termCvSet)
				(heads bLet bDo bBranch bJump bJumpInd)))
		(theorem F sxd_termT1 ((i y set) (bound a b c x set))
			#"iterEdge i y sxr_BTerm -> ~ sx_head y = sym_Nil -> sxb_ap sxd_termR1 y e. i \/ (ws_isSet (sxb_ap sxd_termR1 y) /\ sx_head (sxb_ap sxd_termR1 y) = sym_Nil)"
			(tree-hT term-g 1))
		(theorem F sxd_termT2 ((i y set) (bound a b c x set))
			#"iterEdge i y sxr_BTerm -> ~ sx_head y = sym_Nil -> sxb_ap sxd_termR2 y e. i \/ (ws_isSet (sxb_ap sxd_termR2 y) /\ sx_head (sxb_ap sxd_termR2 y) = sym_Nil)"
			(tree-hT term-g 2))
		(theorem F sxd_termNil () #"sxd_term sx_Nil = mz" '(ax_mp sx_headNode (ax_mp sx_nilSet (ax_mp sx_Nil_set sxb_trZ))))
		(theorem F sxd_termStep ((X class))
			#"sx_ind sxr_BTerm X -> ~ sx_head X = sym_Nil -> sxd_term X = sxb_ap sxd_termC (ws_pr X (ws_pr (sxd_term (sxb_ap sxd_termR1 X)) (sxd_term (sxb_ap sxd_termR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl term-g)))
		(define (setsOf . ps) (map (λ (p) `(Lsyl sx_indSet ,p)) ps))
		(theorem F pub sxd_termLet ((X F K class)) #"sx_isNat X -> sx_isBOp F -> sx_isBTerm K -> sxd_term (sx_bLet X F K) = yb_let (natv X) (sxd_op F) (sxd_term K)"
			`(exp @ exp ,(tree-eq term-g 'bLet '(sxn_syl3 sx_isBTerm_bLet anll anlr anr) `(sxn_syl3 sx_bLet_set ,@(setsOf 'anll 'anlr 'anr)) '(3 . anr) 'nil
				(skel-cong 'yb_let (list (nv 1) `(Lsyl sxd_opCong ,(sxd-arg 2 refl)) f1)))))
		(theorem F pub sxd_termDo ((F K class)) #"sx_isBOp F -> sx_isBTerm K -> sxd_term (sx_bDo F K) = yb_do (sxd_op F) (sxd_term K)"
			`(exp ,(tree-eq term-g 'bDo '(sylc sx_isBTerm_bDo anl anr) `(sylc sx_bDo_set ,@(setsOf 'anl 'anr)) '(2 . anr) 'nil
				(skel-cong 'yb_do (list `(Lsyl sxd_opCong ,(sxd-arg 1 refl)) f1)))))
		(theorem F pub sxd_termBranch ((C K J class))
			#"sx_isNat C -> sx_isBTerm K -> sx_isBTerm J -> sxd_term (sx_bBranch C K J) = yb_branch (natv C) (sxd_term K) (sxd_term J)"
			`(exp @ exp ,(tree-eq term-g 'bBranch '(sxn_syl3 sx_isBTerm_bBranch anll anlr anr) `(sxn_syl3 sx_bBranch_set ,@(setsOf 'anll 'anlr 'anr)) '(2 . anlr) '(3 . anr)
				(skel-cong 'yb_branch (list (nv 1) f1 s1)))))
		(define (term-jump K ty set ctor)
			`(exp ,(tree-eq term-g K `(sylc ,ty anl anr) `(sylc ,set ,@(setsOf 'anl 'anr)) 'nil 'nil
				(skel-cong ctor (list (nv 1) `(Lsyl sxd_from1Eq (Lsyl sxb_spEq ,(sxd-arg 2 refl))))))))
		(theorem F pub sxd_termJump ((B A class)) #"sx_isNat B -> sx_isList sxt_Nat A -> sxd_term (sx_bJump B A) = yb_jump (natv B) (sxd_from1 (sxd_nats A))"
			(term-jump 'bJump 'sx_isBTerm_bJump 'sx_bJump_set 'yb_jump))
		(theorem F pub sxd_termJumpInd ((V A class)) #"sx_isNat V -> sx_isList sxt_Nat A -> sxd_term (sx_bJumpInd V A) = yb_jumpInd (natv V) (sxd_from1 (sxd_nats A))"
			(term-jump 'bJumpInd 'sx_isBTerm_bJumpInd 'sx_bJumpInd_set 'yb_jumpInd))
		(theorem F pub sxd_termExit ((C class)) #"sx_isNat C -> sxd_term (sx_bExit C) = linux_amd64_exit (natv C)"
			(tree-eq term-g 'bExit 'sx_isBTerm_bExit '(Lsyl sx_bExit_set sx_indSet) 'nil 'nil (skel-cong 'linux_amd64_exit (list (nv 1)))))
		# BBlock to `pr S K`, the parameter types from position 1; a program to its blocks from 0
		(def F sxd_block ((X class)) class #"pr (sxd_from1 (sxd_ty (sx_arg1 X))) (sxd_term (sx_arg2 X))")
		(theorem F pub sxd_blockEq ((X Y class)) #"X = Y -> sxd_block X = sxd_block Y"
			`(sylc xPairEq (Lsyl sxd_from1Eq (Lsyl sxb_trEq ,(aq 1 'Lid))) (Lsyl sxb_trEq ,(aq 2 'Lid))))
		(theorem F pub sxd_blockSet ((X class)) #"ws_isSet (sxd_block X)" '(ax_mp sxd_trSet (ax_mp (ax_mp sxd_trSet sxd_from1Set) sxd_prSet)))
		(theorem F pub sxd_blockBlock ((S K class)) #"sxd_block (sx_bBlock S K) = pr (sxd_from1 (sxd_ty S)) (sxd_term K)"
			`(ax_mp tru (sylc xPairEq (Lsyl sxd_from1Eq (Lsyl sxb_trEq ,(sxd-arg 1 refl))) (Lsyl sxb_trEq ,(sxd-arg 2 refl)))))
		(def F sxd_blockE ((dummy x set)) class #"sxb_fn x (sxd_block x)")
		(def F sxd_prog ((X class)) class #"sxb_lst sym_Nil sxd_blockE sxd_consK mz X")
		(theorem F sxd_blockEAt ((X class)) #"ws_isSet X -> sxb_ap sxd_blockE X = sxd_block X"
			(with-dummies (x) '(sylc (sxb_apFn sxd_blockEq) Lid (La1i sxd_blockSet))))
		(theorem F sxd_blockEs ((bound a set)) #"ws_isSet (sxb_ap sxd_blockE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom sxd_blockEAt) (La1i sxd_blockSet))))
		(theorem F pub sxd_progNil () #"sxd_prog sx_Nil = mz" '(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxd_progCons ((H L class))
			#"sx_isBBlock H -> sx_isList sxt_BBlock L -> sxd_prog (sx_Cons H L) = sxd_cons (sxd_block H) (sxd_prog L)"
			(lst-cons 'sxd_blockEAt '(La1i sxd_blockSet) 'sxd_blockEs '(Lsyl sx_isBBlock_el anl) consK))
		# the blocks of a program list as a map from 0, and block `i` of it decoded at `i`
		(def F sxd_idE ((dummy x set)) class #"sxb_fn x x")
		(def F sxd_elems ((X class)) class #"sxb_lst sym_Nil sxd_idE sxd_consK mz X")
		(theorem F sxd_idEAt ((X class)) #"ws_isSet X -> sxb_ap sxd_idE X = X" (with-dummies (x) '(sylc (sxb_apFn Lid) Lid Lid)))
		(theorem F sxd_idEs ((bound a set)) #"ws_isSet (sxb_ap sxd_idE a)" '(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom sxd_idEAt) Lid)))
		(theorem F pub sxd_elemsNil () #"sxd_elems sx_Nil = mz" '(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxd_elemsCons ((H L class))
			#"sx_isBBlock H -> sx_isList sxt_BBlock L -> sxd_elems (sx_Cons H L) = sxd_cons H (sxd_elems L)"
			(lst-cons 'sxd_idEAt '(Lsyl sx_indSet anl) 'sxd_idEs '(Lsyl sx_isBBlock_el anl) consK))
		(def F sxd_pok ((X class) (dummy i h w set)) wff
			#"A. i A. h A. w (pr i h e. sxd_elems X -> w = sxd_block h -> pr i w e. sxd_prog X)")
		(theorem F sxd_pokCong ((X Y class)) #"X = Y -> (sxd_pok X <-> sxd_pok Y)"
			'(!! aleqd i @ !! aleqd h @ !! aleqd w @ imeqd (Lsyl (!! sxd_elEq2 x) sxb_spEq) (imeq2d (Lsyl (!! sxd_elEq2 x) sxb_spEq))))
		(theorem F sxd_pokPAt ((t set) (bound u set)) #"t ec. {u | sxd_pok u} <-> sxd_pok t" '(!! mBeta u @ Lsyl sxd_pokCong (bi2i mSetEq)))
		(theorem F sxd_pokNil () #"sxd_pok sx_Nil"
			'(!! ax_gen i @ !! ax_gen h @ !! ax_gen w @ Lsyl xNone (iand (La1i sxd_elemsNil) Lid)))
		(theorem F sxd_pokAt ((L class) (j h w set)) #"sxd_pok L -> pr j h e. sxd_elems L -> w = sxd_block h -> pr j w e. sxd_prog L"
			(lets ((ev '(Lsyl (bi2i mSetEq) Lid))
					(c3 `(imeq2d @ imeqd (Lsyl Teqeq1 ,ev) (Lsyl sxb_elEq (Lsyl xEq2 ,ev))))
					(c2 `(imeqd (Lsyl sxb_elEq (Lsyl xEq2 ,ev)) (imeq1d (Lsyl Teqeq2 (Lsyl sxd_blockEq ,ev)))))
					(c1 `(imeqd (Lsyl sxb_elEq (Lsyl xEq1 ,ev)) (imeq2d (Lsyl sxb_elEq (Lsyl xEq1 ,ev)))))
					(h3 `(exp @ mpbid (Lsyl ,c3 anl) anr))
					(h2 `(exp @ mpbid (Lsyl ,c2 anl) (Lsyl (!! get c ,h3) anr)))
					(h1 `(exp @ mpbid (Lsyl ,c1 anl) (Lsyl (!! get b ,h2) anr))))
				`(!! get a ,h1)))
		(theorem F sxd_pokCons ((H L class)) #"sx_isBBlock H -> sx_isList sxt_BBlock L -> sxd_pok L -> sxd_pok (sx_Cons H L)"
			(lets ((blk (L 'anl 'anl 'anll)) (lst (L 'anr 'anl 'anll)) (pok (L 'anr 'anll))
					(el (λ (e) `(Lsyl (!! sxd_elEq2 x) ,e)))
					(memC `(mpbid ,(el `(sylc sxd_elemsCons ,blk ,lst)) anlr))
					(c1 '(exp @ Lsyl orl @ iand (Lsyl anl anr) (mEqTrd (Lsyl anr anl) (Lsyl sxd_blockEq (Lsyl anr anr)))))
					(step `(exp @ iand (Lsyl anl anr) (sxn_syl3 sxd_pokAt (Lsyl ,pok anl) (Lsyl anr anr) (Lsyl anr anl))))
					(c2 `(exp @ Lsyl orr @ sylc (!! eximd j ,step) anl anr))
					(body `(mpbird ,(el `(sylc sxd_progCons ,blk ,lst))
						(mpbird (La1i (!! sxd_consAt j)) (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) ,memC) (eord ,c1 ,c2))))))
				`(exp @ exp @ !! iald i @ !! iald h @ !! iald w @ exp @ exp ,body)))
		(theorem F pub sxd_progAt ((L class) (i h w set))
			#"sx_isList sxt_BBlock L -> pr i h e. sxd_elems L -> w = sxd_block h -> pr i w e. sxd_prog L"
			(lets ((okl '(Lsyl (bi1i (!! sxd_pokPAt u)) anr))
					(okc `(sxn_syl3 sxd_pokCons (Lsyl sx_isBBlock_elE (Lsyl sx_elOf anll)) anlr ,okl))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))))
				`(Lsyl sxd_pokAt @ Lsyl (!! sx_abE u v sxd_pokCong) @ !! sx_isListInd x l
					(ax_mp sxd_pokNil (ax_mp sx_Nil_set (!! sx_abI u v sxd_pokCong)))
					(exp @ exp @ sylc (!! sx_abI u v sxd_pokCong) ,set ,okc))))
		# bytes: a cons is `seq_cons` where that is a set, else `mz` (never on typed values)
		(def F sxd_scG ((A D class)) class #"ws_if (ws_isSet (seq_cons A D)) (seq_cons A D) mz")
		(theorem F sxd_scGEq ((A D C E class)) #"A = C -> D = E -> sxd_scG A D = sxd_scG C E"
			(lets ((e '(mEqTrd (Lsyl seq_consCongX anl) (Lsyl seq_consCong anr))))
				`(exp @ sxn_syl3 ws_ifEq (ibid (Lsyl sxb_setEq ,e) (Lsyl sxb_setEq ,(sym e))) ,e ,refl)))
		(theorem F sxd_scGSet ((A D class)) #"ws_isSet (sxd_scG A D)"
			'(cases (sylc sxb_setEq (Lsyl Teqcom ws_ifT) Lid) (sylc sxb_setEq (Lsyl Teqcom ws_ifF) (La1i sx_nilSet))))
		(def F sxd_byK ((dummy a d set)) class #"sxb_fn2 a d (sxd_scG a d)")
		(def F sxd_bytes ((X class)) class #"sxb_lst sym_Nil sxd_natE sxd_byK bytes_empty X")
		(theorem F pub sxd_bytesEq ((X Y class)) #"X = Y -> sxd_bytes X = sxd_bytes Y" 'sxb_spEq)
		(theorem F sxd_byKAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap sxd_byK (ws_pr A D) = sxd_scG A D"
			(with-dummies (a d) '(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc sxd_scGEq anl anr)) anl anr (La1i sxd_scGSet))))
		(theorem F sxd_byKs ((bound a d set)) #"ws_isSet (sxb_ap sxd_byK (ws_pr a d))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc sxd_byKAt Lid (La1i ws_setSet))) (La1i sxd_scGSet)))
		(theorem F pub sxd_bytesNil () #"sxd_bytes sx_Nil = bytes_empty"
			'(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F sxd_bytesConsG ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> sxd_bytes (sx_Cons H L) = sxd_scG (natv H) (sxd_bytes L)"
			(lst-cons 'sxd_natEAt '(La1i sxd_natvSet) 'sxd_natEs '(Lsyl sx_isNat_el anl) '(sxd_byKAt sxd_byKs sxd_scGEq)))
		(theorem F sxd_seqN ((S N M V class)) #"N = M -> (seq_of S N V <-> seq_of S M V)"
			(with-dummies (t c)
				(lets ((wb '(aneq2d @ !! exeqd p @ aneq2d Teqeq2)))
					`(aneqd (aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d ,wb)) (!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d ,wb))
						biidd))))
		(theorem F sxd_seqEx ((S A V class) (bound n set)) #"seq_of S A V -> E. n seq_of S n V"
			'(!! opsUse m (Lsyl ws_natSet seq_nat) @ !! put n @ exp @ mpbid (Lsyl sxd_seqN (mEqTrd (Lsyl Teqcom (Lsyl anr anr)) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl)))) (Lsyl anl anr)))
		(theorem F sxd_consSeqU ((A D N class)) #"ws_isSet A -> seq_of D N seq_univ -> seq_of (seq_cons A D) (ms N) seq_univ"
			'(exp @ !! opsUse a anl @ mpbid (Lsyl seq_ofCong (Lsyl seq_consCongX anr)) (sylc seq_consSeq (Lsyl anr anl) (La1i seq_univAt))))
		(theorem F sxd_scGT ((A D N class)) #"ws_isSet A -> seq_of D N seq_univ -> sxd_scG A D = seq_cons A D"
			'(exp @ Lsyl ws_ifT (Lsyl (!! seq_materialize s) (sylc sxd_consSeqU anl anr))))
		# a typed byte list decodes to a sequence
		(def F sxd_bok ((X class) (dummy n set)) wff #"E. n seq_of (sxd_bytes X) n seq_univ")
		(theorem F sxd_bokCong ((X Y class)) #"X = Y -> (sxd_bok X <-> sxd_bok Y)" '(!! exeqd n @ Lsyl seq_ofCong sxd_bytesEq))
		(theorem F sxd_bokPAt ((t set) (bound w set)) #"t ec. {w | sxd_bok w} <-> sxd_bok t" '(!! mBeta w @ Lsyl sxd_bokCong (bi2i mSetEq)))
		(theorem F sxd_bokNil () #"sxd_bok sx_Nil" '(ax_mp (mpbir (ax_mp sxd_bytesNil seq_ofCong) seq_emptySeq) (!! sxd_seqEx k)))
		(define bok-eq '(mEqTrd (Lsyl (sylc sxd_bytesConsG anl anr) anll) (sylc sxd_scGT (La1i sxd_natvSet) anr)))
		(theorem F sxd_bokConsEq ((H L class))
			#"sx_isNat H -> sx_isList sxt_Nat L -> sxd_bok L -> sxd_bytes (sx_Cons H L) = seq_cons (natv H) (sxd_bytes L)"
			`(exp @ exp @ !! opsUse n anr ,bok-eq))
		(theorem F sxd_bokCons ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> sxd_bok L -> sxd_bok (sx_Cons H L)"
			`(exp @ exp @ !! opsUse n anr @ Lsyl (!! sxd_seqEx k) @ mpbird (Lsyl seq_ofCong ,bok-eq) (sylc sxd_consSeqU (La1i sxd_natvSet) anr)))
		(theorem F pub sxd_bytesSeq ((X class) (bound n set)) #"sx_isList sxt_Nat X -> E. n seq_of (sxd_bytes X) n seq_univ"
			(lets ((okl '(Lsyl (bi1i (!! sxd_bokPAt w)) anr))
					(okc `(sxn_syl3 sxd_bokCons (Lsyl sx_isNat_elE (Lsyl sx_elOf anll)) anlr ,okl))
					(set '(sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))))
				`(Lsyl (!! sx_abE w v sxd_bokCong) @ !! sx_isListInd x l
					(ax_mp sxd_bokNil (ax_mp sx_Nil_set (!! sx_abI w v sxd_bokCong)))
					(exp @ exp @ sylc (!! sx_abI w v sxd_bokCong) ,set ,okc))))
		(theorem F pub sxd_bytesCons ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> sxd_bytes (sx_Cons H L) = seq_cons (natv H) (sxd_bytes L)"
			'(exp @ sxn_syl3 sxd_bokConsEq anl anr (Lsyl (!! sxd_bytesSeq k) anr)))))
