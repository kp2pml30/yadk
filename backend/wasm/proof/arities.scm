# What the checker knows of the parameters of functions
(define-library (backend wasm proof arities)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth)
		(only (backend object proof eval) equation)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof looks) F) backend/wasm/proof/looks:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/arities"))
		(import-unit F backend/wasm/proof/looks:F)
		(define (sym-cat . xs) (string->symbol (apply string-append (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs))))
		(define (tr a b) `(mEqTrd ,a ,b))
		(define (ap f . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,f) ps))
		(define (is-set p) `(Lsyl sx_indSet ,p))

		# -- The parts of a tree of arities, those of an empty one too

		(def F local bwv_a1 ((A class)) class "ws_if (sx_head A = sym_noArity) sx_Z (sx_arg1 A)")
		(def F local bwv_a2 ((A class)) class "ws_if (sx_head A = sym_noArity) sx_noArity (sx_arg2 A)")
		(def F local bwv_a3 ((A class)) class "ws_if (sx_head A = sym_noArity) sx_noArity (sx_arg3 A)")
		(theorem F bwv_viewNo ((A class)) #"A = sx_noArity -> (bwv_a1 A = sx_Z /\ bwv_a2 A = sx_noArity) /\ bwv_a3 A = sx_noArity"
			`(Lsyl (iand (iand ws_ifT ws_ifT) ws_ifT) ,(tr 'sx_headEq '(La1i sx_headNode))))
		(theorem F bwv_notNo ((A class)) "sx_head A = sym_arity -> ~ sx_head A = sym_noArity" `(mpbird (noteqd Teqeq1) (La1i ,(sx-sym-ne 'arity 'noArity))))
		(define not-no '(Lsyl (Lsyl bwv_notNo anl) anr))
		(theorem F bwv_viewAr((A class)) #"sx_head A = sym_arity -> (bwv_a1 A = sx_arg1 A /\ bwv_a2 A = sx_arg2 A) /\ bwv_a3 A = sx_arg3 A"
			'(Lsyl (iand (iand ws_ifF ws_ifF) ws_ifF) bwv_notNo))
		# the case of an empty tree and that of a node, from A's type IS
		(define (by-tree is no node) `(Lmpd (Lsyl sx_isAritiesInv ,is) (eord (exp ,no) (exp ,node))))
		(define (no . p) `(Lsyl ,(apply pth p) (Lsyl bwv_viewNo anr)))
		(define (node . p) `(Lsyl ,(apply pth p) (Lsyl bwv_viewAr (Lsyl anl anr))))
		(define (typed eqv) `(Lsyl (bi2i ,eqv) Lid))
		(theorem F congr_sx_isArities ((A B class)) "A = B -> (sx_isArities A <-> sx_isArities B)" (proof (by congr)))
		(theorem F bwv_a1Ty ((A class)) "sx_isArities A -> sx_isNat (bwv_a1 A)"
			(by-tree 'Lid `(mpbird (Lsyl congr_sx_isNat ,(no 'anl 'anl)) (La1i sx_isNat_Z)) `(mpbird (Lsyl congr_sx_isNat ,(node 'anl 'anl)) ,(pth 'anr 'anr 'anl))))
		(theorem F bwv_a2Ty ((A class)) "sx_isArities A -> sx_isArities (bwv_a2 A)"
			(by-tree 'Lid `(mpbird (Lsyl congr_sx_isArities ,(no 'anl 'anr)) (La1i sx_isArities_noArity)) `(mpbird (Lsyl congr_sx_isArities ,(node 'anl 'anr)) ,(pth 'anr 'anr 'anr 'anl))))
		(theorem F bwv_a3Ty ((A class)) "sx_isArities A -> sx_isArities (bwv_a3 A)"
			(by-tree 'Lid `(mpbird (Lsyl congr_sx_isArities ,(no 'anr)) (La1i sx_isArities_noArity)) `(mpbird (Lsyl congr_sx_isArities ,(node 'anr)) ,(pth 'anr 'anr 'anr 'anr))))

		# -- The equations, by the form of the number

		(theorem F bwv_natSnd ((A K class)) "sx_isNat K -> sx_isNat (ws_snd (ws_pr A K))" '(bi2i (ax_mp ws_sndPr congr_sx_isNat)))
		(theorem F bwv_natMid ((A K N class)) "sx_isNat K -> sx_isNat (ws_fst (ws_snd (ws_pr A (ws_pr K N))))"
			'(bi2i (ax_mp (mEqTr (ax_mp ws_sndPr ws_fstEq) ws_fstPr) congr_sx_isNat)))
		(define forms '(("Z" () (sx_Z)) ("0" (Y) (sx_B0 Y)) ("1" (Y) (sx_B1 Y))))
		(define (sets xs) (map (λ (x) (list 'ws_isSet x)) xs))
		(generate F (λ (env mutation)
			(let ((eqn (λ (row . shut) (apply equation (cons env (cons row shut))))) (nat-snd (λ (a k) `(sx_isNat (ws_snd (ws_pr ,a ,k))))) (nat-mid (λ (a k) `(sx_isNat (ws_fst (ws_snd (ws_pr ,a (ws_pr ,k N))))))))
				(cons (eqn `(bwv_arNo (K) ((ws_isSet K) ,(nat-snd '(sx_noArity) 'K)) (bw_arity (sx_noArity) K)))
					(apply append (map (λ (f) (let ((n (car f)) (vs (cadr f)) (k (caddr f)))
						(list
							(eqn (list (sym-cat "bwv_arc" n) (append '(N P Q) vs) (append (sets (append '(N P Q) vs)) (list (nat-snd '(sx_arity N P Q) k))) (list 'bw_arity '(sx_arity N P Q) k)))
							(eqn (list (sym-cat "bwv_arh" n) (cons 'A vs) (append (sets (cons 'A vs)) (list '(wn (wceq (sx_head A) (sym_noArity))) (nat-snd 'A k))) (list 'bw_arity 'A k)))
							(eqn (list (sym-cat "bwv_ptn" n) (cons 'N vs) (append (sets (cons 'N vs)) (list (nat-mid '(sx_noArity) k))) (list 'bw_put_arity '(sx_noArity) k 'N)))
							(eqn (list (sym-cat "bwv_pth" n) (cons 'A (cons 'N vs)) (append (sets (cons 'A (cons 'N vs))) (list '(wn (wceq (sx_head A) (sym_noArity))) (nat-mid 'A k))) (list 'bw_put_arity 'A k 'N)))))) forms))))))
		(theorem F bwv_arNone ((K class)) "sx_isNat K -> bw_arity sx_noArity K = sx_Z" '(sylc bwv_arNo sx_indSet bwv_natSnd))
		(define (arity-eq a k) `(sylc bw_arityEq ,a ,k))
		(define (put-eq a) `(sxn_syl3 bw_put_arityEq ,a ,same ,same))
		(theorem F bwv_arZ ((A class)) "sx_isArities A -> bw_arity A sx_Z = bwv_a1 A"
			(by-tree 'Lid (tr (arity-eq 'anr same) (tr '(La1i (ax_mp sx_isNat_Z bwv_arNone)) `(opsSym ,(no 'anl 'anl))))
				(tr (ap 'bwv_arhZ (is-set 'anl) not-no'(La1i (ax_mp sx_isNat_Z bwv_natSnd))) `(opsSym ,(node 'anl 'anl)))))
		(define y-is (pth 'anl 'anr 'anl))
		(define ny-is (pth 'anl 'anr 'anr))
		(define (arity-at arh . p)
			(by-tree 'anl
				(tr (arity-eq 'anr same) (tr `(Lsyl bwv_arNone ,ny-is) `(opsSym ,(tr (arity-eq (apply no p) same) `(Lsyl bwv_arNone ,y-is)))))
				(tr (ap arh (is-set '(Lsyl anl anl)) (is-set y-is) not-no`(Lsyl bwv_natSnd ,ny-is)) `(opsSym ,(arity-eq (apply node p) same)))))
		(theorem F bwv_ar0 ((A Y class)) #"sx_isArities A /\ (sx_isNat Y /\ sx_isNat (sx_B0 Y)) -> bw_arity A (sx_B0 Y) = bw_arity (bwv_a2 A) Y" (arity-at 'bwv_arh0 'anl 'anr))
		(theorem F bwv_ar1 ((A Y class)) #"sx_isArities A /\ (sx_isNat Y /\ sx_isNat (sx_B1 Y)) -> bw_arity A (sx_B1 Y) = bw_arity (bwv_a3 A) Y" (arity-at 'bwv_arh1 'anr))
		# (P Q R): the parts, as proofs from a view
		(define (node-eq p q r) `(opsSym (sxn_syl3 sx_arity_eq ,p ,q ,r)))
		(theorem F bwv_putZ ((A N class)) #"sx_isArities A /\ sx_isNat N -> bw_put_arity A sx_Z N = sx_arity N (bwv_a2 A) (bwv_a3 A)"
			(by-tree 'anl
				(tr (put-eq 'anr) (tr (ap 'bwv_ptnZ (is-set '(Lsyl anr anl)) '(La1i (ax_mp sx_isNat_Z bwv_natMid))) (node-eq same (no 'anl 'anr) (no 'anr))))
				(tr (ap 'bwv_pthZ (is-set '(Lsyl anl anl)) (is-set '(Lsyl anr anl)) not-no'(La1i (ax_mp sx_isNat_Z bwv_natMid))) (node-eq same (node 'anl 'anr) (node 'anr)))))
		(define (put-at n l? )
			(let* ((x (pth 'anl 'anr 'anl 'anl)) (bx (pth 'anl 'anr 'anl 'anr)) (n-is (pth 'anl 'anr 'anr))
					(parts (λ (v) (if l? (node-eq (v 'anl 'anl) (put-eq (v 'anl 'anr)) (v 'anr)) (node-eq (v 'anl 'anl) (v 'anl 'anr) (put-eq (v 'anr)))))))
				(by-tree 'anl
					(tr (put-eq 'anr) (tr (ap (sym-cat "bwv_ptn" n) (is-set n-is) (is-set x) `(Lsyl bwv_natMid ,bx)) (parts no)))
					(tr (ap (sym-cat "bwv_pth" n) (is-set '(Lsyl anl anl)) (is-set n-is) (is-set x) not-no`(Lsyl bwv_natMid ,bx)) (parts node)))))
		(theorem F bwv_put0 ((A X N class))
			#"sx_isArities A /\ ((sx_isNat X /\ sx_isNat (sx_B0 X)) /\ sx_isNat N) -> bw_put_arity A (sx_B0 X) N = sx_arity (bwv_a1 A) (bw_put_arity (bwv_a2 A) X N) (bwv_a3 A)" (put-at "0" #t))
		(theorem F bwv_put1 ((A X N class))
			#"sx_isArities A /\ ((sx_isNat X /\ sx_isNat (sx_B1 X)) /\ sx_isNat N) -> bw_put_arity A (sx_B1 X) N = sx_arity (bwv_a1 A) (bwv_a2 A) (bw_put_arity (bwv_a3 A) X N)" (put-at "1" #f))

		# -- An arity after it was put

		(def F local bwv_putOk ((N A L K class)) wff #"(K = L /\ bw_arity (bw_put_arity A L N) K = N) \/ bw_arity (bw_put_arity A L N) K = bw_arity A K")
		(theorem F congr_bw_put_arity ((A B C D E G class)) #"A = B /\ (C = D /\ E = G) -> bw_put_arity A C E = bw_put_arity B D G" '(sxn_syl3 bw_put_arityEq anl (Lsyl anl anr) (Lsyl anr anr)))
		(theorem F bwv_putOkEq ((N A B L K I J class)) #"A = B /\ (L = K /\ I = J) -> (bwv_putOk N A L I <-> bwv_putOk N B K J)"
			(rw '((a . anl) (l . (Lsyl anl anr)) (k . (Lsyl anr anr)))
				'(or (and (= k l) (= (bw_arity (bw_put_arity a l V) k) V)) (= (bw_arity (bw_put_arity a l V) k) (bw_arity a k))) #f))
		(def F local bwv_putAll ((N L K class) (dummy a set)) wff #"A. a (sx_isNat N /\ sx_isArities a -> bwv_putOk N a L K)")
		(theorem F bwv_putAllEq ((N P L K class)) "P = ws_pr L K -> (bwv_putAll N (ws_fst P) (ws_snd P) <-> bwv_putAll N L K)"
			`(!! aleqd a (imeq2d (Lsyl bwv_putOkEq (iand ,same (iand ,(tr 'ws_fstEq '(La1i ws_fstPr)) ,(tr 'ws_sndEq '(La1i ws_sndPr))))))))
		(theorem F bwv_putGet ((N A L K class)) #"bwv_putAll N L K /\ (sx_isNat N /\ sx_isArities A) -> bwv_putOk N A L K"
			`(Lmpd anr (sylc (!! bwv_spec a (imeqd (aneq2d congr_sx_isArities) (Lsyl bwv_putOkEq (iand Lid (iand ,same ,same))))) (Lsyl sx_indSet (Lsyl anr anr)) anl)))
		(define a-ty '(Lsyl anr anr))
		(define (value put arc) (tr (arity-eq put same) arc))
		(theorem F bwv_arcOfZ ((N P Q class)) #"(sx_isNat N /\ sx_isArities P) /\ sx_isArities Q -> bw_arity (sx_arity N P Q) sx_Z = N"
			(tr (ap 'bwv_arcZ (is-set '(Lsyl anl anl)) (is-set '(Lsyl anr anl)) (is-set 'anr) '(La1i (ax_mp sx_isNat_Z bwv_natSnd))) '(La1i mEqId)))
		(define node-ty #"((sx_isNat N /\ sx_isArities P) /\ sx_isArities Q) /\ (sx_isNat Y /\ ")
		(define (arc-by n) (ap n (is-set (pth 'anl 'anl 'anl)) (is-set (pth 'anl 'anl 'anr)) (is-set (pth 'anl 'anr)) (is-set (pth 'anr 'anl)) `(Lsyl bwv_natSnd ,(pth 'anr 'anr))))
		(theorem F bwv_arcOf0 ((N P Q Y class)) (string-append node-ty "sx_isNat (sx_B0 Y)) -> bw_arity (sx_arity N P Q) (sx_B0 Y) = bw_arity P Y") (arc-by 'bwv_arc0))
		(theorem F bwv_arcOf1 ((N P Q Y class)) (string-append node-ty "sx_isNat (sx_B1 Y)) -> bw_arity (sx_arity N P Q) (sx_B1 Y) = bw_arity Q Y") (arc-by 'bwv_arc1))
		(define a1t `(Lsyl bwv_a1Ty ,a-ty))
		(define a2t `(Lsyl bwv_a2Ty ,a-ty))
		(define a3t `(Lsyl bwv_a3Ty ,a-ty))
		(define n-ty '(Lsyl anl anr))
		(define (put-ty side x) `(sxn_syl3 bw_put_arityTy ,side ,x ,n-ty))
		(theorem F bwv_pZZ ((N A class)) #"T. /\ (sx_isNat N /\ sx_isArities A) -> bwv_putOk N A sx_Z sx_Z"
			`(orld (iand ,same ,(value `(Lsyl bwv_putZ (iand ,a-ty ,n-ty)) `(Lsyl bwv_arcOfZ (iand (iand ,n-ty ,a2t) ,a3t))))))
		(define (from-z arc side ar)
			`(orrd ,(tr (value `(Lsyl bwv_putZ (iand ,a-ty ,n-ty)) `(Lsyl ,arc (iand (iand (iand ,n-ty ,a2t) ,a3t) anl))) `(opsSym (Lsyl ,ar (iand ,a-ty anl))))))
		(theorem F bwv_pZ0 ((N A Y class)) #"(sx_isNat Y /\ sx_isNat (sx_B0 Y)) /\ (sx_isNat N /\ sx_isArities A) -> bwv_putOk N A sx_Z (sx_B0 Y)" (from-z 'bwv_arcOf0 #t 'bwv_ar0))
		(theorem F bwv_pZ1 ((N A Y class)) #"(sx_isNat Y /\ sx_isNat (sx_B1 Y)) /\ (sx_isNat N /\ sx_isArities A) -> bwv_putOk N A sx_Z (sx_B1 Y)" (from-z 'bwv_arcOf1 #f 'bwv_ar1))
		(define (node0 x) `(iand (iand ,a1t ,(put-ty a2t x)) ,a3t))
		(define (node1 x) `(iand (iand ,a1t ,a2t) ,(put-ty a3t x)))
		(define (put-by lemma xs) `(Lsyl ,lemma (iand ,a-ty (iand ,xs ,n-ty))))
		(define (to-z put nodes) `(orrd ,(tr (value (put-by put 'anl) `(Lsyl bwv_arcOfZ ,(nodes '(Lsyl anl anl)))) `(opsSym (Lsyl bwv_arZ ,a-ty)))))
		(theorem F bwv_p0Z ((N A X class)) #"(sx_isNat X /\ sx_isNat (sx_B0 X)) /\ (sx_isNat N /\ sx_isArities A) -> bwv_putOk N A (sx_B0 X) sx_Z" (to-z 'bwv_put0 node0))
		(theorem F bwv_p1Z ((N A X class)) #"(sx_isNat X /\ sx_isNat (sx_B1 X)) /\ (sx_isNat N /\ sx_isArities A) -> bwv_putOk N A (sx_B1 X) sx_Z" (to-z 'bwv_put1 node1))
		(define xx (pth 'anl 'anl 'anl))
		(define yy (pth 'anl 'anl 'anr))
		(define (after put nodes arc) (value (put-by put xx) `(Lsyl ,arc (iand ,(nodes `(Lsyl anl ,xx)) ,yy))))
		(define (other put nodes arc ar) `(orrd ,(tr (after put nodes arc) `(opsSym (Lsyl ,ar (iand ,a-ty ,yy))))))
		(define (same-way put nodes arc ar side ctor)
			(let ((v (after put nodes arc)))
				`(Lmpd (Lsyl bwv_putGet (iand (Lsyl anr anl) (iand ,n-ty ,side))) (eord
					(exp (orld (iand (Lsyl ,ctor (Lsyl anl anr)) (mEqTrd (Lsyl ,v anl) (Lsyl anr anr)))))
					(exp (orrd (mEqTrd (Lsyl ,v anl) (mEqTrd anr (opsSym (Lsyl (Lsyl ,ar (iand ,a-ty ,yy)) anl))))))))))
		(define (pair-ty b c) (string-append #"(((sx_isNat X /\ sx_isNat (" b #" X)) /\ (sx_isNat Y /\ sx_isNat (" c #" Y))) /\ bwv_putAll N X Y) /\ (sx_isNat N /\ sx_isArities A) -> bwv_putOk N A (" b " X) (" c " Y)"))
		(theorem F bwv_p00 ((N A X Y class)) (pair-ty "sx_B0" "sx_B0") (same-way 'bwv_put0 node0 'bwv_arcOf0 'bwv_ar0 a2t 'sx_B0_eq))
		(theorem F bwv_p01 ((N A X Y class)) (pair-ty "sx_B0" "sx_B1") (other 'bwv_put0 node0 'bwv_arcOf1 'bwv_ar1))
		(theorem F bwv_p10 ((N A X Y class)) (pair-ty "sx_B1" "sx_B0") (other 'bwv_put1 node1 'bwv_arcOf0 'bwv_ar0))
		(theorem F bwv_p11 ((N A X Y class)) (pair-ty "sx_B1" "sx_B1") (same-way 'bwv_put1 node1 'bwv_arcOf1 'bwv_ar1 a3t 'sx_B1_eq))
		(define (pair-in x y types rule) `(sylc (!! sx_abI p v bwv_putAllEq) (sylc ws_prSet ,(is-set x) ,(is-set y)) (!! iald a (exp (Lsyl ,rule (iand (Lsyl ,types anl) anr))))))
		(define z-nat '(La1i sx_isNat_Z))
		(define (b0 n z) `(sylc sx_isNat_B0 ,n ,z))
		(define (b1 n) `(Lsyl sx_isNat_B1 ,n))
		(define ih '(Lsyl (!! sx_abE p v bwv_putAllEq) anr))
		(define (both-in x bx y by rule) (pair-in bx by `(iand (iand (iand ,x ,bx) (iand ,y ,by)) ,ih) rule))
		(theorem F bwv_putAllR ((N L K J class)) "K = J -> (bwv_putAll N L K <-> bwv_putAll N L J)" `(!! aleqd a (imeq2d (Lsyl bwv_putOkEq (iand ,same (iand ,same Lid))))))
		(theorem F bwv_putZAll((N K class)) "sx_isNat K -> bwv_putAll N sx_Z K"
			(let* ((c 'bwv_putAllR) (in (λ (set types rule) `(sylc (!! sx_abI w v ,c) ,set (!! iald a (exp (Lsyl ,rule (iand (Lsyl ,types anl) anr))))))) (x '(Lsyl anl anl)))
				`(Lsyl (!! sx_abE w v ,c) (!! sx_isNatInd x
					(ax_mp tru ,(in '(La1i sx_Z_set) '(La1i tru) 'bwv_pZZ))
					(exp (exp ,(in (is-set (b0 x 'anr)) `(iand ,x ,(b0 x 'anr)) 'bwv_pZ0)))
					(exp ,(in (is-set (b1 'anl)) `(iand anl ,(b1 'anl)) 'bwv_pZ1))))))
		(theorem F bwv_putPairs ((N L K class)) "sx_isNat L -> sx_isNat K -> bwv_putAll N L K"
			(let ((x4 (up 4)) (z4 (at 4 1)))
				`(exp (Lsyl (!! sx_abE p v bwv_putAllEq) (sylc (!! sxa_ind2 x y
					(sylc (!! sx_abI p v bwv_putAllEq) (sylc ws_prSet (La1i sx_Z_set) sx_indSet) bwv_putZAll)
					(exp ,(pair-in (b0 'anl 'anr) z-nat `(iand anl ,(b0 'anl 'anr)) 'bwv_p0Z))
					(exp (exp (exp (exp ,(let ((x x4) (y '(Lsyl anr (Lsyl anl anl)))) (both-in x (b0 x z4) y (b0 y '(Lsyl anr anl)) 'bwv_p00))))))
					(exp (exp (exp ,(let ((x (up 3)) (y '(Lsyl anr anl))) (both-in x (b0 x (at 3 1)) y (b1 y) 'bwv_p01)))))
					,(pair-in (b1 'Lid) z-nat `(iand Lid ,(b1 'Lid)) 'bwv_p1Z)
					(exp (exp (exp ,(let ((x (up 3)) (y (at 3 1))) (both-in x (b1 x) y (b0 y '(Lsyl anr anl)) 'bwv_p10)))))
					(exp (exp ,(let ((x (up 2)) (y (at 2 1))) (both-in x (b1 x) y (b1 y) 'bwv_p11))))) anl anr)))))
		(theorem F pub bwv_putArity ((N A L K class))
			#"(sx_isNat N /\ sx_isArities A) /\ (sx_isNat L /\ sx_isNat K) -> (K = L /\ bw_arity (bw_put_arity A L N) K = N) \/ bw_arity (bw_put_arity A L N) K = bw_arity A K"
			'(Lsyl bwv_putGet (iand (sylc bwv_putPairs (Lsyl anl anr) (Lsyl anr anr)) anl)))

		# -- The functions with an arity

		(def F bwv_defAt ((S K P class) (dummy l c set)) wff "E. l E. c w32_hasAt S K (w32_defined (pAdd u2 P) l c)")
		(define from #"E. k ((pNat k /\ natv K = pAdd (natv L) k) /\ (~ paLT (natv M) (natv (nat_pred V)) /\ bwv_defAt (bwd_funcs X) k (natv (nat_pred V))))")
		(def F bwv_from ((X L K V M class) (dummy k set)) wff from)
		(theorem F bwv_fromIs ((X L K V M class) (bound k set)) (string-append "bwv_from X L K V M <-> " from) 'biid)
		(theorem F bwv_msInj ((A B class)) #"(pNat A /\ pNat B) /\ ms A = ms B -> A = B" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_predInc ((N class)) "sx_isNat N -> natv (nat_pred (nat_inc N)) = natv N"
			'(Lsyl bwv_msInj (iand (iand (Lsyl natvNat (Lsyl nat_predTy nat_incTy)) natvNat) (mEqTrd (sylc sxa_predV nat_incTy nat_incNz) sxa_incV))))
		(theorem F bwv_place ((A B N K class)) #"(pNat A /\ pNat K) /\ (B = ms A /\ N = pAdd B K) -> N = pAdd A (ms K)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F bwv_funcsVec ((R class)) "sx_isList sxt_WFunc R -> w32_vec (bwd_funcs R)" '(Lsyl w32ex_vecOf bwd_funcsVec))
		(define F (congr-lemmas F '((bwv_from 5 #t) (bwv_defAt 3 #t))))
		(theorem F pub bwv_headDef ((H R class)) #"sx_isWFunc H /\ sx_isList sxt_WFunc R -> bwv_defAt (bwd_funcs (sx_Cons H R)) mz (natv (sx_arg1 H))"
			(puts `((l (Lsyl bwd_repSet (Lsyl natvNat (sylc nat_subTy (La1i ,(sxb-isnat 4096)) (Lsyl anl (Lsyl anr (Lsyl sx_isWFuncInv anl))))))) (c (La1i (! sxd_trSet bwd_codeR1 bwd_codeR2 bwd_codeC sym_wEnd mz (sx_arg2 H)))))
				(λ (lf eqs) (lf '(w32_hasAt f Z (w32_defined V l c)) `(mpbird ,(rw '((f . (sylc bwd_funcsCons anl anr))) '(w32_hasAt f V V) #f)
					(Lsyl bwv_hasHead (iand (Lsyl bwd_funcSet anl) (Lsyl bwv_funcsVec anr))))))))
		(theorem F bwv_nextDef ((H R K P class)) #"(sx_isWFunc H /\ sx_isList sxt_WFunc R) /\ bwv_defAt (bwd_funcs R) K P -> bwv_defAt (bwd_funcs (sx_Cons H R)) (ms K) P"
			(let ((h (pth 'anl 'anl)) (r (pth 'anl 'anr)))
				`(sylc (!! eximd l (!! eximd c (exp (mpbird ,(rw `((f . (Lsyl (sylc bwd_funcsCons anl anr) anl))) '(w32_hasAt f V V) #f)
					(Lsyl bwv_hasNext (iand (Lsyl (iand (Lsyl bwd_funcSet anl) (Lsyl bwv_funcsVec anr)) anl) anr)))))) anl anr)))
		(theorem F bwv_fromHead((H R L K V M class))
			#"((sx_isWFunc H /\ sx_isList sxt_WFunc R) /\ (sx_isNat L /\ sx_isNat M)) /\ ((K = L /\ V = nat_inc (sx_arg1 H)) /\ nat_le (sx_arg1 H) M = sx_True) -> bwv_from (sx_Cons H R) L K V M"
			(let* ((n `(Lsyl ,(pth 'anr 'anl) (Lsyl sx_isWFuncInv ,(pth 'anl 'anl 'anl))))
					(v (tr `(Lsyl natvEq (Lsyl nat_predEq ,(pth 'anr 'anl 'anr))) `(Lsyl bwv_predInc ,n))))
				`(Lsyl (bi2i (!! bwv_fromIs k)) ,(puts '((k (La1i (xSetN pZeroNat))))
					(λ (lf eqs)
						`(iand ,(lf '(and (pNat k) (= V (pAdd V k))) `(iand (La1i pZeroNat) ,(tr `(Lsyl natvEq ,(pth 'anr 'anl 'anl)) `(opsSym (Lsyl pAdd0 (Lsyl natvNat ,(pth 'anl 'anr 'anl)))))))
							,(lf '(and (not (paLT V V)) (bwv_defAt V k V))
								`(iand (mpbird (noteqd (Lsyl ordLtCongR ,v)) (mpbid (sylc sxa_leV ,n ,(pth 'anl 'anr 'anr)) ,(pth 'anr 'anr)))
									(mpbird ,(rw `((v . ,v)) '(bwv_defAt V V v) #f) (Lsyl bwv_headDef ,(pth 'anl 'anl)))))))))))
		(theorem F bwv_fromNext ((H R L K V M class))
			#"((sx_isWFunc H /\ sx_isList sxt_WFunc R) /\ sx_isNat L) /\ bwv_from R (nat_inc L) K V M -> bwv_from (sx_Cons H R) L K V M"
			(let ((l-is (pth 'anl 'anl 'anr)) (k-is (pth 'anr 'anl 'anl)))
				`(Lmpd (Lsyl (bi1i (!! bwv_fromIs k)) anr) (!! opsElim k (exp (Lsyl (bi2i (!! bwv_fromIs q)) ,(puts `((q (Lsyl ws_natSet (Lsyl pSuccNat ,k-is))))
					(λ (lf eqs)
						`(iand ,(lf '(and (pNat q) (= V (pAdd V q))) `(iand (Lsyl pSuccNat ,k-is) (Lsyl bwv_place (iand (iand (Lsyl natvNat ,l-is) ,k-is) (iand (Lsyl sxa_incV ,l-is) ,(pth 'anr 'anl 'anr))))))
							,(lf '(and V (bwv_defAt V q V)) `(iand ,(pth 'anr 'anr 'anl) (Lsyl bwv_nextDef (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anr 'anr))))))))))))))

		(generate F (λ (env mutation) (list
			(equation env '(bwv_asNil (L A) ((sx_isList (sxt_WFunc) (sx_Nil)) (ws_isSet L) (ws_isSet A)) (bw_arities (sx_Nil) L A)))
			(equation env '(bwv_asCons (H R L A) ((sx_isList (sxt_WFunc) (sx_Cons H R)) (ws_isSet L) (ws_isSet A)) (bw_arities (sx_Cons H R) L A)) 'nat_inc 'bw_put_arity)
			(equation env '(bwv_okCons (H R T M) ((sx_isList (sxt_WFunc) (sx_Cons H R)) (ws_isSet T) (ws_isSet M)) (bw_all_ok (sx_Cons H R) T M)) 'nat_le 'bw_ok))))
		(theorem F pub bwv_allOkCons ((H R T M class))
			#"((sx_isWFunc H /\ sx_isList sxt_WFunc R) /\ (sx_isArities T /\ sx_isNat M)) /\ bw_all_ok (sx_Cons H R) T M = sx_True -> nat_le (sx_arg1 H) M = sx_True /\ (bw_ok (sx_arg2 H) (sx_wIs sx_Nil) T M = sx_True /\ bw_all_ok R T M = sx_True)"
			(let ((one `(Lsyl bwv_ifYes ,(tr `(opsSym ,(ap 'bwv_okCons `(sylc sx_isList_Cons (Lsyl sx_isWFunc_el ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)) (is-set (pth 'anl 'anr 'anl)) (is-set (pth 'anl 'anr 'anr)))) 'anr))))
				`(iand (Lsyl anl ,one) (Lsyl bwv_ifYes (Lsyl anr ,one)))))
		(def F local bwv_asAt ((K T M X L A class)) wff
			#"(sx_isNat L /\ sx_isArities A) -> bw_all_ok X T M = sx_True -> bw_arity (bw_arities X L A) K = bw_arity A K \/ bwv_from X L K (bw_arity (bw_arities X L A) K) M")
		(def F local bwv_asOk ((K T M X class) (dummy l a set)) wff "A. l A. a bwv_asAt K T M X l a")
		(theorem F congr_bw_arities ((A B C D E G class)) #"A = B /\ (C = D /\ E = G) -> bw_arities A C E = bw_arities B D G" '(sxn_syl3 bw_aritiesEq anl (Lsyl anl anr) (Lsyl anr anr)))
		(theorem F congr_bw_all_ok ((A B C D E G class)) #"A = B /\ (C = D /\ E = G) -> bw_all_ok A C E = bw_all_ok B D G" '(sxn_syl3 bw_all_okEq anl (Lsyl anl anr) (Lsyl anr anr)))
		(theorem F bwv_asAtEq ((K T M X Y L I A B class)) #"X = Y /\ (L = I /\ A = B) -> (bwv_asAt K T M X L A <-> bwv_asAt K T M Y I B)"
			(rw '((x . anl) (l . (Lsyl anl anr)) (a . (Lsyl anr anr)))
				'(imp (and (sx_isNat l) (sx_isArities a)) (imp (= (bw_all_ok x V V) V) (or (= (bw_arity (bw_arities x l a) V) (bw_arity a V)) (bwv_from x l V (bw_arity (bw_arities x l a) V) V)))) #f))
		(theorem F bwv_asOkEq ((K T M X Y class)) "X = Y -> (bwv_asOk K T M X <-> bwv_asOk K T M Y)" `(!! aleqd l (!! aleqd a (Lsyl bwv_asAtEq (iand Lid (iand ,same ,same))))))
		(theorem F bwv_asGet ((K T M X L A class)) #"bwv_asOk K T M X /\ (sx_isNat L /\ sx_isArities A) -> bwv_asAt K T M X L A"
			`(sylc (!! bwv_spec a (Lsyl bwv_asAtEq (iand ,same (iand ,same Lid)))) (Lsyl sx_indSet (Lsyl anr anr))
				(sylc (!! bwv_spec l (!! aleqd a (Lsyl bwv_asAtEq (iand ,same (iand Lid ,same))))) (Lsyl sx_indSet (Lsyl anl anr)) anl)))
		(define as-ctx #"((sx_isWFunc H /\ sx_isList sxt_WFunc R) /\ ((sx_isNat K /\ sx_isNat M) /\ sx_isArities T)) /\ bwv_asOk K T M R")
		(theorem F bwv_asStep ((K T M H R L A class))
			(string-append "((" as-ctx #") /\ (sx_isNat L /\ sx_isArities A)) /\ bw_all_ok (sx_Cons H R) T M = sx_True -> bw_arity (bw_arities (sx_Cons H R) L A) K = bw_arity A K \/ bwv_from (sx_Cons H R) L K (bw_arity (bw_arities (sx_Cons H R) L A) K) M")
			(let* ((hr (pth 'anl 'anl 'anl 'anl)) (h `(Lsyl anl ,hr)) (r `(Lsyl anr ,hr)) (ty (pth 'anl 'anl 'anl 'anr)) (k `(Lsyl ,(pth 'anl 'anl) ,ty)) (m `(Lsyl ,(pth 'anl 'anr) ,ty)) (t `(Lsyl anr ,ty))
					(l (pth 'anl 'anr 'anl)) (a (pth 'anl 'anr 'anr)) (n `(Lsyl nat_incTy (Lsyl ,(pth 'anr 'anl) (Lsyl sx_isWFuncInv ,h))))
					(ok `(Lsyl bwv_allOkCons (iand (iand ,hr (iand ,t ,m)) anr)))
					(v (ap 'bwv_asCons `(sylc sx_isList_Cons (Lsyl sx_isWFunc_el ,h) ,r) (is-set l) (is-set a)))
					(ih `(Lmpd (Lsyl ,(pth 'anr 'anr) ,ok) (Lmpd (iand (Lsyl nat_incTy ,l) (sxn_syl3 bw_put_arityTy ,a ,l ,n))
						(Lsyl bwv_asGet (iand ,(pth 'anl 'anl 'anr) (iand (Lsyl nat_incTy ,l) (sxn_syl3 bw_put_arityTy ,a ,l ,n))))))))
				`(mpbird ,(rw `((v . ,(arity-eq v same))) '(or (= v V) (bwv_from V V V v V)) #f) (Lmpd ,ih (eord
					(exp (Lmpd (Lsyl (Lsyl bwv_putArity (iand (iand ,n ,a) (iand ,l ,k))) anl) (eord
						(exp (orrd (Lsyl bwv_fromHead (iand (Lsyl (iand ,hr (iand ,l ,m)) ,(pth 'anl 'anl)) (iand (iand (Lsyl anl anr) (mEqTrd (Lsyl anr anl) (Lsyl anr anr))) (Lsyl (Lsyl anl ,ok) ,(pth 'anl 'anl)))))))
						(exp (orld (mEqTrd (Lsyl anr anl) anr))))))
					(exp (orrd (Lsyl bwv_fromNext (iand (Lsyl (iand ,hr ,l) anl) anr)))))))))
		(def F local bwv_asAll ((K T M X class)) wff #"((sx_isNat K /\ sx_isNat M) /\ sx_isArities T) -> bwv_asOk K T M X")
		(theorem F bwv_asAllEq ((K T M X Y class)) "X = Y -> (bwv_asAll K T M X <-> bwv_asAll K T M Y)" '(imeq2d bwv_asOkEq))
		(theorem F bwv_asEvery ((K T M X class)) "sx_isList sxt_WFunc X -> bwv_asAll K T M X"
			`(Lsyl (!! sx_abE w v bwv_asAllEq) (!! sx_isListInd p q
				(ax_mp (a1i (!! ax_gen l (!! ax_gen a (exp (orld ,(arity-eq (ap 'bwv_asNil '(La1i sx_isList_Nil) '(Lsyl sx_indSet (Lsyl anl anl)) '(Lsyl sx_indSet (Lsyl anr anl))) same))))))
					(ax_mp sx_Nil_set (!! sx_abI w v bwv_asAllEq)))
				(exp (exp (sylc (!! sx_abI w v bwv_asAllEq) (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))
					(exp (!! iald l (!! iald a (exp (exp (Lsyl bwv_asStep (iand (iand (Lsyl (Lsyl (iand (iand (iand (Lsyl sx_isWFunc_elE (Lsyl sx_elOf ,(pth 'anl 'anl 'anl))) ,(pth 'anl 'anl 'anr)) anr)
						(Lmpd anr (Lsyl (!! sx_abE w v bwv_asAllEq) (Lsyl sx_elOf ,(pth 'anl 'anr))))) anl) anl) (Lsyl anr anl)) anr)))))))))))))
		(theorem F pub bwv_arityOf ((K T M X L class))
			#"((sx_isNat K /\ sx_isNat M) /\ (sx_isArities T /\ sx_isList sxt_WFunc X)) /\ ((sx_isNat L /\ bw_all_ok X T M = sx_True) /\ ~ sx_head (bw_arity (bw_arities X L sx_noArity) K) = sym_Z) -> bwv_from X L K (bw_arity (bw_arities X L sx_noArity) K) M"
			(let ((l `(iand ,(pth 'anr 'anl 'anl) (La1i sx_isArities_noArity))))
				`(Lmpd (Lmpd ,(pth 'anr 'anl 'anr) (Lmpd ,l (Lsyl bwv_asGet (iand (Lmpd (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl)) (Lsyl bwv_asEvery ,(pth 'anl 'anr 'anr))) ,l)))) (eord
					(exp (sylc absurd ,(pth 'anl 'anr 'anr) (mEqTrd (Lsyl sx_headEq (mEqTrd anr (Lsyl bwv_arNone ,(pth 'anl 'anl 'anl 'anl)))) (La1i sx_headNode))))
					(exp anr)))))
))
