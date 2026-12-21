# The decoder of YAIR's Ty group (`Ty` and `IrList Ty`) to R3.1.3's `ir_t*` and `ir_pair` chains, by `sxb_tr`
(define-library (bootstrap sx-compiler bridge ty)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (bootstrap sx-compiler decode tree) F) bootstrap/sx-compiler/decode/tree:)
		(prefix (only (bootstrap sx-compiler bridge yair) F) bootstrap/sx-compiler/bridge/yair:))
	(export F sxc-arg sxc-case)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/ty"))
		(import-unit F bootstrap/sx-compiler/decode/tree:F)
		(import-unit F bootstrap/sx-compiler/bridge/yair:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (anrs k) (Ll (rep 'anr k)))
		# `sx_argJ Y = A` from `ye: Y = sx_node S (ws_pr ..)`, and `sx_head Y = S`
		(define (sxc-arg j ye)
			`(mEqTrd ,(case j
					((1) `(Lsyl ws_fstEq (Lsyl sx_argsEq ,ye)))
					((2) `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,ye))))
					((3) `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,ye)))))
					(else `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,ye)))))))
				(La1i ,(case j ((1) 'sx_arg1Node) ((2) 'sx_arg2Node) ((3) 'sx_arg3Node) (else 'sx_arg4Node)))))
		(define (hd ye) `(mEqTrd (Lsyl sx_headEq ,ye) (La1i sx_headNode)))
		# `ws_if (sx_head Y = S1) A1 (ws_if (sx_head Y = S2) A2 .. D) = V` at head K: clauses ((S . proof of A = V) ..),
		# `dflt` the proof of D = V
		(define (sxc-case ye k clauses dflt)
			(cond
				((null? clauses) dflt)
				((eq? (caar clauses) k) `(mEqTrd (Lsyl ws_ifT ,(hd ye)) ,(cdar clauses)))
				(else `(mEqTrd (Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,(hd ye)) (La1i ,(sx-sym-ne k (caar clauses)))))
					,(sxc-case ye k (cdr clauses) dflt)))))
		# the graphs: R1 the list of `tCode`, the head of `pair`, the Ty of `tTable`; R2 the tail of `pair`; else `nil`
		(def F sxb_tyR1v ((Y class)) class
			#"ws_if (sx_head Y = sym_tCode) (sx_arg1 Y) (ws_if (sx_head Y = sym_pair) (sx_arg1 Y) (ws_if (sx_head Y = sym_tTable) (sx_arg2 Y) sx_nil))")
		(def F sxb_tyR2v ((Y class)) class #"ws_if (sx_head Y = sym_pair) (sx_arg2 Y) sx_nil")
		(def F sxb_tyCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_tWord) (ir_tWord (sxb_wd (sx_arg1 Y))) (ws_if (sx_head Y = sym_tCode) (ir_tCode (ws_fst D)) (ws_if (sx_head Y = sym_tMem) (ir_tMem (sxb_wd (sx_arg1 Y))) (ws_if (sx_head Y = sym_tTable) (ir_tTable (sxb_wd (sx_arg1 Y)) (ws_fst D)) (ir_pair (ws_fst D) (ws_snd D)))))")
		(def F sxb_tyR1 ((dummy y set)) class #"sxb_fn y (sxb_tyR1v y)")
		(def F sxb_tyR2 ((dummy y set)) class #"sxb_fn y (sxb_tyR2v y)")
		(def F sxb_tyC ((dummy y d set)) class #"sxb_fn2 y d (sxb_tyCv y d)")
		(def F sxb_ty ((X class)) class #"sxb_tr sxb_tyR1 sxb_tyR2 sxb_tyC sym_nil cz X")
		# congruences, context `X = Y` (and `D = E`)
		(define (ifq c a b) `(sxn_syl3 ws_ifEq ,c ,a ,b))
		(define (hq h) `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))
		(define (aq j h) (case j ((1) `(Lsyl ws_fstEq (Lsyl sx_argsEq ,h))) (else `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h))))))
		(theorem F pub sxb_wdEq ((X Y class)) #"X = Y -> sxb_wd X = sxb_wd Y" (ifq (hq 'Lid) refl (ifq (hq 'Lid) refl refl)))
		(theorem F sxb_tyR1vEq ((X Y class)) #"X = Y -> sxb_tyR1v X = sxb_tyR1v Y"
			(ifq (hq 'Lid) (aq 1 'Lid) (ifq (hq 'Lid) (aq 1 'Lid) (ifq (hq 'Lid) (aq 2 'Lid) refl))))
		(theorem F sxb_tyR2vEq ((X Y class)) #"X = Y -> sxb_tyR2v X = sxb_tyR2v Y" (ifq (hq 'Lid) (aq 2 'Lid) refl))
		(theorem F sxb_tyCvEq ((X Y D E class)) #"X = Y -> D = E -> sxb_tyCv X D = sxb_tyCv Y E"
			(lets ((h (hq 'anl)) (w `(Lsyl sxb_wdEq ,(aq 1 'anl))) (f '(Lsyl ws_fstEq anr)) (s '(Lsyl ws_sndEq anr))
					(p (λ (a b) `(sylc ir_pairEq ,a ,b))))
				`(exp ,(ifq h (p refl w) (ifq h (p refl f) (ifq h (p refl w) (ifq h (p refl (p w f)) (p f s))))))))
		(theorem F sxb_tyR1At ((X class)) #"ws_isSet X -> ws_isSet (sxb_tyR1v X) -> sxb_ap sxb_tyR1 X = sxb_tyR1v X"
			(with-dummies (y) '(sxb_apFn sxb_tyR1vEq)))
		(theorem F sxb_tyR2At ((X class)) #"ws_isSet X -> ws_isSet (sxb_tyR2v X) -> sxb_ap sxb_tyR2 X = sxb_tyR2v X"
			(with-dummies (y) '(sxb_apFn sxb_tyR2vEq)))
		(theorem F sxb_tyCAt ((X D class))
			#"ws_isSet X -> ws_isSet D -> ws_isSet (sxb_tyCv X D) -> sxb_ap sxb_tyC (ws_pr X D) = sxb_tyCv X D"
			(with-dummies (y d) '(sxb_apFn2 sxb_tyCvEq)))
		(define n1s '(ax_mp ir_czIsSet (ax_mp ir_czIsSet ir_pairIsSet)))
		(define n2s `(ax_mp ,n1s (ax_mp ir_czIsSet ir_pairIsSet)))
		(define n3s `(ax_mp ,n2s (ax_mp ir_czIsSet ir_pairIsSet)))
		(theorem F sxb_tyCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (sxb_tyCv Y D)"
			(lets ((w '(La1i sxb_wdSet)) (p (λ (a b) `(sylc ir_pairIsSet ,a ,b))) (i (λ (a b) `(sylc sxc_ifSet ,a ,b))))
				`(exp ,(i (p '(La1i ir_czIsSet) w) (i (p `(La1i ,n1s) 'anl) (i (p `(La1i ,n2s) w) (i (p `(La1i ,n3s) (p w 'anl)) (p 'anl 'anr))))))))
		(define prs '(ax_mp ws_setSet (ax_mp ws_setSet ws_prSet)))
		(theorem F sxbr_tyCs ((y b c set)) #"ws_isSet (sxb_ap sxb_tyC (ws_pr y (ws_pr b c)))"
			(lets ((cv `(ax_mp (ax_mp ws_setSet (ax_mp (ax_mp ws_sndPr Teqcom) sxb_setEq))
						(ax_mp (ax_mp ws_setSet (ax_mp (ax_mp ws_fstPr Teqcom) sxb_setEq)) sxb_tyCvSet)))
					(at `(ax_mp ,cv (ax_mp ,prs (ax_mp ws_setSet sxb_tyCAt)))))
				`(ax_mp ,cv (ax_mp (ax_mp ,at Teqcom) sxb_setEq))))
		(theorem F sxbr_tyS ((i y b c set)) #"iterEdge i y sxr_c_Ty -> ~ sx_head y = sym_nil -> ws_isSet (sxb_ap sxb_tyC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i sxbr_tyCs)))
		(theorem F sxbr_tyAt ((i y set) (bound a b set))
			#"iterEdge i y sxr_c_Ty <-> E. a (sx_isc_Width a /\ y = sx_tWord a) \/ E. a (a es. i /\ ((sx_head a = sym_pair \/ sx_head a = sym_nil) /\ y = sx_tCode a)) \/ E. a (sx_isc_Width a /\ y = sx_tMem a) \/ E. a E. b (sx_isc_Width a /\ (b es. i /\ ((sx_head b = sym_tWord \/ sx_head b = sym_tCode \/ sx_head b = sym_tMem \/ sx_head b = sym_tTable) /\ y = sx_tTable a b))) \/ y = sx_nil \/ E. a E. b (a es. i /\ ((sx_head a = sym_tWord \/ sx_head a = sym_tCode \/ sx_head a = sym_tMem \/ sx_head a = sym_tTable) /\ (b es. i /\ ((sx_head b = sym_pair \/ sx_head b = sym_nil) /\ y = sx_pair a b))))"
			(lets ((eqy '(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)) (memi '(Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl)))
				`(!! relationAt p q @ exp @ oreqd
					(oreqd (oreqd (oreqd (oreqd (!! exeqd a @ aneq2d ,eqy) (!! exeqd a @ aneqd ,memi @ aneq2d ,eqy))
						(!! exeqd a @ aneq2d ,eqy))
						(!! exeqd a @ !! exeqd b @ aneq2d @ aneqd ,memi @ aneq2d ,eqy))
						,eqy)
					(!! exeqd a @ !! exeqd b @ aneqd ,memi @ aneq2d @ aneqd ,memi @ aneq2d ,eqy))))
		# per rule case: (bound variables, path of `y = ..` and the membership paths of the children in the case's
		# conjunction, head, R1's and R2's value: `nil` or a child (argument number . membership path))
		(define ty-cases
			`(((a) ,(anrs 2) tWord nil nil)
				((a) ,(anrs 3) tCode (1 . ,(L 'anl 'anr)) nil)
				((a) ,(anrs 2) tMem nil nil)
				((a b) ,(anrs 4) tTable (2 . ,(L 'anl 'anr 'anr)) nil)
				(() anr nil nil nil)
				((a b) ,(anrs 5) pair (1 . ,(L 'anl 'anr)) (2 . ,(L 'anl 'anr 'anr 'anr)))))
		(define r1-clauses (λ (ye) `((tCode . ,(sxc-arg 1 ye)) (pair . ,(sxc-arg 1 ye)) (tTable . ,(sxc-arg 2 ye)))))
		(define r2-clauses (λ (ye) `((pair . ,(sxc-arg 2 ye)))))
		# hT of graph `k` (1 or 2): in each case, from the context `(edge /\ ~ head) /\ conjunction`
		(define (ty-hT k)
			(define (body c)
				(lets ((ye (cadr c)) (K (caddr c)) (v (if (= k 1) (cadddr c) (list-ref c 4)))
						(at (if (= k 1) 'sxb_tyR1At 'sxb_tyR2At))
						(ev (sxc-case ye K ((if (= k 1) r1-clauses r2-clauses) ye) refl))
						(vs (if (eq? v 'nil) '(La1i sx_nil_set) '(La1i ws_setSet)))
						(eq (tr `(sylc ,at (La1i ws_setSet) (sylc sxb_setEq ,(sym ev) ,vs)) ev)))
					(cond
						((eq? K 'nil) `(sylc absurd ,(L 'anr 'anl) ,(hd ye)))
						((eq? v 'nil) `(Lsyl orr (iand (sylc sxb_setEq ,(sym eq) (La1i sx_nil_set)) (mEqTrd (Lsyl sx_headEq ,eq) (La1i sx_headNode)))))
						(else `(Lsyl orl (mpbird (Lsyl sxb_elEq ,eq) (Lsyl (!! sxc_esEl x) ,(cdr v))))))))
			(define (wrap c)
				(if (null? (car c)) `(exp ,(body c))
					`(Lcom12 @ ,@(apply append (map (λ (v) `(!! eex ,v @)) (car c))) Lcom12 @ exp ,(body c))))
			(let ((bs (map wrap ty-cases)))
				`(exp @ Lmpd (Lsyl (bi1i (!! sxbr_tyAt a b)) anl) @
					,@(fold (λ (acc b) `(eord ,acc ,b)) (car bs) (cdr bs)))))
		(theorem F sxbr_tyT1 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_c_Ty -> ~ sx_head y = sym_nil -> sxb_ap sxb_tyR1 y e. i \/ (ws_isSet (sxb_ap sxb_tyR1 y) /\ sx_head (sxb_ap sxb_tyR1 y) = sym_nil)"
			(ty-hT 1))
		(theorem F sxbr_tyT2 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_c_Ty -> ~ sx_head y = sym_nil -> sxb_ap sxb_tyR2 y e. i \/ (ws_isSet (sxb_ap sxb_tyR2 y) /\ sx_head (sxb_ap sxb_tyR2 y) = sym_nil)"
			(ty-hT 2))
		(define obl '((!! sxbr_tyT1 a b x) (!! sxbr_tyT2 a b x) sxbr_tyS ir_czIsSet))
		(theorem F pub sxb_tyNil () #"sxb_ty sx_nil = cz" '(ax_mp sx_headNode (ax_mp ir_czIsSet (ax_mp sx_nil_set sxb_trZ))))
		(theorem F pub sxb_tySet ((X class)) #"sx_ind sxr_c_Ty X -> ws_isSet (sxb_ty X)"
			`(!! sxb_trSet i y z b c ,@obl))
		(theorem F sxb_tyS ((X class)) #"sx_ind sxr_c_Ty X -> ~ sx_head X = sym_nil -> sxb_ty X = sxb_ap sxb_tyC (ws_pr X (ws_pr (sxb_ty (sxb_ap sxb_tyR1 X)) (sxb_ty (sxb_ap sxb_tyR2 X))))"
			`(!! sxb_trS i y z b c ,@obl))
		# a constructor equation, context `G`: `ind` the rule typing of `X = sx_K ..` (`ye: X = X`), `sX` its sethood,
		# the children (argument . typing) of R1 and R2 or `nil`, `leaf` the proof `ws_if .. leaf = result` at the end
		(define (ty-eq K ind sX c1 c2 leaf)
			(lets ((ye refl)
					(child (λ (k c clauses at)
						(lets ((ev (sxc-case ye K (clauses ye) refl))
								(vs (if (eq? c 'nil) '(La1i sx_nil_set) `(Lsyl sx_indSet ,(cdr c))))
								(rx (tr `(sylc ,at ,sX (sylc sxb_setEq ,(sym ev) ,vs)) ev))
								(val (if (eq? c 'nil) (tr `(Lsyl sxb_trEq ,rx) '(La1i sxb_tyNil)) `(Lsyl sxb_trEq ,rx)))
								(set (if (eq? c 'nil) '(La1i ir_czIsSet) `(Lsyl sxb_tySet ,(cdr c)))))
							(list val set))))
					(r1 (child 1 c1 r1-clauses 'sxb_tyR1At))
					(r2 (child 2 c2 r2-clauses 'sxb_tyR2At))
					(d `(sylc ws_prEq ,(car r1) ,(car r2)))
					(dset `(sylc ws_prSet ,(cadr r1) ,(cadr r2)))
					(fs (λ (pr s) `(sylc sxb_setEq (La1i (ax_mp ,pr Teqcom)) ,s)))
					(cv `(sylc sxb_tyCvSet ,(fs 'ws_fstPr (cadr r1)) ,(fs 'ws_sndPr (cadr r2))))
					(nhd `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne K 'nil)))))
				(tr `(sylc sxb_tyS ,ind ,nhd)
					`(sylc sxb_apEq ,refl (sylc ws_prEq ,refl ,d))
					`(sxn_syl3 sxb_tyCAt ,sX ,dset ,cv)
					(sxc-case ye K (map (λ (s) (cons s leaf)) '(tWord tCode tMem tTable)) leaf))))
		(define (p a b) `(sylc ir_pairEq ,a ,b))
		(define wd1 `(Lsyl sxb_wdEq ,(sxc-arg 1 refl)))
		(define f1 '(La1i ws_fstPr))
		(define s1 '(La1i ws_sndPr))
		(theorem F pub sxb_tyWord ((W class)) #"sx_isc_Width W -> sxb_ty (sx_tWord W) = ir_tWord (sxb_wd W)"
			(ty-eq 'tWord '(Lsyl anl sx_isc_Ty_tWord) '(Lsyl sx_tWord_set sx_indSet) 'nil 'nil (p refl wd1)))
		(theorem F pub sxb_tyCode ((S class)) #"sx_isc_IrList__c_Ty S -> sxb_ty (sx_tCode S) = ir_tCode (sxb_ty S)"
			(ty-eq 'tCode '(Lsyl anl sx_isc_Ty_tCode) '(Lsyl sx_tCode_set (Lsyl sx_indSet anl)) '(1 . anl) 'nil (p refl f1)))
		(theorem F pub sxb_tyMem ((W class)) #"sx_isc_Width W -> sxb_ty (sx_tMem W) = ir_tMem (sxb_wd W)"
			(ty-eq 'tMem '(Lsyl anl sx_isc_Ty_tMem) '(Lsyl sx_tMem_set sx_indSet) 'nil 'nil (p refl wd1)))
		(theorem F pub sxb_tyTable ((W E class)) #"sx_isc_Width W -> sx_isc_Ty E -> sxb_ty (sx_tTable W E) = ir_tTable (sxb_wd W) (sxb_ty E)"
			`(exp ,(ty-eq 'tTable '(Lsyl anl (sylc sx_isc_Ty_tTable anl anr)) '(sylc sx_tTable_set (Lsyl sx_indSet anl) (Lsyl sx_indSet (Lsyl anl anr)))
				'(2 . (Lsyl anl anr)) 'nil (p refl (p `(Lsyl sxb_wdEq ,(sxc-arg 1 refl)) f1)))))
		(theorem F pub sxb_tyPair ((H T class)) #"sx_isc_Ty H -> sx_isc_IrList__c_Ty T -> sxb_ty (sx_pair H T) = ir_pair (sxb_ty H) (sxb_ty T)"
			`(exp ,(ty-eq 'pair '(Lsyl anl (sylc sx_isc_IrList__c_Ty_pair anl anr)) '(sylc sx_pair_set (Lsyl sx_indSet (Lsyl anl anl)) (Lsyl sx_indSet (Lsyl anl anr)))
				'(1 . (Lsyl anl anl)) '(2 . (Lsyl anl anr)) (p f1 s1))))))
