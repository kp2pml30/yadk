# The items of a program of rank 2, from octet 40 on: none opens a body while one is to end. By induction over the rules of the records
(define-library (backend baseline proof aheads-lisp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) el-ex eqs)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof terms) str)
		(only (backend baseline proof aheads) on S same kind-by raised lefts)
		(prefix (only (backend baseline proof aheads) F) backend/baseline/proof/aheads:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/aheads-lisp"))
		(import-unit F backend/baseline/proof/aheads:F)
		(define (sym . ts) (string->symbol (apply str ts)))
		(define (eals names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))
		(define (ialds names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define suc-set '(ax_mp xSetS skvSucSet))
		(define nat0 `(La1i ,(bkM-nat 0)))

		# --What the records from the cursor U to V do to the bodies to end
		(define (ahead u n) (str "blt_ahead Fs " u " " n))
		(define (spans from to) (str "blt_follows O Fs -> A. n (pNat n -> (" (ahead "V" from) " -> " (ahead "U" to) "))"))
		(def F local blt_keeps ((O Fs U V class) (dummy n set)) wff (spans "n" "n"))
		(def F local blt_closes ((O Fs U V class) (dummy n set)) wff (spans "n" "(ms n)"))
		(def F local blt_forks ((O Fs U V class) (dummy n set)) wff (spans "(ms n)" "n"))
		(def F local blt_leads ((O Fs U V class)) wff (str "blt_follows O Fs -> (" (ahead "V" "(ms mz)") " -> " (ahead "U" "mz") ")"))
		(def F local blt_whole ((O Fs U V class)) wff (str "blt_follows O Fs -> (" (ahead "V" "mz") " -> " (ahead "U" "mz") ")"))
		(define (add-at F name from to)
			(let* ((row (λ (n f t) (str "(pNat " n " -> (" (ahead "V" f) " -> " (ahead "U" t) "))")))
					(F (add-theorem F (sym name "C") '((Fs U V n N class)) (str "n = N -> (" (row "n" (from "n") (to "n")) " <-> " (row "N" (from "N") (to "N")) ")") '(:steps (by congr)))))
				(add-theorem F (sym name "At") '((O Fs U V N class) (hN "xSet N")) (str name #" O Fs U V /\ (blt_follows O Fs /\ pNat N) -> (" (ahead "V" (from "N")) " -> " (ahead "U" (to "N")) ")")
					(named `(Lmpd ,(on 'anr 'anr) (!! opsUse n (La1i hN) (mpbid (Lsyl ,(sym name "C") anr) (Lsyl (!! eal n) (Lmpd ,(on 'anl 'anr 'anl) ,(on 'anl 'anl))))))))))
		(define (plain n) n)
		(define (more n) (str "(ms " n ")"))
		(define F (add-at F "blt_keeps" plain plain))
		(define F (add-at F "blt_closes" plain more))
		(define F (add-at F "blt_forks" more plain))

		# --1 record
		(define set-hyps '((hF "xSet F") (hE "xSet E") (hV "xSet V")))
		(define (add-step F name kind)
			(add-theorem F (sym "blt_step" name) `((O Fs U V F E class) ,@set-hyps) (str #"blv_record O U F E V /\ " kind " F -> blt_" name " O Fs U V")
				(named `(exp (!! iald n (exp (exp (Lsyl (!! blt_aheadStep p t s x r hF hE hV) (iand (iand ,(at 3 1) (Lsyl anl ,(up 3)))
					(iand anr (Lmpd ,(at 3 2) (Lsyl (!! eal n) (Lsyl anr ,(up 3))))))))))))))
		(define F (add-step F "keeps" "blt_plain"))
		(define F (add-step F "closes" "blt_endsOne"))
		(define F (add-step F "forks" "blt_beginsOne"))
		(theorem F blt_stepleads ((O Fs U V F E class) (hF "xSet F") (hE "xSet E") (hV "xSet V")) #"blv_record O U F E V /\ blt_opensOne F -> blt_leads O Fs U V"
			(named `(exp (exp (Lsyl (!! blt_aheadStep p t s x r hF hE hV) (iand (iand ,(at 2 1) (Lsyl anl ,(up 2))) (iand anr (Lsyl anr ,(up 2)))))))))

		# --Records one behind the other
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define suc-nat `(Lsyl pSuccNat ,(at 3 2)))
		(define (use name n-set nat h) `(Lsyl (,(sym "blt_" name "At") ,n-set) (iand ,h (iand ,(at 3 1) ,nat))))
		(define (in-order p) (named `(exp (!! iald n (exp (exp ,p))))))
		(theorem F blt_keepsKeeps ((O Fs U W V class)) #"blt_keeps O Fs U W /\ blt_keeps O Fs W V -> blt_keeps O Fs U V"
			(in-order `(Lmpd (Lmpd anr ,(use "keeps" S (at 3 2) (from 3 'anr))) ,(use "keeps" S (at 3 2) (from 3 'anl)))))
		(theorem F blt_keepsCloses ((O Fs U W V class)) #"blt_keeps O Fs U W /\ blt_closes O Fs W V -> blt_closes O Fs U V"
			(in-order `(Lmpd (Lmpd anr ,(use "closes" S (at 3 2) (from 3 'anr))) ,(use "keeps" suc-set suc-nat (from 3 'anl)))))
		(theorem F blt_forksCloses ((O Fs U W T V class)) #"blt_forks O Fs U W /\ (blt_closes O Fs W T /\ blt_closes O Fs T V) -> blt_closes O Fs U V"
			(in-order `(Lmpd (Lmpd (Lmpd anr ,(use "closes" S (at 3 2) (from 3 'anr 'anr))) ,(use "closes" suc-set suc-nat (from 3 'anr 'anl))) ,(use "forks" suc-set suc-nat (from 3 'anl)))))
		(theorem F blt_leadsCloses ((O Fs U W V class)) #"blt_leads O Fs U W /\ blt_closes O Fs W V -> blt_whole O Fs U V"
			(named `(exp (exp (Lmpd (Lmpd anr (Lsyl (blt_closesAt ,(num 0)) (iand ,(from 2 'anr) (iand ,(at 2 1) ,nat0)))) (Lmpd ,(at 2 1) ,(from 2 'anl)))))))
		(theorem F blt_wholeWhole ((O Fs U W V class)) #"blt_whole O Fs U W /\ blt_whole O Fs W V -> blt_whole O Fs U V"
			(named `(exp (exp (Lmpd (Lmpd anr (Lmpd ,(at 2 1) ,(from 2 'anr))) (Lmpd ,(at 2 1) ,(from 2 'anl)))))))
		(theorem F blt_keepsSelf ((O Fs U class)) "blt_keeps O Fs U U" (named '(a1i (!! ax_gen n (a1i Lid)))))
		(theorem F blt_wholeSelf ((O Fs U class)) "blt_whole O Fs U U" '(a1i Lid))
		(theorem F blt_startAhead ((O Fs A U V W X E class))
			#"(blt_whole O Fs A U /\ blt_leads O Fs U V) /\ ((blt_keeps O Fs V W /\ blt_closes O Fs W X) /\ blt_whole O Fs X E) -> blt_whole O Fs A E"
			(named `(Lsyl blt_wholeWhole (iand ,(on 'anl 'anl) (Lsyl blt_wholeWhole (iand (Lsyl blt_leadsCloses (iand ,(on 'anl 'anr) (Lsyl blt_keepsCloses ,(on 'anr 'anl)))) ,(on 'anr 'anr)))))))

		# --The records with their ops
		(define (put-set k) `(blt_leadSet ,(num k)))
		(define (step name k e-set rec) `(Lsyl (,(sym "blt_step" name) ,(put-set k) ,e-set ,S) (iand ,rec (Lsyl ,(kind-by k) ,same))))
		(define (step-up name k e-set rec) `(Lsyl (,(sym "blt_step" name) (blt_leadSet blm_addSet) ,e-set ,S) (iand ,rec ,(raised k same))))
		(theorem F blt_endCloses ((O P Fs G K class) (u v set)) "blv_end O P u blv_up G K v -> blt_closes O Fs u v"
			(named (lefts (list
				(el-ex '(a b e) (step-up "closes" 20 S (on 'anr 'anl)))
				(el-ex '(a c s e) (step-up "closes" 21 S (on 'anr 'anl)))
				(el-ex '(c) (step-up "closes" 22 (num 0) (on 'anr 'anr)))
				`(Lsyl ,(el-ex '(x y j a c d e m) (step "closes" 79 'blm_addSet (on 'anr 'anr 'anl))) anr)))))
		(theorem F blt_slotKeeps ((O Y L Fs class) (u s x v set)) "blv_slot O Y L u s x v -> blt_keeps O Fs u v"
			(named (lefts (list
				(el-ex '(a) (step "keeps" 86 (num 0) 'anr))
				(el-ex '(b d y z) `(Lsyl ,(lefts (list (step "keeps" 87 (num 0) 'anr) (step "keeps" 87 (num 0) 'anr))) anr))
				(el-ex '(s1 n e r p t) (step "keeps" 88 S (on 'anr 'anl 'anr)))))))

		# --Members of a relation of the records that say something of 2 cursors, the first and the last of NAMES
		(define (joined names) (apply str (map (λ (x) (str " " (symbol->string x))) names)))
		(define (big x) (sym (list->string (map (λ (c) (if (and (>= c #\a) (<= c #\z)) (- c 32) c)) (string->list (symbol->string x))))))
		(define (member names)
			(let ((n (map symbol->string names)))
				(if (= (length n) 3) (str "(pr (pr " (car n) " " (cadr n) ") " (caddr n) ")")
					(str "(pr (pr " (car n) " " (cadr n) ") (pr " (caddr n) " " (cadddr n) "))"))))
		(define (last-of xs) (car (reverse xs)))
		(define (halves sets own)
			(if (= (length sets) 3) `(xInjD (xSetP ,(car sets) ,(cadr sets)) ,(caddr sets) (xSetP ,S ,S) ,S ,own)
				`(xInjD (xSetP ,(car sets) ,(cadr sets)) (xSetP ,(caddr sets) ,(cadddr sets)) (xSetP ,S ,S) (xSetP ,S ,S) ,own)))
		(define (add-members F name kind names)
			(let* ((bigs (map big names)) (hyps (map (λ (x) (sym "h" (symbol->string x))) bigs)) (hyp-binders (zip (λ (h x) (list h (str "xSet " (symbol->string x)))) hyps bigs))
					(want (λ (names) (str "blt_" kind " O Fs " (symbol->string (car names)) " " (symbol->string (last-of names)))))
					(all (apply str (map (λ (x) (str "A. " (symbol->string x) " ")) names)))
					(row (λ (y) (str all "(" y " = " (member names) " -> " (want names) ")")))
					(cls (str name " O Fs")) (count (length names)) (member-c `(!! ,(sym name "C") ,@names))
					(pairs (λ (xs) (foldr (λ (x r) (if r (str "(" x #" /\ " r ")") x)) #false xs)))
					(equal (zip (λ (x X) (str (symbol->string x) " = " (symbol->string X))) names bigs))
					(eq-proof (foldr (λ (i r) (if r `(iand ,(at count i) ,r) (at count i))) #false (iota 1 1 (+ count 1))))
					(F (add-theorem F (sym name "WantC") `((O Fs ,(car names) ,(last-of names) ,(car bigs) ,(last-of bigs) class))
						(str (car equal) #" /\ " (last-of equal) " -> (" (want names) " <-> " (want bigs) ")") '(:steps (by congr))))
					(F (add-theorem F (sym name "MemberC") `((,@names ,@bigs class)) (str (pairs equal) " -> " (member bigs) " = " (member names)) '(:steps (by congr))))
					(F (add-theorem F (sym name "E") `((O Fs ,@bigs class) ,@hyp-binders) (str (member bigs) " e. " cls " -> " (want bigs))
						(named (let loop ((xs names) (hs hyps))
							(if (null? xs)
								`(mpbid (Lsyl ,(sym name "WantC") (iand ,(at count 1) ,(at count count))) (Lmpd (Lsyl ,(sym name "MemberC") ,eq-proof) ,(eals names `(Lsyl (!! ,(sym name "In") ,@names) ,(up count)))))
								`(!! opsUse ,(car xs) (La1i ,(car hs)) ,(loop (cdr xs) (cdr hs))))))))
					(own (halves hyps 'anr)))
				(add-theorem F (sym name "Made") `((O Fs ,@bigs class) (y set) ,@hyp-binders) (str (want bigs) #" /\ y = " (member bigs) " -> y ec. " cls)
					(named `(sylc sx_elEq anr (Lsyl (ax_mp ,(if (= count 3) `(xSetP (xSetP ,(car hyps) ,(cadr hyps)) ,(caddr hyps)) `(xSetP (xSetP ,(car hyps) ,(cadr hyps)) (xSetP ,(caddr hyps) ,(cadddr hyps))))
							(!! sx_abI y1 z1 ,member-c))
						,(ialds names `(exp (mpbid (Lsyl ,(sym name "WantC") (iand
								(Lsyl anl (xInjD ,(car hyps) ,(cadr hyps) ,S ,S (Lsyl anl ,own)))
								,(if (= count 3) `(Lsyl anr ,own) `(Lsyl anr (xInjD ,(caddr hyps) ,(cadddr hyps) ,S ,S (Lsyl anr ,own))))))
							,(from 1 'anl))))))))))
		(define (fine names kind) (str (apply str (map (λ (x) (str "A. " (symbol->string x) " ")) names)) "(y = " (member names) " -> blt_" kind " O Fs " (symbol->string (car names)) " " (symbol->string (last-of names)) ")"))
		(define four '(u g k v))
		(define three '(u m v))
		(def F local blt_closers ((O Fs class) (dummy y u g k v set)) class (str "{y | " (fine four "closes") "}"))
		(def F local blt_keepers ((O Fs class) (dummy y u m v set)) class (str "{y | " (fine three "keeps") "}"))
		(def F local blt_wholes ((O Fs class) (dummy y u m v set)) class (str "{y | " (fine three "whole") "}"))
		(define (add-in F name kind names)
			(let* ((all (apply str (map (λ (x) (str "A. " (symbol->string x) " ")) names)))
					(row (λ (y) (str all "(" y " = " (member names) " -> blt_" kind " O Fs " (symbol->string (car names)) " " (symbol->string (last-of names)) ")")))
					(F (add-theorem F (sym name "C") `((O Fs X class) (y set) (bound ,@names set)) (str "y = X -> ((" (row "y") ") <-> (" (row "X") "))") '(:steps (by congr)))))
				(add-theorem F (sym name "In") `((O Fs X class) (bound ,@names set)) (str "X e. " name " O Fs -> " (row "X")) (named `(!! sx_abE y1 z1 (!! ,(sym name "C") ,@names))))))
		(define F (add-members (add-in F "blt_closers" "closes" four) "blt_closers" "closes" four))
		(define F (add-members (add-in F "blt_keepers" "keeps" three) "blt_keepers" "keeps" three))
		(define F (add-members (add-in F "blt_wholes" "whole" three) "blt_wholes" "whole" three))

		# --An induction: the rule with its classes, what its rows say, and the proof of a row from what is known of i
		(define (made cls sets p eq) `(Lsyl (,(sym "blt_" cls "Made") ,@sets) (iand ,p ,eq)))
		(define (known cls sets p) `(Lsyl (,(sym "blt_" cls "E") ,@sets) (Lsyl (!! ble_inFine o1) (iand anr ,p))))
		(define (row names p) (el-ex names `(exp ,p)))
		(define (ruled F name rule params cls hyps proof)
			(let* ((ps (joined params)) (is (λ (i y) (str name "Row" ps " " i " " y)))
					(F (add-theorem F (sym name "RowC") `((,@params class) (i y j x set)) (str #"i = j /\ y = x -> (" (is "i" "y") " <-> " (is "j" "x") ")") '(:steps (by congr))))
					(F (add-theorem F (sym name "RowAt") `((,@params class) (i y set)) (str "iterEdge i y (" rule ps ") <-> " (is "i" "y"))
						(named `(!! relationAt i1 y1 (exp (Lsyl ,(sym name "RowC") (iand ,(eqs 'anl) ,(eqs 'anr))))))))
					(F (add-theorem F (sym name "RowFine") `((,@params Fs class) (i y set) (bound o1 set) ,@hyps) (str (is "i" "y") " -> A. o1 (o1 es. i -> o1 ec. blt_" cls " O Fs) -> y ec. blt_" cls " O Fs") (named proof))))
				(add-theorem F (sym name "All") `((,@params Fs Mm class) ,@hyps) (str "sx_ind (" rule ps ") Mm -> Mm e. blt_" cls " O Fs")
					(named `(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! ,(sym name "RowFine") o1 ,@(map car hyps)) (bi1i ,(sym name "RowAt")))))))))
		(define eq (on 'anl 'anr))
		(define (got . steps) (apply on (cons 'anl (cons 'anl steps))))

		# --Bodies of rank 1
		(def F local blt_bodyRow ((O P class) (i y set) (dummy u v w g k j x f r t set)) wff
			(flat #"E. u E. g E. k E. v (blv_end O P u blv_up g k v /\ y = blv_isBody u g k v) \/
			E. u E. g E. x E. f E. k E. v E. w E. r E. t ((((blv_isName x /\ blv_op P blv_up g x f r t) /\ blv_record O u r mz w) /\ blv_isBody w (yb_set g x t) k v e. i) /\
			y = blv_isBody u g (yb_let x f k) v) \/
			E. u E. g E. f E. k E. v E. w E. r (((blv_do blv_up g f r /\ blv_record O u r mz w) /\ blv_isBody w g k v e. i) /\ y = blv_isBody u g (yb_do f k) v) \/
			E. u E. g E. x E. k E. j E. v E. w E. t (((pr x (yb_bv u1) e. g /\
			blv_record O u (blv_put (pAdd blv_up (Tb1 (Tb1 u4))) mz mz x mz mz mz) mz w) /\ (blv_isBody w g k t e. i /\ blv_isBody t g j v e. i)) /\
			y = blv_isBody u g (yb_branch x k j) v)"))
		(theorem F blt_bodyRowC ((O P class) (i y j x set)) #"i = j /\ y = x -> (blt_bodyRow O P i y <-> blt_bodyRow O P j x)" (proof (by congr)))
		(theorem F blt_bodyRowAt ((O P class) (i y set)) "iterEdge i y (blv_bodyRule O P blv_up) <-> blt_bodyRow O P i y"
			(named `(!! relationAt i1 y1 (exp (Lsyl blt_bodyRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define all-sets (list S S S S))
		(define (plain-step k-by rec) `(Lsyl (blt_stepkeeps ,S ,(num 0) ,S) (iand ,rec ,k-by)))
		(theorem F blt_bodyRowFine ((O P Fs class) (i y set) (bound o1 set)) "blt_bodyRow O P i y -> A. o1 (o1 es. i -> o1 ec. blt_closers O Fs) -> y ec. blt_closers O Fs"
			(named (lefts (list
				(row '(u g k v) (made "closers" all-sets `(Lsyl blt_endCloses ,(got)) eq))
				(row '(u g x f k v w r t) (made "closers" (list S S (pS (num 5) S S S) S)
					`(Lsyl blt_keepsCloses (iand ,(plain-step `(Lsyl blt_opPlain ,(got 'anl 'anl 'anr)) (got 'anl 'anr)) ,(known "closers" (list S `(abp_setSet ,S (xSetP ,S ,S)) S S) (got 'anr)))) eq))
				(row '(u g f k v w r) (made "closers" (list S S (pS (num 6) S S) S)
					`(Lsyl blt_keepsCloses (iand ,(plain-step `(Lsyl blt_doPlain ,(got 'anl 'anl)) (got 'anl 'anr)) ,(known "closers" all-sets (got 'anr)))) eq))
				(row '(u g x k j v w t) (made "closers" (list S S (pS (num 7) S S S) S)
					`(Lsyl blt_forksCloses (iand ,(step-up "forks" 19 (num 0) (got 'anl 'anr)) (iand ,(known "closers" all-sets (got 'anr 'anl)) ,(known "closers" all-sets (got 'anr 'anr))))) eq))))))
		(theorem F blt_bodyAll ((O P Fs X class)) "sx_ind (blv_bodyRule O P blv_up) X -> X e. blt_closers O Fs"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! blt_bodyRowFine o1) (bi1i blt_bodyRowAt))))))
		(theorem F blt_blockWhole ((O P Fs B class) (u v set)) "blv_block O P blv_up u B v -> blt_whole O Fs u v"
			(named (el-ex '(s k e w) `(Lsyl blt_leadsCloses (iand ,(step "leads" 37 S (on 'anl 'anr 'anl)) (Lsyl (blt_closersE ,@all-sets) (Lsyl blt_bodyAll ,(on 'anr 'anr))))))))

		# --The blocks of both kinds
		(define set-set `(abp_setSet ,S (xSetP ,S ,(num 0))))
		(define blocks-proof (λ (whole)
			(lefts (list
				(row '(u) (made "wholes" (list S (num 0) S) '(La1i blt_wholeSelf) 'anl))
				(row '(u b d v w) (made "wholes" (list S set-set S) `(Lsyl blt_wholeWhole (iand (Lsyl ,whole ,(got 'anl 'anr)) ,(known "wholes" (list S S S) (got 'anr)))) eq))))))
		(def F local blt_blocksRow ((O P class) (i y set) (dummy u v w b d set)) wff
			(flat #"E. u y = pr (pr u mz) u \/
			E. u E. b E. d E. v E. w (((~ pr b mz e. d /\ blv_block O P blv_up u b w) /\ pr (pr w d) v e. i) /\ y = pr (pr u (yb_set d b mz)) v)"))
		(theorem F blt_blocksRowC ((O P class) (i y j x set)) #"i = j /\ y = x -> (blt_blocksRow O P i y <-> blt_blocksRow O P j x)" (proof (by congr)))
		(theorem F blt_blocksRowAt ((O P class) (i y set)) "iterEdge i y (blv_blocksRule O P blv_up) <-> blt_blocksRow O P i y"
			(named `(!! relationAt i1 y1 (exp (Lsyl blt_blocksRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F blt_blocksRowFine ((O P Fs class) (i y set) (bound o1 set)) "blt_blocksRow O P i y -> A. o1 (o1 es. i -> o1 ec. blt_wholes O Fs) -> y ec. blt_wholes O Fs"
			(named (blocks-proof 'blt_blockWhole)))
		(theorem F blt_blocksAll ((O P Fs X class)) "sx_ind (blv_blocksRule O P blv_up) X -> X e. blt_wholes O Fs"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! blt_blocksRowFine o1) (bi1i blt_blocksRowAt))))))
		(theorem F blt_blocksWhole ((O P N Fs U V class) (hU "xSet U") (hV "xSet V")) "blv_blocks O P blv_up N U V -> blt_whole O Fs U V"
			(named `(Lsyl ,(el-ex '(d) `(Lsyl (blt_wholesE hU ,S hV) (Lsyl blt_blocksAll anr))) anr)))

		# --Rank 2: the constants, and the lambdas of a group
		(def F local blt_slotsRow ((O Y L N class) (i y set) (dummy u v w s x set)) wff
			(flat #"E. u y = pr (pr u N) u \/
			E. u E. s E. v E. w E. x (((~ s = N /\ (pr s x e. L /\ blv_slot O Y L u s x w)) /\ pr (pr w (ms s)) v e. i) /\ y = pr (pr u s) v)"))
		(define next-of (λ (first) `(Lsyl blt_keepsKeeps (iand ,first ,(known "keepers" (list S suc-set S) (got 'anr))))))
		(define F (ruled F "blt_slots" "blv_slotsRule" '(O Y L N) "keepers" '((hN "xSet N"))
			(lefts (list
				(row '(u) (made "keepers" (list S 'hN S) '(La1i blt_keepsSelf) 'anl))
				(row '(u s v w x) (made "keepers" (list S S S) (next-of `(Lsyl blt_slotKeeps ,(got 'anl 'anr 'anr))) eq))))))
		(def F local blt_groupRow ((O C R X N Z class) (i y set) (dummy u v w j q b a m set)) wff
			(flat #"E. u y = pr (pr u Z) u \/
			E. u E. j E. v E. w E. q E. b E. a E. m (((~ j = Z /\ pr j (pr q b) e. R) /\ ((pr b a e. C /\ blv_count q m) /\
			(blv_record O u (blv_put (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) mz mz a X (ms j) m) N w /\ blv_zeros O u mz N))) /\ pr (pr w (ms j)) v e. i /\
			y = pr (pr u j) v)"))
		(define F (ruled F "blt_group" "blv_groupRule" '(O C R X N Z) "keepers" '((hN "xSet N") (hZ "xSet Z"))
			(lefts (list
				(row '(u) (made "keepers" (list S 'hZ S) '(La1i blt_keepsSelf) 'anl))
				(row '(u j v w q b a m) (made "keepers" (list S S S) (next-of (step "keeps" 95 'hN (got 'anl 'anr 'anr 'anl))) eq))))))

		# --The ops and the bodies of rank 2
		(theorem F blt_lispOpKeeps ((O C L Fs class) (n u f v set)) "blv_lispOp O C L n u f v -> blt_keeps O Fs u v"
			(named (lefts (list
				(el-ex '(c s) (step "keeps" 90 (num 0) (on 'anr 'anr)))
				(el-ex '(g i j) (step "keeps" 91 S (on 'anr 'anl)))
				(el-ex '(x) (step "keeps" 92 (num 0) 'anr))
				(el-ex '(q b g a m) (step "keeps" 93 S (on 'anr 'anr 'anl)))
				(el-ex '(r g m w) `(Lsyl blt_keepsKeeps (iand ,(step "keeps" 94 S (on 'anr 'anl 'anr 'anl))
					(Lsyl (blt_keepersE ,S ,(num 0) ,S) (Lsyl (blt_groupAll ,suc-set ,S) ,(on 'anr 'anr))))))
				(el-ex '(g x) (step "keeps" 100 S (on 'anr 'anl)))
				(el-ex '(b x a e) (step "keeps" 96 'blm_addSet (on 'anr 'anr 'anl)))))))
		(def F local blt_codeRow ((O C L class) (i y set) (dummy u v w n k j x f l e set)) wff
			(flat #"E. u E. n E. f E. k E. v E. w ((blv_lispOp O C L n u f w /\ blv_isCode w (ms n) k v e. i) /\ y = blv_isCode u n (yb_let n f k) v) \/
			E. u E. n E. x E. k E. j E. v E. w E. e ((blv_record O u (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x mz mz mz) mz w /\
			(blv_isCode w n k e e. i /\ blv_isCode e n j v e. i)) /\ y = blv_isCode u n (yb_branch x k j) v) \/
			E. u E. n E. k E. x E. v (blv_record O u (blv_put (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz k x mz mz) mz v /\ y = blv_isCode u n (ll_return k x) v) \/
			E. u E. n E. x E. l E. k E. e E. v ((blv_record O u (blv_put (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x k mz e) (pAdd e n) v /\
			(blv_args O u e l /\ blv_zeros O u e n)) /\ y = blv_isCode u n (ll_apply x l k) v)"))
		(define F (ruled F "blt_code" "blv_codeRule" '(O C L) "closers" '()
			(lefts (list
				(row '(u n f k v w) (made "closers" (list S S (pS (num 5) S S S) S)
					`(Lsyl blt_keepsCloses (iand (Lsyl blt_lispOpKeeps ,(got 'anl)) ,(known "closers" (list S suc-set S S) (got 'anr)))) eq))
				(row '(u n x k j v w e) (made "closers" (list S S (pS (num 7) S S S) S)
					`(Lsyl blt_forksCloses (iand ,(step "forks" 97 (num 0) (got 'anl)) (iand ,(known "closers" all-sets (got 'anr 'anl)) ,(known "closers" all-sets (got 'anr 'anr))))) eq))
				(row '(u n k x v) (made "closers" (list S S (pS (num 13) S S) S) (step "closes" 98 (num 0) (got)) eq))
				(row '(u n x l k e v) (made "closers" (list S S (pS (num 14) S S S) S) (step "closes" 99 'blm_addSet (got 'anl)) eq))))))
		(define (body n-set p) `(Lsyl (blt_closersE ,S ,n-set ,S ,S) (Lsyl blt_codeAll ,p)))
		(theorem F blt_codeBlockWhole ((O W C L Fs B class) (u v set)) "blv_codeBlock O W C L u B v -> blt_whole O Fs u v"
			(named (el-ex '(a k w) `(Lsyl ,(lefts (list
				`(Lsyl blt_leadsCloses (iand ,(step "leads" 84 (num 0) (on 'anl 'anr)) ,(body (num 2) 'anr)))
				(el-ex '(e) `(Lsyl blt_leadsCloses (iand ,(step "leads" 85 S (on 'anl 'anr 'anl)) ,(body 'blm_addSet 'anr)))))) anr))))
		(def F local blt_codeBlocksRow ((O W C L class) (i y set) (dummy u v w b d set)) wff
			(flat #"E. u y = pr (pr u mz) u \/
			E. u E. b E. d E. v E. w (((~ pr b mz e. d /\ blv_codeBlock O W C L u b w) /\ pr (pr w d) v e. i) /\ y = pr (pr u (yb_set d b mz)) v)"))
		(define F (ruled F "blt_codeBlocks" "blv_codeBlocksRule" '(O W C L) "wholes" '() (blocks-proof 'blt_codeBlockWhole)))

		# --The whole: from octet 40 to the end
		(theorem F blt_wholeToC ((O Fs U K T D class)) "T = D -> (blt_whole O Fs U (blv_at K T) <-> blt_whole O Fs U (blv_at K D))" (proof (by congr)))
		(theorem F blt_spelledWhole ((O K W Fs class) (bound t set) (hK "xSet K")) "blv_spellsLisp O K W -> E. t blt_whole O Fs (blv_at u40 mz) (blv_at K t)"
			(let* ((end-set `(xSetP hK ,S)) (last `(Lsyl (blt_wholesE ,S ,S ,end-set) (Lsyl blt_codeBlocksAll ,(on 'anr 'anr))))
					(all `(Lsyl blt_startAhead (iand
						(iand (Lsyl (blt_blocksWhole ,(pS (num 64) (num 0)) ,S) ,(on 'anl 'anr 'anl)) ,(step "leads" 83 (num 0) (on 'anl 'anr 'anr)))
						(iand (iand (Lsyl (blt_keepersE ,S ,(num 0) ,S) (Lsyl (blt_slotsAll ,S) ,(on 'anr 'anl 'anl))) ,(step "closes" 89 (num 0) (on 'anr 'anl 'anr))) ,last)))))
				(named (el-ex '(n t1 p s y c l u v w x b d) `(!! xPut t ,S (mpbird (Lsyl blt_wholeToC anr) (Lsyl ,all anl)))))))
		(theorem F blt_placeC ((Fs P Q R class)) "P = Q -> (pr P R e. Fs <-> pr Q R e. Fs)" (proof (by congr)))
		(define ends-there "A. s (pr K s e. Fs -> s = mz)")
		(def F local blt_endsAll ((Fs K class) (dummy s set)) wff ends-there)
		(theorem F blt_endAhead ((Fs K T class) (hK "xSet K")) "blt_endsAll Fs K -> blt_ahead Fs (blv_at K T) mz"
			(named `(!! iald p (!! iald t (!! iald s (exp (mpbird (Lsyl blt_listC (Lmpd
				(mpbird (Lsyl blt_placeC (Lsyl (xFst hK ,S) ,(on 'anr 'anl))) ,(on 'anr 'anr 'anr)) (Lsyl (!! eal s) anl))) (La1i blt_readyNone))))))))
		(theorem F pub blt_lispReady ((O K W Fs R class) (bound s set) (hK "xSet K") (hR "xSet R"))
			(str #"(blv_spellsLisp O K W /\ (blt_follows O Fs /\ " ends-there #")) /\ pr u40 R e. Fs -> blt_ready R mz")
			(named `(Lsyl (blt_aheadAt ,(num 64) ,(num 0) hR) (iand
				(!! opsUse t (Lsyl (!! blt_spelledWhole t hK) ,(on 'anl 'anl)) (Lmpd (Lsyl (blt_endAhead hK),(on 'anl 'anl 'anr 'anr)) (Lmpd ,(on 'anl 'anl 'anr 'anl) anr)))
				(iand ,same (iand (La1i ,(bkM-nat 64)) anr))))))
		(theorem F pub blt_lispOnTop ((O K W Fs R class) (bound s set) (hK "xSet K") (hR "xSet R"))
			(str #"(blv_spellsLisp O K W /\ (blt_follows O Fs /\ " ends-there #")) /\ pr u40 R e. Fs -> blt_onTop blt_weights R")
			'(Lsyl anr (!! blt_lispReady s hK hR)))
	))
