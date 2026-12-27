# How the theorem of a row of rank 2 gives its lift, for any `Lo` that has what the row asks for: `row-lift`, and `named-lifts` for the rows that are about their own names
(define-library (backend baseline proof lisprows)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof code) baseline-code)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof fixed) row-is)
		(only (backend baseline proof rowtexts) named-in)
		(only (backend baseline proof lifting) heads most)
		(only (backend baseline proof lisplifting) lisp-lift lisp-lifted)
		(prefix (only (backend baseline proof lisplifting) F) backend/baseline/proof/lisplifting:)
		(prefix (only (backend baseline proof typelists) F) backend/baseline/proof/typelists:))
	(export F row-lift named-lifts whole-of asks below few any ends places)
	(begin
		(define F (unit "backend/baseline/proof/lisprows"))
		(import-unit F backend/baseline/proof/lisplifting:F)
		(import-unit F backend/baseline/proof/typelists:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (sym . ts) (string->symbol (apply str ts)))
		(define few (number-text (- (offset "blc_names") 10)))
		(define any "blc_any_type")
		(define ends '(hB hC hO hG hZ))
		(define places "(blr_lispPlaces A)")
		(define ranked "(blr_lispRanked A)")
		(define (below x k) (str "(pNat " x #" /\ paLT " x " " k ")"))

		# --The item of an op with FIELDS, each (TEXT . SET), its `E` words and the items behind; and what the row asks of `Lo` where this item is at work
		(define (item-of op fields) (str "(blt_put blc_" (mm0-name op) (foldr (λ (f r) (str " " (car f) r)) "" fields) ")"))
		(define (whole-of op fields count) (str "(pr (blt_with " (item-of op fields) " " count " X) Is)"))
		(define (asks op fields count text) (str "(pr M (pr Un " (whole-of op fields count) ") e. Lo -> " text ")"))

		# F with the theorem NAME, that GIVEN gives the lift of the item to JS and THEN: STEPS is the text of the steps, FITS proves from GIVEN that they are few enough
		# where `E` is a number, or for the ops from `fill` on just that they are at most 1024, and MACHINE proves the lift of the row for each `r`
		(define all-classes `(,@(filter (λ (x) (not (memq x '(Dp Ev Eh)))) heads) E X Is Y Un P L R N Nn Fn An Bv Cv Dv Vv Kn Kp Hv Rv Wv Xt Nv Nm Bc Sh Be Lv Le Sl))
		(define all-sets '(M A B C O G Z E X Is Y Un Nn Fn An Bv Cv Dv Vv Kn Kp Hv Wv Xt Nv Nm Bc Lv))
		(define (hyp x) (sym "h" (symbol->string x)))
		(define (not-below a b) (if (= a b) `(ordIrrefl ,(bkM-nat a)) `(sxrLtAsym ,(bkM-nat b) ,(bkM-lt b a))))
		(define (row-lift F name opfields count block grown bound given js then steps fits machine)
			(let* ((text (str given " -> " (lisp-lifted places ranked grown (item-of op fields) count js then)))
					(k (offset (str "blc_" op))) (rest-set (apply pS (map cdr fields))) (fill (offset "blc_op-fill"))
					# FITS is for `E` words, or for no word where the item comes again with 1 word less
					(fits (if (< k fill) `(bpl_fitsLow ,(num k) ,rest-set ,(bkM-lt k fill) ,fits) `(bpl_fitsFlat ,(num k) ,rest-set ,(not-below k fill) ,fits))))
				(add-theorem F name `((,@(named-in text all-classes) class) (b set) (bound ,@bound r o q g g1 j set)
						,@(map (λ (v) (list (hyp v) (str "xSet " (symbol->string v)))) (named-in text all-sets)))
					text
					`(Lsyl (!! bpl_made r o q g g1 j hM ,(num k) ,(apply pS (map cdr fields)) (xSetN ,(bkM-nat (cadr (assoc block baseline-code)))))
						(iand (iand ,(row-is k) ,fits) (!! iald r ,machine))))))
		(define (fits-text e kt) (str "(pNat " kt #" /\ ~ paLT (pAdd (pMul u80 " e ") u400) " kt ")"))

		# --The rows that are about their own names
		(theorem F bpl_roomHere ((N class)) (str #"pNat N /\ paLT N " few " -> ~ paLT blc_names (ms (ms N))") (proof (by lia :cert ((0 1)))))
		(theorem F bpl_roomNext ((N class)) (str #"pNat N /\ paLT N " few " -> ~ paLT blc_names (ms (ms (pAdd u1 N)))") (proof (by lia :cert ((0 1)))))
		(define known "pr blr_lispKey (pr Nn Xt) e. Y")
		(define next "(pAdd u1 Nn)")
		(define (typed w) (str "(blr_lispTyped Xt (pAdd u2 Nn) " w ")"))
		(define nat-next 'blm_addSet)
		# each row is (NAME OP FIELDS COUNT GIVEN JS NEXT STEPS FACTS THEOREM SETS LOW): NEXT is #false where the names stay, or the text and the set of the new type; FACTS is
		# #false where the steps are few for the `COUNT` alone, or a text with its proof; LOW is the path in GIVEN to that the names are few
		(define (named-lifts F rows) (fold (λ (F row)
			(apply (λ (name op fields count given js next-type steps facts thm sets low)
				(define steps-name (sym "bpl_steps" name))
				(define F1
					(add-theorem F steps-name `((,@(if facts '(E Nn Vv) (list (string->symbol count))) class)) (str (if facts (car facts) (str "pNat " count)) " -> " (fits-text count steps)) '(:steps (by lia))))
				(define few-now (apply on (cons 'anr low)))
				(define then (if next-type (str "(pr " next " " (typed (car next-type)) ")") "(pr Nn Xt)"))
				(define sets-then
					(if next-type (list nat-next `(blz_typedSet hXt blm_addSet ,(cdr next-type))) '(hNn hXt)))
				(row-lift F1 (sym "bpl_lift" name) op fields count (str "row-" (list->string (cdr (cdr (cdr (string->list op))))))
					"(blr_lispGrows A)" '() (str known #" /\ (" given ")") js (str "(yb_set Y blr_lispKey " then ")") steps
					(if facts `(a1d (Lsyl ,steps-name ,(cadr facts))) `(La1i ,steps-name))
					`(Lmpd (Lsyl (,thm ,@sets ,@ends) anr)
						(Lsyl (blr_liftNames hM hY hNn hXt ,@sets-then)
							(iand anl (iand (a1d (Lsyl ,(if next-type 'bpl_roomNext 'bpl_roomHere) ,few-now)) (La1i ,(if next-type 'blr_lowsTyped 'Lid))))))))
				row))
			F rows))
	))
