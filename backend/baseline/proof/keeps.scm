# A row that leaves the names of rank 2 as they are is one for all that is known, whatever that is: before the first body, and between 2 of them, the loop knows no names
(define-library (backend baseline proof keeps)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) field)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof objects) add-public)
		(only (backend baseline proof ranks) row-classes lift-text before-text after-text goes without)
		(prefix (only (backend baseline proof ranks) F) backend/baseline/proof/ranks:))
	(export F fits-text)
	(begin
		(define F (unit "backend/baseline/proof/keeps"))
		(import-unit F backend/baseline/proof/ranks:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# --What such a row may take from the memory: its names, that there is room, and that the first 2 types are `any`
		(define (fits-text n x) (str "(~ paLT blc_names (ms (ms " n #")) /\ (pr mz blc_any_type e. " x #" /\ pr u1 blc_any_type e. " x "))"))
		(define (names n x) (str "(blr_lispBook M A " n " " x #" /\ " (fits-text n x) ")"))
		# and what holds of them in 2 memories, of whatever names
		(define (both n x) (str "(blr_lispBook M A " n " " x #" /\ blr_lispBook N A " n " " x ")"))
		(define kept (str "E. n E. x " (both "n" "x")))
		(def F local blr_keptNames ((M N A class) (dummy n x set)) wff kept)
		(theorem F blr_sameNamesSet ((M N A class) (bound n x set)) (str (both "n" "x") " -> blr_keptNames M N A") (named (ex '(n x) 'Lid)))
		(theorem F blr_sameNamesC ((M N A Nn Xn class) (n x set))
			(str #"n = Nn /\ x = Xn -> ((" (both "n" "x") " -> blr_keptNames M N A) <-> (" (both "Nn" "Xn") " -> blr_keptNames M N A))") (proof (by congr)))
		(theorem F blr_sameNamesOf ((M N A Nn Xn class) (hNn "xSet Nn") (hXn "xSet Xn")) (str (both "Nn" "Xn") " -> blr_keptNames M N A")
			(named `(ax_mp tru ,(wits '((n hNn) (x hXn)) `(mpbid (Lsyl blr_sameNamesC (iand anlr anr)) (La1i (!! blr_sameNamesSet n x)))))))
		(theorem F blr_keptNamesOut ((M N A class) (bound n x set)) (str "blr_keptNames M N A -> " kept) 'Lid)
		(theorem F blr_sameNames ((M N A Nn Xn class) (bound n x set) (hNn "xSet Nn") (hXn "xSet Xn")) (str (both "Nn" "Xn") " -> " kept)
			`(Lsyl (!! blr_keptNamesOut n x) (blr_sameNamesOf hNn hXn)))
		# --Their words end below the next field
		(define (at-field name) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) (La1i ,(bkM-nat (field name))))))
		(theorem F blr_roomTypes ((A B C O S K class))
			#"bls_order A B C O S /\ (pNat K /\ ~ paLT blc_names K) -> blm_less (blm_span (pAdd A blf_types) (pAdd (pAdd A blf_types) (pMul u8 K))) (blm_span (pAdd A blf_types) (pAdd A blf_places))"
			(let ((nats '(iand (Lsyl bls_natA anl) anrl)) (types (at-field "types")))
				`(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand (iand ,types (Lsyl blr_endNat ,nats)) (iand ,types ,(at-field "places")))
					(iand (Lsyl ordIrrefl ,types) (Lsyl blr_endBelow (iand ,nats anrr))))))))

		# --The lift
		(define ranked "(blr_lispRanked A)")
		(define own "(blr_lispNames A)")
		(define classes (without '(Ev Eh Y Yn) row-classes))
		(define each-text (str "A. n A. x (" (names "n" "x") " -> " (lift-text own "(blr_lispLater A)" "(pr n x)" "(pr n x)") ")"))
		(define each (str "blr_liftEach" (foldr (λ (c r) (str " " (symbol->string c) r)) " b" classes)))
		(define F
			(put F 'decls (cons (list 'def 'blr_liftEach 'pub (def-text 'blr_liftEach `((,@classes class) (b set) (dummy n x set)) 'wff each-text) #false) (get F 'decls '()))))
		(define F (add-theorem F 'blr_liftEachAll `((,@classes class) (b set) (bound n x set)) (str each " -> " each-text) (named 'Lid)))
		(define F (add-public F 'blr_liftEachOf `((,@classes class) (b set) (bound n x set)) (str each-text " -> " each) (named 'Lid)))

		# --The loop goes on: in the context ((what was known /\ the names) /\ it goes on)
		(define before (before-text ranked "Y"))
		(define known (str #"(pr blr_lispKey (pr Nn Xn) e. Y /\ " (names "Nn" "Xn") ")"))
		(define F
			(add-theorem F 'blr_staysGoes
				`((,@(append (without '(Ev Eh Yn Kt Bl) row-classes) '(Nn Xn)) class) (b set) (bound m n x set) (hM "xSet M") (hY "xSet Y") (hNn "xSet Nn") (hXn "xSet Xn"))
				(str "((" before #" /\ " known #") /\ " (goes ranked "(blr_lispGrows A)" "Y" "Y") ") -> " (after-text own "(blr_lispLater A)" "(pr Nn Xn)" "(pr Nn Xn)" "m"))
				(let* ((kept (on 'anr 'anl 'anr 'anl)) (there (on 'anl 'anl 'anr)) (stays (on 'anr 'anr 'anr)) (row `(Lsyl (blr_lispLaterOut hM xSetS (xSetP hNn hXn)) ,(snd kept)))
						(was `(Lsyl (Lsyl anl (!! blr_rankOut n x hM hY)) ,(on 'anl 'anl 'anl 'anr 'anl 'anr 'anl))) (firm `(iand ,was ,(fst row)))
						(book `(Lsyl (!! blr_lispKnows n x xSetS hNn hXn) ,(fst stays))))
					(named `(exp (Lmpd
						(iand (iand ,(on 'anr 'anl 'anl) (iand (iand ,(fst kept) (Lsyl (blr_lispGrowsIn hM xSetS hY) (iand (Lsyl (blr_firmGrown hM hY) ,firm) ,(snd row)))) ,(on 'anr 'anl 'anr 'anr)))
							(iand ,(on 'anr 'anr 'anl) (iand
								(Lsyl (blr_rankIn xSetS hY hNn hXn) (iand (Lsyl (blr_firmRanked hM xSetS hY) ,firm)
									(iand ,(fst there) (iand ,book ,(pth there 'anr 'anr)))))
								,(snd stays))))
						(Lsyl (!! eal m) (Lsyl (!! blr_liftGoesAll m) anlr))))))))

		# in the context ((for all names /\ (what was known /\ it goes on)) /\ the names)
		(define F
			(add-public F 'blr_liftStays `((,@classes Y class) (b set) (hM "xSet M") (hY "xSet Y")) (str each " -> " (lift-text ranked "(blr_lispGrows A)" "Y" "Y"))
				(let* ((given (on 'anl 'anr 'anl)) (in (λ steps (pth (apply pth (cons given '(anr anl))) 'anl))) (coming (pth given 'anr 'anl)) (names-now (on 'anr 'anr))
						(own-lift `(Lmpd ,names-now (Lsyl (!! eal x) (Lsyl (!! eal n) (Lsyl (!! blr_liftEachAll n x) ,(on 'anl 'anl))))))
						(says `(Lmpd ,(fst names-now) (Lsyl (!! blr_lispSays k z) (La1i (iani hM (iani (iani xSetS xSetS) (xSetP xSetS xSetS))))))))
					(named `(Lsyl blr_liftIn (exp (Lmpd
						(Lsyl (Lsyl anr (!! blr_rankOut n x hM hY)) ,(on 'anr 'anl 'anr 'anl 'anr 'anl))
						(!! opsElim n (!! opsElim x (exp (Lsyl blr_liftOut (iand ,own-lift (iand
							(iand ,(fst given) (iand (iand ,(fst coming) (iand ,says ,(pth coming 'anr 'anr))) ,(pth given 'anr 'anr)))
							(Lsyl (!! blr_liftGoesOf m) (!! iald m (Lsyl (!! blr_staysGoes m k z hM hY xSetS xSetS) (iand (iand ,given anr) ,(on 'anl 'anr 'anr))))))))))))))))))
	))
