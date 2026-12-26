# The rows that work through a list, both halves: what the machine makes of the item at work is the turn that the meaning of the whole list wants of the lifted items
(define-library (backend baseline proof rounds)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof objects) add-public)
		(prefix (only (backend baseline proof passes) F) backend/baseline/proof/passes:)
		(prefix (only (backend baseline proof calms) F) backend/baseline/proof/calms:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/rounds"))
		(import-unit F backend/baseline/proof/passes:F)
		(import-unit F backend/baseline/proof/calms:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (hyp v) (string->symbol (str "h" (symbol->string v))))
		(define (sets-of vs) (map (λ (v) (list (hyp v) (str "xSet " (symbol->string v)))) vs))
		(define small #" /\ paLT ")
		(define (number v) (str "(pNat " v small v " " (number-text (expt 2 40)) ")"))
		(define (name v) (str "bls_isName " v))
		(define lift-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Lo X Is Y Un Rn P L R N))
		(define lift-vars '(M A B C O G Z Is Y Un))

		# An item is (FIELDS E X), with the fields of `blt_put`, and MADE are the texts of the pushed ones
		(define (with fields e x) (str "(blt_with (blt_put " fields ") " e " " x ")"))
		(define (listed items) (foldr (λ (i r) (str "(pr " i " " r ")")) "Is" items))
		(define (constant x v) (with (str "blc_any_const u40 " x " mz mz mz " v) "mz" "mz"))
		(define again (λ (fields) (with fields "Kn" "(blt_later X)")))
		(define (recounts fields e items) (str "blr_recounts Lo Un (pr " (with fields e "X") " Is) " (listed items)))
		(define (lift row fields e items steps)
			(str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs (blr_lispPlaces A) (blr_lispRanked A) (blr_lispGrows A) Lo (blt_put " fields ") " e " X Is Y Un " (listed items) " Y Rn "
				(number-text steps) " mz bln_" (mm0-name row) " P L R N b"))

		# The row for the item FIELDS of the names VARS, of which GIVEN holds; TURN and DONE are (GIVEN ITEMS STEPS PROOF), where the proof brings what is given into the form of the machine's half,
		# in ((GIVEN /\ the state) /\ (the given of the turn /\ the count of the items))
		(define quiet `(Lsyl blr_lispQuiet ,(on 'anl 'anr)))
		(define (row F called row-name fields vars given word turn done)
			(define all-vars (append '(Kn) (append word vars)))
			(define turn-text (str "(" (car turn) #" /\ " (recounts fields "(ms Kn)" (cadr turn)) " -> " (lift row-name fields "(ms Kn)" (cadr turn) (caddr turn)) ")"))
			(define done-text (str "(" (recounts fields "mz" (cadr done)) " -> " (lift row-name fields "mz" (cadr done) (caddr done)) ")"))
			(define (from half vars counted)
				`(exp (Lsyl (,(list-ref half 3) ,@(map hyp lift-vars) ,@(map hyp vars)) (iand ,(list-ref half 4) (iand ,quiet ,counted)))))
			(add-public F called `((,@lift-classes ,@all-vars class) (b set) ,@(sets-of (append lift-vars all-vars)))
				(str given #" /\ (bls_order A B C O S /\ blr_loStays A B C S Nb Lo) -> " turn-text #" /\ " done-text)
				`(iand ,(from turn all-vars (on 'anr 'anr)) ,(from done vars 'anr))))
		(define given (on 'anl 'anl))
		(define nat-k (on 'anr 'anl))

		(define (fill-of v) (str "blc_op_fill mz mz mz mz Dv " v))
		(define F (row F 'blz_fillRow "row-fill" (fill-of "Vv") '(Dv Vv) (str "(" (name "Dv") #" /\ " (number "Vv") ")") '(Wv)
			(list (str #"(pNat Kn /\ (pr mz Wv e. X /\ " (name "Wv") "))")
				(list (constant "Dv" "Vv") (with "blc_op_set mz mz u1 Dv (pAdd (Tb1 u1) Wv) mz" "mz" "mz") (again (fill-of "(pAdd u1 Vv)"))) 171 'blr_fillTurn
				`(iand ,(on 'anr 'anl 'anl) (iand ,(on 'anr 'anl 'anr 'anl) (iand ,(on 'anr 'anl 'anr 'anr) ,given))))
			(list #false '() 9 'blr_fillDone given)))

		(define (load-of v) (str "blc_op_load_names mz mz mz mz Dv " v))
		(define F (row F 'blz_loadRow "row-load-names" (load-of "Vv") '(Dv Vv) (str "(" (name "Dv") #" /\ " (number "Vv") ")") '()
			(list "pNat Kn"
				(list (constant "Dv" "Vv") (with "blc_op_get mz (pAdd (Tb1 u1) Vv) u1 Dv mz mz" "mz" "mz") (again (load-of "(pAdd u1 Vv)"))) 135 'blr_loadTurn `(iand ,nat-k ,given))
			(list #false '() 9 'blr_loadDone given)))

		(define (out-of o) (str "blc_op_outwards mz Zv " o " Cv Xv mz"))
		(define read-out (with "blc_op_get mz Zv Ov Xv mz mz" "mz" "mz"))
		(define out-given `(iand ,(on 'anl 'anl 'anl 'anl) (iand ,(on 'anl 'anl 'anl 'anr 'anl) (iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anl 'anl 'anr 'anr)))))
		(define F (row F 'blz_outRow "row-outwards" (out-of "Ov") '(Zv Ov Cv Xv) (str "((" (name "Zv") #" /\ (" (name "Ov") #" /\ " (name "Xv") #")) /\ " (number "Cv") ")") '()
			(list "pNat Kn" (list (constant "Xv" "mz") read-out (again (out-of "Zv"))) 136 'blr_outwardsTurn `(iand ,nat-k ,out-given))
			(list #false (list (constant "Xv" "(pAdd u1 Cv)") read-out) 82 'blr_outwardsDone out-given)))

		(define (words-of v) (str "blc_op_put_words mz mz mz mz mz " v))
		(define F (row F 'blz_storeRow "row-put-words" (words-of "Vv") '(Vv) (number "Vv") '(Wv)
			(list #"(pNat Kn /\ (pr mz Wv e. X /\ yb_bits u40 Wv))"
				(list (constant "(Tb1 u1)" "Vv") (constant "u4" "Wv") (with "blc_op_put_octets u8 mz u1 (Tb1 u1) u4 mz" "mz" "mz") (again (words-of "(pAdd u8 Vv)"))) 180 'blr_wordsTurn
				`(iand ,(on 'anr 'anl 'anl) (iand ,(on 'anr 'anl 'anr 'anl) (iand ,(on 'anr 'anl 'anr 'anr) ,given))))
			(list #false '() 9 'blr_wordsDone given)))
	))
