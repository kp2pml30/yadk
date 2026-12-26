# What the reader's arena holds between 2 items of `next-item`: the constants and their slots, what waits, and what a datum may change
(define-library (frontend lisp reader proof holds)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof blocks) mm0-name)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:)
		(prefix (only (frontend lisp reader proof puts) F) frontend/lisp/reader/proof/puts:)
		(prefix (only (frontend lisp reader proof names) F) frontend/lisp/reader/proof/names:)
		(prefix (only (frontend lisp reader proof firsts) F) frontend/lisp/reader/proof/firsts:)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/holds"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/lisp/reader/proof/puts:F)
		(import-unit F frontend/lisp/reader/proof/names:F)
		(import-unit F frontend/lisp/reader/proof/firsts:F)
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define str string-append)
		(define (all-of xs) (if (null? (cdr xs)) (car xs) (str "(" (car xs) #" /\ " (all-of (cdr xs)) ")")))

		# -- Fields
		(def F lrc_field ((M A K X class)) wff "mem_raw_loadRel M (pAdd A K) u8 X")
		(define (field f x) (str "lrc_field M A blf_reader_" (mm0-name f) " " x))
		(def F lrc_symbol ((A Q W class)) class "pAdd (lrc_symbols A Q) (pMul blc_size_symbol W)")
		(def F lrc_isSymbol ((A Q W class)) wff #"pNat W /\ ~ paLT (lrc_undones A Q) (lrc_symbol A Q (ms W))")

		# -- The program, and the arena up to its end Z
		(def F lrc_ends ((M A Q Z class)) wff (str (field "out-end" "Z") #" /\ (pNat Z /\ ~ paLT Z (lrc_out A Q))"))
		(def F lrc_room ((M A Z class) (dummy k set)) wff #"E. k (pAdd A k = Z /\ blm_area M A k)")
		(define rows '("expression" "operands" "choice" "second" "let" "forms" "define" "rest-of" "body-of" "leave" "end" "datum" "element" "pair" "fill-in"))
		(def F lrc_row ((M L A I B class)) wff "lrc_field M (pAdd A blf_reader_rows) (pMul u8 I) (blm_word L B)")
		(define numbers '("mz" "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "(Tb0 (Tb1 u1))" "(Tb1 (Tb1 u1))" "u8" "(Tb1 u4)" "(Tb0 (Tb1 u2))" "(Tb1 (Tb1 u2))" "(Tb0 (Tb0 (Tb1 u1)))" "(Tb1 (Tb0 (Tb1 u1)))" "(Tb0 (Tb1 (Tb1 u1)))"))
		(def F lrc_rows ((M L A class)) wff
			(flat (all-of (zip (λ (i b) (str "lrc_row M L A " i " bln_row_" (mm0-name b))) numbers rows))))
		(def F lrc_ready ((P L M A Q N class) (dummy z set)) wff
			#"((((yb_layout P L /\ blb_has P) /\ pNat N) /\ (pNat Q /\ paLT Q blc_most_text)) /\ lrc_rows M L A) /\ E. z (lrc_ends M A Q z /\ lrc_room M A z)")

		# -- What stays as it is: the starts and ends of the parts, and the text, which lies apart from the arena
		(def F lrc_fields ((M A Q class)) wff
			(str (field "symbols" "(lrc_symbols A Q)") #" /\ ((" (field "todos" "(lrc_todos A Q)") #" /\ " (field "todo-end" "(lrc_consts_at A Q)") #") /\ ("
				(field "consts" "(lrc_consts_at A Q)") #" /\ " (field "const-end" "(lrc_out A Q)") "))"))
		(def F lrc_octets ((M X Q T class) (dummy i b c set)) wff #"A. i A. b A. c (pr i c e. T /\ b = pAdd X i -> (pNat i /\ paLT i Q) /\ bytes_at M b c)")
		(def F lrc_text ((M A Q T class) (dummy x z set)) wff
			(str "E. x E. z (((" (field "text" "x") #" /\ blm_area M x Q) /\ lrc_ends M A Q z) /\ ((~ paLT A (pAdd x Q) \/ ~ paLT x z) /\ lrc_octets M x Q T))"))
		(def F lrc_plain ((Y class) (dummy v d set)) wff #"A. v A. d (lrn_symbol Y v d /\ (paLT v blc_first_hash \/ paLT blc_last_hash v) -> lt_free d)")
		(def F lrc_words ((Y class)) wff #"((lrt_once Y /\ lrt_sole Y) /\ (lrc_knows Y /\ lrn_owns Y)) /\ lrc_plain Y")

		# -- The constants G in the slots below S, up to the cursor U: J is the number of their instructions and list words
		(def F lrc_slotOf ((X G D class) (dummy s set)) wff #"E. s ((X = ms s /\ pNat s) /\ pr s D e. G)")
		(def F lrc_known ((M A Q Y G class) (dummy v w x d set)) wff
			(str "A. v A. w (pr v w e. Y -> lrc_isSymbol A Q w /\\ E. x (lrc_field M (lrc_symbol A Q w) blf_symbol_slot x /\\ "
				#"(x = mz \/ E. d (lrn_symbol Y w d /\ lrc_slotOf x G d))))"))
		(def F lrc_prims ((M A G class) (dummy n x set)) wff
			(str #"A. n (pNat n /\ paLT n blc_primitive_count -> E. x (lrc_field M (pAdd A blf_reader_primitives) (pMul u8 n) x /\ "
				#"(x = mz \/ lrc_slotOf x G (lm_prim n))))"))
		(def F lrc_filled ((M A Q Y G S J U class)) wff
			(str "((" (field "const" "U") #" /\ " (field "slots" "S") #") /\ ((pNat U /\ ~ paLT U (lrc_consts_at A Q)) /\ ~ paLT (lrc_out A Q) U)) /\ "
				#"(((pNat S /\ pNat J) /\ ~ paLT J S) /\ (blv_row G mz S /\ lrc_run M (lrc_names Y) G S (blv_at (lrc_consts_at A Q) mz) mz (blv_at U J)))"))
		(def F lrc_has ((M A Q Y T G S J class) (dummy u set)) wff
			#"((lrc_fields M A Q /\ lrc_text M A Q T) /\ lrc_words Y) /\ ((lrc_known M A Q Y G /\ lrc_prims M A G) /\ E. u lrc_filled M A Q Y G S J u)")
		(def F lrc_consts ((M A Q Y T G S J class)) wff #"lrc_has M A Q Y T G S J /\ lrc_less lrc_firsts G")
		(def F lrc_count ((M A C J class)) wff
			(str (field "count" "(pAdd C J)") #" /\ ((pNat C /\ pNat J) /\ ~ paLT blv_most (pAdd C J))"))

		# -- What waits: at U lies the item for the datum of the node at V, and it is the next one
		(def F lrc_waits ((M A Q U V class)) wff
			(str #"((pNat U /\ ~ paLT U (lrc_todos A Q)) /\ ~ paLT (lrc_consts_at A Q) (pAdd U blc_size_todo)) /\ (" (field "todo" "(pAdd U blc_size_todo)")
				#" /\ (lrc_field M U blf_todo_what (Tb1 (Tb1 u2)) /\ lrc_field M U blf_todo_node V))"))
		(def F lrc_top ((M A U class)) wff (field "todo" "U"))
		(def F lrc_made ((M A Z class)) wff (field "made" "Z"))

		# -- What a datum may change that waits at U, and what may change without a change of the constants, in an arena up to Z
		(def F lrc_inSymbols ((A Q K E class) (dummy u v w set)) class
			#"relationClass u v (E. w (lrc_isSymbol A Q w /\ (u = pAdd (lrc_symbol A Q w) K /\ v = pAdd (lrc_symbol A Q w) E)))")
		(define (span x y) (str "blm_span " x " " y))
		(define (fields-span x y) (span (str "(pAdd A blf_reader_" (mm0-name x) ")") (if (equal? y "reader") "(lrc_steps_at A Q)" (str "(pAdd A blf_reader_" (mm0-name y) ")"))))
		(define (parts-text xs) (if (null? (cdr xs)) (car xs) (str "blm_and (" (car xs) ") (" (parts-text (cdr xs)) ")")))
		(def F lrc_writes ((A Q U class)) class
			(parts-text (list (fields-span "begun" "number") (fields-span "todo" "todos") (fields-span "const" "consts") (fields-span "slots" "blocks") (fields-span "count" "primitives")
				(fields-span "const-frame" "bind-frame") (fields-span "octets-frame" "is-frame") (span "U" "(lrc_out A Q)") "lrc_inSymbols A Q blf_symbol_slot blc_size_symbol")))
		(def F lrc_free ((A Q Z class)) class
			(parts-text (list (fields-span "at" "symbols") (fields-span "symbol-count" "todos") (fields-span "low" "out-end") (fields-span "level" "slots") (fields-span "blocks" "primitives")
				(fields-span "classes" "rows") (fields-span "words" "reader") (span "(lrc_steps_at A Q)" "(lrc_nodes A Q)") (span "(lrc_undones A Q)" "(lrc_consts_at A Q)")
				(span "(lrc_out A Q)" "Z") "lrc_inSymbols A Q blf_symbol_level blf_symbol_slot")))

		# -- The places where a datum starts and ends, and its steps: E is the end of its nodes
		(def F lrc_next () class "bln_next_item")
		(def F lrc_unreadable () class "bln_unreadable")
		(def F lrc_two ((A W class)) class "sxd_from1 (cgr_w A (cgr_w W mz))")
		(def F lrc_turn ((Q class)) class "pMul u1000 (ms Q)")
		(def F lrc_steps ((Q E class)) class "pMul (lrc_turn Q) (pMul (Tb1 u2) E)")
		(def F lrc_mostSteps ((Q class)) class "lrc_steps Q (pAdd (pMul u2 Q) u2)")
))
