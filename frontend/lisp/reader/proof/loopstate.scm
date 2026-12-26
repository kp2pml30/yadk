# The state of the first loop in front of an octet of the text: the fields, the 2 tables, the tree of words, the nodes and the machine
(define-library (frontend lisp reader proof loopstate)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof blocks) mm0-name)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof holds) F) frontend/lisp/reader/proof/holds:)
		(prefix (only (frontend lisp reader proof whole) F) frontend/lisp/reader/proof/whole:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/loopstate"))
		(import-unit F frontend/lisp/reader/proof/holds:F)
		(import-unit F frontend/lisp/reader/proof/whole:F)
		(define str string-append)
		(define (both a b) (str "(" a #" /\ " b ")"))
		(define (field f x) (str "lrc_field M A blf_reader_" (mm0-name f) " " x))

		(def F lrt_lined ((I class)) class "io_cat I (bytes_one sxt_lf)")

		# -- The tables
		(def F lrt_row ((M L A I B class)) wff "lrc_field M (pAdd A blf_reader_tokens) (pMul u8 I) (blm_word L B)")
		(define (row i b) (str "lrt_row M L A " i " bln_row_" (mm0-name b)))
		(def F lrt_rows ((M L A class)) wff
			(flat (both (both (both (row "mz" "nothing") (row "u1" "note")) (both (row "u2" "hash") (row "(Tb1 u1)" "dot")))
				(both (both (both (row "u4" "hashed") (row "(Tb1 u2)" "sign")) (both (row "(Tb0 (Tb1 u1))" "number") (row "(Tb1 (Tb1 u1))" "word-goes-on"))) (row "u8" "string")))))
		(def F lrt_classes ((M A class) (dummy c k set)) wff
			#"A. c (pNat c /\ paLT c u100 -> E. k ((pNat k /\ paLT k (Tb0 (Tb0 (Tb1 u1)))) /\ (lrn_class c k /\ lrc_field M (pAdd A blf_reader_classes) (pMul u8 c) k)))")

		# -- The symbols
		(def F lrt_blank4 ((M X class)) wff
			#"(lrc_field M X blf_symbol_level mz /\ lrc_field M X blf_symbol_index mz) /\ (lrc_field M X blf_symbol_scope mz /\ lrc_field M X blf_symbol_slot mz)")
		(def F lrt_blanks ((M A Q V class) (dummy v set)) wff #"A. v (pNat v /\ paLT v V -> lrt_blank4 M (lrc_symbol A Q v))")

		# -- The fields
		(def F lrt_reads ((M A X K R G J S class)) wff
			(flat (both (both (field "at" "(pAdd X K)") (both (field "token" "R") (both (field "begun" "(pAdd X G)") "pNat G"))) (both (field "number" "J") (field "minus" "S")))))
		(def F lrt_makes ((M A Q O F E class)) wff
			(flat (both (both (field "open" "(lrn_at (lrc_nodes A Q) O)") (field "last" "F")) (field "node" "(lrn_at (lrc_nodes A Q) E)"))))
		(def F lrt_spelt ((R class)) wff #"R = u4 \/ (R = Tb1 u2 \/ R = Tb1 (Tb1 u1))")
		(def F lrt_stepped ((M A Q Z R W class) (dummy x set)) wff (str "E. x (" (field "step" "x") #" /\ (lrt_spelt R -> lrt_step (lrc_steps_at A Q) Z W x))"))
		(def F lrt_wordsAt ((M A Q Y Z C V class)) wff
			(flat (both (both "lrt_tree M (lrc_steps_at A Q) C Z Y V" (field "free-step" "(lrt_at (lrc_steps_at A Q) C)")) (both (both "lrt_blanks M A Q V" (field "symbol-count" "V")) "lrc_words Y"))))

		# -- What the first loop never changes, and all of it
		(def F lrt_ends ((M A Q X class)) wff
			(flat (both (both (field "text" "X") (field "stop" "(pAdd X Q)"))
				(both (both (field "root" "(lrc_nodes A Q)") (field "nodes-end" "(lrc_symbols A Q)")) (both (field "steps-end" "(lrc_nodes A Q)") (field "symbol-end" "(lrc_undones A Q)"))))))
		(def F lrt_firm ((P L M A Q I X N class)) wff
			#"(lrc_ready P L M A Q N /\ (bytes_seq I Q /\ (lrc_text M A Q I /\ lrc_fields M A Q))) /\ ((lrt_rows M L A /\ lrt_classes M A) /\ lrt_ends M A Q X)")
		(def F lrt_state ((P L M A Q I X K Y Z R G J S W O F E C V N class)) wff
			(str #"(lrt_firm P L M A Q I X N /\ ((pNat K /\ ~ paLT (ms Q) K) /\ lrn_ledger K R E C V)) /\ "
				#"((lrt_reads M A X K R G J S /\ (lrt_stepped M A Q Z R W /\ lrt_wordsAt M A Q Y Z C V)) /\ (lrt_makes M A Q O F E /\ lrn_ready (lrt_lined I) K M (lrc_nodes A Q) Y R G J S W O F E))"))
		(def F lrt_token ((P L M A Q I X K Y Z O F E C V N class) (dummy r g j s w set)) wff "E. r E. g E. j E. s E. w lrt_state P L M A Q I X K Y Z r g j s w O F E C V N")
		(def F lrt_loop ((P L M A Q I K N class) (dummy x y z o f e c v set)) wff "E. x E. y E. z E. o E. f E. e E. c E. v lrt_token P L M A Q I x K y z o f e c v N")
))
