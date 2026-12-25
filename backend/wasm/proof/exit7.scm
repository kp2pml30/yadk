# The octets that the backend of ../image.scm makes of (bLet 1 (bConst 64 7); bExit 1), read by the definitions
(define-library (backend wasm proof exit7)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (core form) def-text)
		(only (frontend lisp source machine) flat)
		(only (logic word lia) lia-add lia-mul)
		(only (backend wasm proof items) add sm spares literal hex)
		(only (backend wasm proof reads) cong)
		(prefix (only (backend wasm proof reads) F) backend/wasm/proof/reads:)
		(prefix (only (model wasm wasm32 file) F) model/wasm/wasm32/file:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/exit7"))
		(import-unit F backend/wasm/proof/reads:F)
		(import-unit F model/wasm/wasm32/file:F)

		(define rows
			'(
				"0061736d0100000001b8808080008480"
				"8080006084808080007f7f7f7f818080"
				"80007f6081808080007f808080800060"
				"80808080008080808000608180808000"
				"7e8080808000028f8180800083808080"
				"009680808000776173695f736e617073"
				"686f745f707265766965773187808080"
				"0066645f726561640080808080009680"
				"808000776173695f736e617073686f74"
				"5f707265766965773188808080006664"
				"5f777269746500808080800096808080"
				"00776173695f736e617073686f745f70"
				"72657669657731898080800070726f63"
				"5f657869740081808080000394808080"
				"00838080800082808080008280808000"
				"8380808000048c808080008180808000"
				"70008480808000058b80808000818080"
				"800000908080800007a7808080008280"
				"80800086808080006d656d6f72790280"
				"8080800086808080005f737461727400"
				"838080800009a5808080008180808000"
				"80808080004181808080000b83808080"
				"00838080800084808080008580808000"
				"0a808180800083808080009d80808000"
				"818080800080a08080007e4280808080"
				"8080808080001285808080000b928080"
				"8000818080800080a08080007e128480"
				"8080000bbd808080008180808000ff9f"
				"8080007e428780808080808080800021"
				"810020810042fe808080808080808000"
				"540440208100a7108280808000051284"
				"808080000b0b"))
		(define (digit c) (if (< c 97) (- c 48) (- c 87)))
		(define octets
			(list->vector (foldr append '() (map (λ (row)
							(let loop ((cs (string->list row))) (if (null? cs) '() (cons (+ (* 16 (digit (car cs))) (digit (cadr cs))) (loop (cddr cs)))))) rows))))
		(define size (vector-length octets))
		(define (octet i) (vector-ref octets i))

		# -- `x7_I` are the octets from I on, a public definition per row of 16
		(define (T i) (if (= i size) "mz" (str "x7_" i)))
		(define F
			(fold (λ (u i)
					(let ((public (= 0 (remainder i 16))) (end (if (= 0 (remainder i 16)) (min size (+ i 16)) (+ i 1))))
						(let ((text (let loop ((k i)) (if (= k end) (T end) (str "seq_cons " (hex (octet k)) " " (if (= (+ k 1) end) (T end) (str "(" (loop (+ k 1)) ")")))))))
							(put u 'decls (cons (list 'def (sm (T i)) (if public 'pub 'local) (def-text (sm (T i)) '() 'class text) #false) (get u 'decls '()))))))
				F (reverse (iota 0 1 size))))
		(define (distinct l) (fold (λ (l x) (if (memv x l) l (cons x l))) '() l))
		(define F
			(fold (λ (u n)
					(add
						(add u (sm "x7e" n) '() (str (hex n) " = " (literal n)) '(:steps (by lia)))
						(sm "x7in" n) '() (str (literal n) " e. seq_octets") `(wrOctIn ,(nat n) ,(lt n 256))))
				F (distinct (vector->list octets))))
		(define (S i) (sm "x7s" i))
		(define (H i) (sm "x7t" i))
		(define F
			(fold (λ (u i)
					(let ((n (octet i)))
						(add (add (add u
									(S i) '() (str "seq_of " (T i) " " (literal (- size i)) " seq_octets")
									`(wrOctSeq ,(sm "x7e" n) ,(sm "x7in" n) ,(S (+ i 1)) ,(suc (- size (+ i 1)))))
								(H i) '() (str "xSet " (T i)) `(wrSeqSet ,(S i)))
							(sm "x7b" i) '() (str "wb_byte " (T i) " " (literal n) " " (T (+ i 1)))
							`(wrOctet ,(num-set n) ,(sm "x7e" n) ,(S (+ i 1))))))
				(add (add F (S size) '() (str "seq_of mz mz seq_octets") 'seq_emptySeq) (H size) '() "xSet mz" (num-set 0))
				(reverse (iota 0 1 size))))

		# -- What is read from I on: U with the theorem, the octet behind it, and its value as a text and a proof that it is a set
		(define (reading was k) (k (car was) (cadr was) (caddr was) (cadddr was)))
		(define (B i) (sm "x7b" i))
		(define (not-below a b) (if (= a b) (list 'ordIrrefl (nat a)) (list 'sxrLtAsym (nat b) (lt b a))))
		# a number of BITS, SIGN is "mz" or "u1"; more than 1 octet for the same number are allowed, so the last is 0 here
		(define (leb u i bits sign)
			(let ((signed (equal? sign "u1")))
				(define (says i n x j) (str "sx_ind wb_lebRule (pr (pr " sign " " (literal n) ") (pr " (T i) " (pr " (literal x) " " (T j) ")))"))
				(define (name i) (sm "x7n" i))
				(let loop ((u u) (i i) (n bits) (k (λ (u j x) (list u j (literal x) (num-set x) x))))
					(let ((b (octet i)))
						(if (< b 128)
							(k (add u (name i) '() (says i n b (+ i 1))
									(cond
										((not (= b 0)) (error "leb: the last octet is not 0: " i))
										(signed `(ax_mp (iani (iani ,(B i) (iani ,(lt 0 64) ,(lt 0 128))) (iani (iani (iani ,(nat (- n 1)) ,(nat n)) ,(suc (- n 1))) (iani ,(nat 0) (wrPowPos ,(nat (- n 1))))))
												(wrLastI ,(num-set (- n 1)) ,(num-set n) ,(H i) ,(num-set 0) ,(H (+ i 1)))))
										(else `(ax_mp (iani (iani ,(B i) ,(lt 0 128)) (iani (iani ,(nat n) ,(nat 0)) (wrPowPos ,(nat n)))) (wrLast ,(num-set n) ,(H i) ,(num-set 0) ,(H (+ i 1)))))))
								(+ i 1) b)
							(loop u (+ i 1) (- n 7)
								(λ (u j m)
									(let ((x (+ (* 128 m) (- b 128))) (j7 (- n 7)))
										(k (add u (name i) '() (says i n x j)
												`(ax_mp (iani (iani (iani ,(B i) ,(not-below b 128)) (iani (iani ,(nat n) ,(nat x)) (iani (iani ,(nat j7) ,(ne j7 0)) ,(lia-add j7 7))))
														(iani ,(name (+ i 1)) (Teqtr ,(lia-add x 128) (Teqcom (Teqtr (Taddeq1 ,(lia-mul 128 m)) ,(lia-add (* 128 m) b))))))
													(wrMore ,(num-set (if signed 1 0)) ,(num-set n) ,(num-set j7) ,(H i) ,(num-set b) ,(H (+ i 1)) ,(num-set m) ,(num-set x) ,(H j))))
											j x)))))))))
		(define (u32 u i) (leb u i 32 "mz"))
		# a constant octet as the definitions write it
		(define (tag i) (let ((n (octet i))) `(wrOctet (xSetN (woXNat ,(nat (quotient n 16)) ,(nat (remainder n 16)))) mEqId ,(S (+ i 1)))))

		# -- Lists. A kind of item: its name, its text for o x p, the names bound in it, and what reads 1 at I with its proof
		(define (kind name bound say item) (list name bound say item))
		(define (kind-binders k) (list (append '(bound o x p) (cadr k) '(set))))
		(define (says k) (caddr k))
		(define (kind-cong u k) (cong u (sm "x7c" (car k)) (cadr k) (says k)))
		(define (vec u i k)
			(let ((A ((says k) "o" "x" "p")) (item (cadddr k)) (c (sm "x7c" (car k))) (named (λ (what i) (sm "x7" (car k) what i))))
				(let ((r (u32 u i)))
					(lets ((u (car r)) (start (cadr r)) (count (cadddr (cdr r))))
						(let loop ((u u) (i start) (n count) (k2
									(λ (u end text set parts)
										(list (add u (named "s" i) (kind-binders k) (str "wb_list o x p (" A ") " (T i) " " text " " (T end))
												`(wrList ,(num-set count) ,(H i) ,set ,(H start) ,(H end) ,(sm "x7n" i) ,(named "l" start)))
											end text set parts))))
							(define (items u n end text set proof)
								(add u (named "l" i) (kind-binders k) (str "wrItems o x p (" A ") " (literal n) " " (T i) " " text " " (T end)) proof))
							(if (= n 0)
								(k2 (items u 0 i "mz" 'none `(wrNil ,(H i))) i "mz" (num-set 0) '())
								(lets ((r (item u i)) (j (cadr r)) (x (caddr r)) (xset (cadddr r)) (b (cadddr (cdr r))))
									(loop (car r) j (- n 1)
										(λ (u end text set parts)
											(let ((whole (str "(seq_cons " x " " text ")")))
												(k2
													(items u n end whole 'none
														`(wrCons ,c ,(suc (- n 1)) ,(num-set (- n 1)) ,(H i) ,xset ,(H j) ,set ,(H end) ,b ,(named "l" j)))
													end whole `(woSetCons ,xset ,set) (cons r parts))))))))))))
		(define N (λ (i) (sm "x7n" i)))
		(define (value r) (cadddr (cdr r)))
		(define char (kind "char" '() (λ (o x p) (str "wb_byte " o " " x " " p " /\\ paLT " x " u80"))
				(λ (u i) (let ((c (octet i))) (list u (+ i 1) (literal c) (num-set c) `(iani ,(B i) ,(lt c 128)))))))
		(define valtype (kind "valtype" '() (λ (o x p) (str "wb_valtype " o " " x " " p))
				(λ (u i)
					(let ((wide (= (octet i) 126)))
						(list u (+ i 1) (if wide "u40" "u20") (num-set (if wide 64 32)) `(ax_mp ,(tag i) (,(if wide 'wrV64 'wrV32) ,(H i) ,(H (+ i 1)))))))))
		(define functype (kind "type" '() (λ (o x p) (str "wb_functype " o " " x " " p))
				(λ (u i)
					(let ((q (+ i 1)))
						(reading (vec u q valtype) (λ (u r a as)
							(reading (vec u r valtype) (λ (u p b bs)
								(let ((x (str "(w32_sig " a " " b ")")))
									(list
										(add u (sm "x7ty" i) '() (str "wb_functype " (T i) " " x " " (T p))
											(with-dummies ,(spares 3) `(ax_mp (iani (iani ,(tag i) ,(sm "x7valtypes" q)) (iani ,(sm "x7valtypes" r) mEqId))
													(wrType ,as ,bs ,(H q) ,(H r) ,(H i) (xSetP ,as ,bs) ,(H p)))))
										p x `(xSetP ,as ,bs) (sm "x7ty" i)))))))))))
		# an item with a theorem of its own, at I and with the octets from P behind it
		(define (item-at u what i text p proof) (add u (sm "x7" what i) '() (str text " " (T p)) proof))
		(define (name-at u i q) (item-at u "name" i (str "wb_name " (T i) " " (caddr q)) (cadr q) (with-dummies ,(spares 3) (sm "x7chars" i))))
		(define import (kind "import" '() (λ (o x p) (str "wb_import " o " " x " " p))
				(λ (u i)
					(reading (vec u i char) (λ (u q m ms)
						(reading (vec (name-at u i (list u q m)) q char) (λ (u r n ns)
							(reading (u32 (name-at u q (list u r n)) (+ r 1)) (λ (u p j js)
								(let ((x (str "(w32_import " m " " n " " j ")")) (xs `(xSetP ,(num-set 0) (xSetP ,js (xSetP ,ms ,ns)))))
									(list
										(item-at u "im" i (str "wb_import " (T i) " " x) p
											`(ax_mp (iani (iani (iani ,(sm "x7name" i) ,(sm "x7name" q)) (iani ,(B r) ,(N (+ r 1)))) mEqId)
												(wrImport ,ms ,ns ,js ,(H q) ,(H r) ,(H (+ r 1)) ,(H i) ,xs ,(H p))))
										p x xs (sm "x7im" i))))))))))))
		(define index (kind "index" '() (λ (o x p) (str "wb_u u20 " o " " x " " p))
				(λ (u i) (reading (u32 u i) (λ (u j x xs) (list u j x xs (N i)))))))
		(define table (kind "table" '() (λ (o x p) (str "wb_table " o " " x " " p))
				(λ (u i)
					(reading (leb u (+ i 2) 64 "mz") (λ (u p x xs)
						(list (item-at u "tb" i (str "wb_table " (T i) " " x) p
								`(ax_mp (iani (iani ,(tag i) ,(B (+ i 1))) ,(N (+ i 2))) (wrTable ,(H (+ i 1)) ,(H (+ i 2)) ,(H i) ,xs ,(H p))))
							p x xs (sm "x7tb" i)))))))
		(define mem (kind "mem" '() (λ (o x p) (str "wb_mem " o " " x " " p))
				(λ (u i)
					(reading (leb u (+ i 1) 64 "mz") (λ (u p x xs)
						(list (item-at u "me" i (str "wb_mem " (T i) " " x) p `(ax_mp (iani ,(B i) ,(N (+ i 1))) (wrMem ,(H (+ i 1)) ,(H i) ,xs ,(H p)))) p x xs (sm "x7me" i)))))))
		(define export (kind "export" '() (λ (o x p) (str "wb_export " o " " x " " p))
				(λ (u i)
					(reading (vec u i char) (λ (u q n ns)
						(reading (u32 (name-at u i (list u q n)) (+ q 1)) (λ (u p j js)
							(lets ((k (octet q)) (x (str "(w32_export " n " " (literal k) " " j ")")) (xs `(xSetP ,ns (xSetP ,(num-set k) ,js))))
								(list
									(item-at u "ex" i (str "wb_export " (T i) " " x) p
										`(ax_mp (iani (iani ,(sm "x7name" i) (iani ,(B q) ,(lt k 4))) (iani ,(N (+ q 1)) mEqId))
											(wrExport ,ns ,(num-set k) ,js ,(H q) ,(H (+ q 1)) ,(H i) ,xs ,(H p))))
									p x xs (sm "x7ex" i))))))))))

		# -- Instructions
		(define set2+1 `(woMsSet ,(num-set 2)))
		(define (instr u i)
			(let ((op (octet i)) (q (+ i 1)))
				(define (done u text set p proof)
					(list (item-at u "op" i (str "wb_instr " (T i) " " text) p `(ax_mp (iani ,(tag i) ,(car proof)) ,(cadr proof))) p text set))
				(define (hexed i) `(xSetN (woXNat ,(nat (quotient (octet i) 16)) ,(nat (remainder (octet i) 16)))))
				(define (indexed name lemma mark)
					(reading (u32 u q) (λ (u p x xs)
						(let ((set (mark xs)))
							(done u (str "(" name " " x ")") set p `((iani ,(N q) ,lemma) (wrIndexed ,(hexed i) ,(H q) ,xs ,set ,(H i) ,(H p))))))))
				(define (const width bits side)
					(reading (leb u q bits "u1") (λ (u p x xs)
						(let ((set `(xSetP ,(num-set 0) (xSetP ,(num-set 0) (xSetP ,(num-set bits) ,xs)))))
							(done u (str "(w32_const " width " " x ")") set p
								`((,side (iani mEqId (iani ,(N q) mEqId))) (wrConst ,(hexed i) ,(H q) ,xs ,set ,(H i) ,(H p))))))))
				(define (plain text set lemma) (done u text set q `((iani ,lemma mEqId) (wrPlainI ,(hexed i) ,(H q) ,set ,(H i) ,(H q)))))
				(case op
					((#x10) (indexed "w32_call" 'wrCall (λ (x) `(xSetP ,(num-set 4) (xSetP ,(num-set 0) ,x)))))
					((#x12) (indexed "w32_returnCall" 'wrReturnCall (λ (x) `(xSetP ,(num-set 4) (xSetP ,(num-set 2) ,x)))))
					((#x20) (indexed "w32_localGet" 'wrLocalGet (λ (x) `(xSetP ,set2+1 (xSetP ,(num-set 2) ,x)))))
					((#x21) (indexed "w32_localSet" 'wrLocalSet (λ (x) `(xSetP ,set2+1 (xSetP ,set2+1 ,x)))))
					((#x41) (const "u20" 32 'orl))
					((#x42) (const "u40" 64 'orr))
					((#x54) (plain "(w32_relop w32_op_lt_u u40)" `(xSetP ,(num-set 0) (xSetP ,set2+1 (xSetP ,set2+1 ,(num-set 64)))) 'wrLtU))
					((#xa7) (plain "w32_wrap" `(xSetP ,(num-set 0) (xSetP ,(num-set 4) ,(num-set 0))) 'wrWrap))
					(else (error "instr: not one of this file: " (list i op))))))
		# up to the octet Z, 5 for `else` or 11 for `end`; the 5th part of what is read is its 1st instruction with its set
		(define (code u i z)
			(let ((zs (num-set z)) (zt (if (= z 5) "wb_else" "wb_end")))
				(define (done u text set p first proof)
					(list (add u (sm "x7c" i) '() (str "sx_ind wb_codeRule (pr " zt " (pr " (T i) " (pr " text " " (T p) ")))") proof) p text set first))
				(cond
					((= (octet i) z)
						(done u "mz" (num-set 0) (+ i 1) #false `(ax_mp (iani (,(if (= z 5) 'orl 'orr) mEqId) ,(B i)) (wrCodeEnd ,zs ,(H i) ,(H (+ i 1))))))
					((= (octet i) 4)
						(let ((r (+ i 2)))
							(reading (code u r 5) (λ (u s a as)
								(reading (code u s 11) (λ (u t b bs)
									(reading (code u t z) (λ (u p d ds)
										(lets ((first (str "(w32_if (w32_sig mz mz) " a " " b ")"))
												(fs `(xSetP ,(num-set 2) (xSetP ,(num-set 4) (xSetP (xSetP ,(num-set 0) ,(num-set 0)) (xSetP ,as ,bs)))))
												(cs `(woSetCons ,fs ,ds)))
											(done u (str "(seq_cons " first " " d ")") cs p #false
												`(ax_mp (iani (iani (iani ,(B i) ,(B (+ i 1))) mEqId) (iani (iani ,(sm "x7c" r) ,(sm "x7c" s)) ,(sm "x7c" t)))
													(wrCodeIf ,zs ,(H i) ,(H (+ i 1)) ,(H r) ,as ,(H s) ,bs ,(H t) ,ds ,cs ,(H p)))))))))))))
					(else
						(reading (instr u i) (λ (u q a as)
							(reading (code u q z) (λ (u p d ds)
								(let ((cs `(woSetCons ,as ,ds)))
									(done u (str "(seq_cons " a " " d ")") cs p (list a as)
										`(ax_mp (iani ,(sm "x7op" i) (iani ,(sm "x7c" q) mEqId)) (wrCodeCons ,zs ,(H i) ,as ,(H q) ,ds ,cs ,(H p)))))))))))))

		(define some (kind "some" '(g) (λ (o x p) (str "E. g (wb_u u20 " o " g " p " /\\ " x " = w32_some g)"))
				(λ (u i) (reading (u32 u i) (λ (u p f fs)
					(let ((xs `(xSetP ,(num-set 0) ,fs))) (list u p (str "(w32_some " f ")") xs `(ax_mp (iani ,(N i) mEqId) (wrSome ,fs ,(H i) ,xs ,(H p))))))))))
		(define elem (kind "elem" '() (λ (o x p) (str "wb_elem " o " " x " " p))
				(λ (u i)
					(reading (u32 u i) (λ (u q flags _)
						(lets ((read (code u q 11)) (first (cadddr (cdr read))) (r (cadr read)) (a (literal 1)) (as (num-set 1)))
							(reading (vec (car read) r some) (λ (u p l ls)
								(let ((x (str "(w32_segment " a " " l ")")) (xs `(xSetP ,as ,ls)))
									(list
										(item-at u "el" i (str "wb_elem " (T i) " " x) p
											(with-dummies ,(spares 4)
												`(ax_mp (iani (iani ,(N i) (wrOneExpr ,(cadr first) ,(sm "x7c" q))) (iani ,(sm "x7somes" r) mEqId))
													(wrElem ,as ,ls ,(H q) ,(H r) ,(H i) ,xs ,(H p)))))
										p x xs (sm "x7el" i)))))))))))

		# -- Functions
		(define F (cong F 'x7clocals '() (λ (o x p) (str "wb_locals " o " " x " " p))))
		(define F (cong F 'x7cfunc '() (λ (o x p) (str "wb_func " o " " x " " p))))
		(define entry (kind "code" '() (λ (o x p) (str "wb_code " o " " x " " p))
				(λ (u i)
					(lets ((sized (u32 u i)) (n (value sized)) (f (cadr sized)) (groups (u32 (car sized) f)) (g (cadr groups)) (count (u32 (car groups) g)) (t (cadr count))
							(q (+ t 1)) (wide (= (octet t) 126)) (ts (num-set (if wide 64 32))) (many (nat (value count)))
							(l (str "(seq_rep " (if wide "u40" "u20") " " (caddr count) ")")) (rep `(wrRepSeq ,ts ,many)) (ls `(wrSeqSet ,rep))
							(o3 '((bound o x p set)))
							(u (item-at (car count) "lo" g (str "wb_locals " (T g) " " l) q
									`(ax_mp (iani (iani ,(N g) (ax_mp ,(tag t) (,(if wide 'wrV64 'wrV32) ,(H t) ,(H q)))) mEqId) (wrLocals ,(num-set (value count)) ,ts ,(H t) ,(H g) ,ls ,(H q)))))
							(u (add u (sm "x7ll" f) o3 (str "wb_lists o x p (wb_locals o x p) " (T f) " " l " " (T q))
									`(wrLists1 x7clocals ,(H f) ,(H g) ,ls ,(H q) ,(N f) ,(sm "x7lo" g) ,rep))))
						(if (not (= (value groups) 1)) (error "entry: not 1 group of locals: " i))
						(reading (code u q 11) (λ (u p c cs)
							(lets ((x (str "(pr " l " " c ")")) (xs `(xSetP ,ls ,cs))
									(u (item-at u "fn" f (str "wb_func " (T f) " " x) p
											(with-dummies ,(spares 3) `(ax_mp (iani (iani ,(sm "x7ll" f) ,(sm "x7c" q)) mEqId) (wrFunc ,ls ,cs ,(H q) ,(H f) ,xs ,(H p))))))
									(u (add u (sm "x7sz" i) o3 (str "wb_sized o x p (wb_func o x p) " (T i) " " x " " (T p))
											`(ax_mp (iani ,(N i) (iani (wrPlain x7cfunc ,(H f) ,xs ,(H p) ,(sm "x7fn" f)) (wrLens ,(S p) ,(S f) ,(lia-add n (- size p)))))
												(wrSized ,(H i) ,(num-set n) ,(H f) ,xs ,(H p))))))
								(list (item-at u "co" i (str "wb_code " (T i) " " x) p (with-dummies ,(spares 3) `(ax_mp ,(sm "x7sz" i) (wrCode ,(H i) ,xs ,(H p)))))
									p x xs (sm "x7co" i) l ls c cs))))))))
		(define F (fold kind-cong F (list char valtype functype import index table mem export some elem entry)))

		# -- The section at I with items of 1 kind
		(define F (add F 'x7cmodule '((Y F G T M E X class)) #"F = G -> w32_module Y F T M mz E mz X mz = w32_module Y G T M mz E mz X mz" '(:steps (by congr))))
		(define (section u i k)
			(lets ((a (str "wb_list i r s (" ((says k) "i" "r" "s") ") ")) (names (append '(bound o v p i r s) (cadr k) '(set))) (c (sm "x7cs" (car k)))
					(u (add u c (list names '(O X P class)) (str "o = O /\\ (v = X /\\ p = P) -> (" a "o v p <-> " a "O X P)") '(:steps (by congr))))
					(sized (u32 u (+ i 1))) (n (value sized)) (q (cadr sized)) (r (vec (car sized) q k)) (p (cadr r)))
				(cons
					(add (car r) (sm "x7sec" i) (list names) (str "wb_section o v p " (literal (octet i)) " (" a "o v p) " (T i) " " (caddr r) " " (T p))
						`(wrSec ,c ,(num-set (octet i)) ,(num-set n) ,(H i) ,(H (+ i 1)) ,(H q) ,(cadddr r) ,(H p)
							,(B i) ,(N (+ i 1)) ,(sm "x7" (car k) "s" q) (wrLens ,(S p) ,(S q) ,(lia-add n (- size p)))))
					(cdr r))))
		(define-values (F sections)
			(let loop ((u F) (i 8) (ks (list functype import index table mem export elem entry)) (l '()))
				(if (null? ks) (values u (reverse l)) (let ((r (section u i (car ks)))) (loop (car r) (cadr r) (cdr ks) (cons (cons i (cdr r)) l))))))

		# -- The module
		(def F exit7_file () class #"x7_0")
		(def F exit7_types () class (flat #"seq_cons (w32_sig (seq_cons u20 (seq_cons u20 (seq_cons u20 (seq_cons u20 mz)))) (seq_cons u20 mz))
				(seq_cons (w32_sig (seq_cons u20 mz) mz) (seq_cons (w32_sig mz mz) (seq_cons (w32_sig (seq_cons u40 mz) mz) mz)))"))
		(def F exit7_start () class #"w32_defined u2 (seq_rep u40 u1000) (seq_cons (w32_const u40 mz) (seq_cons (w32_returnCall wb_5) mz))")
		(def F exit7_hang () class #"w32_defined u2 (seq_rep u40 u1000) (seq_cons (w32_returnCall u4) mz)")
		(def F exit7_main () class (flat #"w32_defined wb_3 (seq_rep u40 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))))
				(seq_cons (w32_const u40 wb_7) (seq_cons (w32_localSet u1) (seq_cons (w32_localGet u1)
				(seq_cons (w32_const u40 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) (seq_cons (w32_relop w32_op_lt_u u40)
				(seq_cons (w32_if (w32_sig mz mz) (seq_cons (w32_localGet u1) (seq_cons w32_wrap (seq_cons (w32_call u2) mz))) (seq_cons (w32_returnCall u4) mz)) mz))))))"))
		(def F exit7_functions ((F G class)) class (flat #"seq_cons (w32_import wp1_module wp1_read mz) (seq_cons (w32_import wp1_module wp1_write mz) (seq_cons (w32_import wp1_module wp1_exit u1)
				(seq_cons F (seq_cons G (seq_cons exit7_main mz)))))"))
		(def F exit7_with ((F G class)) class (flat #"w32_module exit7_types (exit7_functions F G) (w32_some u4) (w32_limits u10 u10000) mz
				(seq_cons (w32_segment u1 (seq_cons (w32_some wb_3) (seq_cons (w32_some u4) (seq_cons (w32_some wb_5) mz)))) mz) mz
				(seq_cons (w32_export wp1_memory u2 mz) (seq_cons (w32_export wp1_start mz wb_3) mz)) mz"))
		(define (seq-of set) (if (eq? (car set) 'woSetCons) `(w32ex_consSeq ,(cadr set) ,(seq-of (caddr set))) 'wrNilSeq))
		(define (nth k) (list-ref sections k))
		(define (sec-text k) (caddr (nth k)))
		(define (sec-set k) (cadddr (nth k)))
		(define (sec-parts k) (car (cddddr (nth k))))
		(define (sec-name k) (sm "x7sec" (car (nth k))))

		# the preamble
		(define F
			(fold (λ (u k)
					(add u (sm "x7drop" k) '() (str "seq_drop x7_0 " (literal k) " = " (T k))
						(if (= k 1) `(ax_mp ,(S 1) w32ex_dropCons) `(wrDropNext ,(nat (- k 1)) ,(sm "x7drop" (- k 1)) ,(suc (- k 1)) ,(S k)))))
				F (iota 1 1 9)))
		(define F (add F 'x7rep0 '() "seq_rep mz mz = mz" 'ws_repZero))
		(define F
			(fold (λ (u k)
					(add u (sm "x7rep" k) '() (str "seq_rep mz " (literal k) " = " (foldr (λ (_ t) (str "(seq_cons mz " t ")")) "mz" (iota 0 1 k)))
						`(wrRepNext ,(nat (- k 1)) ,(suc (- k 1)) ,(sm "x7rep" (- k 1)))))
				F (iota 1 1 4)))
		(define (plain-octet i) (let ((n (octet i))) (if (< n 2) (literal n) (hex n))))
		(define F
			(fold (λ (u i)
					(let ((tail (λ (end from) (foldr (λ (i t) (str "(seq_cons " (plain-octet i) " " t ")")) end (iota from 1 (if (equal? end "mz") 8 5)))))
							(next `(wrTakeNext ,(S (+ i 1)) ,(nat (- 7 i)) ,(suc (- 7 i)) ,(if (< (octet i) 2) (sm "x7e" (octet i)) 'mEqId) ,(sm "x7take" (+ i 1)))))
						(add u (sm "x7take" i) '() (str "seq_take " (T i) " " (literal (- 8 i)) " = " (tail (if (< i 6) "(seq_rep mz wb_3)" "mz") i))
							(if (= i 5) `(Teqtr ,next (Teqcom x7rep3)) next))))
				(add F 'x7take8 '() (str "seq_take " (T 8) " mz = mz") 'ws_takeZero)
				(reverse (iota 0 1 8))))
		(theorem F x7preamble () #"seq_take exit7_file u8 = wb_preamble" 'x7take0)

		# the functions behind the imports
		(define (part-text p) (caddr p))
		(define (part-set p) (cadddr p))
		(define (cons-text ps) (foldr (λ (p t) (str "(seq_cons " p " " t ")")) "mz" ps))
		(define (cons-set ps) (foldr (λ (p t) `(woSetCons ,p ,t)) (num-set 0) ps))
		# of each: type, locals and body, each as a text and a set
		(define defined
			(map (λ (both) (append (list (part-text (car both)) (part-set (car both))) (list-tail (cdr both) 5))) (zip cons (sec-parts 2) (sec-parts 7))))
		(define (defined-text d) (str "(w32_defined " (car d) " " (caddr d) " " (list-ref d 4) ")"))
		(define (defined-set d) `(xSetP ,(num-set 1) (xSetP ,(cadr d) (xSetP ,(cadddr d) ,(list-ref d 5)))))
		(define later (cons-text (map defined-text defined)))
		(define later-set (cons-set (map defined-set defined)))
		(define F
			(let loop ((ds defined) (k 0))
				(if (null? ds)
					(add F (sm "x7fns" k) '() "wb_funcs mz mz = mz" (with-dummies (d1 d2 d3) 'wrFuncsNil))
					(let ((types (map cadr ds)) (d (car ds)) (code-sets (map (λ (d) `(xSetP ,(cadddr d) ,(list-ref d 5))) ds)))
						(add (loop (cdr ds) (+ k 1)) (sm "x7fns" k) '()
							(str "wb_funcs " (cons-text (map car ds)) " " (cons-text (map (λ (d) (str "(pr " (caddr d) " " (list-ref d 4) ")")) ds))
								" = " (cons-text (map defined-text ds)))
							`(Teqtr (wrFuncs ,(cadr d) ,(cadddr d) ,(list-ref d 5) ,(seq-of (cons-set (cdr types))) ,(seq-of (cons-set (cdr code-sets))))
								(ax_mp (iani mEqId ,(sm "x7fns" (+ k 1))) woConsC)))))))
		(define F
			(let loop ((is (sec-parts 1)) (k 0))
				(if (null? is)
					(add F (sm "x7cat" k) '() (str "w32_cat mz " later " = " later) `(ax_mp ,(seq-of later-set) ws_appEmptyL))
					(add (loop (cdr is) (+ k 1)) (sm "x7cat" k) '()
						(str "w32_cat " (cons-text (map part-text is)) " " later " = " (foldr (λ (p t) (str "(seq_cons " p " " t ")")) later (map part-text is)))
						`(Teqtr (wrCatNext ,(part-set (car is)) ,(seq-of (cons-set (map part-set (cdr is)))) ,(seq-of later-set))
							(ax_mp (iani mEqId ,(sm "x7cat" (+ k 1))) woConsC))))))
		(define F
			(add F 'x7all '() (str "w32_cat " (sec-text 1) " (wb_funcs " (sec-text 2) " " (sec-text 7) ") = exit7_functions exit7_start exit7_hang")
				`(Teqtr (ax_mp (iani mEqId x7fns0) woCatC) x7cat0)))

		(define functions-set (foldr (λ (p t) `(woSetCons ,(part-set p) ,t)) later-set (sec-parts 1)))
		(define (module-tail)
			(let ((none (num-set 0)))
				`(xSetP (xSetP ,none ,(part-set (car (sec-parts 3)))) (xSetP (xSetP ,(part-set (car (sec-parts 4))) ,(num-set 65536))
						(xSetP ,none (xSetP ,(sec-set 6) (xSetP ,none (xSetP ,(sec-set 5) ,none))))))))
		(define (module-set functions) `(xSetP ,(sec-set 0) (xSetP ,functions ,(module-tail))))
		(theorem F pub exit7_read () #"wb_module exit7_file (exit7_with exit7_start exit7_hang)"
			(with-dummies ,(spares 6)
				(let ((single (λ (k) `(wrSecC mEqId (w32ex_consOne ,(part-set (car (sec-parts k)))) ,(sec-name k)))) (end (λ (k) (H (cadr (nth k))))))
					`(ax_mp
						,(fold (λ (p q) (list 'iani p q)) '(iani (wrBytesOf x7s0) x7preamble)
							`((wrSecC (Teqcom x7drop8) mEqId ,(sec-name 0)) ,(sec-name 1) ,(sec-name 2) ,(single 3) ,(single 4) ,(sec-name 5) ,(sec-name 6) ,(sec-name 7)
								(wrSameLen ,(seq-of (sec-set 2)) ,(seq-of (sec-set 7))) (ax_mp (Teqcom x7all) x7cmodule)))
						(wrModule ,(sec-set 0) ,(sec-set 1) ,(sec-set 2) ,(part-set (car (sec-parts 3))) ,(part-set (car (sec-parts 4))) ,(sec-set 5) ,(sec-set 6) ,(sec-set 7)
							,(end 0) ,(end 1) ,(end 2) ,(end 3) ,(end 4) ,(end 5) ,(end 6) ,(H 0) ,(module-set functions-set))))))
		# from the equality P of 2 pairs or vectors, whose sets are A and B, that of the tails and of the heads
		(define (split a b p)
			(if (eq? (car a) 'xSetP)
				`(xInjD ,(cadr a) ,(caddr a) ,(cadr b) ,(caddr b) ,p)
				`(Lsyl (wrConsInj ,(cadr a) ,(cadr b) ,(seq-of (caddr a)) ,(seq-of (caddr b))) ,p)))
		(define (into path a b p)
			(if (null? path) p
				(let ((s (split a b p)) (part (if (eq? (car path) 'head) cadr caddr)))
					(into (cdr path) (part a) (part b) (if (eq? (car path) 'head) (fst s) (snd s))))))
		(define exchanged-set
			(foldr (λ (p t) `(woSetCons ,(part-set p) ,t))
				(let ((s (map defined-set defined))) (cons-set (cons (cadr s) (cons (car s) (cddr s)))))
				(sec-parts 1)))
		# the first instructions of the 2 functions are a constant and a call
		(theorem F pub exit7_exchanged () #"~ wb_module exit7_file (exit7_with exit7_hang exit7_start)"
			(let ((a (module-set functions-set)) (b (module-set exchanged-set)))
				`(mt ,(into '(tail head tail tail tail head tail tail tail head head) a b `(wrModuleOnce ,a ,b exit7_read)) ,(ne 0 4))))
))
