# The octets that the backend of ../image.scm makes of (bLet 1 (bConst 64 7); bExit 1), read by the definitions
(define-library (backend wasm proof exit7)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (core form) def-text)
		(only (logic word lia) lia-add lia-mul)
		(only (backend wasm proof items) add sm spares literal hex)
		(only (backend wasm proof reads) cong)
		(prefix (only (backend wasm proof reads) F) backend/wasm/proof/reads:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/exit7"))
		(import-unit F backend/wasm/proof/reads:F)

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
									(λ (u end text set)
										(list (add u (named "s" i) (kind-binders k) (str "wb_list o x p (" A ") " (T i) " " text " " (T end))
												`(wrList ,(num-set count) ,(H i) ,set ,(H start) ,(H end) ,(sm "x7n" i) ,(named "l" start)))
											end text set (named "s" i)))))
							(define (items u n end text set proof)
								(add u (named "l" i) (kind-binders k) (str "wrItems o x p (" A ") " (literal n) " " (T i) " " text " " (T end)) proof))
							(if (= n 0)
								(k2 (items u 0 i "mz" 'none `(wrNil ,(H i))) i "mz" (num-set 0))
								(lets ((r (item u i)) (j (cadr r)) (x (caddr r)) (xset (cadddr r)) (b (cadddr (cdr r))))
									(loop (car r) j (- n 1)
										(λ (u end text set)
											(let ((whole (str "(seq_cons " x " " text ")")))
												(k2
													(items u n end whole 'none
														`(wrCons ,c ,(suc (- n 1)) ,(num-set (- n 1)) ,(H i) ,xset ,(H j) ,set ,(H end) ,b ,(named "l" j)))
													end whole `(woSetCons ,xset ,set))))))))))))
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
											`(ax_mp (iani (iani ,(sm "x7name" i) ,(sm "x7name" q)) (iani (iani ,(B r) ,(N (+ r 1))) mEqId))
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
		(define F (fold kind-cong F (list char valtype functype import index table mem export)))
		(define F (car (vec F 14 functype)))
		(define F (car (vec F 77 import)))
))
