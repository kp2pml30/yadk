# What a record says of its op
#
#   lc_op_reads                what each op that is done here has in its record, or that the record has the number of another one
#   lc_reads_const, lc_reads_ROW   the same for 1 number: `yb_const`, and the ops of `alus`, on 2 names of 1 width
(define-library (backend baseline proof loop-ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(prefix (only (backend amd64-baseline proof countnum) F) backend/amd64-baseline/proof/countnum:)
		(prefix (only (backend baseline proof loop-open) F) backend/baseline/proof/loop-open:))
	(export F alus set-of binary-unfold binary-is goal all-binary number-list not-these record-vars reads is)
	(begin
		(define F (unit "backend/baseline/proof/loop-ops"))
		(import-unit F backend/amd64-baseline/proof/countnum:F)
		(import-unit F backend/baseline/proof/loop-open:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))

		# The ops on 2 names of 1 width that `amd64.myair` has in 1 macro or next to it: number, name, and whether the record has the width
		(define alus '((3 "add" #true) (4 "sub" #true) (23 "mul" #true) (26 "and" #false) (27 "or" #false) (28 "xor" #false)))
		(define others-binary '(5 6 24 25 29 30 31 35 36 33))

		# --Records are equal only word by word
		(define kinds '("I" "N" "A" "B" "C" "D" "V"))
		(define others '("J" "E" "F" "G" "H" "K" "L"))
		(define (set-name x) (sym "s" x))
		(define (is-sets xs) (map (λ (x) (list (set-name x) (cat "is_set " x))) xs))
		(define (tail-set xs) (if (null? (cdr xs)) (set-name (car xs)) (list 'xSetP (set-name (car xs)) (tail-set (cdr xs)))))
		(define (eq-steps xs ys from)
			(define inj (list 'xInjD (set-name (car xs)) (tail-set (cdr xs)) (set-name (car ys)) (tail-set (cdr ys)) from))
			(cons (list 'Lsyl 'anl inj) (if (null? (cddr xs)) (list (list 'Lsyl 'anr inj)) (eq-steps (cdr xs) (cdr ys) (list 'Lsyl 'anr inj)))))
		(define (put xs) (cat "(br_put" (apply cat (map (λ (x) (cat " " x)) xs)) ")"))
		(define part (eq-steps kinds others 'Lid))
		(define (at i) (list-ref part i))

		(define record '("nj" "nn" "na" "nb" "nc" "nd" "nv"))
		(define is (cat "r = " (put record)))
		(define (n k) (cat "#" (dec k)))
		# A word of a record: a number, a variable, or a sum
		(define (set-of x)
			(cond ((eq? (string-ref x 0) #\#) (list 'xSetN (bkM-nat (string->number (substring x 1 (string-length x)) 10)))) ((eq? (string-ref x 0) #\() '(!! lc_sum_set e g h j)) (else 'xSetS)))
		(define (same-record lemma-name words) (list 'exp (append (cons 'Lsyl (list (cons lemma-name (append (map set-of words) (map set-of record))))) '((mEqTrd (opsSym anl) anr)))))
		(define (any-of xs) (if (null? (cdr xs)) (car xs) (cat (car xs) " ∨ " (any-of (cdr xs)))))
		(define const-is "((nj = #1 ∧ (f = yb_const nn nv ∧ yb_bits nn nv)) ∧ (x = na ∧ t = yb_bv nn))")
		(define binary-is "((br_binary nj nn f nb nc n m ∧ (pr nb (yb_bv n) ∈ G ∧ pr nc (yb_bv n) ∈ G)) ∧ (x = na ∧ t = yb_bv m))")
		(define number-is (cat "(" (any-of (map (λ (k) (cat "nj = " (n k))) '(2 7 8 9 10 32 34 11 12 13 125 126 18 16 17))) ")"))
		(define unary-is "((i = Tb1 (Tb1 u1) ∧ (f = yb_zext wb a ∧ ¬ paLT wb wa)) ∨ (i = u8 ∧ (f = yb_trunc wb a ∧ ¬ paLT wa wb))) ∧ ((w = wb ∧ v = mz) ∧ br_width wb) ∨ (i = Tb1 u4 ∧ f = yb_shl v a) ∧ (w = wa ∧ wb = wa) ∨ (i = Tb0 (Tb1 u2) ∧ f = yb_lshr v a) ∧ (w = mz ∧ wb = wa) ∨ (i = u20 ∧ f = yb_ashr v a) ∧ ((w = wa ∧ wb = wa) ∧ yb_wide wa) ∨ (i = Tb0 (Tb1 u8) ∧ f = yb_sext wb a) ∧ ((w = wb ∧ v = mz) ∧ (wa = u20 ∧ wb = u40))")
		(define binary-row
			(cat "((nj = Tb1 u1 ∧ f = yb_add nb nc) ∨ (nj = u4 ∧ f = yb_sub nb nc) ∨ (nj = Tb1 (Tb1 (Tb1 u2)) ∧ f = yb_mul nb nc)) ∧ (nn = n ∧ m = n) ∨ ((nj = Tb1 u2 ∧ f = yb_eq nb nc) ∨ (nj = Tb0 (Tb1 u1) ∧ f = yb_ltu nb nc)) ∧ (nn = mz ∧ m = u1) ∨ "
				"((nj = Tb0 (Tb0 (Tb0 (Tb1 u1))) ∧ f = yb_divu nb nc) ∨ (nj = Tb1 (Tb0 (Tb0 (Tb1 u1))) ∧ f = yb_remu nb nc)) ∧ (nn = mz ∧ m = n) ∨ yb_wide n ∧ ("
				"((nj = Tb0 (Tb1 (Tb0 (Tb1 u1))) ∧ f = yb_and nb nc) ∨ (nj = Tb1 (Tb1 (Tb0 (Tb1 u1))) ∧ f = yb_or nb nc) ∨ (nj = Tb0 (Tb0 (Tb1 (Tb1 u1))) ∧ f = yb_xor nb nc)) ∧ (nn = mz ∧ m = n) ∨ "
				"((nj = Tb1 (Tb0 (Tb1 (Tb1 u1))) ∧ f = yb_shlBy nb nc) ∨ (nj = Tb0 (Tb1 (Tb1 (Tb1 u1))) ∧ f = yb_lshrBy nb nc) ∨ (nj = Tb1 (Tb1 (Tb1 (Tb1 u1))) ∧ f = yb_ashrBy nb nc) ∨ (nj = Tb1 (Tb1 u8) ∧ f = yb_divs nb nc) ∨ "
				"(nj = Tb0 (Tb0 (Tb1 u4)) ∧ f = yb_rems nb nc)) ∧ (nn = n ∧ m = n) ∨ (nj = Tb1 u10 ∧ f = yb_lts nb nc) ∧ (nn = n ∧ m = u1))"))
		(define binary-unfold (list 'unf (cat "br_binary nj nn f nb nc n m → " binary-row) 'Lid))
		(define goal (cat "((" const-is " ∨ ∃ n ∃ m " binary-is ") ∨ " number-is ")"))

		# The alternatives of `br_op`: a name, the words of the record, and what else is said
		(define (record-of words) (cat "r = " (put words)))
		(define (leaf name k rest) (list name (cons (n k) rest)))
		(define const-body "(f = yb_const wa k ∧ yb_bits wa k) ∧ (r = br_put u1 wa x mz mz mz k ∧ t = yb_bv wa)")
		(define binary-body "(br_binary i w f a b wa wb ∧ (pr a (yb_bv wa) ∈ G ∧ pr b (yb_bv wa) ∈ G)) ∧ (r = br_put i w x a b mz mz ∧ t = yb_bv wb)")
		(define binary-here "((br_binary nj nn f nb nc wa wb ∧ (pr nb (yb_bv wa) ∈ G ∧ pr nc (yb_bv wa) ∈ G)) ∧ (x = na ∧ t = yb_bv wb))")
		(define unary-body "(br_unary i w v f a wa wb ∧ pr a (yb_bv wa) ∈ G) ∧ (r = br_put i w x a mz mz v ∧ t = yb_bv wb)")
		(define addr-body "(f = yb_addr b ∧ pr b (pr s k) ∈ W) ∧ (r = br_put u2 mz x b mz mz mz ∧ t = yb_code s)")
		(define word-body "(f = code_ptr_word a ∧ pr a (yb_code s) ∈ G) ∧ (r = br_put (Tb1 (Tb1 u2)) mz x a mz mz mz ∧ t = yb_bv u40)")
		(define code-body "(f = code_ptr_code s a ∧ br_long G a) ∧ (r = br_put (Tb0 (Tb0 (Tb1 u1))) mz x a mz mz mz ∧ t = yb_code s)")
		(define load-body "(f = ym_load a k l o ∧ (ym_load_order o ∧ br_align k o l)) ∧ r = br_put (Tb1 (Tb0 (Tb1 u1))) k x a mz mz o")
		(define cas-body "((f = ym_cas a k b c o q ∧ br_octets G k c) ∧ (br_update_order o ∧ (q = ord_rlx ∨ q = ord_acq))) ∧ r = br_put (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) k x a b c (pAdd o (pMul u8 q))")
		(define rmw-body "(f = ym_rmw u a k b o ∧ (br_update_order o ∧ br_update_kind u)) ∧ r = br_put (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) k x a b mz (pAdd o (pMul u8 u))")
		(define mmap-body "(f = linux_amd64_mmap a ∧ r = br_put (Tb0 (Tb1 u4)) mz x a mz mz mz)")
		(define munmap-body "(f = ym_munmap a b ∧ r = br_put u10 mz x a b mz (Tb1 (Tb1 u2)))")
		(define read-body "(f = linux_amd64_read a b c ∧ r = br_put u10 mz x a b c mz)")
		(define list-body "(f = linux_amd64_list a b c ∧ r = br_put u10 mz x a b c (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))))))")
		(define write-body "(f = linux_amd64_write a b c ∧ (r = br_put (Tb1 u8) mz x a b c mz ∨ r = br_put u10 mz x a b c u1))")
		(define updates (cat "(br_octets G k b ∧ (∃ c ∃ o ∃ q (" cas-body ") ∨ ∃ u ∃ o (" rmw-body ")))"))
		(define loads (cat "(br_long G a ∧ ym_size k) ∧ t = yb_bv (pMul u8 k) ∧ (∃ l ∃ o (" load-body ") ∨ ∃ b " updates ")"))
		(define calls-3 (cat "(br_long G c ∧ (" read-body " ∨ " list-body " ∨ " write-body "))"))
		(define calls-2 (cat "(br_long G b ∧ (" munmap-body " ∨ ∃ c " calls-3 "))"))
		(define calls-1 (cat "(br_long G a ∧ (" mmap-body " ∨ ∃ b " calls-2 "))"))
		(define op-body
			(cat "(∃ wa ∃ k (" const-body ") ∨ ∃ b ∃ s ∃ k (" addr-body ") ∨ ∃ a ∃ b ∃ i ∃ w ∃ wa ∃ wb (" binary-body ") ∨ ∃ a ∃ i ∃ w ∃ wa ∃ wb ∃ v (" unary-body ") ∨ ∃ a ∃ s (" word-body ") ∨ ∃ a ∃ s (" code-body ")) ∨ "
				"∃ a ∃ k (" loads ") ∨ t = yb_bv u40 ∧ ∃ a " calls-1))
		(define (from body) (cat "(" body ") → " is " → " goal))
		(define (over names step) (foldr (λ (x p) (list '!! 'eex x p)) step names))
		(define (first name k words) (list name (cat "r = " (put (cons (n k) words)) " → " is " → #" (dec k) " = nj") (same-record 'lc_put_first (cons (n k) words))))
		(define (number name k) (list name (cat (n k) " = nj → nj = " (n k)) 'Teqcom))
		(define (binds xs) (apply cat (map (λ (x) (cat "∃ " (symbol->string x) " ")) xs)))
		# An alternative with 1 number: the bound names, its facts and its words behind the number
		(define (excluded name xs body k words)
			(define w (sym name "_w")) (define s (sym name "_s")) (define l (sym name "_l"))
			(append (list (first w k words) (number s k) (list l (from body) (list 'by 'taut w s)))
				(if (null? xs) '() (list (list (sym name "_x") (from (cat (binds xs) "(" body ")")) (over xs l))))))
		(define all-binary (append (map car alus) others-binary))
		(define F
			(add-decls F
				(list
					(lemma 'lc_sum_set 'local '((A B class) (bound a b c i set)) "is_set (pAdd A B)"
						'(s "¬ pAdd A B = mz → is_set (pAdd A B)" (!! abl_sumSet a b c i)) '(cg "pAdd A B = mz → (is_set (pAdd A B) ↔ is_set mz)" (by congr)) '(z "is_set mz" (ax_mp pZeroNat yn_number)) '(by taut s cg z))
					(lemma 'lc_put_first 'local (append '((I N A B C D V J E F G H K L class)) (append (is-sets kinds) (is-sets others))) (cat (put kinds) " = " (put others) " → I = J") (at 0))
					(lemma 'lc_put_all 'local (append '((I N A B C D V J E F G H K L class)) (append (is-sets kinds) (is-sets others)))
						(cat (put kinds) " = " (put others) " → ((I = J ∧ N = E) ∧ A = F) ∧ ((B = G ∧ C = H) ∧ (D = K ∧ V = L))")
						(list 'iand (list 'iand (list 'iand (at 0) (at 1)) (at 2)) (list 'iand (list 'iand (at 3) (at 4)) (list 'iand (at 5) (at 6)))))
					(lemma 'lc_read_const 'local '((G class) (x f r t wa k nj nn na nb nc nd nv set) (bound n m e g h j set)) (from const-body)
						(list 'e1 (cat "r = br_put #1 wa x #0 #0 #0 k → " is " → ((#1 = nj ∧ wa = nn) ∧ x = na) ∧ ((#0 = nb ∧ #0 = nc) ∧ (#0 = nd ∧ k = nv))") (same-record 'lc_put_all '("#1" "wa" "x" "#0" "#0" "#0" "k")))
						'(q "#1 = nj → nj = #1" Teqcom)
						'(c1 "wa = nn ∧ k = nv → (f = yb_const wa k ↔ f = yb_const nn nv)" (by congr)) '(c2 "wa = nn ∧ k = nv → (yb_bits wa k ↔ yb_bits nn nv)" (by congr)) '(c3 "wa = nn → (t = yb_bv wa ↔ t = yb_bv nn)" (by congr))
						'(by taut e1 q c1 c2 c3))
					(lemma 'lc_read_binary 'local '((G class) (x f r t a b i w wa wb nj nn na nb nc nd nv set) (bound n m e g h j set)) (from binary-body)
						(list 'e1 (cat "r = br_put i w x a b #0 #0 → " is " → ((i = nj ∧ w = nn) ∧ x = na) ∧ ((a = nb ∧ b = nc) ∧ (#0 = nd ∧ #0 = nv))") (same-record 'lc_put_all '("i" "w" "x" "a" "b" "#0" "#0")))
						'(c1 "(i = nj ∧ w = nn) ∧ (a = nb ∧ b = nc) → (br_binary i w f a b wa wb ↔ br_binary nj nn f nb nc wa wb)" (by congr))
						'(c2 "a = nb → (pr a (yb_bv wa) ∈ G ↔ pr nb (yb_bv wa) ∈ G)" (by congr)) '(c3 "b = nc → (pr b (yb_bv wa) ∈ G ↔ pr nc (yb_bv wa) ∈ G)" (by congr))
						(list 'lk (cat "(" binary-body ") → " is " → " binary-here) '(by taut e1 c1 c2 c3))
						(list 'cg (cat "n = wa ∧ m = wb → (" binary-is " ↔ " binary-here ")") '(by congr))
						(list 'pk (cat "(" binary-here " ∧ n = wa) ∧ m = wb → " binary-is) '(by taut cg))
						(list 'z (cat binary-here " → ∃ n ∃ m " binary-is) '(!! xPut n xSetS (!! xPut m xSetS pk)))
						'(by taut lk z))
					(lemma 'lc_read_unary 'local '((G class) (x f r t a i w wa wb v nj nn na nb nc nd nv set) (bound n m e g h j set)) (from unary-body)
						(list 'unf (cat "br_unary i w v f a wa wb → " unary-is) 'Lid) '(ns "br_unary i w v f a wa wb → (((i = #7 ∨ i = #8) ∨ (i = #9 ∨ i = #10)) ∨ (i = #32 ∨ i = #34))" (by taut unf))
						(list 'mv (cat "i = nj → (((i = #7 ∨ i = #8) ∨ (i = #9 ∨ i = #10)) ∨ (i = #32 ∨ i = #34) ↔ ((nj = #7 ∨ nj = #8) ∨ (nj = #9 ∨ nj = #10)) ∨ (nj = #32 ∨ nj = #34))") '(by congr))
						(list 'e1 (cat "r = br_put i w x a #0 #0 v → " is " → i = nj") (same-record 'lc_put_first '("i" "w" "x" "a" "#0" "#0" "v")))
						'(by taut ns mv e1)))))
		(define steps
			(append (excluded "addr" '(b s k) addr-body 2 '("#0" "x" "b" "#0" "#0" "#0")) (append (excluded "word" '(a s) word-body 11 '("#0" "x" "a" "#0" "#0" "#0"))
				(append (excluded "code" '(a s) code-body 12 '("#0" "x" "a" "#0" "#0" "#0")) (append (excluded "load" '(l o) load-body 13 '("k" "x" "a" "#0" "#0" "o"))
					(append (excluded "cas" '(c o q) cas-body 125 '("k" "x" "a" "b" "c" "(pAdd o (pMul u8 q))")) (excluded "rmw" '(u o) rmw-body 126 '("k" "x" "a" "b" "#0" "(pAdd o (pMul u8 u))"))))))))
		(define system
			(append (excluded "map" '() mmap-body 18 '("#0" "x" "a" "#0" "#0" "#0")) (append (excluded "unmap" '() munmap-body 16 '("#0" "x" "a" "b" "#0" "#11"))
				(append (excluded "read" '() read-body 16 '("#0" "x" "a" "b" "c" "#0")) (append (excluded "list" '() list-body 16 '("#0" "x" "a" "b" "c" "#217"))
					(list (first 'w1 17 '("#0" "x" "a" "b" "c" "#0")) (number 'w2 17) (first 'w3 16 '("#0" "x" "a" "b" "c" "#1")) (number 'w4 16) (list 'write_l (from write-body) '(by taut w1 w2 w3 w4))
						(list 'c3 (from calls-3) '(by taut read_l list_l write_l)) (list 'c3x (from (cat "∃ c " calls-3)) '(!! eex c c3))
						(list 'c2 (from calls-2) '(by taut unmap_l c3x)) (list 'c2x (from (cat "∃ b " calls-2)) '(!! eex b c2))
						(list 'c1 (from calls-1) '(by taut map_l c2x)) (list 'c1x (from (cat "∃ a " calls-1)) '(!! eex a c1))))))))
		(define record-vars '(x f r t nj nn na nb nc nd nv set))
		(define F
			(add-decls F
				(list
					(apply lemma (append (list 'lc_read_call 'local (list '(G class) record-vars '(bound n m a b c e g h j set)) (from (cat "∃ a " calls-1))) (append system '(c1x))))
					(apply lemma (append (list 'lc_read_rest 'local (list '(W G class) record-vars '(bound n m a b c k l o q u s e g h j set))
							(from (cat "(∃ b ∃ s ∃ k (" addr-body ") ∨ (∃ a ∃ s (" word-body ") ∨ ∃ a ∃ s (" code-body "))) ∨ ∃ a ∃ k (" loads ")")))
						(append steps (list (list 'u1 (from updates) '(by taut cas_x rmw_x)) (list 'u2 (from (cat "∃ b " updates)) '(!! eex b u1)) (list 'u3 (from loads) '(by taut load_x u2)) (list 'u4 (from (cat "∃ a ∃ k (" loads ")")) (over '(a k) 'u3))
							'(by taut addr_x word_x code_x u4)))))
					(lemma 'lc_op_reads 'local (list '(W G class) record-vars '(bound n m a b c k l o q u s i w v wa wb e g h j set)) (cat "br_op W G x f r t → " is " → " goal)
						(list 'unf (cat "br_op W G x f r t → " op-body) 'Lid)
						(list 'a1 (from (cat "∃ wa ∃ k (" const-body ")")) (over '(wa k)'(!! lc_read_const n m e g h j)))
						(list 'a2 (from (cat "∃ a ∃ b ∃ i ∃ w ∃ wa ∃ wb (" binary-body ")")) (over '(a b i w wa wb)'(!! lc_read_binary n m e g h j)))
						(list 'a3 (from (cat "∃ a ∃ i ∃ w ∃ wa ∃ wb ∃ v (" unary-body ")")) (over '(a i w wa wb v) '(!! lc_read_unary n m e g h j)))
						(list 'a4 (from (cat "∃ a " calls-1)) '(!! lc_read_call n m a b c e g h j))
						(list 'a5 (from (cat "(∃ b ∃ s ∃ k (" addr-body ") ∨ (∃ a ∃ s (" word-body ") ∨ ∃ a ∃ s (" code-body "))) ∨ ∃ a ∃ k (" loads ")")) '(!! lc_read_rest n m a b c k l o q u s e g h j))
						'(by taut unf a1 a2 a3 a4 a5)))))

		# --1 number
		(define number-list '(2 7 8 9 10 32 34 11 12 13 125 126 18 16 17))
		(define (not-these c ks) # steps of `nj = c → ¬ nj = k`, and their names
			(define (name k) (sym "d" (dec k)))
			(cons (map (λ (k) (list (name k) (cat "nj = " (n c) " → ¬ nj = " (n k)) (list 'lc_not_number (bkM-ne c k)))) ks) (map name ks)))
		(define bin-const (not-these 1 (append number-list all-binary)))
		(define reads "br_op W G x f r t → ")
		(define (alu-theorem a)
			(define c (car a)) (define name (cadr a))
			(define out (not-these c (cons 1 number-list)))
			(define bin (not-these c (filter (λ (k) (not (= k c))) all-binary)))
			(define op (cat "f = yb_" name " nb nc"))
			(define (this n) (cat "((" op " ∧ " (if (list-ref a 2) (cat "nn = " n) "nn = mz") ") ∧ ((pr nb (yb_bv " n ") ∈ G ∧ pr nc (yb_bv " n ") ∈ G) ∧ (x = na ∧ t = yb_bv " n ")))"))
			(define reads-this (cat "∃ k " (this "k")))
			(list
				(apply lemma (append (list (sym "lc_binary_" name) 'local '((nj nn f nb nc n m set)) (cat "nj = " (n c) " → br_binary nj nn f nb nc n m → (" op " ∧ " (if (list-ref a 2) "nn = n" "nn = mz") ") ∧ m = n"))
					(cons binary-unfold (append (car bin) (list (append '(by taut unf) (cdr bin)))))))
				(apply lemma (append (list (sym "lc_reads_" name) 'local (list '(W G class) record-vars '(bound n m a b c k l o q u s i w v wa wb e g h j set)) (cat reads is " → nj = " (n c)" → " reads-this))
					(append (car out)
						(list (list 'rd (cat reads is " → " goal) '(!! lc_op_reads n m a b c k l o q u s i w v wa wb e g h j))
							(list 'b1 (cat "nj = " (n c) " → br_binary nj nn f nb nc n m → (" op " ∧ " (if (list-ref a 2) "nn = n" "nn = mz") ") ∧ m = n") (sym "lc_binary_" name))
							'(c1 "m = n → (t = yb_bv m ↔ t = yb_bv n)" (by congr))
							(list 'lk (cat "nj = " (n c) " → " binary-is " → " (this "n")) '(by taut b1 c1)) (list 'cg (cat "k = n → (" (this "k") " ↔ " (this "n") ")") '(by congr))
							(list 'pk (cat (this "n") " ∧ k = n → " (this "k")) '(by taut cg)) (list 'z (cat (this "n") " → " reads-this) '(!! xPut k xSetS pk))
							(list 'l2 (cat binary-is " → nj = " (n c) " → " reads-this) '(by taut lk z)) (list 'l3 (cat "∃ n ∃ m " binary-is " → nj = " (n c) " → " reads-this) '(!! eex n (!! eex m l2)))
							(append '(by taut rd l3) (cdr out))))))))
		(define F
			(add-decls F
				(append
					(list
						(lemma 'lc_not_number 'local '((I C K class) (n "¬ C = K")) "I = C → ¬ I = K" '(m "I = C → I = K → C = K" (exp (mEqTrd (opsSym anl) anr))) '(by taut m n))
						(apply lemma (append (list 'lc_binary_const 'local '((nj nn f nb nc n m set)) "nj = #1 → ¬ br_binary nj nn f nb nc n m") (cons binary-unfold (append (car bin-const) (list (append '(by taut unf) (cdr bin-const)))))))
						(let ((out (not-these 1 number-list)))
							(apply lemma (append (list 'lc_reads_const 'local (list '(W G class) record-vars '(bound n m a b c k l o q u s i w v wa wb e g h j set)) (cat reads is " → nj = #1 → (f = yb_const nn nv ∧ yb_bits nn nv) ∧ (x = na ∧ t = yb_bv nn)"))
								(append (car out)
									(list (list 'rd (cat reads is " → " goal) '(!! lc_op_reads n m a b c k l o q u s i w v wa wb e g h j)) '(b1 "nj = #1 → ¬ br_binary nj nn f nb nc n m" lc_binary_const)
										(list 'l2 (cat binary-is " → ¬ nj = #1") '(by taut b1)) (list 'l3 (cat "∃ n ∃ m " binary-is " → ¬ nj = #1") '(!! eex n (!! eex m l2)))
										(append '(by taut rd l3) (cdr out))))))))
					(foldr (λ (a r) (append (alu-theorem a) r)) '() alus))))
		))
