# The reader of YAIR (frontend/yair/text) and the check of types on small texts: which rule refuses a bad one, and where
# Usage: ya-elab -I . THIS

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx source eval) from-list)
	(frontend sx text read) (frontend yair text program) (frontend yair text check))

(define (sx-list l) (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil l))
(define (name-text n)
	(let loop ((n n) (out '())) (if (= n 0) (list->string out) (loop (quotient n 256) (cons (remainder n 256) out)))))
(define (datum d)
	(cond
		((eq? d 'dNil) '())
		((eq? (car d) 'dName) (string->symbol (name-text (nat->number (cadr d)))))
		((eq? (car d) 'dNumber) (nat->number (cadr d)))
		(else (cons (datum (cadr d)) (datum (caddr d))))))
# `ok`, `datums`, or the rule and the place
(define (outcome text)
	(let ((d (rd-text (sx-list (string->bytes text)))))
		(if (eq? d 'None) 'datums
			(let ((p (yr-program (cadr d))))
				(if (eq? (car p) 'yNo) (list (cadr p) (datum (caddr p)))
					(let ((r (yk-program (cadr p))))
						(if (eq? r 'ykOk) 'ok (list (cadr r) (map nat->number (from-list (caddr r)))))))))))

(define dialects "(dialect int) (dialect mem_raw) (dialect code_ptr) (dialect linux_amd64)")
# ITEMS behind a word `w`, a 0 and 1 of 1 bit, `c`, and an octet `o`: they are the items 3 and on of block 0
(define (body items)
	(string-append dialects "(block a () (let w (const 64 5)) (let c (const 1 1)) (let o (const 8 7)) " items ")"
		"(block b ((x (bv 64)) (r (code (bv 8)))) (linux_amd64_exit x)) (block e ((x (bv 8))) (let y (int_zext 64 x)) (linux_amd64_exit y))"
		"(block f ((r (code (bv 64) (code) (bv 8)))) (jump f (r)))"))
(define (to-f types) (body (string-append "(let q (code_ptr_code (code " types ") w)) (jump f (q))")))
(define (op text) (body (string-append text " (linux_amd64_exit w)")))
# the same with an object `n`: ITEMS are the items 4 and on
(define (objects items)
	(string-append "(dialect int) (dialect mem_raw) (dialect ref) (dialect linux_amd64)"
		"(block a () (let w (const 64 5)) (let c (const 1 1)) (let o (const 8 7)) (let n (ref_empty)) " items ")"
		"(block new ((r any) (x (bv 64))) (linux_amd64_exit x)) (block full () (jump a ())) (block e ((x any)) (jump e (x)))"
		"(block num ((x (bv 64))) (jump num (x))) (block to ((x (code any))) (jump to (x))) (block at ((x (code (bv 64)))) (jump at (x)))"))
(define (object text) (objects (string-append text " (linux_amd64_exit w)")))

(define good
	(list
		"(dialect linux_amd64) (dialect int) (block a () (let x (const 64 0)) (linux_amd64_exit x)) # end"
		# the dialects behind the blocks, and 1 twice
		"(block a () (let x (const 64 0)) (linux_amd64_exit x)) (dialect linux_amd64) (dialect linux_amd64)"
		(op "(let x (int_add w w)) (let y (int_sub x w)) (let z (int_eq o o)) (let u (int_ltu x y))")
		(op "(let x (int_zext 8 o)) (let y (int_trunc 1 w)) (let z (int_shl 70 o)) (let u (int_lshr 3 z)) (let v (int_eq u o))")
		(op "(let x (int_mul w w)) (let y (int_divu x w)) (let z (int_remu o o)) (let u (int_eq z o)) (let v (int_eq y w))")
		(op "(let x (int_and w w)) (let y (int_or x w)) (let z (int_xor x y)) (let u (int_lts x y)) (let v (int_eq u c))")
		(op "(let x (int_shlBy w w)) (let y (int_lshrBy x w)) (let z (int_ashrBy x y)) (let u (int_ashr 70 z)) (let v (int_eq u w))")
		(op "(let h (const 32 9)) (let x (int_divs h h)) (let y (int_rems x h)) (let z (int_ashr 0 y)) (let u (int_sext 64 z)) (let v (int_eq u w))")
		(op "(let x (mem_raw_load w 1 na)) (mem_raw_store w 1 x na)(let y (mem_raw_load w 8 na)) (mem_raw_store w 8 y na) (mem_raw_forget w y)")
		(op "(let x (linux_amd64_read w w w)) (let y (linux_amd64_write x w w)) (let z (linux_amd64_mmap y))")
		(op "(let x (linux_amd64_ask 8 w w w w)) (let y (linux_amd64_list x w w))")
		(body "(let r (addr e)) (let v (code_ptr_word r)) (let q (code_ptr_code (code (bv 8)) v)) (jump-indirect q (o))")
		(body "(let r (addr e)) (jump b (w r))")
		(body "(let q (addr e)) (let r (addr b)) (jump-indirect r (w q))")
		# both arms may set 1 name, and names of ops, blocks and forms are names
		(body "(branch c ((let x (const 64 0)) (linux_amd64_exit x)) ((let x (const 64 1)) (linux_amd64_exit x)))")
		(op "(let let (int_add w w)) (let block (int_add let w))")
		(op "(let int_add (int_add w w)) (let b (int_add int_add w)) (let na (int_add b b))")
		(op "(let m (const 64 #xffffffffffffffff)) (let n (const 1 1)) (let k (const 64 0))")
		(object "(let k (ref_kind)) (let y (any-eq n n)) (let s (any-read-slot n k)) (any-write-slot s w n)")
		(object "(let x (any-read-octets 8 n w)) (any-write-octets 8 n w x) (let y (any-read-octets 64 n w)) (any-write-octets 64 n y y)")
		(object "(let q (addr e)) (let v (to-any q)) (let u (to-any v)) (let p (cast (code any) u)) (let z (cast (code (bv 8) (code)) n))")
		(object "(let x (mem_raw_load w 8 na))")
		(object "(let i (const 64 #x1ffffffffffffffd)) (let x (any-read-slot n i)) (let j (const 64 #x1ffffffffffffffe)) (let y (any-read-octets 8 n j))")
		(objects "(let q (addr e)) (jump-indirect q (n))")
		(objects "(ref_new w w (new (w)) (full ()))") (objects "(ref_new w w (e ()) (e (n)))")
		# the words of `ref` are names without the dialect, those of an `any` need none
		(op "(let ref_new (int_add w w)) (let ref_kind (int_add ref_new w))")
		"(dialect linux_amd64) (block a () (let x (const 64 0)) (linux_amd64_exit x)) (block b ((r any)) (let y (any-eq r r)) (jump b (r)))"))

(define bad
	(list
		(list "(" 'datums) (list "(block a \"x\")" 'datums)
		# the forms of a text
		(list "" '(ykStart ())) (list "(dialect int)" '(ykStart ()))
		(list "a" '(whyItem a)) (list "(a)" '(whyItem (a))) (list "(a b)" '(whyItem a)) (list "(block)" '(whyItem (block)))
		(list "(dialect float)" '(whyItem float)) (list "(dialect int 1)" '(whyItem int)) (list "(import int)" '(whyItem import))
		(list "(block a () (jump a ())) (block a ())" '(whyTwice a)) (list "(block a)" '(whyItem (a ())))
		(list "(block a ((x (bv 64))) (jump a (x)))" '(ykStart (0)))
		# parameters and types
		(list "(block a ((x (bv 1)) (x (bv 1))))" '(whyTwice (a x)))
		(list "(block a ((x (bv)) ))" '(whyType (a (x (bv))))) (list "(block a ((x (bv 1) 1)))" '(whyType (a (x (bv 1) 1))))
		(list "(block a ((x (code (int 1)))))" '(whyType (a (x (code (int 1)))))) (list "(block a (x))" '(whyItem (a (x))))
		(list "(block a () (jump b (a))) (block b ((x any)) (jump b (x)))" '(whyOp (a (jump b (a)))))
		(list "(block a () (jump a ())) (block b ((x word)) (jump b (x)))" '(whyType (b (x word))))
		(list "(block a () (jump a ())) (block b ((x any 1)) (jump b (x)))" '(whyType (b (x any 1))))
		(list "(block a () (jump a ())) (block b ((x (any))) (jump b (x)))" '(whyType (b (x (any)))))
		(list "(block a () (jump a ())) (block b ((x (bv 65))) (jump b (x)))" '(ykWidth (1)))
		(list "(block a () (jump a ())) (block b ((x (code (bv 1) (bv 0)))) (jump b (x)))" '(ykWidth (1)))
		(list "(block a () (jump a ())) (block b ((x any) (y (bv 0))) (jump b (x y)))" '(ykWidth (1)))
		(list "(block a () (jump a ())) (block b ((x (code)) (y (bv 0))) (jump b (x y)))" '(ykWidth (1)))
		# items
		(list (body "") '(whyEnd (a ()))) (list "(block a ())" '(whyEnd (a ()))) (list (body "w") '(whyItem (a (w)))) (list (op "(let x)") '(whyItem (a (let x))))
		(list (op "(assume w)") '(whyItem (a (assume w)))) (list (op "(let (x) (const 64 1))") '(whyItem (a (let (x) (const 64 1)))))
		(list (op "(let w (const 64 1))") '(whyTwice (a (let w (const 64 1)))))
		(list (body "(branch c ((let w (const 64 1))) ())") '(whyTwice (a (let w (const 64 1)))))
		(list (body "(jump a ()) (jump a ())") '(whyEnd (a (jump a ())))) (list (body "(branch c () ()) (jump a ())") '(whyEnd (a (branch c))))
		(list (body "(branch c ((jump a ())) ())") '(whyEnd (a ()))) (list (body "(branch c ((jump a ())))") '(whyItem (a (branch))))
		(list (body "(branch n ((jump a ())) ((jump a ())))") '(whyOp (a (branch n))))
		# a name of the other arm, and one that comes later
		(list (body "(branch c ((let x (const 64 1)) (jump a ())) ((linux_amd64_exit x)))") '(whyOp (a (linux_amd64_exit x))))
		(list (op "(let x (int_add y w)) (let y (int_add w w))") '(whyOp (a (let x (int_add y w)))))
		(list (op "(let x (int_add x w))") '(whyOp (a (let x (int_add x w)))))
		(list (body "(jump c ())") '(whyOp (a (jump c ())))) (list (body "(jump-indirect b ())") '(whyOp (a (jump-indirect b ()))))
		(list (body "(jump b (w n))") '(whyOp (a (jump b (w n))))) (list (body "(jump b w)") '(whyOp (a (jump b w))))
		(list (body "(linux_amd64_exit)") '(whyOp (a (linux_amd64_exit)))) (list (body "(linux_amd64_exit 1)") '(whyOp (a (linux_amd64_exit 1))))
		# operands
		(list (op "(let x w)") '(whyOp (a (let x w)))) (list (op "(let x (int_div w w))") '(whyOp (a (let x (int_div w w)))))
		(list (op "(let x (int_add w 1))") '(whyOp (a (let x (int_add w 1))))) (list (op "(let x (int_add w))") '(whyOp (a (let x (int_add w)))))
		(list (op "(let x (int_add w w w))") '(whyOp (a (let x (int_add w w w)))))
		(list (op "(let x (int_shl w 1))") '(whyOp (a (let x (int_shl w 1))))) (list (op "(let x (int_shl w w))") '(whyOp (a (let x (int_shl w w)))))
		(list (op "(let x (const 64))") '(whyOp (a (let x (const 64))))) (list (op "(let x (addr w))") '(whyOp (a (let x (addr w)))))
		(list (op "(let x (mem_raw_load w 8))") '(whyOp (a (let x (mem_raw_load w 8)))))
		(list (op "(let x (mem_raw_load w 8 acq))") '(whyOp (a (let x (mem_raw_load w 8 acq)))))
		(list (op "(let x (code_ptr_code (bv 8) w))") '(whyOp (a (let x (code_ptr_code (bv 8) w)))))
		(list (op "(let na (int_add w w)) (let x (mem_raw_load w 8 na))") '(whyOp (a (let x (mem_raw_load w 8 na)))))
		# an op of a dialect that is not declared
		(list "(block a () (let x (int_add x x)))" '(whyOp (a (let x (int_add x x)))))
		(list "(block a () (linux_amd64_exit x))" '(whyItem (a (linux_amd64_exit x))))
		# types of operands
		(list (op "(let x (const 0 0))") '(ykWidth (0 3))) (list (op "(let x (const 65 0))") '(ykWidth (0 3)))
		(list (op "(let x (const 8 256))") '(ykConst (0 3))) (list (op "(let x (const 64 #x10000000000000000))") '(ykConst (0 3)))
		(list (op "(let x (int_add w o))") '(ykType (0 3))) (list (op "(let r (addr b)) (let x (int_add r r))") '(ykType (0 4)))
		(list (op "(let x (int_mul w o))") '(ykType (0 3))) (list (op "(let x (int_divu o w))") '(ykType (0 3)))
		(list (op "(let r (addr b)) (let x (int_remu r r))") '(ykType (0 4)))
		# only 32 and 64 bits, the same for both operands, also of a count
		(list (op "(let x (int_and o o))") '(ykType (0 3))) (list (op "(let x (int_or c c))") '(ykType (0 3))) (list (op "(let x (int_xor w o))") '(ykType (0 3)))
		(list (op "(let x (int_shlBy w o))") '(ykType (0 3))) (list (op "(let x (int_lshrBy o o))") '(ykType (0 3)))
		(list (op "(let h (const 32 1)) (let x (int_ashrBy w h))") '(ykType (0 4))) (list (op "(let h (const 32 1)) (let x (int_divs h w))") '(ykType (0 4)))
		(list (op "(let h (const 33 1)) (let x (int_rems h h))") '(ykType (0 4))) (list (op "(let x (int_lts o o))") '(ykType (0 3)))
		(list (op "(let x (int_ashr 1 o))") '(ykType (0 3))) (list (op "(let r (addr b)) (let x (int_ashr 1 r))") '(ykType (0 4)))
		(list (op "(let x (int_sext 64 w))") '(ykType (0 3))) (list (op "(let x (int_sext 64 o))") '(ykType (0 3)))
		(list (op "(let h (const 32 1)) (let x (int_sext 32 h))") '(ykResize (0 4))) (list (op "(let h (const 32 1)) (let x (int_sext 63 h))") '(ykResize (0 4)))
		(list (op "(let x (int_ashr w w))") '(whyOp (a (let x (int_ashr w w))))) (list (op "(let x (int_ashrBy 1 w))") '(whyOp (a (let x (int_ashrBy 1 w)))))
		(list (op "(let x (int_not w))") '(whyOp (a (let x (int_not w)))))
		(list (op "(let r (addr b)) (let x (int_eq r r))") '(ykType (0 4))) (list (op "(let r (addr b)) (let x (int_shl 1 r))") '(ykType (0 4)))
		(list (op "(let x (int_zext 8 w))") '(ykResize (0 3))) (list (op "(let x (int_trunc 64 o))") '(ykResize (0 3)))
		(list (op "(let x (int_zext 65 w))") '(ykWidth (0 3))) (list (op "(let x (int_trunc 0 o))") '(ykWidth (0 3)))
		(list (op "(let x (mem_raw_load w 4 na))") '(ykOctets (0 3))) (list (op "(mem_raw_store w 2 w na)") '(ykOctets (0 3)))
		(list (op "(let x (mem_raw_load o 8 na))") '(ykType (0 3))) (list (op "(mem_raw_store w 8 o na)") '(ykType (0 3)))
		(list (op "(mem_raw_store w 1 w na)") '(ykType (0 3))) (list (op "(mem_raw_store o 8 w na)") '(ykType (0 3)))
		(list (op "(mem_raw_forget w o)") '(ykType (0 3))) (list (op "(mem_raw_forget o w)") '(ykType (0 3)))
		(list (op "(let r (addr b)) (let x (int_zext 64 r))") '(ykType (0 4))) (list (op "(let r (addr b)) (let x (int_trunc 1 r))") '(ykType (0 4)))
		(list (op "(let x (linux_amd64_mmap o))") '(ykType (0 3))) (list (op "(let x (linux_amd64_write o w w))") '(ykType (0 3)))
		(list (op "(let x (linux_amd64_write w o w))") '(ykType (0 3))) (list (op "(let x (linux_amd64_read w w o))") '(ykType (0 3)))
		(list (op "(let x (linux_amd64_ask 8 w w w o))") '(ykType (0 3))) (list (op "(let x (linux_amd64_list w w o))") '(ykType (0 3)))
		(list (op "(let x (code_ptr_word w))") '(ykType (0 3))) (list (op "(let x (code_ptr_code (code) o))") '(ykType (0 3)))
		(list (op "(let x (code_ptr_code (code (bv 0)) w))") '(ykWidth (0 3)))
		(list (op "(let x (mem_raw_store w 8 w na))") '(ykNoValue (0 3))) (list (op "(int_add w w)") '(ykUnused (0 3)))
		(list (body "(linux_amd64_exit o)") '(ykType (0 3))) (list (body "(branch w ((jump a ())) ((jump a ())))") '(ykType (0 3)))
		# objects: ops that are not there yet, by their names
		(list (object "(let k (any-get-kind n))") '(ykLater (0 4))) (list (object "(let k (any-num-slots n))") '(ykLater (0 4)))
		(list (object "(any-num-octets n)") '(ykLater (0 4)))
		(list (objects "(ref_newOpaque w)") '(whyLater (a (ref_newOpaque w))))
		(list "(block a () (let x (ref_empty)) (jump a ()))" '(whyOp (a (let x (ref_empty)))))
		(list "(block a () (ref_newOpaque))" '(whyItem (a (ref_newOpaque))))
		# their operands
		(list (object "(let x (ref_empty w))") '(whyOp (a (let x (ref_empty w))))) (list (object "(let x (ref_kind w))") '(whyOp (a (let x (ref_kind w)))))
		(list (object "(let x (any-read-octets 7 n w))") '(whyOp (a (let x (any-read-octets 7 n w)))))
		(list (object "(let x (any-read-octets 0 n w))") '(whyOp (a (let x (any-read-octets 0 n w)))))
		(list (object "(let x (any-read-octets 32 n w))") '(ykOctets (0 4))) (list (object "(any-write-octets 16 n w o)") '(ykOctets (0 4)))
		(list (object "(let x (any-read-slot n 1))") '(whyOp (a (let x (any-read-slot n 1)))))
		(list (object "(let x (to-any w))") '(ykType (0 4))) (list (object "(let x (cast (code) w))") '(ykType (0 4)))
		(list (object "(let x (cast any n))") '(whyOp (a (let x (cast any n))))) (list (object "(let x (cast (bv 64) n))") '(whyOp (a (let x (cast (bv 64) n)))))
		(list (object "(let x (cast (code (bv 0)) n))") '(ykWidth (0 4)))
		(list (object "(let x (any-eq n w))") '(ykType (0 4))) (list (object "(let x (any-eq w n))") '(ykType (0 4)))
		(list (object "(let x (int_eq n n))") '(ykType (0 4)))
		(list (object "(let x (any-read-slot w w))") '(ykType (0 4))) (list (object "(let x (any-read-slot n o))") '(ykType (0 4)))
		(list (object "(any-write-slot w w n)") '(ykType (0 4))) (list (object "(any-write-slot n o n)") '(ykType (0 4)))
		(list (object "(any-write-slot n w w)") '(ykType (0 4)))
		(list (object "(let x (any-read-octets 8 w w))") '(ykType (0 4))) (list (object "(let x (any-read-octets 8 n o))") '(ykType (0 4)))
		(list (object "(any-write-octets 8 w w o)") '(ykType (0 4))) (list (object "(any-write-octets 8 n o o)") '(ykType (0 4)))
		(list (object "(any-write-octets 8 n w w)") '(ykType (0 4)))
		# the lowering makes the offset of a slot from a constant
		(list (object "(let i (const 64 #x1ffffffffffffffe)) (let x (any-read-slot n i))") '(ykIndex (0 5)))
		(list (object "(let i (const 64 #x1ffffffffffffffe)) (any-write-slot n i n)") '(ykIndex (0 5)))
		(list (objects "(let i (const 64 #x1ffffffffffffffe)) (branch c ((jump full ())) ((any-write-slot n i n) (jump full ())))") '(ykIndex (0 5 1 0)))
		(list (object "(let i (const 64 #x1ffffffffffffffe)) (any-write-slot n w n) (any-write-slot n i n)") '(ykIndex (0 6)))
		(list (object "(any-read-slot n w)") '(ykUnused (0 4))) (list (object "(let x (any-write-slot n w n))") '(ykNoValue (0 4)))
		(list (objects "(linux_amd64_exit n)") '(ykType (0 4)))
		(list (string-append "(dialect code_ptr)" (object "(let q (addr e)) (let x (code_ptr_word q))")) '(ykCodePtr (0 5)))
		(list (string-append "(dialect code_ptr)" (object "(let q (code_ptr_code (code) w))")) '(ykCodePtr (0 4)))
		(list (string-append "(dialect code_ptr)" (object "(let q (code_ptr_code (code any) w))")) '(whyOp (a (let q (code_ptr_code (code any) w)))))
		(list (objects "(ref_new w w (new (w)))") '(whyOp (a (ref_new w w (new (w))))))
		(list (objects "(ref_new w 1 (new (w)) (full ()))") '(whyOp (a (ref_new w 1 (new (w)) (full ())))))
		(list (objects "(ref_new w w (new w) (full ()))") '(whyOp (a (ref_new w w (new w) (full ())))))
		(list (objects "(ref_new w w (w (w)) (full ()))") '(whyOp (a (ref_new w w (w (w)) (full ())))))
		(list (objects "(ref_new w w (new (w)) (full ())) (jump a ())") '(whyEnd (a (ref_new w w (new (w)) (full ())))))
		(list (objects "(ref_new w o (new (w)) (full ()))") '(ykType (0 4))) (list (objects "(ref_new n w (new (w)) (full ()))") '(ykType (0 4)))
		(list (objects "(ref_new w w (new ()) (full ()))") '(ykArgs (0 4))) (list (objects "(ref_new w w (new (n w)) (full ()))") '(ykArgs (0 4)))
		(list (objects "(ref_new w w (full ()) (full ()))") '(ykArgs (0 4))) (list (objects "(ref_new w w (e ()) (e ()))") '(ykArgs (0 4)))
		(list (objects "(ref_new w w (num ()) (full ()))") '(ykArgs (0 4))) (list (objects "(ref_new w w (to ()) (full ()))") '(ykArgs (0 4)))
		(list (objects "(ref_new w w (e ()) (e (w)))") '(ykArgs (0 4)))
		# an `any`, a word and a `code` are 3 types, also within a `code`
		(list (objects "(jump num (n))") '(ykArgs (0 4))) (list (objects "(jump to (n))") '(ykArgs (0 4)))
		(list (objects "(jump e (w))") '(ykArgs (0 4))) (list (objects "(let q (addr e)) (jump e (q))") '(ykArgs (0 5)))
		(list (objects "(let q (addr e)) (jump at (q))") '(ykArgs (0 5))) (list (objects "(let q (addr num)) (jump to (q))") '(ykArgs (0 5)))
		(list (objects "(let q (addr full)) (jump to (q))") '(ykArgs (0 5))) (list (objects "(let q (addr new)) (jump to (q))") '(ykArgs (0 5)))
		(list (objects "(let q (addr e)) (jump-indirect q (w))") '(ykArgs (0 5)))
		# arguments, and a place in an arm
		(list (body "(jump b (w))") '(ykArgs (0 3))) (list (body "(jump b (w w))") '(ykArgs (0 3))) (list (body "(jump a (w))") '(ykArgs (0 3)))
		(list (body "(let r (addr b)) (jump b (w r))") '(ykArgs (0 4))) (list (body "(jump-indirect w ())") '(ykType (0 3)))
		(list (body "(let r (addr e)) (jump-indirect r (w))") '(ykArgs (0 4)))
		(list (to-f "(bv 64) (code) (bv 8)") 'ok) (list (to-f "(bv 64) (code) (bv 1)") '(ykArgs (0 4)))
		(list (to-f "(bv 64) (bv 8) (bv 8)") '(ykArgs (0 4))) (list (to-f "(bv 64) (code)") '(ykArgs (0 4)))
		(list (to-f "(bv 64) (code) (bv 8) (bv 8)") '(ykArgs (0 4))) (list (to-f "(bv 64) (code (code)) (bv 8)") '(ykArgs (0 4)))
		(list (body "(branch c ((jump a ())) ((let x (const 64 1)) (branch c ((linux_amd64_exit o)) ((jump a ())))))") '(ykType (0 3 1 1 0 0)))
		(list (string-append (body "(jump a ())") "(block z () (linux_amd64_exit z))") '(whyOp (z (linux_amd64_exit z))))
		(list (string-append (body "(jump a ())") "(block z () (let x (const 8 0)) (linux_amd64_exit x))") '(ykType (4 1)))))

# a block of N names, behind MORE
(define (names more n)
	(list->string
		(append (string->list (string-append more "(dialect linux_amd64) (block a () "))
			(let loop ((i 1) (out (string->list (string-append "(linux_amd64_exit x" (number->string n 10) "))"))))
				(if (> i n) out
					(loop (+ i 1)
						(append (string->list (string-append "(let x" (number->string (- (+ n 1) i) 10) " (const 64 0)) ")) out)))))))

# the same for a block of N parameters
(define (parameters n)
	(list->string
		(append (string->list "(block a () (jump a ())) (block b (")
			(let loop ((i 1) (out (string->list ") (jump a ()))")))
				(if (> i n) out (loop (+ i 1) (append (string->list (string-append "(x" (number->string i 10) " (bv 64)) ")) out)))))))

# a program with objects whose first block has nothing of them
(define first "(block z () (jump a ())) (block b ((r any)) (jump b (r)))")
(define many
	(list (list (names "" 4095) 'ok) (list (names "" 4096) '(ykNames (0 4095)))
		(list (parameters 4095) 'ok) (list (parameters 4096) '(ykNames (1)))
		(list (names first 4092) 'ok) (list (names first 4093) '(ykNames (2 4092)))))

(define (main sys)
	(let loop ((l (append (map (λ (t) (list t 'ok)) good) bad many)) (n 0) (wrong 0))
		(cond
			((null? l) (write-stdout sys (string-append "yair-text cases: " (number->string n 10) ", " (number->string wrong 10) " wrong\n")) (if (= wrong 0) 0 1))
			((equal? (outcome (car (car l))) (cadr (car l))) (loop (cdr l) (+ n 1) wrong))
			(else
				(write-stderr sys (string-append (list->string (render (outcome (car (car l))) '())) " and not " (list->string (render (cadr (car l)) '())) ": " (car (car l)) "\n"))
				(loop (cdr l) (+ n 1) (+ wrong 1))))))
