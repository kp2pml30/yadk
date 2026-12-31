# M-YAIR to the raw text of YAIR (docs/spec/bootstrap.yamd, M-YAIR). It isn't trusted: a program means what comes out. The forms are in
# README.md
#
# A block is expanded from its start to its end with the rest of the work as a function. A name of the text has a name in the output,
# which no other value of the same body has, so all that comes later can still use it. Where a body is cut, by a loop or behind an `if`,
# the new block gets the names that it uses; constants are made again instead
(define-library (frontend myair expand)
	(import (owl toplevel) (only (frontend lisp expand read) complain place-of peel put-at))
	(export expand-program blocks-of notes-of block-name block-params block-items block-place strip)
	(begin
		(define (strip x) (let ((d (peel x))) (if (pair? d) (map strip d) d)))
		(define (find p l) (cond ((null? l) #f) ((p (car l)) (car l)) (else (find p (cdr l)))))
		(define (count l) (fold (λ (n _) (+ n 1)) 0 l))
		(define (name? x) (symbol? (peel x)))
		(define (head x) (let ((d (peel x))) (and (pair? d) (name? (car d)) (peel (car d)))))
		# the names that the reader of YAIR takes
		(define (letter? c) (or (<= 97 c 122) (<= 65 c 90) (= c 95)))
		(define (plain? s)
			(let ((l (string->list (symbol->string s))))
				(and (letter? (car l)) (every (λ (c) (or (letter? c) (<= 48 c 57) (memv c '(42 43 45 62 63)))) l))))
		# of the accesses of raw memory and of the fences; no value has such a name
		(define orders '(na rlx acq rel acq_rel sc))
		(define (new-name x at)
			(let ((s (peel x)) (at (place-of x at)))
				(cond
					((not (symbol? s)) (complain at "a name has to be here"))
					((or (memq s orders) (not (plain? s))) (complain at (str "not a name of YAIR: " s)))
					(else s))))

		# -- The ops of YAIR: the kinds of their operands and the type of the value, #f for none. An operand is a value, a number, a type, a
		# block, or one of a list of orders; the numbers in front are those of the operands
		(define (word? t) (and (pair? t) (eq? (car t) 'bv)))
		(define (bits n) (list 'bv n))
		(define ops
			(let ((same (λ (as) (cadr (car as)))) (word (λ (as) (bits 64))) (bit (λ (as) (bits 1))) (object (λ (as) 'any)) (none (λ (as) #f))
					(width (λ (as) (bits (car as)))) (octets (λ (as) (bits (* 8 (cadr as))))))
				(list
					(list 'const '(number number) width)
					(list 'int_add '(value same) same) (list 'int_sub '(value same) same)
					(list 'int_mul '(value same) same) (list 'int_divu '(value same) same) (list 'int_remu '(value same) same)
					(list 'int_eq '(value same) bit) (list 'int_ltu '(value same) bit)
					(list 'int_zext '(number value) width) (list 'int_trunc '(number value) width)
					(list 'int_shl '(number value) (λ (as) (cadr (cadr as)))) (list 'int_lshr '(number value) (λ (as) (cadr (cadr as))))
					(list 'int_and '(value same) same) (list 'int_or '(value same) same) (list 'int_xor '(value same) same)
					(list 'int_shlBy '(value same) same) (list 'int_lshrBy '(value same) same) (list 'int_ashrBy '(value same) same)
					(list 'int_ashr '(number value) (λ (as) (cadr (cadr as)))) (list 'int_lts '(value same) bit) (list 'int_sext '(number value) width)
					(list 'int_divs '(value same) same) (list 'int_rems '(value same) same)
					(list 'mem_raw_load '(value number (na rlx acq)) octets) (list 'mem_raw_store '(value number stored (na rlx rel)) none)
					(list 'mem_raw_cas '(value number stored stored (rlx acq rel acq_rel) (rlx acq)) octets)
					(list 'mem_raw_exchange '(value number stored (rlx acq rel acq_rel)) octets) (list 'mem_raw_fetchAdd '(value number stored (rlx acq rel acq_rel)) octets)
					(list 'mem_raw_fetchAnd '(value number stored (rlx acq rel acq_rel)) octets) (list 'mem_raw_fetchOr '(value number stored (rlx acq rel acq_rel)) octets)
					(list 'mem_raw_fence '((acq rel acq_rel sc)) none)
					(list 'mem_raw_forget '(value value) none)
					(list 'code_ptr_word '(value) word) (list 'code_ptr_code '(type value) car)
					(list 'linux_amd64_read '(value value value) word) (list 'linux_amd64_write '(value value value) word)
					(list 'linux_amd64_mmap '(value) word)
					(list 'linux_amd64_ask '(number value value value value) word) (list 'linux_amd64_list '(value value value) word)
					(list 'wasm_grow '(value) word)
					(list 'wasip1_fd_read '(value value value value) word) (list 'wasip1_fd_write '(value value value value) word)
					(list 'wasip1_path_open '(value value value value value value value value value) word) (list 'wasip1_fd_close '(value) word)
					(list 'wasip1_fd_sync '(value) word) (list 'wasip1_fd_seek '(value value value value) word)
					(list 'wasip1_fd_prestat_get '(value value) word) (list 'wasip1_fd_prestat_dir_name '(value value value) word)
					(list 'wasip1_fd_fdstat_get '(value value) word) (list 'wasip1_fd_filestat_get '(value value) word) (list 'wasip1_fd_readdir '(value value value value value) word)
					(list 'wasip1_path_create_directory '(value value value) word) (list 'wasip1_path_remove_directory '(value value value) word)
					(list 'wasip1_path_unlink_file '(value value value) word) (list 'wasip1_path_rename '(value value value value value value) word)
					(list 'code-to-any '(value) object) (list 'to-any '(value) object) (list 'cast '(type value) car) (list 'any-eq '(value value) bit)
					(list 'any-klass '(value) object) (list 'any-is-code '(value) bit) (list 'klass-flags '(value) (λ (as) (bits 3))) (list 'ref-plain-klass-klass '() object)
					(list 'any-num-slots '(value) word) (list 'any-num-octets '(value) word)
					(list 'any-read-slot '(value value) object) (list 'any-write-slot '(value value value) none)
					(list 'any-read-octets '(number value value) width) (list 'any-write-octets '(number value value wide) none)
					(list 'float_add '(value same) same) (list 'float_sub '(value same) same) (list 'float_mul '(value same) same) (list 'float_div '(value same) same)
					(list 'float_min '(value same) same) (list 'float_max '(value same) same) (list 'float_sqrt '(value) same)
					(list 'float_ceil '(value) same) (list 'float_floor '(value) same) (list 'float_trunc '(value) same) (list 'float_nearest '(value) same)
					(list 'float_eq '(value same) bit) (list 'float_ne '(value same) bit) (list 'float_lt '(value same) bit)
					(list 'float_gt '(value same) bit) (list 'float_le '(value same) bit) (list 'float_ge '(value same) bit)
					(list 'float_from_signed '(number value) width) (list 'float_from_unsigned '(number value) width)
					(list 'float_to_signed '(number value) width) (list 'float_to_unsigned '(number value) width) (list 'float_resize '(number value) width)
					(list 'ref_empty '() object) (list 'smallint_wrap '(small) object))))
		# the names that the reader of YAIR text has for ops and terminators
		(define names-in-text '((code-to-any . to-any) (ref-plain-new . ref_new)))
		(define (name-in-text h) (let ((p (assq h names-in-text))) (if p (cdr p) h)))

		# -- What the whole program knows, a list for each kind: a constant is (NAME . N), a structure (NAME SIZE (FIELD OFFSET OCTETS) ...) with
		# its start in the offsets, a macro (NAME ARGS TEMPLATE PLACE), a block (NAME . TYPES), a table (NAME BLOCK ...), a procedure (NAME
		# OFFSET OCTETS RESULT) with the place of its frame
		(define (all-of kind) (λ (g) (get g kind '())))
		(define (with g kind x) (put g kind (cons x (get g kind '()))))
		(define constants-of (all-of 'constant))
		(define structs-of (all-of 'struct))
		(define macros-of (all-of 'macro))
		(define heads-of (all-of 'head))
		(define tables-of (all-of 'table))
		(define procedures-of (all-of 'procedure))
		# (NAME BLOCK ...), the blocks as in the text
		(define unsealers-of (all-of 'unsealers))
		(define (stable? g) (pair? (get g 'stable '())))

		(define words '(let begin local items call return dispatch fill-table if when unless branch loop set jump jump-indirect linux_amd64_exit wasip1_proc_exit
			ref_new ref-plain-new ref-plain-klass-new ref-plain-new-with-klass ref_seal ref_unseal get field element size offset chars mask not int_not addr
			invariant + - * << >> = != < > <= >= span_len span_behind span_load span_store span_sub span_unpin any-span mem_raw_span smallint_unwrap))
		# the terminators of YAIR
		(define ends '(jump jump-indirect linux_amd64_exit wasip1_proc_exit ref_new ref-plain-new ref-plain-klass-new ref-plain-new-with-klass ref_seal ref_unseal))
		# whether NAME has a meaning at the head of a form
		(define (word-of name g) (cond ((assq name (macros-of g)) "a macro") ((or (memq name words) (assq name ops)) "a word of M-YAIR") (else #f)))
		# the operands of a form that name structures, fields, tables or blocks, where no value can be
		(define plain-places '((get 2 3) (set 2 3) (field 2 3) (element 2) (offset 1 2) (size 1) (call 1) (jump 1) (addr 1) (dispatch 1) (fill-table 1) (ref_seal 1) (ref_unseal 1)))
		# (NAME . LOOP?) of each name that the template T sets, but for the ARGS, which are those of the use
		(define (set-by t args)
			(define (one x loop? r) (if (and (name? x) (not (memq (peel x) args))) (cons (cons (peel x) loop?) r) r))
			(let walk ((t t) (r '()))
				(let ((d (peel t)))
					(if (not (pair? d)) r
						(let ((r (fold (λ (r x) (walk x r)) r d)) (as (cdr d)))
							(cond
								((and (eq? (head t) 'let) (pair? as))
									(if (pair? (peel (car as))) (fold (λ (r x) (one x #f r)) r (peel (car as))) (one (car as) #f r)))
								((and (eq? (head t) 'loop) (pair? as) (pair? (cdr as)) (or (pair? (peel (cadr as))) (null? (peel (cadr as)))))
									(fold (λ (r p) (if (pair? (peel p)) (one (car (peel p)) #f r) r)) (one (car as) #t r) (peel (cadr as))))
								(else r)))))))
		# the use of the macro M with ARGS: (NAME . DATUM) in OWN are names that it sets and constants, all else is of the place of the use
		(define (instance m args own at g)
			(let walk ((t (caddr m)))
				(let ((d (peel t)))
					(define (of x own?)
						(let ((b (or (assq x args) (and own? (assq x own))))) (if b (cdr b) (put-at at x))))
					(cond
						((symbol? d) (of d #t))
						((pair? d)
							(lets ((h (head t)) (arg (and h (assq h args))) (word (and h (not arg) (word-of h g))) (plain (if word (let ((p (assq h plain-places))) (if p (cdr p) '())) '())))
								(if (and arg (name? (cdr arg)) (assq (peel (cdr arg)) (macros-of g)))
									(complain at (str "the macro " (car m) " has " h " as the head of a form, which is the macro " (strip (cdr arg)) " here")))
								(put-at at
									(let loop ((xs d) (i 0))
										(cond
											((null? xs) '())
											((and (name? (car xs)) (or (memv i plain) (and word (= i 0)))) (cons (of (peel (car xs)) #f) (loop (cdr xs) (+ i 1))))
											(else (cons (walk (car xs)) (loop (cdr xs) (+ i 1)))))))))
						(else t)))))
		# (X N L): X with the macros at its head opened. A name that a macro sets gets a number from N on, so that it is another one for each
		# use; USED? says which names can't be taken. A loop has BLOCK in its name too, and with `stable-names` the number L
		(define (opened-from x n l used? block at g)
			(let ((m (and (head x) (assq (head x) (macros-of g)))) (at (place-of x at)))
				(if (not m) (list x n l)
					(lets ((args (cdr (peel x))) (names (set-by (caddr m) (cadr m))))
						(define (numbered n) (map (λ (s) (cons (car s) (string->symbol (if (cdr s) (str block "-" (car s) "+" (if (stable? g) l n)) (str (car s) "+" n))))) names))
						(if (not (= (count args) (count (cadr m))))
							(complain at (str "the macro " (car m) " takes " (count (cadr m)) " datums, here are " (count args))))
						(let loop ((n n))
							(let ((own (numbered n)))
								(if (find (λ (b) (used? (cdr b))) own) (loop (+ n 1))
									(opened-from (instance m (zip cons (cadr m) args) (append own (constants-of g)) at g) (+ n 1) (if (find cdr names) (+ l 1) l) used?
										block at g))))))))
		(define (opened x at g) (car (opened-from x 0 1 (λ (_) #f) 'loop at g)))

		(define arithmetic
			(list (cons '+ (λ (l) (fold + 0 l))) (cons '* (λ (l) (fold * 1 l)))
				(cons '- (λ (l) (and (= (count l) 2) (- (car l) (cadr l)))))
				(cons '<< (λ (l) (and (= (count l) 2) (* (car l) (expt 2 (cadr l))))))
				(cons '>> (λ (l) (and (= (count l) 2) (quotient (car l) (expt 2 (cadr l))))))))
		(define (struct-of x at g)
			(or (and (name? x) (assq (peel x) (structs-of g))) (complain (place-of x at) (str "no structure: " (strip x)))))
		# the name that has got a number in `opened-from`, as it stands in the macro
		(define (written s)
			(let loop ((l (reverse (string->list (symbol->string s)))) (digits? #f))
				(cond ((null? l) s) ((<= 48 (car l) 57) (loop (cdr l) #t)) ((and digits? (= (car l) 43) (pair? (cdr l))) (string->symbol (list->string (reverse (cdr l))))) (else s))))
		(define (field-of s x at)
			(or (and (name? x) (or (assq (peel x) (cddr s)) (assq (written (peel x)) (cddr s)))) (complain (place-of x at) (str "the structure " (car s) " has no field " (strip x)))))
		(define (operands x n at)
			(let ((as (cdr (peel x))))
				(if (= (count as) n) as (complain (place-of x at) (str (head x) " takes " n " operands, here are " (count as))))))
		# the number that X is, #f if it isn't known here; HIDDEN? says which names are no constants
		(define (number-of x at g hidden?)
			(lets ((x (opened x at g)) (at (place-of x at)) (d (peel x)) (h (head x)))
				(cond
					((integer? d) (if (< d 0) (complain at (str "below 0: " d)) d))
					((symbol? d) (let ((c (and (not (hidden? d)) (assq d (constants-of g))))) (and c (cdr c))))
					((not h) #f)
					((eq? h 'size)
						(lets ((s (car (operands x 1 at))) (t (and (name? s) (assq (peel s) (tables-of g))))) (if t (count (cdr t)) (cadr (struct-of s at g)))))
					((eq? h 'offset) (let ((as (operands x 2 at))) (cadr (field-of (struct-of (car as) at g) (cadr as) at))))
					((eq? h 'chars)
						(let ((t (peel (car (operands x 1 at)))))
							(if (not (string? t)) (complain at (str "chars takes a text, not " (strip t))))
							(let ((l (string->bytes t)))
								(if (> (length l) 8) (complain at (str "chars takes at most 8 octets, here are " (length l))))
								(foldr (λ (c n) (+ c (* 256 n))) 0 l))))
					((assq h arithmetic) =>
						(λ (f)
							(let ((ns (map (λ (a) (number-of a at g hidden?)) (cdr d))))
								(and (pair? ns) (every number? ns)
									(let ((n ((cdr f) ns)))
										(cond ((not n) (complain at (str h " takes 2 operands"))) ((< n 0) (complain at (str "below 0: " (strip x)))) (else n)))))))
					(else #f))))
		(define (number-here x at g) (or (number-of x at g (λ (_) #f)) (complain (place-of x at) (str "not a number that is known here: " (strip x)))))

		(define (check-width n at) (if (not (<= 1 n 64)) (complain at (str "a width is 1 to 64, not " n))))
		(define (append-all ls) (foldr append '() ls))
		# -- Spans (docs/spec/yair/span.yamd): 3 values, an owner, a start and a length. In a scope a span is 1 name with (KIND OWNER START
		# LENGTH), and `(KIND)` is its type until the text is written. An owner of nobody is the empty object, whose address is 0
		(define (span-type? t) (and (pair? t) (memq (car t) '(span span-pinned)) (null? (cdr t))))
		(define span-values (list (cons "-owner" 'any) (cons "-start" (bits 64)) (cons "-len" (bits 64))))
		# the type T with the spans in it as their 3 values
		(define (flat-type t)
			(if (and (pair? t) (eq? (car t) 'code))
				(cons 'code (foldr (λ (t r) (if (span-type? t) (append (map cdr span-values) r) (cons (flat-type t) r))) '() (cdr t)))
				t))
		# the names of the output that V is, and (NAME . TYPE) for each if T is the type of V
		(define (names-of v) (if (pair? v) (cdr v) (list v)))
		(define (typed-names v t) (if (pair? v) (zip (λ (n s) (cons n (cdr s))) (cdr v) span-values) (list (cons v t))))
		(define (type-here x at)
			(let ((t (strip x)))
				(if (and (word? t) (= (count t) 2) (integer? (cadr t))) (check-width (cadr t) (place-of x at)))
				(if (or (eq? t 'any) (and (pair? t) (eq? (car t) 'code)) (and (word? t) (= (count t) 2) (integer? (cadr t)))) t
					(complain (place-of x at) (str "no type: " t)))))
		# (NAME . TYPE) of X or (X TYPE), where X alone is a word
		(define (param x at)
			(let ((d (peel x)) (at (place-of x at)))
				(cond
					((symbol? d) (cons (new-name x at) (bits 64)))
					((and (pair? d) (= (count d) 2)) (cons (new-name (car d) at) (let ((t (strip (cadr d)))) (if (span-type? t) t (type-here (cadr d) at)))))
					(else (complain at "a parameter is NAME or (NAME TYPE)")))))
		(define (params-of x at)
			(let ((d (peel x))) (if (or (null? d) (pair? d)) (map (λ (p) (param p (place-of x at))) d) (complain (place-of x at) "a list of parameters has to be here"))))
		# (NAME . VALUE) for each of the parameters PS, where a span has the names NAME-owner and so on, or others if a parameter has one of them
		(define (param-values ps)
			(foldr
				(λ (p r)
					(define (named tail)
						(let loop ((n (str (car p) tail)))
							(if (find (λ (q) (eq? (car q) (string->symbol n))) ps) (loop (str n "+0")) (string->symbol n))))
					(cons (cons (car p) (if (span-type? (cdr p)) (cons (car (cdr p)) (map (λ (s) (named (car s))) span-values)) (car p))) r))
				'() ps))

		# -- The state of an expansion, which goes from body to body: a counter for names, the new blocks, the last one first, what is said
		# of loops, the name of the block of the text, a counter for the names of new blocks, which other names don't change
		# PASSED has the names from outside that a loop of the name passes on, as far as they are known
		(define-record-type state (state-of n blocks notes name made passed) state?
			(n st-n) (blocks st-blocks) (notes st-notes) (name st-name) (made st-made) (passed st-passed))
		(define-record-type block (flat-block name params items place) block? (name block-name) (params block-params) (items block-items) (place block-place))
		(define (make-block name params items place)
			(flat-block name (map (λ (p) (cons (car p) (flat-type (cdr p)))) params) items place))
		(define (with-n st n) (state-of n (st-blocks st) (st-notes st) (st-name st) (st-made st) (st-passed st)))
		(define (with-blocks st bs) (state-of (st-n st) bs (st-notes st) (st-name st) (st-made st) (st-passed st)))
		(define (with-passed st name vs) (state-of (st-n st) (st-blocks st) (st-notes st) (st-name st) (st-made st) (cons (cons name vs) (st-passed st))))
		# ST with what the later state LATER knows of loops
		(define (knowing st later) (state-of (st-n st) (st-blocks st) (st-notes st) (st-name st) (st-made st) (st-passed later)))
		(define (with-note st x) (state-of (st-n st) (st-blocks st) (cons x (st-notes st)) (st-name st) (st-made st) (st-passed st)))
		(define (with-made st m) (state-of (st-n st) (st-blocks st) (st-notes st) (st-name st) m (st-passed st)))

		# -- The scope at a place of a body. VARS are (NAME . VALUE), LOOPS those around it, ITEMS the output of this body, the last one
		# first. VALUES has (VALUE TYPE CONSTANT) for each name of the output that can be used, CONSTANT is (WIDTH . N) or #f
		(define-record-type scope (scope-of vars loops items values) scope? (vars sc-vars) (loops sc-loops) (items sc-items) (values sc-values))
		(define (with-var sc x v) (scope-of (cons (cons x v) (sc-vars sc)) (sc-loops sc) (sc-items sc) (sc-values sc)))
		(define (emptied sc) (scope-of (sc-vars sc) (sc-loops sc) '() (sc-values sc)))
		(define (emit sc item at) (scope-of (sc-vars sc) (sc-loops sc) (cons (put-at at item) (sc-items sc)) (sc-values sc)))
		(define (add-value sc v type constant) (scope-of (sc-vars sc) (sc-loops sc) (sc-items sc) (cons (list v type constant) (sc-values sc))))
		# the names of OUTER, with what the body of SC has
		(define (names-from outer sc) (scope-of (sc-vars outer) (sc-loops outer) (sc-items sc) (sc-values sc)))
		(define (type-of v sc) (cadr (assq v (sc-values sc))))
		(define (constant-of v sc) (caddr (assq v (sc-values sc))))
		(define (ended sc item at st) (cons (reverse (cons (put-at at item) (sc-items sc))) st))

		# (K NAME STATE): one that no value of SC has, X itself if it can be
		(define (fresh x sc st k)
			(let loop ((n (+ (st-n st) 1)))
				(let ((v (string->symbol (str x "+" n))))
					(if (assq v (sc-values sc)) (loop (+ n 1))
						(k v (with-n st n))))))
		(define (free-name x sc st k) (if (assq x (sc-values sc)) (fresh x sc st k) (k x st)))
		# the name of a new block
		(define (fresh-block g sc st k)
			(if (stable? g)
				(let ((m (+ (st-made st) 1))) (k (string->symbol (str (st-name st) "+" m)) (with-made st m)))
				(fresh (st-name st) sc st k)))

		(define (cddddr l) (cdr (cdddr l)))
		# the values that the items use
		(define (used items)
			(define (names l r) (foldr (λ (a r) (if (and (symbol? a) (not (memq a orders))) (cons a r) r)) r l))
			(define (of-op d r)
				(case (car d) ((addr) r) ((code_ptr_code cast) (cons (caddr d) r)) ((ref_sealed) (names (cddr d) r)) (else (names (cdr d) r))))
			(foldr
				(λ (i r)
					(let ((d (peel i)))
						(case (car d)
							((let) (of-op (caddr d) r))
							((branch) (cons (cadr d) (append (used (caddr d)) (append (used (cadddr d)) r))))
							((jump) (names (caddr d) r))
							((jump-indirect) (cons (cadr d) (names (caddr d) r)))
							((ref_new ref-plain-klass-new) (names (list (cadr d) (caddr d)) (names (cadr (cadddr d)) (names (cadr (car (cddddr d))) r))))
							((ref-plain-new-with-klass) (cons (cadr d) (names (cadr (caddr d)) (names (cadr (cadddr d)) r))))
							((ref_unseal) (cons (caddr d) (names (cadr (cadddr d)) (names (cadr (car (cddddr d))) r))))
							(else (of-op d r)))))
				'() items))
		(define (first-of-each values) (reverse (fold (λ (r v) (if (assq (car v) r) r (cons v r))) '() values)))
		# (VALUE TYPE CONSTANT) of what ITEMS use of VALUES, each once, the oldest first
		(define (taken items values)
			(let ((us (used items)))
				(fold (λ (r v) (if (and (memq (car v) us) (not (assq (car v) r))) (cons v r) r)) '() (first-of-each values))))
		(define (constants-again vs items at)
			(append (map (λ (v) (put-at at (list 'let (car v) (list 'const (car (caddr v)) (cdr (caddr v)))))) (filter caddr vs)) items))
		(define (values-only vs) (filter (λ (v) (not (caddr v))) vs))

		# -- Blocks

		# the block NAME with PS, (NAME . TYPE) each, and the blocks made of it: (BLOCKS NOTES)
		(define (expand-block g name ps items at)
			(define (hidden? sc) (λ (s) (assq s (sc-vars sc))))
			(define (known x at sc) (number-of x at g (hidden? sc)))
			(define (known-here x at sc) (or (known x at sc) (complain (place-of x at) (str "not a number that is known here: " (strip x)))))

			# -- Values: (K VALUE SCOPE STATE). BIND is the name in the output for a new value, or #f; WIDTH what a number gets, or #f

			(define (made op type constant bind at sc st k)
				# the ops with a type in them
				(define out (if (memq (car op) '(code_ptr_code cast)) (cons (car op) (cons (flat-type (cadr op)) (cddr op))) op))
				(define (done v st) (k v (add-value (emit sc (list 'let v out) at) v type constant) st))
				(if bind (done bind st) (fresh 't sc st done)))
			(define (literal n width bind at sc st k)
				(check-width (or width 64) at)
				(lets ((w (or width 64)) (there (and (not bind) (find (λ (v) (equal? (caddr v) (cons w n))) (sc-values sc)))))
					(cond
						((>= n (expt 2 w)) (complain at (str n " has more than " w " bits")))
						(there (k (car there) sc st))
						(else (made (list 'const w n) (bits w) (cons w n) bind at sc st k)))))
			(define (value x width bind at sc st k)
				(lets ((x (opened x at g)) (at (place-of x at)) (n (known x at sc)) (h (head x)))
					(cond
						(n (literal n width bind at sc st k))
						((name? x)
							(let ((v (assq (peel x) (sc-vars sc))))
								(cond
									((not v) (complain at (str "no such name here: " (peel x))))
									((pair? (cdr v)) (complain at (str (peel x) " is a span, which stands for no single value")))
									(else (k (cdr v) sc st)))))
						(h (operation h x width bind at sc st k))
						(else (complain at (str "no expression: " (strip x)))))))
			# -- Spans: (K V SCOPE STATE), where V is that of a span in a scope. All 3 values are made, in order, also those that nothing uses
			(define (span? x at sc)
				(let ((x (opened x at g)))
					(if (name? x) (let ((v (assq (peel x) (sc-vars sc)))) (and v (pair? (cdr v)))) (memq (head x) '(any-span mem_raw_span span_sub span_unpin)))))
			(define (word-value x at sc st k) (value x 64 #f at sc st (λ (v sc st) (wants-bits x v at sc 64) (k v sc st))))
			(define (added a x at sc st k)
				(if (equal? (known x at sc) 0) (k a sc st)
					(word-value x at sc st
						(λ (i sc st) (if (equal? (constant-of a sc) '(64 . 0)) (k i sc st) (made (list 'int_add a i) (bits 64) #f #f at sc st k))))))
			(define (span-value x at sc st k)
				(if (not (span? x at sc)) (complain (place-of x at) (str (strip x) " is no span")))
				(lets ((x (opened x at g)) (at (place-of x at)) (h (head x)))
					(define (words kind owner a n sc st)
						(word-value a at sc st (λ (a sc st) (word-value n at sc st (λ (n sc st) (k (list kind owner a n) sc st))))))
					(case h
						((any-span)
							(let ((as (operands x 3 at)))
								(value (car as) #f #f at sc st
									(λ (o sc st)
										(if (not (eq? (type-of o sc) 'any)) (complain at (str (strip (car as)) " is " (type-of o sc) ", not any")))
										(made (list 'any-octets-start o) (bits 64) #f #f at sc st
											(λ (start sc st)
												(added start (cadr as) at sc st
													(λ (a sc st) (word-value (caddr as) at sc st (λ (n sc st) (k (list 'span o a n) sc st)))))))))))
						((mem_raw_span)
							(let ((as (operands x 2 at))) (made '(ref_empty) 'any #f #f at sc st (λ (o sc st) (words 'span-pinned o (car as) (cadr as) sc st)))))
						((span_sub)
							(let ((as (operands x 3 at)))
								(span-value (car as) at sc st
									(λ (s sc st)
										(added (caddr s) (cadr as) at sc st
											(λ (a sc st) (word-value (caddr as) at sc st (λ (n sc st) (k (list (car s) (cadr s) a n) sc st)))))))))
						# no maker gives an owner to a span-pinned yet, so its address is the offset from nobody
						((span_unpin)
							(let ((s (car (operands x 1 at))))
								(span-value s at sc st
									(λ (v sc st)
										(if (not (eq? (car v) 'span-pinned)) (complain at (str (strip s) " is no span-pinned")))
										(k (cons 'span (cdr v)) sc st)))))
						(else (k (cdr (assq (peel x) (sc-vars sc))) sc st)))))
			(define (any-value x width at sc st k) (if (span? x at sc) (span-value x at sc st k) (value x width #f at sc st k)))
			(define (type-of-any v sc) (if (pair? v) (list (car v)) (type-of v sc)))
			# (K KIND BITS OWNER START SCOPE STATE) of an access to the span S at octet I
			# the alignment of an access that X says
			(define (aligned x at sc)
				(let ((n (known-here x at sc))) (if (not (memv n '(1 2 4 8))) (complain (place-of x at) (str "an alignment is 1, 2, 4 or 8, not " n)))))
			(define (reached n al s i at sc st k)
				(let ((n (known-here n at sc)))
					(if (not (memv n '(8 64))) (complain at (str "an access has 8 or 64 bits, not " n)))
					(aligned al at sc)
					(span-value s at sc st (λ (s sc st) (added (caddr s) i at sc st (λ (a sc st) (k (car s) n (cadr s) a sc st)))))))
			(define (width-of v at sc)
				(let ((t (type-of v sc))) (if (word? t) (cadr t) (complain at (str "not a number of bits but " t)))))
			(define (wants-bits x v at sc n)
				(if (not (equal? (type-of v sc) (bits n))) (complain (place-of x at) (str (strip x) " is " (type-of v sc) ", not " (bits n)))))
			# (K V W SCOPE STATE) for 2 values of 1 width, which a number takes from the other one
			(define (two a b width at sc st k)
				(define (second first other v sc st k)
					(value other (width-of v at sc) #f at sc st
						(λ (w sc st) (wants-bits other w at sc (width-of v at sc)) (k w sc st))))
				(if (and (known a at sc) (not (known b at sc)))
					(value b width #f at sc st (λ (w sc st) (second b a w sc st (λ (v sc st) (k v w sc st)))))
					(value a width #f at sc st (λ (v sc st) (second a b v sc st (λ (w sc st) (k v w sc st)))))))
			(define (no-procedure b at)
				(if (and (name? b) (assq (peel b) (procedures-of g))) (complain (place-of b at) (str (peel b) " is a procedure, which only a call gets to"))))
			(define (value-plus v n bind at sc st k)
				(if (= n 0) (k v sc st) (literal n 64 #f at sc st (λ (c sc st) (made (list 'int_add v c) (bits 64) #f bind at sc st k)))))
			(define (plus-offset x n width bind at sc st k)
				(value x 64 #f at sc st (λ (v sc st) (wants-bits x v at sc 64) (value-plus v n bind at sc st k))))
			# (K VALUE OCTETS SCOPE STATE) of the address of the field F of S at B, which has 1 or 8 octets
			(define (cell b s f at sc st k)
				(lets ((s (struct-of s at g)) (e (field-of s f at)))
					(if (not (memv (caddr e) '(1 8))) (complain (place-of f at) (str "the field " (car e) " has " (caddr e) " octets, not 1 or 8")))
					(plus-offset b (cadr e) 64 #f at sc st (λ (v sc st) (k v (caddr e) sc st)))))
			(define (operation h x width bind at sc st k)
				(define (n-operands n) (operands x n at))
				(define (both op type)
					(let ((as (n-operands 2)))
						(two (car as) (cadr as) #f at sc st (λ (v w sc st) (made (op v w) type #f bind at sc st k)))))
				(define (negated op)
					(let ((as (n-operands 2)))
						(two (car as) (cadr as) #f at sc st (λ (v w sc st) (made (op v w) (bits 1) #f #f at sc st (λ (v sc st) (no v sc st)))))))
				(define (no v sc st) (literal 0 1 #f at sc st (λ (z sc st) (made (list 'int_eq v z) (bits 1) #f bind at sc st k))))
				(define (sum op as)
					(let loop ((a (car as)) (as (cdr as)) (sc sc) (st st))
						(if (null? as) (value a width bind at sc st k)
							(two a (car as) width at sc st
								(λ (v w sc st)
									(let ((last? (null? (cdr as))))
										(made (list op v w) (type-of v sc) #f (and last? bind) at sc st
											(λ (r sc st) (if last? (k r sc st) (more op r (cdr as) sc st))))))))))
				(define (more op v as sc st)
					(value (car as) (width-of v at sc) #f at sc st
						(λ (w sc st)
							(wants-bits (car as) w at sc (width-of v at sc))
							(let ((last? (null? (cdr as))))
								(made (list op v w) (type-of v sc) #f (and last? bind) at sc st
									(λ (r sc st) (if last? (k r sc st) (more op r (cdr as) sc st))))))))
				(define (shifted op a n)
					(value a width #f at sc st
						(λ (v sc st)
							(width-of v at sc)
							(if (>= n (width-of v at sc)) (complain at (str "a shift by " n ", but the value has " (width-of v at sc) " bits")))
							(if (= n 0) (k v sc st) (made (list op n v) (type-of v sc) #f bind at sc st k)))))
				(define (log2 n) (let loop ((i 0)) (cond ((= n (expt 2 i)) i) ((> (expt 2 i) n) #f) (else (loop (+ i 1))))))
				(case h
					((+) (if (< (count (peel x)) 3) (complain at "+ takes at least 2 operands")) (sum 'int_add (cdr (peel x))))
					((-) (sum 'int_sub (n-operands 2)))
					((*)
						(lets ((as (n-operands 2)) (n (known (car as) at sc)) (m (or n (known (cadr as) at sc))) (a (if n (cadr as) (car as))) (i (and m (log2 m))))
							(if (not i) (complain at "* takes a value and a power of 2"))
							(shifted 'int_shl a i)))
					((<< >>) (let ((as (n-operands 2))) (shifted (if (eq? h '<<) 'int_shl 'int_lshr) (car as) (known-here (cadr as) at sc))))
					((=) (both (λ (v w) (list 'int_eq v w)) (bits 1)))
					((<) (both (λ (v w) (list 'int_ltu v w)) (bits 1)))
					((>) (both (λ (v w) (list 'int_ltu w v)) (bits 1)))
					((!=) (negated (λ (v w) (list 'int_eq v w))))
					((<=) (negated (λ (v w) (list 'int_ltu w v))))
					((>=) (negated (λ (v w) (list 'int_ltu v w))))
					((not) (let ((a (car (n-operands 1)))) (value a 1 #f at sc st (λ (v sc st) (wants-bits a v at sc 1) (no v sc st)))))
					# all bits the other way round
					((int_not)
						(value (car (n-operands 1)) width #f at sc st
							(λ (v sc st)
								(let ((w (width-of v at sc)))
									(check-wide h w at)
									(literal (- (expt 2 w) 1) w #f at sc st (λ (m sc st) (made (list 'int_xor v m) (bits w) #f bind at sc st k)))))))
					((const) (let ((as (n-operands 2))) (literal (known-here (cadr as) at sc) (known-here (car as) at sc) bind at sc st k)))
					((span_len) (span-value (car (n-operands 1)) at sc st (λ (s sc st) (k (cadddr s) sc st))))
					# no backend has `int_and` for 1 bit
					((span_behind)
						(let ((as (n-operands 2)))
							(define (wide-bit op sc st k)
								(made op (bits 1) #f #f at sc st (λ (b sc st) (made (list 'int_zext 64 b) (bits 64) #f #f at sc st k))))
							(span-value (car as) at sc st
								(λ (s sc st)
									(span-value (cadr as) at sc st
										(λ (t sc st)
											(wide-bit (list 'any-eq (cadr s) (cadr t)) sc st
												(λ (same sc st)
													(wide-bit (list 'int_ltu (caddr t) (caddr s)) sc st
														(λ (more sc st)
															(made (list 'int_and same more) (bits 64) #f #f at sc st
																(λ (both sc st)
																	(literal 1 64 #f at sc st
																		(λ (one sc st) (made (list 'int_eq both one) (bits 1) #f bind at sc st k)))))))))))))))
					((span_load)
						(let ((as (n-operands 4)))
							(reached (car as) (cadr as) (caddr as) (cadddr as) at sc st
								(λ (kind n o a sc st)
									(made (if (eq? kind 'span) (list 'span-read-octets n o a) (list 'mem_raw_load a (quotient n 8) 'na)) (bits n) #f bind at sc st k)))))
					((any-span mem_raw_span span_sub span_unpin) (complain at (str h " gives a span, which stands for no single value")))
					# the lowest N bits
					((mask)
						(lets ((as (n-operands 2)) (n (known-here (car as) at sc)))
							(value (cadr as) width #f at sc st
								(λ (v sc st)
									(let ((w (width-of v at sc)))
										(check-resize 'int_trunc n (cadr as) v at sc)
										(made (list 'int_trunc n v) (bits n) #f #f at sc st (λ (v sc st) (made (list 'int_zext w v) (bits w) #f bind at sc st k))))))))
					((field)
						(let ((as (n-operands 3)))
							(plus-offset (car as) (cadr (field-of (struct-of (cadr as) at g) (caddr as) at)) 64 bind at sc st k)))
					((element)
						(let ((as (n-operands 3)))
							(value (put-at at (list '+ (car as) (put-at at (list '* (caddr as) (cadr (struct-of (cadr as) at g)))))) 64 bind at sc st k)))
					((get)
						(let ((as (n-operands 3)))
							(cell (car as) (cadr as) (caddr as) at sc st
								(λ (v n sc st) (made (list 'mem_raw_load v n 'na) (bits (* 8 n)) #f bind at sc st k)))))
					((addr)
						(lets ((b (car (n-operands 1))) (t (and (name? b) (assq (peel b) (heads-of g)))))
							(if (not t) (complain (place-of b at) (str "no such block, or one that a loop makes: " (strip b))))
							(no-procedure b at)
							(made (list 'addr (car t)) (cons 'code (cdr t)) #f bind at sc st k)))
					((if)
						(let ((as (n-operands 3)))
							(split (car as) (cadr as) (caddr as) at sc st
								(λ (c yes no sc st)
									(split-value c yes no width at sc st k)))))
					(else
						(let ((o (assq h ops)))
							(if (eq? h 'call) (complain at "a call is an item or the whole value of a let"))
							(if (eq? h 'smallint_unwrap) (complain at "smallint_unwrap gives 2 values: (let (OK X) (smallint_unwrap V))"))
							(if (not o) (complain at (str "no such op: " h)))
							(op-of o x at sc st
								(λ (op type sc st)
									(if type (made op type #f bind at sc st k) (complain at (str h " has no value")))))))))
			(define (check-resize op n x v at sc)
				(let ((w (width-of v at sc)))
					(check-width n at)
					(if (if (eq? op 'int_zext) (< n w) (> n w)) (complain at (str (strip x) " has " w " bits, which " op " does not make " n)))))
			(define (check-wide op w at) (if (not (memv w '(32 64))) (complain at (str op " takes words of 32 or 64 bits, not " w))))
			(define (check-atomic k at) (if (not (memv k '(1 2 4 8))) (complain at (str "an atomic access has 1, 2, 4 or 8 octets, not " k))))
			# what only the numbers in an op can have wrong; AS are its operands, VS what they are here
			(define (check-op op as vs at sc)
				(case op
					((int_zext int_trunc) (check-resize op (car vs) (cadr as) (vector-ref (cadr vs) 0) at sc))
					((int_and int_or int_xor int_shlBy int_lshrBy int_ashrBy int_ashr int_lts int_divs int_rems)
						(check-wide op (width-of (vector-ref (cadr vs) 0) at sc) at))
					((int_sext)
						(let ((w (width-of (vector-ref (cadr vs) 0) at sc)))
							(if (not (and (= (car vs) 64) (= w 32))) (complain at (str "int_sext makes 64 bits of 32, not " (car vs) " of " w)))))
					((float_add float_sub float_mul float_div float_min float_max float_sqrt float_ceil float_floor float_trunc float_nearest
							float_eq float_ne float_lt float_gt float_le float_ge)
						(check-wide op (width-of (vector-ref (car vs) 0) at sc) at))
					((float_from_signed float_from_unsigned float_to_signed float_to_unsigned float_resize)
						(let ((w (width-of (vector-ref (cadr vs) 0) at sc)))
							(check-wide op w at)
							(if (not (memv (car vs) '(32 64))) (complain at (str op " gives 32 or 64 bits, not " (car vs))))
							(if (and (eq? op 'float_resize) (= (car vs) w)) (complain at (str "float_resize has to change the width, which is " w)))))
					((mem_raw_load mem_raw_store)
						(if (eq? (last vs #f) 'na)
							(if (not (memv (cadr vs) '(1 8))) (complain at (str "an access has 1 or 8 octets, not " (cadr vs))))
							(check-atomic (cadr vs) at)))
					((mem_raw_cas mem_raw_exchange mem_raw_fetchAdd mem_raw_fetchAnd mem_raw_fetchOr) (check-atomic (cadr vs) at))
					((any-read-octets any-write-octets) (if (not (memv (car vs) '(8 64))) (complain at (str "an access has 8 or 64 bits, not " (car vs)))))
					(else #t)))
			# X without the alignment of an access of raw memory, which is in front of its last operands; the text of YAIR has none
			(define (without-alignment x at sc)
				(lets ((d (peel x)) (behind (case (head x) ((mem_raw_load) 1) ((mem_raw_store) 2) (else #f))))
					(if (and behind (= (count d) (+ 4 behind)))
						(begin
							(aligned (list-ref d 3) at sc)
							(if (not (or (eq? (peel (last d #f)) 'na) (= (known-here (list-ref d 3) at sc) (known-here (caddr d) at sc))))
								(complain at (str "an atomic access is aligned to its " (strip (caddr d)) " octets, not to " (strip (list-ref d 3)))))
							(put-at (place-of x at) (append (take d 3) (drop d 4))))
						x)))
			# (K OP TYPE SCOPE STATE)
			(define (op-of o x at sc st k)
				(define plain (without-alignment x at sc))
				# DONE has the operands, those that are values with their types
				(let loop ((as (operands plain (count (cadr o)) at)) (kinds (cadr o)) (done '()) (sc sc) (st st))
					(if (null? kinds)
						(let ((all (reverse done)))
							(check-op (car o) (operands plain (count (cadr o)) at) all at sc)
							(k (cons (name-in-text (car o)) (map plain-operand all)) ((caddr o) (map typed-operand all)) sc st))
						(lets ((a (car as)) (here (place-of a at)) (next (λ (d sc st) (loop (cdr as) (cdr kinds) (cons d done) sc st))))
							(define (one width check?)
								(value a width #f at sc st
									(λ (v sc st)
										(if check? (wants-bits a v at sc width))
										(next (vector v (type-of v sc)) sc st))))
							(case (car kinds)
								((value) (one #f #f))
								((same) (one (cadr (typed-word (car (reverse done)) at)) #t))
								((stored) (one (* 8 (cadr (reverse done))) #t))
								((wide) (one (car (reverse done)) #t))
								((small) (one 30 #t))
								((number) (next (known-here a at sc) sc st))
								((type) (next (type-here a at) sc st))
								(else (if (memq (peel a) (car kinds)) (next (peel a) sc st) (complain here (str "the order has to be one of " (car kinds) ", not " (strip a))))))))))
			(define (plain-operand a) (if (vector? a) (vector-ref a 0) a))
			(define (typed-operand a) (if (vector? a) (list (vector-ref a 0) (vector-ref a 1)) a))
			(define (typed-word a at)
				(let ((t (vector-ref a 1))) (if (word? t) t (complain at (str "not a number of bits but " t)))))
			# a condition of a branch: a negated one swaps the arms, so that no op is made for it
			(define (split x yes no at sc st k)
				(lets ((x (opened x at g)) (here (place-of x at)) (h (head x)) (as (if h (cdr (peel x)) '())))
					(define (other h) (split (put-at here (cons h as)) no yes here sc st k))
					(case h
						((not) (split (car (operands x 1 at)) no yes here sc st k))
						((!=) (other '=))
						((<=) (other '>))
						((>=) (other '<))
						(else (value x 1 #f here sc st (λ (c sc st) (wants-bits x c here sc 1) (k c yes no sc st)))))))

			# -- A block behind both arms of a branch. MORE makes its items from a scope and a state. (K TO STATE), where TO gives the end of
			# an arm; EXTRA are parameters in front, (VALUE . TYPE)

			(define (behind extra more at sc st k)
				(lets ((inner (fold (λ (sc e) (add-value sc (car e) (cdr e) #f)) (emptied sc) extra))
						(r (more inner (with-blocks st '())))
						(vs (filter (λ (v) (not (assq (car v) extra))) (taken (car r) (sc-values sc))))
						(params (append extra (map (λ (v) (cons (car v) (cadr v))) (values-only vs)))) (names (map car (values-only vs))))
					(fresh-block g inner (cdr r)
						(λ (name st2)
							(k (λ (first sc st at) (ended sc (list 'jump name (append first names)) at st))
								(with-blocks st2 (st-blocks st))
								(λ (st) (with-blocks st (append (st-blocks st2) (cons (make-block name params (constants-again vs (car r) at) at) (st-blocks st))))))))))
			(define (branched c yes no at sc st)
				(lets ((a (yes (emptied sc) st)) (b (no (emptied sc) (cdr a))))
					(ended sc (list 'branch c (car a) (car b)) at (cdr b))))
			(define (finished r close) (cons (car r) (close (cdr r))))
			# the type of the value of X, a number or #f where only numbers say it. What is wrong in X is said when it is expanded
			(define (type-in x at sc)
				(lets ((x (opened x at g)) (at (place-of x at)) (h (head x)) (as (if h (cdr (peel x)) '())))
					(define (first-of xs) (fold (λ (t a) (or t (type-in a at sc))) #f xs))
					(cond
						((known x at sc) #f)
						((name? x) (let ((v (assq (peel x) (sc-vars sc)))) (and v (not (pair? (cdr v))) (type-of (cdr v) sc))))
						((eq? h 'span_len) (bits 64))
						((eq? h 'span_behind) (bits 1))
						((eq? h 'span_load) (bits (known-here (car (operands x 4 at)) at sc)))
						((not h) #f)
						((memq h '(+ - * << >>)) (first-of as))
						((memq h '(= != < > <= >= not)) (bits 1))
						((memq h '(field element)) (bits 64))
						((eq? h 'mask) (first-of (cdr (operands x 2 at))))
						((eq? h 'int_not) (first-of (operands x 1 at)))
						((eq? h 'if) (first-of (cdr (operands x 3 at))))
						((eq? h 'get) (let ((as (operands x 3 at))) (bits (* 8 (caddr (field-of (struct-of (cadr as) at g) (caddr as) at))))))
						((eq? h 'addr) (let ((t (assq (strip (car (operands x 1 at))) (heads-of g)))) (and t (cons 'code (cdr t)))))
						((assq h ops) =>
							(λ (o)
								((caddr o)
									(zip
										(λ (a kind)
											(case kind ((number) (known-here a at sc)) ((type) (type-here a at)) (else (list #f (or (type-in a at sc) (bits 64))))))
										(operands x (count (cadr o)) at) (cadr o)))))
						(else #f))))
			(define (split-value c a b width at sc st k)
				(lets ((guess (or (type-in a at sc) (type-in b at sc) (bits (or width 64)))))
					(fresh 't sc st
						(λ (r st)
							(behind (list (cons r guess)) (λ (sc st) (k r sc st)) at sc st
								(λ (to st close)
									(define (arm x)
										(λ (sc st)
											(value x (and (word? guess) (cadr guess)) #f at sc st
												(λ (v sc st)
													(if (not (equal? (type-of v sc) guess)) (complain (place-of x at) (str (strip x) " is " (type-of v sc) ", the other arm " guess)))
													(to (list v) sc st at)))))
									(finished (branched c (arm a) (arm b) at sc st) close)))))))

			# -- Items

			# whether nothing can come behind the items
			(define (ends? items loops)
				(and (pair? items)
					(lets ((x (opened (last items #f) #f g)) (h (head x)) (as (if h (cdr (peel x)) '())))
						(define (arm x) (ends? (list x) loops))
						(cond
							((not h) #f)
							((memq h loops) #t)
							((or (memq h ends) (memq h '(return dispatch))) #t)
							((memq h '(begin local)) (ends? as loops))
							((eq? h 'if) (and (= (count as) 3) (arm (cadr as)) (arm (caddr as))))
							((eq? h 'branch) (and (= (count as) 3) (ends? (peel (cadr as)) loops) (ends? (peel (caddr as)) loops)))
							((eq? h 'loop) (and (pair? as) (pair? (cdr as)) (ends? (cddr as) (cons (peel (car as)) loops))))
							(else #f)))))

			# FALL is what comes behind the items, #f for nothing: a function of a scope and a state, and whether it is only a jump
			(define (body items at sc st fall)
				(if (null? items)
					(if fall ((cdr fall) sc st) (complain at "a body has to end in a jump or an exit"))
					(lets ((new (opened-from (car items) (+ (st-n st) 1) (+ (st-made st) 1) (λ (s) (assq s (sc-vars sc))) (st-name st) at g)) (x (car new))
							(st (with-made (with-n st (- (cadr new) 1)) (- (caddr new) 1))) (at (place-of x at)) (h (head x)) (rest (cdr items)) (as (if h (cdr (peel x)) '())))
						(define (n-operands n) (operands x n at))
						(define (go sc st) (body rest at sc st fall))
						(define (behind-with sc) (and (or (pair? rest) fall) (λ (inner st) (body rest at (names-from sc inner) st fall))))
						(define (behind-it) (behind-with sc))
						(define (last-here)
							(if (pair? rest) (complain (place-of (car rest) at) "nothing gets here")))
						(define (parted c yes no sc st)
							(lets ((loops (map car (sc-loops sc))) (yes? (not (ends? yes loops))) (no? (not (ends? no loops)))
									(more (and (or (pair? rest) fall) (λ (inner st) (body rest at (names-from sc inner) st fall)))))
								(define (arm items fall) (λ (sc st) (body items at sc st fall)))
								(define (one yes-fall no-fall) (branched c (arm yes yes-fall) (arm no no-fall) at sc st))
								(cond
									((not (or yes? no?)) (last-here) (one #f #f))
									((not more) (one #f #f))
									((and (null? rest) (car fall)) (one fall fall))
									((and yes? no?)
										(behind '() more at sc st
											(λ (to st close)
												(let ((jump (cons #t (λ (sc st) (to '() sc st at)))))
													(finished (branched c (arm yes jump) (arm no jump) at sc st) close)))))
									(else (let ((f (cons #f more))) (one f f))))))
						(cond
							((not h) (complain at (str "no item: " (strip x))))
							((assq h (sc-loops sc)) => (λ (l) (last-here) (again l as at sc st)))
							(else
								(case h
									((begin) (body (append as rest) at sc st fall))
									((local)
										(if (ends? as (map car (sc-loops sc))) (last-here))
										(body as at sc st (let ((more (behind-it))) (and more (cons #f more)))))
									((let)
										(if (pair? (peel (car (n-operands 2))))
											(unwrapped (peel (car as)) (cadr as) at sc st go)
											(lets ((xs (n-operands 2)) (name (new-name (car xs) at)))
												(if (assq name (sc-vars sc)) (complain at (str "set before: " name)))
												(cond
													((eq? (head (opened (cadr xs) at g)) 'call)
														(called (cdr (peel (opened (cadr xs) at g))) name at sc st (λ (r) (behind-with (with-var sc name r)))))
													((span? (cadr xs) at sc) (span-value (cadr xs) at sc st (λ (v sc st) (go (with-var sc name v) st))))
													(else
														(free-name name sc st
															(λ (v st) (value (cadr xs) #f v at sc st (λ (v sc st) (go (with-var sc name v) st))))))))))
									((if)
										(if (null? as) (complain at "an if without a condition"))
										(let ((no (if (= (count as) 2) '() (list (caddr (n-operands 3))))))
											(split (car as) (list (cadr as)) no at sc st parted)))
									((when unless)
										(if (null? as) (complain at (str h " without a condition")))
										(split (car as) (if (eq? h 'when) (cdr as) '()) (if (eq? h 'when) '() (cdr as)) at sc st
											parted))
									((branch)
										(let ((xs (n-operands 3)))
											(split (car xs) (items-of (cadr xs) at) (items-of (caddr xs) at) at sc st parted)))
									((set)
										(let ((xs (n-operands 4)))
											(cell (car xs) (cadr xs) (caddr xs) at sc st
												(λ (v n sc st)
													(value (cadddr xs) (* 8 n) #f at sc st
														(λ (w sc st)
															(wants-bits (cadddr xs) w at sc (* 8 n))
															(go (emit sc (list 'mem_raw_store v n w 'na) at) st)))))))
									((loop)
										(if (ends? (list x) (map car (sc-loops sc))) (last-here))
										(looped as at sc st (behind-it)))
									((jump)
										(last-here)
										(let ((xs (n-operands 2)))
											(target xs at sc st (λ (b vs sc st) (ended sc (list 'jump b vs) at st)))))
									((jump-indirect)
										(last-here)
										(let ((xs (n-operands 2)))
											(value (car xs) #f #f at sc st
												(λ (c sc st)
													(let ((t (type-of c sc)))
														(if (not (and (pair? t) (eq? (car t) 'code))) (complain (place-of (car xs) at) (str (strip (car xs)) " is " t ", not code")))
														(arguments (str "the code " (strip (car xs))) (items-of (cadr xs) at) (cdr t) at sc st (λ (vs sc st) (ended sc (list 'jump-indirect c vs) at st))))))))
									((linux_amd64_exit wasip1_proc_exit)
										(last-here)
										(value (car (n-operands 1)) 64 #f at sc st (λ (v sc st) (ended sc (list h v) at st))))
									((span_store)
										(let ((xs (n-operands 5)))
											(reached (car xs) (cadr xs) (caddr xs) (cadddr xs) at sc st
												(λ (kind n o a sc st)
													(value (list-ref xs 4) n #f at sc st
														(λ (w sc st)
															(wants-bits (list-ref xs 4) w at sc n)
															(go (emit sc (if (eq? kind 'span) (list 'span-write-octets n o a w) (list 'mem_raw_store a (quotient n 8) w 'na)) at) st)))))))
									((ref-plain-new-with-klass)
										(last-here)
										(let ((xs (n-operands 3)))
											(an-object (car xs) at sc st
												(λ (klass sc st)
													(new-target (cadr xs) 1 at sc st
														(λ (ok sc st)
															(new-target (caddr xs) 0 at sc st (λ (no sc st) (ended sc (list h klass ok no) at st)))))))))
									((ref_new ref-plain-new ref-plain-klass-new)
										(last-here)
										(let ((xs (n-operands 4)))
											(value (car xs) 64 #f at sc st
												(λ (r sc st)
													(value (cadr xs) 64 #f at sc st
														(λ (b sc st)
															(new-target (caddr xs) 1 at sc st
																(λ (ok sc st)
																	(new-target (cadddr xs) 0 at sc st
																		(λ (no sc st) (ended sc (list (name-in-text h) r b ok no) at st)))))))))))
									((ref_seal)
										(last-here)
										(let ((xs (n-operands 4)))
											(an-object (cadr xs) at sc st
												(λ (o sc st)
													(new-target (caddr xs) 1 at sc st
														(λ (ok sc st)
															(new-target (cadddr xs) 0 at sc st
																(λ (no sc st)
																	(value 2 64 #f at sc st
																		(λ (slots sc st)
																			(value 0 64 #f at sc st
																				(λ (octets sc st)
																					(fresh-block g sc st
																						(λ (b st)
																							# the new object gets what is in it in a block of its own
																							(lets ((xs (map (λ (i) (string->symbol (str "x+" i))) (iota 0 1 (+ (count (cadr ok)) 1))))
																									(types (map (λ (v) (type-of v sc)) (cadr ok)))
																									(items (list (list 'ref_sealed (car (unsealers-here (car (n-operands 4)) at)) 'sealed+0 (car xs)) (list 'jump (car ok) (cons 'sealed+0 (cdr xs)))))
																									(new (make-block b (zip cons (cons 'sealed+0 xs) (cons 'any (cons 'any types))) (map (λ (i) (put-at at i)) items) at)))
																								(ended sc (list 'ref_new slots octets (list b (cons o (cadr ok))) no) at (with-blocks st (cons new (st-blocks st)))))))))))))))))))
									((ref_unseal)
										(last-here)
										(lets ((xs (n-operands 4)) (u (unsealers-here (car xs) at)))
											(if (not (memq name (map peel (cdr u)))) (complain at (str name " is none of the unsealers " (car u))))
											(an-object (cadr xs) at sc st
												(λ (x sc st)
													(new-target (caddr xs) 1 at sc st
														(λ (ok sc st)
															(new-target (cadddr xs) 0 at sc st
																(λ (no sc st) (ended sc (list 'ref_unseal (car u) x ok no) at st)))))))))
									((call) (called as #f at sc st (λ (_) (behind-it))))
									((return)
										(last-here)
										(let ((p (assq (st-name st) (procedures-of g))))
											(if (not p) (complain at "a return outside of a procedure"))
											(arguments (str "the return of " (car p)) as (results-of p) at sc st
												(λ (vs sc st)
													(let ((base (car (car ps))))
														(value-plus base (cadr p) #f at sc st
															(λ (a sc st)
																(made (list 'mem_raw_load a 8 'na) (bits 64) #f #f at sc st
																	(λ (w sc st)
																		(let ((t (cons 'code (cons (bits 64) (results-of p)))))
																			(made (list 'code_ptr_code t w) t #f #f at sc st
																				(λ (c sc st) (ended sc (list 'jump-indirect c (cons base vs)) at st)))))))))))))
									((fill-table)
										(let ((xs (n-operands 2)))
											(value (cadr xs) 64 #f at sc st
												(λ (p sc st)
													(wants-bits (cadr xs) p at sc 64)
													(let loop ((bs (cdr (table-of (car xs) at))) (n 0) (sc sc) (st st))
														(if (null? bs) (go sc st)
															(value-plus p n #f at sc st
																(λ (a sc st)
																	(made (list 'addr (car bs)) (cons 'code (cdr (assq (car bs) (heads-of g)))) #f #f at sc st
																		(λ (c sc st) (store a (list 'code_ptr_word c) at sc st (λ (sc st) (loop (cdr bs) (+ n 8) sc st)))))))))))))
									((dispatch)
										(last-here)
										(lets ((xs (n-operands 4)) (t (table-of (car xs) at)) (types (cdr (assq (cadr t) (heads-of g)))))
											(value (put-at at (list '+ (cadr xs) (put-at at (list '* (caddr xs) 8)))) 64 #f at sc st
												(λ (a sc st)
													(made (list 'mem_raw_load a 8 'na) (bits 64) #f #f at sc st
														(λ (w sc st)
															(made (list 'code_ptr_code (cons 'code types) w) (cons 'code types) #f #f at sc st
																(λ (c sc st)
																	(arguments (str "the table " (car t)) (items-of (cadddr xs) at) types at sc (with-note st (list 'dispatch (st-name st) (car t)))
																		(λ (vs sc st) (ended sc (list 'jump-indirect c vs) at st)))))))))))
									(else
										(let ((o (assq h ops)))
											(if (not o) (complain at (str "no item: " h)))
											(op-of o x at sc st
												(λ (op type sc st) (if type (complain at (str "nothing takes the value of " h)) (go (emit sc op at) st)))))))))))
			)
			(define (items-of x at) (let ((d (peel x))) (if (or (pair? d) (null? d)) d (complain (place-of x at) "a list has to be here"))))
			# (K VALUES SCOPE STATE) of the arguments XS of WHAT for the parameters TYPES, or for any with #f
			(define (arguments what xs types at sc st k)
				(if (and types (not (= (count xs) (count types))))
					(complain at (str what " takes " (count types) " values, here are " (count xs))))
				(let loop ((xs xs) (types types) (vs '()) (sc sc) (st st))
					(if (null? xs) (k (reverse vs) sc st)
						(let ((t (and types (car types))))
							(any-value (car xs) (and t (word? t) (cadr t)) at sc st
								(λ (v sc st)
									(if (and t (not (equal? t (type-of-any v sc)))) (complain (place-of (car xs) at) (str (strip (car xs)) " is " (type-of-any v sc) ", but " what " wants " t)))
									(loop (cdr xs) (and types (cdr types)) (append (reverse (names-of v)) vs) sc st)))))))
			# the block X of the text with its types
			(define (block-of x at)
				(no-procedure x at)
				(or (assq (new-name x at) (heads-of g)) (complain (place-of x at) (str "no such block, or one that a loop makes: " (strip x)))))
			# (K BLOCK VALUES SCOPE STATE)
			(define (target xs at sc st k)
				(let ((b (block-of (car xs) at)))
					(arguments (car b) (items-of (cadr xs) at) (cdr b) at sc st (λ (vs sc st) (k (car b) vs sc st)))))
			(define (unsealers-here x at) (or (and (name? x) (assq (peel x) (unsealers-of g))) (complain (place-of x at) (str "no unsealers: " (strip x)))))
			# NAMES, whether X is a small integer and which one: 2 ops in the output. GO is what comes behind
			(define (unwrapped names x at sc st go)
				(let ((x (opened x at g)))
					(if (not (and (= (count names) 2) (eq? (head x) 'smallint_unwrap))) (complain at "2 names are for (smallint_unwrap V)"))
					(lets ((ok (new-name (car names) at)) (n (new-name (cadr names) at)) (set? (λ (s) (if (assq s (sc-vars sc)) (complain at (str "set before: " s))))))
						(set? ok)
						(set? n)
						(if (eq? ok n) (complain at (str "set before: " n)))
						(define (one op type name v sc st k) (free-name name sc st (λ (r st) (made (list op v) (bits type) #f r at sc st k))))
						(an-object (car (operands x 1 at)) at sc st
							(λ (v sc st)
								(one 'smallint_is 1 ok v sc st
									(λ (o sc st)
										(if (eq? n '_) (go (with-var sc ok o) st)
											(one 'smallint_value 30 n v sc st (λ (i sc st) (go (with-var (with-var sc ok o) n i) st)))))))))))
			(define (an-object x at sc st k)
				(value x #f #f at sc st
					(λ (v sc st)
						(if (not (equal? (type-of v sc) 'any)) (complain (place-of x at) (str (strip x) " is " (type-of v sc) ", not any")))
						(k v sc st))))
			# (B ARGS) of a maker, where B gets N values more in front
			(define (new-target x n at sc st k)
				(lets ((at (place-of x at)) (xs (items-of x at)))
					(if (not (= (count xs) 2)) (complain at "a target is (BLOCK (ARG ...))"))
					(let ((b (block-of (car xs) at)))
						(if (< (count (cdr b)) n) (complain at (str (car b) " takes no object")))
						(arguments (car b) (items-of (cadr xs) at) (if (= n 1) (cddr b) (cdr b)) at sc st (λ (vs sc st) (k (list (car b) vs) sc st))))))

			# -- Calls. The frame of a procedure is a field behind its 1st parameter: the address to return to, then what the caller of now keeps, 1 word
			# each. No procedure can call itself, so there is 1 caller at a time

			(define (table-of x at) (or (and (name? x) (assq (peel x) (tables-of g))) (complain (place-of x at) (str "no table: " (strip x)))))
			(define (results-of p) (if (cadddr p) (list (cadddr p)) '()))
			# (K SCOPE STATE)
			(define (store a op at sc st k)
				(made op (bits 64) #f #f at sc st (λ (w sc st) (k (emit sc (list 'mem_raw_store a 8 w 'na) at) st))))
			(define (keep v type a at sc st k)
				(cond
					((equal? type (bits 64)) (k (emit sc (list 'mem_raw_store a 8 v 'na) at) st))
					((and (word? type) (< (cadr type) 64)) (store a (list 'int_zext 64 v) at sc st k))
					((and (pair? type) (eq? (car type) 'code)) (store a (list 'code_ptr_word v) at sc st k))
					(else (complain at (str "a call can't keep " v ", which is " type)))))
			(define (kept-again v type a at sc st k)
				(define (from op) (made (list 'mem_raw_load a 8 'na) (bits 64) #f #f at sc st (λ (w sc st) (made (op w) type #f v at sc st (λ (_ sc st) (k sc st))))))
				(cond
					((equal? type (bits 64)) (made (list 'mem_raw_load a 8 'na) type #f v at sc st (λ (_ sc st) (k sc st))))
					((word? type) (from (λ (w) (list 'int_trunc (cadr type) w))))
					(else (from (λ (w) (list 'code_ptr_code type w))))))
			# (K SCOPE STATE) behind F for each of VS, with the address of its place
			(define (each-kept f vs base offset at sc st k)
				(if (null? vs) (k sc st)
					(value-plus base offset #f at sc st
						(λ (a sc st) (f (car (car vs)) (cadr (car vs)) a at sc st (λ (sc st) (each-kept f (cdr vs) base (+ offset 8) at sc st k)))))))
			(define (called as result at sc st more)
				(if (not (= (count as) 2)) (complain at "a call is (call NAME (X ...))"))
				(if (not (more #f)) (complain at "a body has to end in a jump or an exit"))
				(lets ((x (car as)) (p (and (name? x) (assq (peel x) (procedures-of g)))))
					(if (not p) (complain (place-of x at) (str "no procedure: " (strip x))))
					(if (and result (not (cadddr p))) (complain at (str (car p) " gives no value")))
					(if (and (not result) (cadddr p)) (complain at (str "nothing takes the value of " (car p))))
					(arguments (car p) (items-of (cadr as) at) (cdr (assq (car p) (heads-of g))) at sc st
						(λ (vs sc st)
							(free-name (or result 'none) sc st
								(λ (r st)
									(lets ((base (car vs)) (extra (cons (cons base (bits 64)) (if result (list (cons r (cadddr p))) '())))
											(inner (fold (λ (sc e) (add-value sc (car e) (cdr e) #f)) (emptied sc) extra))
											(b ((more r) inner (with-blocks st '())))
											(used (filter (λ (v) (not (assq (car v) extra))) (taken (car b) (sc-values sc)))) (kept (values-only used)) (size (* 8 (+ 1 (count kept)))))
										(fresh-block g sc (with-note (cdr b) (list 'call (car p) size at))
											(λ (name st2)
												(lets ((front (each-kept kept-again kept base (+ (cadr p) 8) at (scope-of '() '() '() (map (λ (e) (list (car e) (cdr e) #f)) extra)) st2 (λ (sc st) (cons (reverse (sc-items sc)) st))))
														(there (make-block name extra (append (car front) (constants-again used (car b) at)) at))
														(st3 (with-blocks (cdr front) (append (st-blocks st2) (cons there (st-blocks st))))))
													(value-plus base (cadr p) #f at sc st3
														(λ (a sc st)
															(made (list 'addr name) (cons 'code (map cdr extra)) #f #f at sc st
																(λ (c sc st)
																	(store a (list 'code_ptr_word c) at sc st
																		(λ (sc st)
																			(each-kept keep kept base (+ (cadr p) 8) at sc st
																				(λ (sc st) (ended sc (list 'jump (car p) vs) at st)))))))))))))))))))

			# -- Loops: (loop NAME (PARAM ...) ITEM ...), PARAM is (X FIRST), or X for a name from outside that keeps its place. An entry of
			# LOOPS is (NAME PARAMS MORE): #f in PARAMS for one that each round gives, else the value, as in MORE, those from outside

			(define (again l as at sc st)
				(lets ((params (cadr l)) (state (filter (λ (p) (not (car p))) params)))
					(arguments (str "the loop " (car l)) as (map cdr state) at sc st
						(λ (vs sc st)
							(let loop ((ps params) (vs vs) (r '()))
								(define (these l) (append (reverse l) r))
								(cond
									((null? ps) (ended sc (list 'jump (car l) (append (reverse r) (caddr l))) at st))
									((car (car ps)) (loop (cdr ps) vs (these (names-of (car (car ps))))))
									((span-type? (cdr (car ps))) (loop (cdr ps) (cdddr vs) (these (list (car vs) (cadr vs) (caddr vs)))))
									(else (loop (cdr ps) (cdr vs) (these (list (car vs)))))))))))
			(define (looped as at sc st more)
				(if (or (null? as) (null? (cdr as))) (complain at "a loop is (loop NAME (PARAM ...) ITEM ...)"))
				(lets ((name (new-name (car as) at)) (invariant (and (pair? (cddr as)) (eq? (head (caddr as)) 'invariant) (caddr as)))
						(items (if invariant (cdddr as) (cddr as))))
					(if (assq name (heads-of g)) (complain at (str "2 blocks are named " name)))
					(if (word-of name g) (complain at (str "the loop " name " has the name of " (word-of name g))))
					(if (assq name (sc-loops sc)) (complain at (str "a loop in one of the same name: " name)))
					# PS: (NAME VALUE TYPE FIXED?), FIRST: what the jump to it gives
					(let start ((xs (items-of (cadr as) at)) (ps '()) (first '()) (sc1 sc) (st st))
						(if (pair? xs)
							(lets ((x (car xs)) (here (place-of x at)) (d (peel x)) (x-name (new-name (if (pair? d) (car d) x) here)))
								(cond
									((assq x-name ps) (complain here (str "set before: " x-name)))
									((pair? d)
										(if (not (= (count d) 2)) (complain here "a parameter of a loop is NAME or (NAME FIRST)"))
										(any-value (cadr d) #f here (scope-of (sc-vars sc) (sc-loops sc) (sc-items sc1) (sc-values sc1)) st
											(λ (v sc1 st)
												(define (with p st) (start (cdr xs) (cons (list x-name p (type-of-any v sc1) #f) ps) (cons v first) sc1 st))
												(if (pair? v)
													(let own ((tails (map car span-values)) (r '()) (st st))
														(if (null? tails) (with (cons (car v) (reverse r)) st)
															(fresh (str x-name (car tails)) sc1 st (λ (n st) (own (cdr tails) (cons n r) st)))))
													(free-name x-name sc1 st with)))))
									(else
										(let ((v (assq x-name (sc-vars sc))))
											(if (not v) (complain here (str "no such name here: " x-name)))
											(start (cdr xs) (cons (list x-name (cdr v) (type-of-any (cdr v) sc1) #t) ps) (cons (cdr v) first) sc1 st)))))
							(lets ((ps (reverse ps)) (first (append-all (map names-of (reverse first)))) (params (map (λ (p) (cons (and (cadddr p) (cadr p)) (caddr p))) ps))
									(own (append-all (map (λ (p) (typed-names (cadr p) (caddr p))) ps)))
									(vars (fold (λ (vs p) (cons (cons (car p) (cadr p)) vs)) (sc-vars sc) ps))
									(values (fold (λ (vs p) (cons (list (car p) (cdr p) #f) vs)) (sc-values sc1) own)))
								# a round passes on the names from outside, which are known only when the body is there: until they stay the same
								(let round ((outer (let ((p (assq name (st-passed st)))) (if p (cdr p) '()))) (st st))
									(lets ((r (body items at (scope-of vars (cons (list name params outer) (sc-loops sc)) '() values) (with-blocks st '()) (and more (cons #f more))))
											(vs (filter (λ (v) (not (assq (car v) own))) (taken (car r) (sc-values sc1))))
											(now (map car (values-only vs))))
										(if (equal? now outer)
											(lets ((all (append own (map (λ (v) (cons (car v) (cadr v))) (values-only vs)))) (st2 (cdr r)))
												(ended sc1 (list 'jump name (append first outer)) at
													(with-note
														(with-blocks st2 (append (st-blocks st2) (cons (make-block name all (constants-again vs (car r) at) at) (st-blocks st))))
														(list 'loop name all (and invariant (strip invariant))))))
											(round now (with-passed (knowing st (cdr r)) name now))))))))))

			(let loop ((l ps)) (if (pair? l) (begin (if (assq (car (car l)) (cdr l)) (complain at (str "set before: " (car (car l))))) (loop (cdr l)))))
			(lets ((vars (param-values ps)) (flat (append-all (zip (λ (x p) (typed-names (cdr x) (cdr p))) vars ps)))
					(sc (scope-of vars '() '() (reverse (map (λ (p) (list (car p) (cdr p) #f)) flat))))
					(r (body items at sc (state-of 0 '() '() name 0 '()) #f)) (st (cdr r)))
				(list (cons (make-block name flat (car r) at) (reverse (st-blocks st))) (reverse (st-notes st)))))

		# -- Lowerings: (lowering NAME RANK (PARAM ...) FIRST ITEMS LAST), where ITEMS is (PUSH ...) or (if C ITEMS ITEMS). The pushes are made from the
		# last one to the first. A macro that stands for several is (items PUSH ...)

		# in front of those in R. The names that a macro sets have BLOCK and the number of pushes behind them
		(define (pushes l r block at g)
			(foldr
				(λ (x r)
					(lets ((at (place-of x at)) (o (car (opened-from x (count r) (count r) (λ (_) #f) block at g))) (h (head o)))
						(if (or (not h) (memq h ends) (memq h '(loop let if when unless branch dispatch return)))
							(complain at (str "not 1 push: " (strip x))))
						(if (eq? h 'items) (pushes (cdr (peel o)) r block at g) (cons (put-at at (list 'local x)) r))))
				r l))
		# (ITEM . COUNTS), BLOCK is another one for each arm
		(define (lowered x last block at g)
			(lets ((x (if (head x) (opened x at g) x)) (at (place-of x at)))
				(cond
					((eq? (head x) 'if)
						(lets ((as (operands x 3 at)) (arm (λ (x s) (lowered x last (str block s) at g))) (a (arm (cadr as) "-yes")) (b (arm (caddr as) "-no")))
							(cons (put-at at (list 'if (car as) (car a) (car b))) (append (cdr a) (cdr b)))))
					((or (pair? (peel x)) (null? (peel x)))
						(let ((ps (pushes (peel x) '() block at g))) (list (put-at at (cons 'begin (append (reverse ps) (list last)))) (count ps))))
					(else (complain at (str "no list of pushes: " (strip x)))))))
		(define (expand-lowering g x)
			(lets ((at (place-of x #f)) (as (operands x 6 at)) (name (peel (car as))) (l (lowered (list-ref as 4) (list-ref as 5) (str name "-push") at g)) (rank (number-here (cadr as) at g))
					(r (expand-block g name (params-of (caddr as) at) (list (cadddr as) (car l)) at)))
				(list (car r) (cons (list 'lowering name rank (fold max 0 (cdr l)) (cdr l)) (cadr r)))))

		# -- Programs

		(define (add-struct g x at)
			(define (shape x at why) (let ((d (peel x))) (if (and (pair? d) (not (= (count d) 2))) (complain (place-of x at) why))))
			(shape (cadr (peel x)) at "a structure is (struct NAME FIELD ...) or (struct (NAME START) FIELD ...)")
			(lets ((as (cdr (peel x))) (d (peel (car as))) (name (new-name (if (pair? d) (car d) (car as)) at)) (start (if (pair? d) (number-here (cadr d) at g) 0)))
				(if (or (assq name (structs-of g)) (assq name (tables-of g))) (complain at (str "2 tables or structures are named " name)))
				(let loop ((fs (cdr as)) (here start) (r '()))
					(if (null? fs)
						(with g 'struct (cons name (cons (- here start) (reverse r))))
						(lets ((f (car fs)) (at (place-of f at)) (_ (shape f at "a field is NAME or (NAME OCTETS)")) (d (peel f)) (field (new-name (if (pair? d) (car d) f) at)) (n (if (pair? d) (number-here (cadr d) at g) 8)))
							(if (assq field r) (complain at (str "2 fields are named " field)))
							(if (= n 0) (complain at (str "the field " field " has no octets")))
							(loop (cdr fs) (+ here n) (cons (list field here n) r)))))))
		(define (add-macro g x at)
			(lets ((as (operands x 2 at)) (h (peel (car as))))
				(if (not (and (pair? h) (every name? h))) (complain at "a macro is (macro (NAME ARG ...) TEMPLATE)"))
				(lets ((names (map peel h)) (name (car names)))
					(if (assq name (macros-of g)) (complain at (str "2 macros are named " name)))
					(with g 'macro (list name (cdr names) (cadr as) at)))))
		# a macro uses only those before it, so each use comes to an end
		(define (check-macros ms)
			(define (heads x r) (let ((d (peel x))) (if (pair? d) (fold (λ (r y) (heads y r)) (if (head x) (cons (head x) r) r) d) r)))
			(let loop ((ms ms) (later '()))
				(if (pair? ms)
					(lets ((m (car ms)) (later (cons (car m) later)) (bad (find (λ (h) (and (memq h later) (not (memq h (cadr m))))) (heads (caddr m) '()))))
						(if bad (complain (cadddr m) (str "the macro " (car m) " uses " bad ", which is not before it")))
						(loop (cdr ms) later)))))
		(define (check-sets g)
			(for-each
				(λ (m)
					(let ((bad (find (λ (s) (word-of (car s) g)) (set-by (caddr m) (cadr m)))))
						(if bad (complain (cadddr m) (str "the macro " (car m) " sets " (car bad) ", " (word-of (car bad) g))))))
				(macros-of g)))
		(define (add-head g name ps at)
			(let ((name (new-name name at)))
				(if (assq name (heads-of g)) (complain at (str "2 blocks are named " name)))
				(with g 'head (cons name (map cdr (params-of ps at))))))
		# (code-table NAME (N BLOCK) ...), the numbers from 0 on in any order
		(define (add-table g x at)
			(lets ((as (cdr (peel x))) (name (new-name (car as) at))
					(es
						(map
							(λ (e)
								(lets ((d (peel e)) (at (place-of e at)))
									(if (not (and (pair? d) (= (count d) 2) (name? (cadr d)))) (complain at "an entry of a table is (N BLOCK)"))
									(cons (number-here (car d) at g) (put-at at (cadr d)))))
							(cdr as))))
				(if (null? es) (complain at (str "the table " name " is empty")))
				(if (or (assq name (tables-of g)) (assq name (structs-of g))) (complain at (str "2 tables or structures are named " name)))
				(let loop ((n 0) (es es) (r '()))
					(if (null? es)
						(let ((bs (reverse r))) (with (with g 'table (cons name (map peel bs))) 'places (list name bs)))
						(lets ((here? (λ (e) (= (car e) n))) (l (filter here? es)))
							(cond
								((null? l) (complain at (str "the table " name " has no entry " n)))
								((pair? (cdr l)) (complain (place-of (cdr (cadr l)) at) (str "2 entries for " n)))
								(else (loop (+ n 1) (filter (λ (e) (not (here? e))) es) (cons (cdr (car l)) r)))))))))
		(define (add g x)
			(lets ((at (place-of x #f)) (h (head x)))
				(if (not h) (complain at "a program has only forms in parentheses"))
				(if (and (not (memq h '(dialect stable-names))) (null? (cdr (peel x)))) (complain at (str h " without a name")))
				(case h
					((dialect) g)
					((stable-names) (operands x 0 at) (with g 'stable #t))
					((define)
						(lets ((as (operands x 2 at)) (name (new-name (car as) at)))
							(if (assq name (constants-of g)) (complain at (str "defined before: " name)))
							(with g 'constant (cons name (number-here (cadr as) at g)))))
					((struct) (add-struct g x at))
					((macro)
						(let ((name (head (car (cdr (peel x))))))
							(if (or (memq name words) (assq name ops)) (complain at (str name " is a word of M-YAIR")))
							(add-macro g x at)))
					((block)
						(let ((as (cdr (peel x))))
							(if (null? (cdr as)) (complain at "a block is (block NAME (PARAM ...) ITEM ...)"))
							(add-head g (car as) (cadr as) at)))
					((lowering) (let ((as (operands x 6 at))) (add-head g (car as) (caddr as) at)))
					((procedure)
						(let ((as (cdr (peel x))))
							(if (< (count as) 4) (complain at "a procedure is (procedure NAME (STRUCT FIELD) RESULT (PARAM ...) ITEM ...)"))
							(lets ((place (peel (cadr as))) (result (if (eq? (peel (caddr as)) 'none) #f (type-here (caddr as) at))) (g (add-head g (car as) (cadddr as) at)) (ps (params-of (cadddr as) at)))
								(if (not (and (pair? place) (= (count place) 2))) (complain (place-of (cadr as) at) "the place of a frame is (STRUCT FIELD)"))
								(if (not (and (pair? ps) (equal? (cdr (car ps)) (bits 64)))) (complain at "the 1st parameter of a procedure is the address of its structure"))
								(let ((f (field-of (struct-of (car place) at g) (cadr place) at)))
									(for-each
										(λ (p)
											(if (and (equal? (cadr p) (cadr f)) (eq? (list-ref p 4) (peel (car place))))
												(complain (place-of (cadr as) at) (str "the procedure " (car p) " has its frame in the same field"))))
										(procedures-of g))
									(with g 'procedure (list (peel (car as)) (cadr f) (caddr f) result (peel (car place)) at))))))
					((code-table) (add-table g x at))
					((ref_unsealers)
						(lets ((as (operands x 2 at)) (name (new-name (car as) at)) (bs (peel (cadr as))))
							(if (not (and (pair? bs) (every name? bs))) (complain at "unsealers are (ref_unsealers NAME (BLOCK ...))"))
							(if (assq name (unsealers-of g)) (complain at (str "2 lists of unsealers are named " name)))
							(with g 'unsealers (cons name bs))))
					(else (complain at (str "no form of a program: " h))))))

		(define-record-type output (output-of blocks notes) output? (blocks blocks-of) (notes notes-of))
		(define (expand-form g x)
			(lets ((h (head x)) (as (cdr (peel x))) (at (place-of x #f)) (block (λ (ps items) (expand-block g (peel (car as)) (params-of ps at) items at))))
				(case h
					((block) (block (cadr as) (cddr as)))
					((procedure) (block (cadddr as) (cddddr as)))
					((lowering) (expand-lowering g x))
					# a block that nothing jumps to: its address stands for the list
					((ref_unsealers) (let ((name (peel (car as)))) (list (list (make-block name '() (list (put-at at (list 'jump name '()))) at)) '())))
					(else #f))))
		# a program starts at its 1st block, which may be behind lists of unsealers
		(define (entry-first g bs)
			(let loop ((lists '()) (others bs))
				(cond
					((null? others) bs)
					((assq (block-name (car others)) (unsealers-of g)) (loop (cons (car others) lists) (cdr others)))
					(else (cons (car others) (append (reverse lists) (cdr others)))))))
		(define (check-unsealers g u)
			(for-each (λ (b) (if (not (assq (peel b) (heads-of g))) (complain (place-of b #f) (str "no such block, or one that a loop makes: " (peel b))))) (cdr u)))
		(define (check-table g t)
			(for-each
				(λ (b)
					(lets ((name (peel b)) (at (place-of b #f)) (h (assq name (heads-of g))) (first (assq (cadr t) (heads-of g))))
						(if (not h) (complain at (str "no such block, or one that a loop makes: " name)))
						(if (assq name (procedures-of g)) (complain at (str name " is a procedure, which only a call gets to")))
						(if (not (equal? (cdr h) (cdr first))) (complain at (str name " takes " (cdr h) ", but " (car first) " takes " (cdr first))))))
				(cadr (assq (car t) (get g 'places '())))))
		# the blocks that ITEMS name
		(define (named items r)
			(foldr
				(λ (i r)
					(let ((d (peel i)))
						(case (car d)
							((let) (if (eq? (car (caddr d)) 'addr) (cons (cadr (caddr d)) r) r))
							((branch) (named (caddr d) (named (cadddr d) r)))
							((jump) (cons (cadr d) r))
							((ref_new ref-plain-klass-new ref_unseal) (cons (car (cadddr d)) (cons (car (car (cddddr d))) r)))
							((ref-plain-new-with-klass) (cons (car (caddr d)) (cons (car (cadddr d)) r)))
							(else r))))
				r items))
		(define (check-frames g notes)
			(for-each
				(λ (n)
					(if (eq? (car n) 'call)
						(let ((octets (caddr (assq (cadr n) (procedures-of g)))))
							(if (> (caddr n) octets) (complain (cadddr n) (str "the frame of " (cadr n) " has " octets " octets, this call needs " (caddr n)))))))
				notes))
		# a frame is for 1 call at a time, so no way may lead from a procedure to a call of it, a table counts with all its blocks
		(define (check-calls g rs)
			(lets ((owners (append-all (map (λ (r) (map (λ (b) (cons (block-name b) (block-name (car (car r))))) (car r))) rs)))
					# from the block NAME of the text to others and to itself, not to those made of it
					(ways (λ (name ns) (filter self (map (λ (n) (let ((o (cdr (assq n owners)))) (if (and (eq? o name) (not (eq? n name))) #f o))) ns))))
					(edges
						(map
							(λ (r)
								(cons (block-name (car (car r)))
									(append (ways (block-name (car (car r))) (foldr (λ (b l) (named (block-items b) l)) '() (car r)))
										(append-all (map (λ (n) (if (eq? (car n) 'dispatch) (cdr (assq (caddr n) (tables-of g))) '())) (cadr r))))))
							rs)))
				(for-each
					(λ (p)
						(let loop ((todo (cdr (assq (car p) edges))) (seen '()))
							(cond
								((null? todo) #t)
								((eq? (car todo) (car p)) (complain (list-ref p 5) (str "the procedure " (car p) " can come to a call of itself")))
								((memq (car todo) seen) (loop (cdr todo) seen))
								(else (loop (append (cdr (assq (car todo) edges)) (cdr todo)) (cons (car todo) seen))))))
					(reverse (procedures-of g)))))
		# the blocks of the program DS, each before those that are made of it, and what is known of its forms:
		# (define NAME N), (struct NAME SIZE (FIELD OFFSET OCTETS) ...), (code-table NAME BLOCK ...), (loop NAME ((VALUE . TYPE) ...) INVARIANT),
		# (procedure NAME OFFSET OCTETS RESULT STRUCT), (dispatch BLOCK TABLE), (lowering NAME RANK MOST COUNTS) with the number of pushes of each arm
		(define (expand-program ds)
			(lets ((g (fold add empty ds)) (_ (check-macros (macros-of g))) (_ (check-sets g)) (_ (for-each (λ (t) (check-table g t)) (tables-of g))) (_ (for-each (λ (u) (check-unsealers g u)) (unsealers-of g)))
					(rs (filter self (map (λ (x) (expand-form g x)) ds))) (blocks (entry-first g (append-all (map car rs)))))
				(let loop ((bs blocks) (names '()))
					(if (pair? bs)
						(let ((n (block-name (car bs))))
							(if (memq n names) (complain (block-place (car bs)) (str "2 blocks are named " n)))
							(loop (cdr bs) (cons n names)))))
				(check-calls g rs)
				(check-frames g (append-all (map cadr rs)))
				(output-of blocks
					(append
						(append-all
							(list (map (λ (c) (list 'define (car c) (cdr c))) (reverse (constants-of g))) (map (λ (s) (cons 'struct s)) (reverse (structs-of g)))
								(map (λ (t) (cons 'code-table t)) (reverse (tables-of g)))))
						(append (map (λ (p) (list 'procedure (car p) (cadr p) (caddr p) (or (cadddr p) 'none) (list-ref p 4))) (reverse (procedures-of g))) (filter (λ (n) (not (eq? (car n) 'call))) (append-all (map cadr rs))))))))))
