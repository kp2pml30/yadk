# What holds at the start of each block in rank 0, between the first record and the exit: some by hand, the rest from what the walks ask for
#
# In the tables here an expression is a number, a symbol for an address or a count of the run, x1 x2 ... for a parameter, a string for the offset of a field,
# (@ STRING ...) for the word of the arena at the sum of these offsets, (word E) for that at any address, or (+ E ...), (- E E) or (* N E). A fact is (<= E E), (< E E), (= E E), (div N E),
# (kind E E), (op E), (names E E), (when E FACT) or (unless E FACT); see facts.scm. (lt E E) and (eq E E) are 1 or 0, (sub E E), (trunc N E) and (lshr N E) the ops.
# start-shape.scm has (is E E), (table FIELD SIZE N) and (rows) besides
#
# In a block of a procedure, `octets` and `changes` are what its caller still needs behind the return
(define-library (backend baseline proof shape)
	(import (owl toplevel)
		(backend baseline proof facts)
		(only (backend baseline proof terms) mm0-name)
		(only (backend baseline proof code) compiler-tables))
	(export shape-of by-hand-in? believed completes not-walked run-facts core-facts fixed-fields the-tables the-pointers expression all-facts)
	(begin
		(define str string-append)
		(define at vector-ref)
		(define top (expt 2 47))

		# --The tables
		# the run has the input from In to Stop, the arena at A, and in 1 piece the table of Count blocks, the open branches, the changes and the output, from Out to End
		(define run
			(ilist '(<= (+ A "blc_size_arena") Blocks) '(<= 1 Count) '(<= (+ Blocks (* 8 Count)) Opens) '(<= Opens Opens-end) '(<= Opens-end Out) '(<= (+ Out 192) End)
				(list '<= 'End top) '(<= (+ In 64) Stop) (list '<= 'Stop top) (list '<= 'Stop (list '+ 'In (expt 2 32))) '()))
		# the fields that have 1 value
		(define fixed
			'(("stop" . Stop) ("top" . (+ A "stack")) ("item" . (+ A "current")) ("rank" . 0) ("lowest" . 0) ("ops" . 37) ("final" . 37) ("shift" . 0) ("heap" . 0) ("stage" . 0)
				("lambda" . 0) ("lambda-end" . 0) ("blocks" . Blocks) ("block-count" . Count) ("given" . Count) ("opens" . Opens) ("opens-end" . Opens-end) ("changes-end" . Out) ("out" . Out)
				("out-end" . End) ("current" "work_front" . 0) ("current" "work_shift" . 0)))
		# and of the others
		(define moving
			'((<= (+ In 64) (@ "next")) (<= (@ "next") Stop) (<= Opens (@ "open")) (<= (@ "open") Opens-end) (div 160 (- (@ "open") Opens)) (<= Opens-end (@ "change")) (<= (@ "change") Out)
				(div 24 (- (@ "change") Opens-end)) (<= (+ Out 186) (@ "pos")) (<= (@ "pos") End) (<= (@ "head") 11)
				(<= (@ "held-x") 4095) (<= (@ "held-y") 4095) (<= (@ "held-z") 4095) (<= (@ "entry-count") 512)
				# a test waits only in a body
				(unless (@ "body") (= (@ "held") 0))))
		# the tables of the arena: the field, the size in octets, and what is in each word: at most a number, `any`, `place` or `constant`
		(define tables
			'(("order" 96 constant 15) ("ring" 96 65535) ("spare" 96 65535) ("moves" 96 255) ("late" 96 255) ("reads" 128 any) ("rows" 1128 constant any) ("used" 1128 constant any)
				("places" 65536 place) ("shapes" 4096 any) ("stack" 12288 any) ("current" 64 any)))
		# what the parameters of a block are that are addresses
		(define pointers
			'(("free_48" (x5 . (+ A "ring"))) ("free_67" (x4 . (+ A "ring" (* 8 x3)))) ("given_41" (x6 . (+ A "head"))) ("next_record_127" (x4 . (+ A "current"))) ("digits" (x3 . (+ A "current"))) ("refused_18" (x2 . (+ A "current")) (x6 . (+ A "current" x3)))
				("first_arm_82" (x7 . (+ A "ring")) (x6 . (+ x4 64 (* 8 x5))))))
		(define (place x) (list (list '<= '(+ A "places") x) (list '<= (list '+ x 16) '(+ A "places" 65536)) (list 'div 16 (list '- x '(+ A "places")))))
		# X is the address of an open branch, or of room for one
		(define (branch x) (list (list '<= 'Opens x) (list '<= (list '+ x 160) 'Opens-end) (list 'div 160 (list '- x 'Opens))))
		# E octets of code, or changes, are left besides what the caller of the procedure needs
		(define (octets e) (list '<= (list '+ '(@ "pos") e 'octets) 'End))
		(define (changes e) (list '<= (list '+ '(@ "change") (list '* 24 e) 'changes) 'Out))
		(define words '(@ "current" "work_e"))
		(define names '(@ "current" "work_list"))
		(define fits (list '<= (list '+ names (list '* 8 words)) 'Stop))
		(define tested '(when (@ "held") (= (@ "current" "work_b") (@ "held-x"))))
		(define (kind-in x) (list (list 'kind 'x1 (list 'word (list '+ 'A "places" (list '* 16 x) 8)))))
		# the octets that `arguments` still needs at the word X, if it is one behind the first 12
		(define (behind-12 x) (list 'unless (list 'lt words 12) (list 'unless (list 'lt x 12) (octets (list '+ (list '* 34 words) (list '- 192 (list '* 18 x)))))))
		# facts that the inference doesn't find: of loops, and of what other blocks have put in memory. A word of the arguments of a block costs 18 octets to store and 16 to
		# load again, or for the first 12 at most 16 to move or load and 16 more for moves in a ring
		(define by-hand
			(list
				(append '("assign" (kind x3 x4)) (place 'x2))
				(append '("assign_14" (kind x3 x4)) (place 'x2))
				# the largest constant, whatever is in the place
				(cons "fetch_107" (cons (octets 10) (kind-in 'x3)))
				(cons "move_60" (kind-in 'x4))
				(cons "alu_190" (ilist (octets 13) '(<= (+ (@ "pos") 18) End) (kind-in 'x4)))
				(cons "copy_85" (kind-in 'x5))
				(cons "arguments_226" (kind-in 'x6))
				# x2 - x1 registers are still to be saved
				(list "each" '(<= x1 x2) '(<= x2 12) (octets '(* 8 (- x2 x1))) (changes '(- x2 x1)))
				(list "free_48" '(<= x1 11))
				(list "arguments" fits (octets (list '* 34 words)))
				(list "out" (list '<= 'x1 words) (list 'names names 'x1) fits
					(list 'when (list 'lt words 12) (octets (list '* 32 words)))
					(list 'unless (list 'lt words 12) (list 'when '(lt x1 12) (octets (list '+ (list '* 34 words) -24))))
					(behind-12 'x1))
				(list "arguments_125" (behind-12 'x3) (list '<= '(+ x3 1) words) (list '= 'x1 (list 'word (list '+ names '(* 8 x3)))) (list 'names names 'x3))
				(list "arguments_117" (behind-12 'x3) (list '<= '(+ x3 1) words) (list '= 'x4 (list 'word (list '+ names '(* 8 x3)))) (list 'names names 'x3))
				(list "arguments_64" fits '(<= 12 (@ "fetch-frame" 8)) (list '<= '(+ (@ "fetch-frame" 8) 1) words) (list 'names names '(+ (@ "fetch-frame" 8) 1))
					(octets (list '+ (list '* 34 words) (list '- 182 '(* 18 (@ "fetch-frame" 8))))))
				(list "clear_reads" '(<= x1 16) fits (list 'names names words) (list 'when (list 'lt words 12) (octets (list '* 32 words)))
					(list 'unless (list 'lt words 12) (octets (list '+ (list '* 16 words) 192))))
				(list "gather" '(<= x1 x4) '(<= x2 x1) '(<= x4 12) (list '<= 'x4 words) fits (list 'names names words) (octets (list '* 16 (list '+ words 'x4))))
				(list "sort" '(<= x1 (@ "count")) '(<= x2 x1) '(<= (@ "count") 12) '(<= x4 12) (list '<= 'x4 words) fits (list 'names names words)
					(octets (list '* 16 (list '+ words '(- (+ (@ "count") x2) x1)))))
				(list "sort_late" '(<= (+ x1 x2) 12) '(<= x4 12) (list '<= 'x4 words) fits (list 'names names words) (octets (list '* 16 (list '+ words 'x1 'x2))))
				(list "keep" '(<= x1 (@ "count")) '(<= (@ "count") 12) '(when (@ "count") (<= 1 x1)) '(<= x4 12) (list '<= 'x4 words) fits (list 'names names words)
					(octets (list '+ (list '* 16 words) '(* 8 x1) '(* 8 (@ "count")))))
				(list "unkeep" '(<= 2 x1) '(<= x1 (+ (@ "count") 2)) '(<= (@ "count") 12) '(<= x3 12) (list '<= 'x3 words) fits (list 'names names words)
					(octets (list '+ (list '* 16 words) '(* 8 (- (+ (@ "count") 2) x1)))))
				# the test that waits is that of a branch on its name; what isn't a branch has it written by `flush`
				(list "go" tested '(when (@ "held") (= (@ "current") 19)) '(unless (@ "body") (= (@ "current") 0)))
				(list "enter" '(op (@ "current")))
				(list "enter_141" '(op x2) '(= x2 (@ "current")))
				(list "enter_133" '(when x1 (= x3 0)) '(op x3) '(= x3 (@ "current")))
				(list "enter_128" '(when x1 (= x3 0)) '(op x3) '(= x3 (@ "current")))
				(list "enter_94" '(when x1 (= (@ "current" "work_b") (@ "held-x"))) '(when x1 (= (@ "current") 19)))
				(list "sink_branch" tested)
				(list "enter_123" '(when x1 (= x3 0)) '(op x3) '(= x3 (@ "current")))
				(list "enter_119" '(= x1 1) '(= x3 (@ "current")))
				(list "enter_112" '(= x1 1) '(= x3 (@ "current")))
				(list "enter_105" '(= x1 1) '(= x3 (@ "current")))
				(list "arguments_96" (behind-12 'x2) (list '<= '(+ x2 1) words))
				(list "arguments_88" '(<= 12 x3) (behind-12 'x3) (list '<= '(+ x3 1) words))
				(list "arguments_73" '(<= 12 x3) (behind-12 'x3) (list '<= '(+ x3 1) words))
				(list "transfer" fits)
				(list "transfer_232" fits (list '= 'x1 (list 'word names)))
				(list "transfer_210" fits)
				# enter's room for changes in front of those that are undone
				(list "second_arm" (list '<= '(+ (@ "change") 240) 'Out) (list '<= (list '+ '(@ "change") 24 (list '* 24 words)) 'Out))
				(list "next_record_384" '(= x4 (word x2)))
				(list "next_record_372" '(= x4 (word x2)))
				(list "next_record_330" '(when x1 (op x5)) '(= x5 (word x3)))
				(list "next_record_266" '(when x1 (op x5)) '(= x5 (word x3)))
				(list "next_record_259" '(when x1 (op x5)) '(= x5 (word x3)))
				(list "emit_constant" (list 'when (list 'lt 'x3 (expt 2 32)) (octets 6)) (list 'unless (list 'lt 'x3 (expt 2 32)) (octets 10)))
				(list "locked_44" '(= x5 (@ "pos")))
				(list "sink_finish_80" '(= x6 (@ "pos")))
				(list "loads" '(<= x1 x3) '(<= x3 12) (list '<= 'x3 words) fits (list 'names names words) (octets (list '* 16 (list '- words 'x1))))
				(list "bring" '(<= 12 x1) fits (list 'names names words) (octets 0) (octets (list '* 16 (list '- words 'x1))))
				(list "transfer_219" fits (list 'when (list 'eq words 1) (list 'names names 1)))
				(list "transfer_201" fits (list 'when (list 'eq words 1) (list 'names names 1)))
				(list "queue" '(<= x1 12) '(<= x3 12))
				(list "parameters" (list '<= 'x1 words) fits (list '<= (list '+ '(@ "change") (list '* 24 (list '- words 'x1))) 'Out))
				(append '("save" (<= x1 12)) (branch 'x4))
				(append '("restore" (<= x1 12) (<= x3 (@ "open"))) (branch 'x3))
				(append '("undo" (<= x4 x1) (<= Opens-end x4) (<= x1 (@ "change"))(div 24 (- x1 Opens-end)) (div 24 (- x4 Opens-end))) (branch 'x3))
				(list "sink_block_225" '(= (trunc 1 (word x2)) 0))
				(list "resolve" '(when (lt 1 x1) (<= (+ Out (lshr 1 x1) 8) End)))
				(list "types" '(<= x1 x4) '(<= In x3) '(<= (+ x3 64 (* 8 x4)) Stop))
				(list "unused" '(<= x1 8))
				(list "next_record_343" '(when x1 (op x5)) '(= x5 (word x3)))
				(list "next_record_336" '(when x1 (op x5)) '(= x5 (word x3)))
				(list "digits" '(<= x1 16))
				(list "drain" '(<= (+ Out x3) End))
				# of the 12,464 octets that `sink-finish` asks for: to the next page, 16 for each of 512 entries, and 3 segments
				(list "to_a_page" '(<= (@ "pos") (+ Out (* 4096 (lshr 12 (+ x2 4095))))) '(<= (+ Out (* 4096 (lshr 12 (+ x2 4095))) 8368) End))
				(list "sink_finish_entries_47" '(<= x1 512) '(<= (+ (@ "pos") (- 8360 (* 16 x1))) End))))
		# what holds by an argument about all of memory that isn't checked here, or that is no linear fact
		(define believed
			'(# the registers in `ring` are those in `order`, so 7 of them are lost and 5 are kept
				("free_43" (when x1 (<= (+ x3 1) x4)) (unless x1 (<= x4 11)))
				# a page ends where the offset has 12 zeros
				("to_a_page" (when (trunc 12 (- (@ "pos") Out)) (<= (+ (@ "pos") 1) (+ Out (* 4096 (lshr 12 (+ x2 4095)))))))))
		# what is in each word of the open branches, the changes and the table of blocks: the start, the size of an entry, and facts of the word v at an offset, where `after` is
		# the next one. A branch has the registers in front of it behind these
		(define records
			(list
				'(opens Opens 160 (0 (<= Opens-end v) (<= v (@ "change")) (div 24 (- v Opens-end))) (48 (<= Out v) (<= (+ v 8) End)) (56 (<= v 4096)) (ring (<= v 65535)))
				(list 'changes 'Opens-end 24 (cons 0 (place 'v)) '(8 (kind v after)))
				# odd for a block that has started, or else twice the offset in the output where the chain of the words that wait for its address starts
				'(blocks Blocks 8 (0 (unless (trunc 1 v) (when (lt 1 v) (<= (+ Out (lshr 1 v) 8) End)))))))
		# the entries of `opens` up to `open` have been written, but that of the last branch isn't yet in these blocks, or the one behind is still used
		(define tops '((save . -160) (first_arm_82 . -160) (sink_arm . 160) (restore . 160)))
		# the loop that has written all of one when it ends
		(define completes '(save))
		# the blocks that load the words of such a chain, and those that store at other addresses of the output than its end
		(define chains '((resolve (when (lt 1 (trunc 32 v)) (<= (+ Out (lshr 1 (trunc 32 v)) 8) End)))))
		(define patches '(emit_label_29 sink_block_216 sink_arm sink_finish locked_44 update_loop_126 sink_finish_80 sink_finish_entries_47 head))

		# the rows of rank 0 without a walk
		(define not-walked '(sink_float_1 sink_float_2 sink_float_compare sink_float_to sink_image))
		(define (row op) (string->symbol (mm0-name (list-ref (cdr (car compiler-tables)) op))))
		(define ops-of-row (fold (λ (ff op) (put ff (row op) (cons op (get ff (row op) '())))) empty (foldr (λ (p r) (append (iota (car p) 1 (+ 1 (cdr p))) r)) '() ops)))
		(define rows (ff-fold (λ (r row ops) (cons row r)) '() ops-of-row))

		# --From the tables to facts
		(define A (the-atom 'A))
		(define (parameter i) (string->symbol (str "X" (number->string i))))
		(define (number-of-x s) (let ((cs (string->list (symbol->string s)))) (and (eqv? (car cs) #\x) (string->number (list->string (cdr cs))))))
		(define (offset s) (if (equal? s "blc_size_arena") (number-of s) (field s)))
		(define (offsets ss) (fold (λ (n s) (+ n (if (number? s) s (offset s)))) 0 ss))
		(define (expression e)
			(cond
				((number? e) (sum e))
				((symbol? e) (the-atom (let ((i (number-of-x e))) (if i (parameter i) e))))
				((string? e) (sum (offset e)))
				(else
					(case (car e)
						((@) (word-at (sum+ A (sum (offsets (cdr e))))))
						((word) (word-at (expression (cadr e))))
						((+) (fold (λ (s e) (sum+ s (expression e))) (sum 0) (cdr e)))
						((-) (sum- (expression (cadr e)) (expression (caddr e))))
						((*) (sum* (expression (caddr e)) (cadr e)))
						((lt eq) (the-atom (list (car e) #false (expression (cadr e)) (expression (caddr e)))))
						((sub) (the-atom (list 'sub 64 (expression (cadr e)) (expression (caddr e)))))
						((trunc lshr) (the-atom (list (car e) (cadr e) (expression (caddr e)))))
						(else (error "shape: no expression " e))))))
		# the facts that F says
		(define (facts-of f)
			(define (of i) (expression (list-ref f i)))
			(case (car f)
				((<=) (list (list 'le (sum- (of 2) (of 1)))))
				((<) (list (list 'le (sum- (sum- (of 2) (of 1)) (sum 1)))))
				((=) (list (list 'le (sum- (of 2) (of 1))) (list 'le (sum- (of 1) (of 2)))))
				((div) (list (list 'div (cadr f) (of 2))))
				((kind names is) (list (list (car f) (of 1) (of 2))))
				((table) (list (list 'table (offset (cadr f)) (+ (offset (cadr f)) (caddr f)) (cadddr f))))
				((rows) (list f))
				((op) (list (list 'op (of 1))))
				((when unless) (map (λ (g) (list (car f) (of 1) g)) (facts-of (caddr f))))
				(else (error "shape: no fact " f))))
		(define (all-facts fs) (foldr (λ (f r) (append (facts-of f) r)) '() fs))
		# the value of a field by its offset, for those that are fixed
		(define fixed-fields
			(fold
				(λ (ff p)
					(let loop ((names (list (car p))) (rest (cdr p)))
						(if (and (pair? rest) (string? (car rest))) (loop (cons (car rest) names) (cdr rest)) (put ff (offsets names) (expression rest)))))
				empty fixed))
		(define the-tables (map (λ (t) (ilist (offset (car t)) (+ (offset (car t)) (cadr t)) (cddr t))) tables))
		(define the-pointers (fold (λ (ff p) (put ff (string->symbol (car p)) (map (λ (q) (cons (expression (car q)) (expression (cdr q)))) (cdr p)))) empty pointers))
		(define (by-name ps) (fold (λ (ff p) (put ff (string->symbol (car p)) (all-facts (cdr p)))) empty ps))
		(define the-hand (by-name by-hand))
		(define the-believed (by-name believed))
		(define the-records (map (λ (r) (ilist (car r) (expression (cadr r)) (caddr r) (map (λ (w) (cons (car w) (all-facts (cdr w)))) (cdddr r)))) records))
		(define core-facts (all-facts moving))
		(define run-facts (all-facts run))
		(define core (with-facts context (append run-facts core-facts)))

		# --1 block
		# an atom for a word that a store has changed
		(define lost (the-atom 'Lost))
		(define (offset-in-arena s) (let ((n (sum-number (sum- s A)))) n))
		(define (read s) (let ((n (offset-in-arena s))) (or (and n (get fixed-fields n #false)) (word-at s))))
		(define (table-at n) (find (λ (t) (and (<= (car t) n) (< n (cadr t)))) the-tables))
		# the table in which S is, whose number says it
		(define (get-factor s a) (let ((p (find (λ (p) (eq? (car p) a)) (cdr s)))) (if p (cdr p) 0)))
		(define (table-of s) (and (= 1 (get-factor s 'A)) (table-at (car s))))
		# the same, or the table in front of that one if S is known to be in there: an index may have less taken away than is added
		(define (table-in cx s)
			(let ((t (table-of s)))
				(if (or (not t) (null? (cddr s)) (provable? cx (sum- (sum- s A) (sum (car t))))) t
					(let ((before (table-at (- (car t) 1))))
						(if (and before (provable? cx (sum- (sum- s A) (sum (car before)))) (provable? cx (sum- (sum+ A (sum (- (cadr before) 8))) s))) before t)))))
		(define (has-atom? s a) (any (λ (p) (sum=? (the-atom (car p)) a)) (cdr s)))
		(define (field-word name) (word-at (sum+ A (sum (offset name)))))
		(define sources
			(list (list 'output (field-word "pos") (the-atom 'Out) (word-at (sum+ (field-word "open") (sum 48)))) (list 'opens (field-word "open") (the-atom 'Opens)) (list 'changes (field-word "change") (the-atom 'Opens-end))
				(list 'blocks (the-atom 'Blocks)) (list 'input (field-word "next") (word-at (sum+ A (sum (offsets '("current" "work_list"))))) (the-atom 'In))))
		(define ends
			(map (λ (p) (list (car p) (expression (cadr p)) (expression (cddr p))))
				'((arena A . (+ A "blc_size_arena")) (output Out . End) (opens Opens . Opens-end) (changes Opens-end . Out) (blocks Blocks . (+ Blocks (* 8 Count))) (input In . Stop))))
		# in which part of memory the address S is, by the atoms of S; KINDS has that of parameters
		(define (part-of kinds s0)
			(define s (linear s0))
			(define plus (filter (λ (p) (> (cdr p) 0)) (cdr s)))
			(cond
				((= 1 (get-factor s 'A)) 'arena)
				((find (λ (r) (any (λ (a) (has-atom? (cons 0 plus) a)) (cdr r))) sources) => car)
				((find (λ (k) k) (map (λ (p) (let ((k (and (symbol? (car p)) (= 1 (cdr p)) (assq (car p) kinds)))) (and k (cdr k)))) plus)) => (λ (k) k))
				(else #false)))
		(define (bounds part) (cdr (assq part ends)))
		(define (within part s n) (let ((b (bounds part))) (list (list 'le (sum- s (car b))) (list 'le (sum- (sum- (cadr b) s) (sum n))))))
		(define (apart? cx p n q l) (or (provable? cx (sum- (sum- q p) (sum n))) (provable? cx (sum- (sum- p q) (sum l)))))
		# a fact with F on each of its sums
		(define (mapped f fact)
			(let go ((x fact)) (cond ((null? x) x) ((and (pair? x) (number? (car x)) (or (null? (cdr x)) (and (pair? (cdr x)) (pair? (cadr x)) (number? (cdadr x))))) (f x)) ((pair? x) (cons (go (car x)) (go (cdr x)))) (else x))))
		(define (fact-of f g) (if (eq? (car g) 'div) (list 'div (cadr g) (f (caddr g))) (mapped f g)))
		# whether F holds by CX, or in each of the cases for the op that CX knows
		(define (holds-by-cases? cx f)
			(or (holds? cx f)
				(let ((op (find (λ (g) (eq? 'op (car g))) (get cx 'others '()))))
					(and op
						(all
							(λ (r)
								(lets
									((cx1 (with-facts cx (list (list 'le (sum- (cadr op) (sum (car r)))) (list 'le (sum- (sum (cdr r)) (cadr op))))))
										# a difference may be known not to wrap now
										(again
											(λ (s)
												(substituted s the-atom
													(λ (name k ss)
														(let ((x (if (memq name '(eq lt)) (the-atom (ilist name k ss)) ((made cx1) name k ss)))) (cond ((not (memq name '(eq lt))) x) ((true? cx1 x) (sum 1)) ((false? cx1 x) (sum 0)) (else x)))))))
										(cx1 (with-facts cx1 (foldr (λ (s r) (if (any (λ (a) (and (pair? a) (eq? 'sub (car a)))) (atoms-of s)) (cons (list 'le (again s)) r) r)) '() (get cx 'facts '())))))
									(or (get cx1 'false #false) (holds? cx1 (fact-of again f)))))
							ops)))))
		(define (sums-of f) (case (car f) ((div) (list (caddr f))) ((when unless) (cons (cadr f) (sums-of (caddr f)))) (else (cdr f))))
		# what a table of `records` says of the word at S, whose value is V and that of the next one AFTER
		(define (in-record cx part s v after)
			(let ((r (assq part the-records)))
				(if (not r) '()
					(lets
						((d (sum- s (cadr r))) (words (cdddr r)) (x (find (λ (w) (and (number? (car w)) (multiple? cx (caddr r) (sum- d (sum (car w)))))) words))
							(w (or x (and (not (any (λ (n) (multiple? cx (caddr r) (sum- d (sum n)))) (iota 0 8 (caddr r)))) (assq 'ring words)))))
						(map (λ (f) (fact-of (λ (s) (substituted s (λ (a) (cond ((eq? a 'v) v) ((eq? a 'after) after) ((symbol? a) (the-atom a)) (else (read (cdr a))))) (made cx))) f)) (if w (cdr w) '()))))))
		(define places (find (λ (t) (eq? 'place (caddr t))) the-tables))
		(define (in-places? cx s) (and (provable? cx (sum- (sum- s A) (sum (car places)))) (provable? cx (sum- (sum+ A (sum (- (cadr places) 8))) s))))
		# where the entries of PART end that have been written, at the start of the block NAME
		(define (written-end part name)
			(if (eq? part 'opens) (sum+ (field-word "open") (sum (let ((n (assq name tops))) (if n (cdr n) 0)))) (field-word "change")))
		(define (known-words cx name part s) # what holds of the word at S by its table
			(let ((t (table-in cx s)))
				(cond
					((and (memq part '(opens changes)) (not (provable? cx (sum- (sum- (written-end part name) s) (sum 8))))) '())
					((memq part '(opens changes blocks)) (in-record cx part s (word-at s) (word-at (sum+ s (sum 8)))))
					((eq? part 'input)
						(foldr
							(λ (f r)
								(if (not (eq? (car f) 'names)) r
									(let ((d (sum- s (cadr f)))) (if (and (provable? cx d) (provable? cx (sum- (sum- (sum* (caddr f) 8) d) (sum 8)))) (cons (list 'le (sum- (sum 4095) (word-at s))) r) r))))
							'() (get cx 'others '())))
					((if t (eq? (caddr t) 'place) (in-places? cx s))
						(let ((w (if (multiple? cx 16 (sum- (sum- s A) (sum (car places)))) s (sum- s (sum 8))))) (list (list 'kind (kind-of cx (word-at w)) (word-at (sum+ w (sum 8)))))))
					((not t) '())
					((number? (last t #false)) (list (list 'le (sum- (sum (last t #false)) (word-at s)))))
					(else '()))))

		(define (into cx) (λ (s) (substituted s (λ (a) (let ((v (and (symbol? a) (assq a (get cx 'vars '()))))) (cond (v (cdr v)) ((symbol? a) (the-atom a)) (else (read (cdr a)))))) (made cx))))
		(define (contradiction? cx) (get cx 'false #false))
		# FACTS hold at the start of the block B: what is asked for by each of its hypotheses, as (FACT TEXT), and its ends as #(CONTEXT TARGET ARGUMENTS WINDOWS WORDS), for
		# those that can be reached
		(define (walk-block b facts kinds)
			(define name (string->symbol (at b 0)))
			(define widths
				(foldr (λ (h r) (let ((s (caddr h))) (if (and (eq? (car h) 'p) (pair? s) (eq? (car s) 'yz_is) (symbol? (list-ref s 4)) (< (list-ref s 3) 64) (not (eq? 'A (list-ref s 4))))
							(cons (list 'le (sum- (sum (- (expt 2 (list-ref s 3)) 1)) (the-atom (list-ref s 4)))) r) r))) '() (at b 2)))
			(define start0 (fold (λ (cx p) (put cx 'vars (cons (cons (caadr (car p)) (cdr p)) (get cx 'vars '())))) core (get the-pointers name '())))
			(define start (put (with-facts start0 (append widths (map (λ (f) (fact-of (into start0) f)) (append (get the-believed name '()) facts)))) 'kinds kinds))
			# facts that contradict each other would make all of the block hold
			(define consistent (if (get start 'false #false) (list (list start '(contradiction) "start")) '()))
			(let loop ((hs (at b 2)) (cxs (list (cons '() start))) (asked consistent) (ends '()))
				(if (null? hs) (cons (reverse asked) (reverse ends))
					(lets
						((h (car hs)) (kind (car h)) (s (caddr h))
							(conds (filter pair? (cadr h)))
							(cxs
								(let grow ((cs conds) (cxs cxs))
									(if (find (λ (c) (equal? (car c) cs)) cxs) cxs
										(lets ((less (reverse (cdr (reverse cs)))) (cxs (grow less cxs)))
											(cons (cons cs (with-condition (cdr (find (λ (c) (equal? (car c) less)) cxs)) (last cs #false))) cxs)))))
							(cx (cdr (find (λ (c) (equal? (car c) conds)) cxs)))
							(of (λ (t) (term->sum cx t)))
							(text (cadddr h)))
						(define (go asks cx2) (loop (cdr hs) (if (eq? cx cx2) cxs (cons (cons conds cx2) cxs)) (append (map (λ (f) (list cx f text)) asks) asked) ends))
						(cond
							((contradiction? cx) (loop (cdr hs) cxs asked ends))
							((eq? kind 'to)
								(loop (cdr hs) cxs asked
									(cons
										(vector cx (at s 0) (map of (at s 1)) (map (λ (w) (cons (of (car w)) (of (cadr w)))) (at s 2)) (map (λ (w) (cons (of (car w)) (cons (of (cadr w)) (of (caddr w))))) (at s 3)) text)
										ends)))
							((and (eq? kind 'w) (pair? s) (eq? (car s) 'ya_word))
								(lets ((p (of (caddr s))) (v (list-ref s 4)) (r (read p)))
									(if (symbol? v)
										(go '()
											(with-facts (put cx 'vars (cons (cons v r) (get cx 'vars '())))
												(append (map (λ (f) (fact-of (λ (s) (substituted s (λ (a) (cond ((eq? a 'v) r) ((symbol? a) (the-atom a)) (else (read (cdr a))))) (made cx))) f))
														(if (eq? 'output (part-of kinds p)) (all-facts (cdr (or (assq name chains) '(#false)))) '()))
													(known-words cx name (part-of kinds p) p))))
										(go (list (list 'le (sum- r (of v))) (list 'le (sum- (of v) r))) cx))))
							((and (eq? kind 'r) (pair? s) (eq? (car s) 'ya_area))
								(lets ((p (of (caddr s))) (n (of (cadddr s))) (part (part-of kinds p)))
									(go (if part (within part p (car n)) (list (list 'no-part p))) cx)))
							((and (eq? kind 'o) (pair? s) (eq? (car s) 'ya_apart))
								(lets ((p (of (cadr s))) (n (car (of (caddr s)))) (q (of (cadddr s))) (l (car (of (list-ref s 4)))) (a (part-of kinds p)) (b (part-of kinds q)))
									(go
										(cond
											((apart? cx p n q l) '())
											((and a b (not (eq? a b))) (append (within a p n) (within b q l)))
											(else (list (list 'no-part p q))))
										cx)))
							((and (eq? kind 'b) (pair? s) (eq? (car s) 'paLT)) (go (list (list 'le (sum- (sum- (of (caddr s)) (of (cadr s))) (sum 1)))) cx))
							# X is at least B behind A, and N octets at most
							((and (eq? kind 'i) (pair? s) (eq? (car s) 'ya_off))
								(lets ((x (of (cadr s))) (a (of (caddr s))) (lo (of (cadddr s))) (hi (of (list-ref s 4))))
									(go (list (list 'le (sum- (sum- x a) lo)) (list 'le (sum- (sum+ a hi) x))) cx)))
							((and (eq? kind 't) (pair? s) (eq? (car s) 'yw_target))
								(go '() (put cx 'targets (cons (cons (list-ref s 4) (of (list-ref s 5))) (get cx 'targets '())))))
							(else (go '() cx)))))))

		# --Between blocks
		(define (block-named t) (let ((cs (string->list (symbol->string t)))) (and (> (length cs) 4) (equal? (take cs 4) '(#\b #\l #\n #\_)) (string->symbol (list->string (drop cs 4))))))
		(define (the-only-atom s) (and (= 0 (car s)) (pair? (cdr s)) (null? (cddr s)) (= 1 (cdadr s)) (caadr s)))
		# the block whose word is S
		(define (block-of s) (let ((a (the-only-atom s))) (and a (symbol? a) (block-named a))))
		# (OFFSET . BLOCK) of the frame where the end E has put the block to return to, if it calls a procedure
		(define (call-of e) (let ((w (find (λ (w) (block-of (cddr w))) (at e 4)))) (and w (cons (offset-in-arena (car w)) (block-of (cddr w))))))
		# where the word is that E jumps to, if it is one: its offset, or `rows` for the table
		(define (word-of e)
			(let ((t (and (symbol? (at e 1)) (assq (at e 1) (get (at e 0) 'targets '())))))
				(and t
					(let ((a (the-only-atom (cdr t))))
						(or (offset-in-arena (cdr a)) 'rows)))))
		# the rows with a walk to which E jumps
		(define (rows-of e)
			(lets ((w (word-of e)) (from (offset "rows")))
				(filter (λ (r) (not (memq r not-walked))) (cond ((eq? w 'rows) rows) ((and w (<= from w) (< w (+ from 1128))) (list (row (quotient (- w from) 8)))) (else '())))))
		# (BLOCK OFFSET RETURN PROCEDURE) of all calls
		(define (calls-of ends-of names)
			(foldr (λ (n r) (foldr (λ (e r) (let ((c (call-of e))) (if c (cons (list n (car c) (cdr c) (block-named (at e 1))) r) r))) r (get ends-of n '()))) '() names))
		# the blocks to which E goes, without a return
		(define (nexts e)
			(cond ((call-of e) => (λ (c) (list (cdr c)))) ((block-named (at e 1)) => list) (else (rows-of e))))
		# and with the start of a procedure that it calls
		(define (targets e) (if (call-of e) (cons (block-named (at e 1)) (nexts e)) (nexts e)))
		# the blocks that a run gets to by the ends of blocks that GO follows
		(define (reached go ends-of from)
			(let loop ((new from) (seen '()))
				(cond ((null? new) seen) ((memq (car new) seen) (loop (cdr new) seen)) (else (loop (append (foldr (λ (e r) (append (go e) r)) '() (get ends-of (car new) '())) (cdr new)) (cons (car new) seen))))))
		# the word at S behind the end E
		(define (behind e s)
			(define cx (at e 0))
			(define w (find (λ (w) (sum=? (car w) s)) (at e 4)))
			(define part (part-of (get cx 'kinds '()) s))
			(define n (offset-in-arena s))
			(cond
				(w (cddr w))
				((all (λ (w) (let ((m (and n (offset-in-arena (car w))))) (cond (m (or (<= (+ n 8) m) (<= (+ m (cadr w)) n))) ((let ((q (part-of (get cx 'kinds '()) (car w)))) (and part q (not (eq? part q)))) #true) (else (apart? cx s 8 (car w) (cadr w)))))) (map (λ (w) (cons (car w) (cons (car (cdr w)) '()))) (at e 3))) (read s))
				(else lost)))
		# the fact G of the target of E, as one at its start; GHOSTS has values for `octets` and `changes`
		(define (before e ghosts g)
			(define (value a)
				(cond
					((not (symbol? a)) (behind e (cdr a)))
					((assq a ghosts) => cdr)
					((eqv? #\X (car (string->list (symbol->string a))))
						(list-ref (at e 2) (- (string->number (list->string (cdr (string->list (symbol->string a))))) 1)))
					(else (the-atom a))))
			(fact-of (λ (s) (substituted s value (made (at e 0)))) g))
		(define (parameters-of g) (filter (λ (a) (and (symbol? a) (eqv? #\X (car (string->list (symbol->string a)))))) (foldr (λ (s r) (append (atoms-of s) r)) '() (sums-of g))))
		(define (words-of g) (filter word-atom? (foldr (λ (s r) (append (atoms-of s) r)) '() (sums-of g))))
		# what a budget leaves for behind it: END - WORD - S is not negative
		(define budgets (list (list 'octets (the-atom 'End) (field-word "pos")) (list 'changes (the-atom 'Out) (field-word "change"))))
		(define (get-word s w) (let ((p (find (λ (p) (sum=? (the-atom (car p)) w)) (cdr s)))) (if p (cdr p) 0)))
		(define (budget-of g)
			(and (eq? (car g) 'le)
				(find (λ (b) (and (= -1 (get-word (cadr g) (caddr b))) (= 1 (get-factor (cadr g) (caadr (cadr b)))))) budgets)))
		# a fact without its conditions, and these as (when S F) and (unless S F)
		(define (bare g) (if (memq (car g) '(when unless)) (bare (caddr g)) g))
		(define (conditions g) (if (memq (car g) '(when unless)) (cons g (conditions (caddr g))) '()))
		(define (rest-of b g) (sum- (sum- (cadr b) (caddr b)) (cadr g)))
		(define (budget b s) (list 'le (sum- (sum- (cadr b) (caddr b)) s)))
		(define own-budgets (map (λ (b) (budget b (the-atom (car b)))) budgets))

		# what the stores of E have to keep, as (FACT TEXT); a fact (never S) says that there is no reason for one
		(define (kept kinds name e)
			(define cx (at e 0))
			(define (of-word w)
				(define s (car w))
				(define n (offset-in-arena s))
				(define t (table-in cx s))
				(cond
					((and n(get fixed-fields n #false)) => (λ (v) (list (list 'le (sum- v (cddr w))) (list 'le (sum- (cddr w) v)))))
					((and t (eq? 'constant (caddr t))) (list (list 'never s)))
					((and t (number? (caddr t))) (list (list 'le (sum- (sum (caddr t)) (cddr w)))))
					((or (and t (eq? 'place (caddr t))) (and (not (part-of '() s)) (in-places? cx s)))
						(let ((second (find (λ (v) (sum=? (car v) (sum+ s (sum 8)))) (at e 4))))
							(if second (list (list 'div 16 (sum- (sum- s A) (sum (car places)))) (list 'kind (kind-of cx (cddr w)) (cddr second)))
								(if (any (λ (v) (sum=? (sum+ (car v) (sum 8)) s)) (at e 4)) '() (list (list 'never s))))))
					(else (in-record cx (part-of kinds s) s (cddr w) (let ((x (find (λ (v) (sum=? (car v) (sum+ s (sum 8)))) (at e 4)))) (if x (cddr x) lost))))))
			(define (of-window w)
				(define s (car w))
				(define part (or (part-of kinds s) (and (in-places? cx s) 'arena)))
				(define t (table-in cx s))
				(define n (offset-in-arena s))
				(define size (cadr w))
				# whether the 8 octets I behind S are a word that is known behind E
				(define (word-there? i) (any (λ (v) (sum=? (car v) (sum+ s (sum i)))) (at e 4)))
				(cond
					((not part) (list (list 'no-part s)))
					(n
						(append (within 'arena s (cadr w))
							(ff-fold (λ (r f v) (if (and (< f (+ n size)) (< n (+ f 8)) (not (word-there? (- f n)))) (cons (list 'never (sum+ A (sum f))) r) r)) '() fixed-fields)
							(foldr (λ (i r) (let ((t (table-at (+ n i)))) (if (and t (not (eq? 'any (caddr t))) (not (word-there? i))) (cons (list 'never (sum+ s (sum i))) r) r))) '() (iota 0 8 size))))
					((and t (not (eq? 'any (caddr t))) (not (all word-there? (iota 0 8 size)))) (list (list 'never s)))
					((and (memq part '(blocks opens changes)) (not (all word-there? (iota 0 8 size)))) (list (list 'never s)))
					(t(list (list 'le (sum- (sum- s A) (sum (car t)))) (list 'le (sum- (sum- (sum+ A (sum (cadr t))) s) (sum (cadr w))))))
					((eq? part 'output) (append (within part s (cadr w)) (if (memq name patches) '() (list (list 'le (sum- s (field-word "pos")))))))
					((eq? part 'input) (list (list 'never s)))
					(else (within part s (cadr w)))))
			(append (foldr (λ (w r) (append (of-word w) r)) '() (at e 4)) (foldr (λ (w r) (append (of-window (cons (car w) (cons (car (cdr w)) '()))) r)) '() (at e 3))))
		# that E, from NAME to T, if it isn't #false, doesn't take more of `opens` and `changes` for written than there was, or it has written 1 entry behind that
		(define (written name t e)
			(foldr
				(λ (p r)
					(lets ((part (car p)) (field (sum+ A (sum (offset (cadr p))))) (old (written-end part name)) (new (sum+ (behind e field) (sum- (written-end part t) (word-at field)))))
						(define entry (all (λ (i) (any (λ (w) (sum=? (car w) (sum+ old (sum i)))) (at e 4))) (iota 0 8 (caddr p))))
						(cons (list 'le (sum- (sum+ old (sum (if entry (caddr p) 0))) new)) r)))
				'() (if (memq name completes) '((changes "change" 24)) '((opens "open" 160) (changes "change" 24)))))
		(define (changed-core e) (filter (λ (g) (any (λ (a) (let ((s (behind e (cdr a)))) (not (sum=? s (the-atom a))))) (words-of g))) core-facts))

		(define asked '(le div kind op names when unless))
		# whether the fact G can be asked for at the start of a block, one of a procedure if INSIDE
		(define (admissible? inside g)
			(and (memq (car g) asked)
				(all
					(λ (a)
						(cond
							((symbol? a) (if (memq a '(octets changes)) inside (or (memq a '(A In Stop Blocks Count Opens Opens-end Out End)) (eqv? #\X (car (string->list (symbol->string a)))))))
							# what holds of the words of a table does so in each block
							((and (word-atom? a) (not (= 0 (get-factor (cdr a) 'Blocks)))) #false)
							((word-atom? a) (let ((t (table-of (cdr a)))) (or (not t) (offset-in-arena (cdr a)) (eq? 'any (last t #false)))))
							(else #true)))
					(foldr (λ (s r) (append (atoms-of s) r)) '() (sums-of g)))))
		# what to add so that G holds: G where nothing carries, and that nothing does
		(define (candidates cx g)
			# without the conditions that hold here or that are on where the output ends, as those differ behind each store
			(define (bare g)
				(if (not (memq (car g) '(when unless))) g
					(let ((c (cadr g)))
						(if (or (sum-number c) (any (λ (a) (sum=? (the-atom a) (field-word "pos"))) (atoms-of c)) (if (eq? (car g) 'when) (holds? cx (list 'ne c)) (holds? cx (list 'le (sum- (sum 0) c)))))
							(bare (caddr g)) (list (car g) c (bare (caddr g)))))))
			(if (eq? 'kind (car g)) (list g) (cons (bare (fact-of linear g))
				(foldr
					(λ (a r)
						(if (or (symbol? a) (word-atom? a) (not (memq (car a) '(add sub shl)))) r
							(lets ((s (linear (the-atom a))) (f (list 'le (if (eq? (car a) 'sub) s (sum- (sum (- (expt 2 64) 1)) s))))) (if (holds? cx f) r (cons f r)))))
					'() (foldr (λ (s r) (append (atoms-of s) r)) '() (sums-of g))))))
		# FS and G, #false if G adds nothing
		(define (joined fs g)
			# the same but for the number in the last sum
			(define (like? f)
				(let go ((f f) (g g))
					(and (eq? (car f) (car g))
						(case (car f)
							((le) (sum=? (cons 0 (cdadr f)) (cons 0 (cdadr g))))
							((when unless) (and (sum=? (cadr f) (cadr g)) (go (caddr f) (caddr g))))
							(else #false)))))
			(define (number f) (if (eq? (car f) 'le) (caadr f) (number (caddr f))))
			(define old (find like? fs))
			(cond
				((and old (<= (number old) (number g))) #false)
				(old (cons g (filter (λ (f) (not (like? f))) fs)))
				((any (λ (f) (equal? f g)) fs) #false)
				(else (cons g fs))))

		# whether the facts that are given by hand and believed are all among those of the table FACTS, by the name of a block
		(define (by-hand-in? facts) (ff-fold (λ (r n fs) (and r (all (λ (f) (any (λ (g) (equal? f g)) (get facts n '()))) fs))) #true the-hand))
		# BLOCKS are of `walked`, and a run starts at ROOTS. (NAMES FACTS FAILURES): the blocks that it gets to, and by the name of a block its facts and the list of
		# (FACT TEXT) that don't follow at it, where TEXT is the name of a hypothesis; and the procedures, see `called`. The facts are those of GIVEN, or are inferred if it is #false
		(define (shape-of blocks roots given)
			(define block-by-name (fold (λ (ff b) (put ff (string->symbol (at b 0)) b)) empty blocks))
			(define first-ends (ff-fold (λ (ff n b) (put ff n (cdr (walk-block b (get the-hand n '()) '())))) empty block-by-name))
			(define names (filter (λ (n) (get block-by-name n #false)) (reached targets first-ends roots)))
			(define calls (calls-of first-ends names))
			(define (sites offset) (filter (λ (c) (= offset (cadr c))) calls))
			# the blocks of each procedure, without those from `refused` on, where a run ends
			(define ending (reached nexts first-ends '(refused)))
			(define procedures
				(fold (λ (ff c) (if (get ff (cadddr c) #false) ff (put ff (cadddr c) (filter (λ (n) (not (memq n ending))) (reached nexts first-ends (list (cadddr c))))))) empty calls))
			(define procedure-of (ff-fold (λ (ff p body) (fold (λ (ff n) (put ff n (cons p (get ff n '())))) ff body)) empty procedures))
			# the part that each parameter points to
			(define kinds
				(let loop ((kinds (fold (λ (ff n) (put ff n '())) empty names)) (rounds 40))
					(define changed #false)
					(let ((new
								(fold
									(λ (kinds n)
										(fold
											(λ (kinds e)
												(let ((t (block-named (at e 1))))
													(if (not t) kinds
														(fold
															(λ (kinds p)
																(let ((k (part-of (get kinds n '()) (cdr p))) (old (get kinds t '())))
																	(if (or (not k) (assq (car p) old)) kinds (put kinds t (cons (cons (car p) k) old)))))
															kinds (zip cons (map parameter (iota 1 1 (+ 1 (length (at e 2))))) (at e 2))))))
											kinds (get first-ends n '())))
									kinds names)))
						(if (or (= rounds 0) (all (λ (n) (= (length (get new n '())) (length (get kinds n '())))) names)) new (loop new (- rounds 1))))))
			# what a procedure and those it calls store in the arena, as (FROM . TO)
			(define (stores body)
				(foldr
					(λ (n r)
						(foldr
							(λ (e r)
								(append
									(foldr
										(λ (w r)
											(let ((o (offset-in-arena (car w))) (t (table-in (at e 0) (car w))))
												(cond (o (cons (cons o (+ o (cadr (list (car w) (car (cdr w)))))) r)) (t (cons (cons (car t) (cadr t)) r)) (else r))))
										'() (map (λ (w) (cons (car w) (cons (car (cdr w)) '()))) (at e 3)))
									(let ((c (call-of e))) (if c (stores (get procedures (block-named (at e 1)) '())) '())) r))
							r (get first-ends n '())))
					'() body))
			(define stored (ff-fold (λ (ff p body) (put ff p (stores body))) empty procedures))
			# whether P keeps the words of G: fields that it doesn't store, and the input
			(define (kept-by? p g)
				(all (λ (a) (let ((n (offset-in-arena (cdr a)))) (if n (all (λ (r) (or (<= (+ n 8) (car r)) (<= (cdr r) n))) (get stored p '())) (eq? 'input (part-of '() (cdr a)))))) (words-of g)))
			# (P OFFSET (BLOCK ...) ((RETURN FACT ...) ...)) for each procedure: the frame with the block to return to, and what holds there and P doesn't touch, as nothing at P has it
			(define (called facts)
				(define (row p)
					(define cs (filter (λ (c) (eq? p (cadddr c))) calls))
					(define returns (foldr (λ (c r) (if (assq (caddr c) r) r (cons (cons (caddr c) (filter (λ (g) (and (not (budget-of (bare g))) (null? (parameters-of g)) (kept-by? p g))) (get facts (caddr c) '()))) r))) '() cs))
					(list p (cadar cs) (get procedures p #false) returns))
				# by name, as the order of symbols in `procedures` is another one in each program
				(map row (sort (λ (p q) (string<? (symbol->string p) (symbol->string q))) (ff-fold (λ (r p _) (cons p r)) '() procedures))))
			(define preds
				(let ((add (λ (ff to from) (if (memq from (get ff to '())) ff (put ff to (cons from (get ff to '())))))))
					(fold
						(λ (ff n)
							(fold
								(λ (ff e)
									(let ((ff (fold (λ (ff t) (add ff t n)) ff (targets e))) (w (word-of e)))
										(if (number? w) (fold (λ (ff c) (add ff (caddr c) n)) ff (sites w)) ff)))
								ff (get first-ends n '())))
						empty names)))
			# what the end E of the block N asks for by FACTS
			(define (asks-of facts n e)
				(define cx (at e 0))
				(define w (word-of e))
				(define c (call-of e))
				(define t (block-named (at e 1)))
				(define same-ghosts (map (λ (b) (cons (car b) (the-atom (car b)))) budgets))
				(define none (map (λ (b) (cons (car b) (sum 0))) budgets))
				(define outside (if (get procedure-of n #false) same-ghosts none))
				# the budgets for a procedure: each of those that the block needs to which it returns
				(define ghosts
					(if (not c) (list outside)
						(foldr
							(λ (b r)
								(foldr
									(λ (g r)
										(let ((x (budget-of (bare g))))
											# one under a condition counts if that isn't known to be false
											(if (and x (eq? (car x) (car b)) (not (any (λ (c) ((if (eq? (car c) 'when) false? true?) cx (cadr (before e outside (list 'le (cadr c)))))) (conditions g))))
												(cons (cons (cons (car b) (cadr (before e outside (list 'le (rest-of b (bare g)))))) none) r) r)))
									r (get facts (cdr c) '())))
							(list none) budgets)))
				(define (of g) (before e outside g))
				(define (has-ghost? g) (any (λ (s) (any (λ (a) (memq a '(octets changes))) (atoms-of s))) (sums-of g)))
				(define (in g) (if (has-ghost? g) (map (λ (gs) (before e gs g)) ghosts) (list (of g))))
				(define (each g) (cons g (λ () (list (of g)))))
				(define text (at e 5))
				# by the fact of another block that gives them
				(map (λ (a) (cons cx (cons text a)))
					(cons
						(cons 'own
							(λ ()
								(append (kept (get kinds n '()) n e) (foldr (λ (t r) (append (written n t e) r)) '() (if (pair? (rows-of e)) (rows-of e) (list t)))
									(if (eq? 'exit (at e 1)) '() (map of (changed-core e)))
									(if t (foldr (λ (p r) (let ((x (cadr (of (list 'le (car p))))) (y (cadr (of (list 'le (cdr p)))))) (ilist (list 'le (sum- x y)) (list 'le (sum- y x)) r))) '() (get the-pointers t '())) '()))))
						(cond
							((eq? 'exit (at e 1)) '())
							# a fact of a row is to hold if the op is one of its own
							((pair? (rows-of e))
								(foldr
									(λ (t r)
										(define conditions (if (eq? w 'rows) (map (λ (op) (the-atom (list 'eq #false (behind e (sum+ A (sum (offset "current")))) (sum op)))) (get ops-of-row t '())) '()))
										(define (holds-here? f) (or (holds? cx f) (and (pair? conditions) (all (λ (c) (holds? cx (list 'when c f))) conditions))))
										(append (map (λ (g) (cons g (λ () (let ((f (of g))) (if (holds-here? f) '() (list f)))))) (get facts t '())) r))
									'() (rows-of e)))
							((number? w)
								(if (null? (sites w)) (list (cons 'own (λ () (list (list 'no-block (sum w))))))
									(foldr
										(λ (c r)
											(foldr
												(λ (g r)
													(cond
														((budget-of (bare g)) r)
														((and (null? (parameters-of g)) (kept-by? (cadddr c) g)) r)
														(else (cons (each g) r))))
												r (get facts (caddr c) '())))
										(map each own-budgets) (sites w))))
							((not (get block-by-name t #false)) (list (cons 'own (λ () (list (list 'no-block (the-atom t)))))))
							(else
								(append (map (λ (g) (cons (if (and c (has-ghost? g)) #false g) (λ () (in g)))) (get facts t '()))
									(if c (map each (filter (λ (g) (and (not (budget-of (bare g))) (null? (parameters-of g)) (kept-by? t g))) (get facts (cdr c) '()))) '())))))))
			# the targets of a block come first
			(define order
				(cdr
					(let visit ((ns roots) (state (cons empty '())))
						(fold
							(λ (state n)
								(if (or (get (car state) n #false) (not (get block-by-name n #false))) state
									(let ((state (visit (foldr (λ (e r) (append (targets e) r)) '() (get first-ends n '())) (cons (put (car state) n #true) (cdr state))))) (cons (car state) (cons n (cdr state))))))
							state ns))))
			(define rank (fold (λ (r n) (cons (put (car r) n (cdr r)) (+ 1 (cdr r)))) (cons empty 0) (reverse order)))
			(define (queued todo n)
				(define k (get (car rank) n 0))
				(let go ((todo todo)) (cond ((or (null? todo) (> (get (car rank) (car todo) 0) k)) (cons n todo)) ((eq? n (car todo)) todo) (else (cons (car todo) (go (cdr todo)))))))
			# whether F is on the room behind the output or the changes
			(define room (list (field-word "pos") (field-word "change")))
			(define (on-room? f) (any (λ (s) (any (λ (a) (any (λ (r) (sum=? (the-atom a) r)) room)) (atoms-of s))) (sums-of f)))
			# Facts are added until none is missing; what has been seen to hold isn't looked at again, as a block only gets more of them. In the 1st round these are the ones
			# that aren't on the room that is left, as what a block needs of that depends on them; in the 3rd all is checked with the facts there are
			(let loop ((todo (reverse order)) (facts (or given the-hand)) (failures empty) (times empty) (done empty) (round (if given 3 1)))
				(define last-round (= round 3))
				(cond
					((and (null? todo) last-round) (list names facts failures (called facts)))
					((null? todo) (loop (reverse order) facts failures empty (if (= round 1) done empty) (+ round 1)))
					(else
						(lets
							((n (car todo)) (todo (cdr todo)) (mine (get facts n '())) (known (get done n '()))
								(result (walk-block (get block-by-name n #false) mine (get kinds n '())))
								(asks
									# a hypothesis may ask for more than 1 fact, so what is known of it is by the place here
									(append (cdr (foldr (λ (a r) (cons (- (car r) 1) (cons (cons (car a) (cons (caddr a) (cons (car r) (λ () (list (cadr a)))))) (cdr r)))) (cons (length (car result)) '()) (car result)))
										(foldr (λ (e r) (append (asks-of facts n e) r)) '() (cdr result))))
								(inside (get procedure-of n #false)) (count (get times n 0)) (fixed (or last-round (memq n roots) (>= count 60)))
								# (FACT TEXT CONTEXT) of those that don't hold
								(missing known
									(let each ((asks asks) (missing '()) (known known))
										(if (null? asks) (values missing known)
											(lets ((ask (car asks)) (cx (car ask)) (text (cadr ask)) (key (caddr ask)) (make (cdddr ask)))
												(if (and key (any (λ (k) (and (eq? (cdr k) key) (eq? (car k) text))) known)) (each (cdr asks) missing known)
													(lets
														((all-of (make)) (now (if (= round 1) (filter (λ (g) (not (on-room? g))) all-of) all-of)) (bad (filter (λ (g) (not (and (memq (car g) asked) (holds-by-cases? cx g)))) now)))
														(each (cdr asks) (append (map (λ (g) (list g text cx)) bad) missing)
															(if (and key (null? bad) (= (length now) (length all-of))) (cons (cons text key) known) known))))))))
								# those of the most atoms first, as others may follow from them
								(new
									(let add ((missing (if fixed '() missing)))
										(if (null? missing) mine
											(lets
												((size (λ (m) (fold (λ (n s) (+ n (length s))) 0 (sums-of (car m))))) (most (fold (λ (n m) (max n (size m))) 0 missing))
													(new
														(fold (λ (fs m) (fold (λ (fs g) (or (and (admissible? inside g) (joined fs g)) fs)) fs (candidates (caddr m) (car m))))
															mine (filter (λ (m) (and (memq (caar m) asked) (= most (size m)))) missing))))
												(if (eq? new mine) (add (filter (λ (m) (< (size m) most)) missing)) new)))))
								(failures (put failures n (map (λ (m) (list (car m) (cadr m))) (reverse missing)))) (done (put done n known)))
							(if (eq? new mine) (loop todo facts failures times done round)
								(loop (fold queued (queued todo n) (get preds n '())) (put facts n new) failures (put times n (+ count 1)) done round)))))))
))
