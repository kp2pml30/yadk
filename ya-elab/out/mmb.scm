# MMB, the binary proof format mm0-c checks (mm0-c/mmb.md), from MMU items as (out mmu) reads them
# (mmb-chunks) or from the proofs of a run in memory, in the same form (core file). Up to its index
# the file is the one `mm0-rs compile -s` makes of the same MMU, byte for byte: the
# statements, proofs and their sharing as mm0-rs imports MMU (mm0-rs/src/mmu/import.rs) and exports
# MMB (mm0-rs/src/mmb/export.rs). Each declaration's nodes are hash-consed, and a node built or
# referred to twice is shared: saved to the heap where it is first written, referred to after. A
# proof's nodes are its statement's, the proof's own, the conclusions of the theorems it applies,
# substituted as their statements share, and the sides of its conversions. A declaration is compiled
# to an object, which names the sorts, terms and theorems it refers to, and objects are linked to a
# file, which gives them indices: an object does not depend on the file. The index has the Name,
# VarN and HypN tables (mm0-c's error messages, audits by name), not mm0-rs's Delm, Nota and Lisp

(define-library (out mmb)
	(import (owl toplevel) (mm0 env) (out mmu))
	(export mmb-chunks mmb-compile mmb-info mmb-cites mmb-link mmb-object? item-proof-pair)
	(begin
		(define (msg . parts)
			(fold (λ (acc x) (string-append acc (if (string? x) x (list->string (render x '()))))) "" parts))

		# --Bytes. A field is a small bytevector of its own; a rope is (), a bytevector or (ROPE . ROPE),
		# in order. Pack completed sections in blocks, not byte lists

		(define (rope a b) (cond ((null? a) b) ((null? b) a) (else (cons a b))))

		# the bytevectors of r in order, before tail; ropes grow to the right, so the left spine is a loop
		(define (rope-chunks r tail)
			(cond
				((pair? r) (rope-chunks (car r) (rope-chunks (cdr r) tail)))
				((null? r) tail)
				(else (cons r tail))))

		(define (rope-length r) (fold (λ (n bv) (+ n (bytevector-length bv))) 0 (rope-chunks r '())))

		(define (rope-bytes r)
			(define (flush batch out)
				(cond ((null? batch) out) ((null? (cdr batch)) (cons (car batch) out))
					(else (cons (bytevector-concatenate (reverse batch)) out))))
			(let loop ((xs (rope-chunks r '())) (n 0) (batch '()) (out '()))
				(if (null? xs)
					(reverse (flush batch out))
					(let ((k (bytevector-length (car xs))))
						(cond ((= k 0) (loop (cdr xs) n batch out))
							((and (pair? batch) (> (+ n k) 65536)) (loop xs 0 '() (flush batch out)))
							(else (loop (cdr xs) (+ n k) (cons (car xs) batch) out)))))))

		(define le bytevector-uint-le)

		(define (check-width n bits field)
			(if (not (<= 0 n (- (<< 1 bits) 1))) (error "MMB unsigned field out of range:" field bits n)))

		(define (u32 n) (check-width n 32 'header) (le n 4))

		(define (u64 n) (check-width n 64 'index) (le n 8))

		# a (cmd, data) pair
		(define (cmd c data)
			(cond
				((= data 0) (le c 1))
				((< data 256) (le (+ (<< data 8) #x40 c) 2))
				((< data 65536) (le (+ (<< data 8) #x80 c) 3))
				(else (check-width data 32 'command-operand) (le (+ (<< data 8) #xC0 c) 5))))

		(define (padding pos) (band (- 8 (band pos 7)) 7))

		(define (zeros k) (le 0 k))

		(define stmt-sort #x04)
		(define stmt-term #x05)
		(define stmt-axiom #x02)
		(define stmt-thm #x06)
		(define stmt-local #x08)
		(define proof-term #x10)
		(define proof-term-save #x11)
		(define proof-ref #x12)
		(define proof-dummy #x13)
		(define proof-thm #x14)
		(define proof-thm-save #x15)
		(define proof-hyp #x16)
		(define proof-conv #x17)
		(define proof-refl #x18)
		(define proof-sym #x19)
		(define proof-cong #x1A)
		(define proof-unfold #x1B)
		(define proof-conv-cut #x1C)
		(define proof-conv-save #x1E)
		(define proof-save #x1F)
		(define unify-term #x30)
		(define unify-term-save #x31)
		(define unify-ref #x32)
		(define unify-dummy #x33)
		(define unify-hyp #x36)

		# a statement and its proof stream, a rope: data is the length of all of it
		(define (stmt-head c n)
			(cond
				((< (+ n 2) 256) (cmd c (+ n 2)))
				((< (+ n 3) 65536) (cmd c (+ n 3)))
				(else (check-width (+ n 5) 32 'statement-length) (cmd c (+ n 5)))))

		(define end-byte (le 0 1))

		(define max-bound (<< 1 55))

		(define sort-bits '((pure . 1) (strict . 2) (provable . 4) (free . 8)))

		# --Streams. A reference is (OP . NAME): the command OP with NAME's index as its data, or with OP
		# reg or bound the last byte of a binder's type, its sort and whether it is bound. A stream
		# under construction is a list, last first, of bytevectors and references. Packed, it is a list of
		# blocks, each a list of bytevectors and numbers of references, which come from 1 in a table
		# (OP → NAME → NUMBER COUNT REFERENCES), last first

		(define refs-empty (list empty 0 '()))

		(define (ref-number refs r)
			(lets ((row (get (car refs) (car r) empty)) (old (get row (cdr r) #f)))
				(if old
					(values old refs)
					(let ((k (+ (cadr refs) 1)))
						(values k (list (put (car refs) (car r) (put row (cdr r) k)) k (cons r (caddr refs))))))))

		# a block's elements, of 8 bytes at most each when linked
		(define block-size 8192)

		# run, the bytevectors before those of block, put on it as 1
		(define (put-run run block)
			(cond ((null? run) block) ((null? (cdr run)) (cons (car run) block))
				(else (cons (bytevector-concatenate run) block))))

		(define (pack stream refs)
			(let loop ((xs stream) (n 0) (run '()) (block '()) (blocks '()) (refs refs))
				(cond
					((null? xs)
						(let ((block (put-run run block)))
							(values (if (null? block) blocks (cons block blocks)) refs)))
					((eq? n block-size) (loop xs 0 '() '() (cons (put-run run block) blocks) refs))
					((pair? (car xs))
						(lets ((k refs (ref-number refs (car xs))))
							(loop (cdr xs) (+ n 1) '() (cons k (put-run run block)) blocks refs)))
					(else (loop (cdr xs) (+ n 1) (cons (car xs) run) block blocks refs)))))

		# the final bytes of blocks, refs a tuple of those of the references
		(define (fill blocks refs)
			(map (λ (block) (bytevector-concatenate (map (λ (x) (if (fixnum? x) (ref refs x) x)) block))) blocks))

		# --Context: (LOOKUP . FAIL). (LOOKUP KIND NAME) is the info of a sort, term or thm declared
		# before, or #false: true of a sort, (NARGS DEFINITION-OR-#FALSE) of a term, (NARGS DEDUP CONCL
		# HYPS) of a theorem, its statement's nodes. (FAIL MESSAGE) does not return

		(define (fail cx . parts) ((cdr cx) (apply msg parts)))

		# s, a sort
		(define (the-sort cx s) (if ((car cx) 'sort s) s (fail cx "not a sort: " s)))

		(define (term-info cx t) (or ((car cx) 'term t) (fail cx "not a term: " t)))

		(define (thm-info cx t) (or ((car cx) 'thm t) (fail cx "not a theorem: " t)))

		(define (deps-bits cx deps bits)
			(fold (λ (acc d) (bior acc (or (get bits d #f) (fail cx "not a bound variable: " d)))) 0 deps))

		# a binder type, or a term's, onto the stream out: 55 bits of dependencies, then the sort
		(define (type-out out op sort deps) (cons (cons op sort) (cons (le deps 7) out)))

		# the stream of the binder types of args, and bound name → its dependency bit
		(define (binders cx args)
			(if (> (length args) #xffff) (fail cx "more than 65535 arguments"))
			(let loop ((bs args) (bit 1) (bits empty) (out '()))
				(if (null? bs)
					(values out bits)
					(let* ((b (car bs)) (s (the-sort cx (binder-sort b))))
						(cond
							((not (eq? (binder-kind b) 'bound)) (loop (cdr bs) bit bits (type-out out 'reg s (deps-bits cx (binder-deps b) bits))))
							((= bit max-bound) (fail cx "more than 55 bound variables"))
							(else (loop (cdr bs) (* bit 2) (if (eq? (binder-name b) '_) bits (put bits (binder-name b) bit)) (type-out out 'bound s bit))))))))

		# variable name → index; _ names none
		(define (var-index args)
			(let loop ((bs args) (i 0) (vars empty))
				(if (null? bs)
					vars
					(loop (cdr bs) (+ i 1) (if (eq? (binder-name (car bs)) '_) vars (put vars (binder-name (car bs)) i))))))

		# --Hash-consing. A node is a list: (var I), (dummy NAME SORT), (term T KID ...), (hyp I EXPR),
		# (thm T NARGS CONCL ARG ... SUBPROOF ...), (conv TARGET CONV PROOF), (refl EXPR), (sym CONV),
		# (cong T CONV ...), (unfold T LHS UNFOLDED CONV ARG ...); a dedup is (KEYS NODES SHARED NEXT),
		# ids from 0, the variables first. KEYS is a trie: a node's elements in order lead to its id, and
		# none is a prefix of another, the first 2 fixing the length

		(define (key-id row xs) (if (and row (pair? xs)) (key-id (get row (car xs) #f) (cdr xs)) row))

		(define (key-put row xs id)
			(if (null? xs) id (put row (car xs) (key-put (get row (car xs) empty) (cdr xs) id))))

		(define (node de id) (get (cadr de) id #f))

		(define (shared? de id) (get (caddr de) id #f))

		(define (reuse de id) (if (shared? de id) de (list (car de) (cadr de) (put (caddr de) id #t) (cadddr de))))

		# the id of node key, shared when it was there
		(define (add de key)
			(let ((old (key-id (car de) key)))
				(if old
					(values old (reuse de old))
					(let ((id (cadddr de)))
						(values id (list (key-put (car de) key id) (put (cadr de) id key) (caddr de) (+ id 1)))))))

		(define (dedup nargs)
			(let loop ((i 0) (de (list empty empty empty 0)))
				(if (= i nargs)
					de
					(lets ((id de (add de (list 'var i)))) (loop (+ i 1) (reuse de id))))))

		# f de x → (values id de) on each of xs in order
		(define (add-all f de xs)
			(if (null? xs)
				(values '() de)
				(lets ((id de (f de (car xs))) (ids de (add-all f de (cdr xs)))) (values (cons id ids) de))))

		# an expression of a statement, vars name → index, dummies name → sort
		(define (expr cx vars dummies de e)
			(cond
				((symbol? e)
					(let ((i (get vars e #f)) (s (get dummies e #f)))
						(cond
							(i (values i de))
							(s (add de (list 'dummy e s)))
							(else (fail cx "not a variable: " e)))))
				((and (pair? e) (symbol? (car e)))
					(lets ((t (term-info cx (car e)))
							(kids de (add-all (λ (de x) (expr cx vars dummies de x)) de (cdr e))))
						(if (= (length kids) (car t))
							(add de (cons 'term (cons (car e) kids)))
							(fail cx "wrong number of arguments: " e))))
				(else (fail cx "not an expression: " e))))

		# --Proofs, as mm0-rs's MMU import adds their nodes. env is (CX VARS DUMMIES PROOFS BOUND), PROOFS
		# hypothesis or :let name → id, BOUND bound argument or dummy → sort

		(define (conv? de id) (memq (car (node de id)) '(refl sym cong unfold)))

		(define (as-conv de id) (if (conv? de id) (values id de) (add de (list 'refl id))))

		# the left or right side of conversion c
		(define (conv-side de c right?)
			(let ((n (node de c)))
				(case (car n)
					((refl) (values (cadr n) (reuse de (cadr n))))
					((sym) (conv-side de (cadr n) (not right?)))
					((cong)
						(lets ((sides de (add-all (λ (de x) (conv-side de x right?)) de (cddr n))))
							(add de (cons 'term (cons (cadr n) sides)))))
					(else (if right? (conv-side de (list-ref n 4) #t) (values (caddr n) (reuse de (caddr n))))))))

		# the conclusion of the theorem of info td for the argument ids args: a subterm its statement
		# shares is made once and reused after, the arguments reused at each variable
		(define (subst de td args)
			(lets ((sde (cadr td))
					(memo (let loop ((args args) (i 0) (m empty))
						(if (null? args) m (loop (cdr args) (+ i 1) (put m i (car args))))))
					(id de memo
						(let walk ((id (caddr td)) (de de) (memo memo))
							(let ((done (get memo id #f)))
								(if done
									(values done (reuse de done) memo)
									(lets ((n (node sde id))
											(kids de memo
												(let loop ((ks (cddr n)) (de de) (memo memo))
													(if (null? ks)
														(values '() de memo)
														(lets ((k de memo (walk (car ks) de memo)) (rest de memo (loop (cdr ks) de memo)))
															(values (cons k rest) de memo)))))
											(new de (add de (cons 'term (cons (cadr n) kids)))))
										(values new de (if (shared? sde id) (put memo id new) memo))))))))
				(values id de)))

		# Check the definition body at the supplied arguments and dummy renaming. The temporary dedup
		# must not contribute saves or dummy slots to the encoded proof
		(define (check-unfold env d args names de unfolded)
			(lets ((cx (car env)) (formals (caddr d)) (ds (list-ref d 4)) (bound (list-ref env 4))
					(sub (fold (λ (m a) (put m (binder-name (car a)) (cdr a))) empty (zip cons formals args))))
				(if (not (= (length names) (length ds))) (fail cx "wrong number of unfold dummies: " (decl-name d)))
				(let loop ((ds ds) (ns names) (seen empty) (sub sub) (de de))
					(if (null? ds)
						(lets ((id _ (expr cx sub empty de (list-ref d 5))))
							(if (not (= id unfolded)) (fail cx "wrong unfolding of " (decl-name d))))
						(lets ((s (cadar ds)) (n (car ns)))
							(if (not (eq? (get bound n #f) (the-sort cx s))) (fail cx n ": not a bound variable of sort " s))
							(if (get seen n #f) (fail cx "duplicate unfold dummy: " n))
							(lets ((id de (expr cx (cadr env) (caddr env) de n)))
								(loop (cdr ds) (cdr ns) (put seen n #t) (put sub (caar ds) id) de)))))))

		(define (proof-conclusion n)
			(case (car n) ((hyp) (caddr n)) ((thm) (cadddr n)) ((conv) (cadr n))))

		# an expression in a proof
		(define (argument cx vars dummies de p)
			(cond
				((symbol? p) (expr cx vars dummies de p))
				((not (and (pair? p) (symbol? (car p)) (list? p) (not (memq (car p) '(:conv :sym :unfold :let))))) (fail cx "not a proof: " p))
				(else
					(lets ((t (term-info cx (car p))) (kids de (add-all (λ (de x) (argument cx vars dummies de x)) de (cdr p))))
						(if (not (= (length kids) (car t))) (fail cx "not a proof: " p))
						(add de (cons 'term (cons (car p) kids)))))))

		# subproof p, ty proof, or conversion p, ty conv
		(define (proof env de p ty)
			(lets ((cx (car env)) (vars (cadr env)) (dummies (caddr env)) (proofs (cadddr env)))
				(define (sub de p ty) (proof env de p ty))
				(define (subs de ps ty) (add-all (λ (de p) (sub de p ty)) de ps))
				(define (expression de p) (argument cx vars dummies de p))
				(define (conv de p) (lets ((c de (sub de p 'conv))) (as-conv de c)))
				(define (shape ok?) (if (not ok?) (fail cx "not a proof: " p)))
				(cond
					((and (symbol? p) (eq? ty 'proof))
						(let ((id (get proofs p #f)))
							(if id (values id (reuse de id)) (fail cx "unknown subproof: " p))))
					((symbol? p) (expr cx vars dummies de p))
					((not (and (pair? p) (symbol? (car p)) (list? p))) (fail cx "not a proof: " p))
					((eq? (car p) ':conv)
						(shape (and (eq? ty 'proof) (= (length p) 4)))
						(lets ((target de (expression de (cadr p))) (c de (conv de (caddr p))) (q de (sub de (cadddr p) 'proof))
								# Validation must not mark nodes shared in the emitted proof
								(left _ (conv-side de c #f)) (right _ (conv-side de c #t)))
							(if (and (= left target) (= right (proof-conclusion (node de q))))
								(add de (list 'conv target c q))
								(fail cx "conversion endpoint mismatch"))))
					((eq? (car p) ':sym)
						(shape (and (eq? ty 'conv) (= (length p) 2)))
						(lets ((c de (conv de (cadr p)))) (add de (list 'sym c))))
					((eq? (car p) ':unfold)
						(shape (and (eq? ty 'conv) (= (length p) 5) (symbol? (cadr p)) (list? (caddr p))))
						(if (not (and (list? (cadddr p)) (all symbol? (cadddr p)))) (fail cx "invalid unfold dummy list"))
						(lets ((t (cadr p)) (info (term-info cx t)) (d (or (cadr info) (fail cx "not a definition: " t)))
								(_ (if (not (= (length (caddr p)) (car info))) (fail cx "wrong number of unfold arguments: " t)))
								(args de (add-all expression de (caddr p)))
								(c de (conv de (list-ref p 4)))
								(lhs de (add de (cons 'term (cons t args))))
								(unfolded de (conv-side de c #f)))
							(check-unfold env d args (cadddr p) de unfolded)
							(add de (append (list 'unfold t lhs unfolded c) args))))
					((eq? (car p) ':let)
						(shape (and (eq? ty 'proof) (= (length p) 4) (symbol? (cadr p))))
						(lets ((q de (sub de (caddr p) 'proof)))
							(proof (list cx vars dummies (put proofs (cadr p) q) (list-ref env 4)) de (cadddr p) 'proof)))
					((eq? ty 'proof)
						(let ((td (thm-info cx (car p))))
							(shape (and (pair? (cdr p)) (list? (cadr p)) (= (length (cadr p)) (car td))))
							(if (not (= (length (cddr p)) (length (cadddr td)))) (fail cx "wrong number of hypotheses: " (car p)))
							(lets ((args de (add-all expression de (cadr p)))
									(hyps de (subs de (cddr p) 'proof))
									(concl de (subst de td args)))
								(add de (append (list 'thm (car p) (car td) concl) args hyps)))))
					(else
						(lets ((t (term-info cx (car p))) (kids de (subs de (cdr p) ty)))
							(shape (= (length kids) (car t)))
							(if (any (λ (k) (conv? de k)) kids)
								(lets ((kids de (add-all as-conv de kids))) (add de (cons 'cong (cons (car p) kids))))
								(add de (cons 'term (cons (car p) kids)))))))))

		# --Writing. A writer is (SLOTS NEXT OUT DUMMIES): node id → heap slot, the next slot, the
		# stream written, the names of the dummies made in order, reversed

		(define (writer nargs out) (list (fold (λ (m i) (put m i i)) empty (iota 0 1 nargs)) nargs out '()))

		(define (w-put w x) (list (car w) (cadr w) (cons x (caddr w)) (cadddr w)))

		(define (w-cmd w c data) (w-put w (cmd c data)))

		(define (w-ref w op name) (w-put w (cons op name)))

		(define (w-slot w id) (get (car w) id #f))

		# the slot of id
		(define (w-keep w id slot) (list (put (car w) id slot) (cadr w) (caddr w) (cadddr w)))

		# the next slot taken, for id when keep?
		(define (w-take w id keep?) (list (if keep? (put (car w) id (cadr w)) (car w)) (+ (cadr w) 1) (caddr w) (cadddr w)))

		(define (w-dummy w name) (list (car w) (cadr w) (caddr w) (cons name (cadddr w))))

		# node id of de in a proof stream, hypothesis i at slot hyps[i]: a shared node is saved where it
		# is first written and referred to after; a shared conversion, but refl, is cut and saved
		(define (write de hyps w id)
			(define (out w id)
				(cond
					((not (shared? de id)) (out-node w id #f))
					((w-slot w id) => (λ (slot) (w-cmd w proof-ref slot)))
					(else (out-node w id #t))))
			(define (out-all w ids) (fold out w ids))
			(define (out-node w id save?)
				(let ((n (node de id)))
					(case (car n)
						((dummy) (w-take (w-dummy (w-ref w proof-dummy (caddr n)) (cadr n)) id save?))
						((term)
							(let ((w (out-all w (cddr n))))
								(if save?
									(w-take (w-ref w proof-term-save (cadr n)) id #t)
									(w-ref w proof-term (cadr n)))))
						((hyp)
							(let ((slot (get hyps (cadr n) #f)))
								(w-cmd (if save? (w-keep w id slot) w) proof-ref slot)))
						((thm)
							(lets ((nargs (caddr n)) (ids (list-tail n 4))
									(w (out (out-all (out-all w (drop ids nargs)) (take ids nargs)) (cadddr n))))
								(if save?
									(w-take (w-ref w proof-thm-save (cadr n)) id #t)
									(w-ref w proof-thm (cadr n)))))
						((conv)
							(let ((w (conv (w-cmd (out (out w (cadr n)) (cadddr n)) proof-conv 0) (caddr n))))
								(if save? (w-take (w-cmd w proof-save 0) id #t) w)))
						(else (error "write: not a proof or an expression:" n)))))
			(define (conv w id)
				(cond
					((not (shared? de id)) (conv-node w id))
					((w-slot w id) => (λ (slot) (w-cmd w proof-ref slot)))
					((eq? (car (node de id)) 'refl) (conv-node w id))
					(else (w-take (w-cmd (conv-node (w-cmd w proof-conv-cut 0) id) proof-conv-save 0) id #t))))
			(define (conv-node w id)
				(let ((n (node de id)))
					(case (car n)
						((refl) (w-cmd w proof-refl 0))
						((sym) (conv (w-cmd w proof-sym 0) (cadr n)))
						((cong) (fold conv (w-cmd w proof-cong 0) (cddr n)))
						((unfold) (conv (w-cmd (out w (cadddr n)) proof-unfold 0) (list-ref n 4)))
						(else (error "write: not a conversion:" n)))))
			(out w id))

		# hypotheses hs in a proof stream, each made a hypothesis: (values w i → slot)
		(define (write-hyps de w hs)
			(let loop ((hs hs) (i 0) (w w) (slots empty))
				(if (null? hs)
					(values w slots)
					(let ((w (write de empty w (car hs))))
						(loop (cdr hs) (+ i 1) (w-take (w-cmd w proof-hyp 0) #f #f) (put slots i (cadr w)))))))

		# an expression in a unify stream: a shared term is saved before its arguments
		(define (unify de w id)
			(let ((slot (w-slot w id)) (n (node de id)))
				(cond
					(slot (w-cmd w unify-ref slot))
					((eq? (car n) 'dummy) (w-take (w-ref w unify-dummy (caddr n)) id (shared? de id)))
					(else
						(fold (λ (w k) (unify de w k))
							(if (shared? de id)
								(w-take (w-ref w unify-term-save (cadr n)) id #t)
								(w-ref w unify-term (cadr n)))
							(cddr n))))))

		# --Compiling, 1 declaration to its object, plain data that names what it refers to:
		#   (sort NAME BITS)                                           its modifiers
		#   (term NAME REFS NARGS RET DATA OP BODY VARS)               RET (SORT . DEF?)
		#   (thm NAME REFS NARGS #false DATA OP BODY VARS HYPS)
		# DATA the packed stream of the table entry and BODY that of the statement OP, both with REFS the
		# references by number from 1; VARS and HYPS names for the index

		(define (object kind name nargs ret data op body . names)
			(lets ((data refs (pack data refs-empty)) (body refs (pack body refs)))
				(ilist kind name (reverse (caddr refs)) nargs ret data op body names)))

		(define (sort-object d)
			(list 'sort (decl-name d) (fold (λ (acc m) (bior acc (cdr (assq m sort-bits)))) 0 (caddr d))))

		(define (check-active cx args w)
			(if (and (pair? (cadddr w)) (> (+ (length (cadddr w)) (fold (λ (n b) (if (eq? (binder-kind b) 'bound) (+ n 1) n)) 0 args)) 55))
				(fail cx "more than 55 active bound variables")
				w))

		(define (dummy-sorts cx vars ds)
			(fold
				(λ (ff x)
					(cond
						((not (and (list? x) (= (length x) 2) (all symbol? x))) (fail cx "not a dummy: " x))
						((or (get vars (car x) #f) (get ff (car x) #f)) (fail cx "duplicate dummy variable: " (car x)))
						(else (put ff (car x) (the-sort cx (cadr x))))))
				empty ds))

		(define (term-object cx d vis)
			(lets ((name (decl-name d)) (args (caddr d)) (nargs (length args)) (ret (cadddr d)) (s (car ret))
					(out bits (binders cx args))
					(out (type-out out 'reg (the-sort cx s) (deps-bits cx (cadr ret) bits)))
					(names (map binder-name args)))
				(if (eq? (decl-kind d) 'term)
					(object 'term name nargs (cons s #f) out stmt-term '() names)
					(lets ((vars (var-index args)) (value de (expr cx vars (dummy-sorts cx vars (list-ref d 4)) (dedup nargs) (list-ref d 5)))
							(u (unify de (writer nargs out) value))
							(w (check-active cx args (write de empty (writer nargs '()) value))))
						(object 'term name nargs (cons s #t) (caddr (w-put u end-byte))
							(bior stmt-term (if (eq? vis 'local) stmt-local 0)) (caddr (w-put w end-byte))
							(append names (reverse (cadddr w))))))))

		# the nodes of an axiom or theorem: (values NARGS DEDUP CONCL HYPS)
		(define (statement cx d)
			(lets ((args (caddr d)) (nargs (length args)) (vars (var-index args))
					(hs de (add-all (λ (de h) (expr cx vars empty de (cadr h))) (dedup nargs) (cadddr d)))
					(concl de (expr cx vars empty de (list-ref d 4))))
				(values nargs de concl hs)))

		# an axiom, or a theorem and its proof's (DUMMIES PROOF) as pf: (values OBJECT INFO)
		(define (thm-object cx d vis pf)
			(lets ((args (caddr d)) (hyps (cadddr d)) (vars (var-index args))
					(out _ (binders cx args))
					(nargs de concl hs (statement cx d))
					(u (fold (λ (w h) (unify de (w-cmd w unify-hyp 0) h)) (unify de (writer nargs out) concl) (reverse hs)))
					(w
						(if pf
							(lets ((named pde
										(let loop ((hyps hyps) (hs hs) (i 0) (named empty) (de de))
											(cond
												((null? hyps) (values named de))
												((eq? (car (car hyps)) '_) (loop (cdr hyps) (cdr hs) (+ i 1) named de))
												(else
													(lets ((id de (add de (list 'hyp i (car hs)))))
														(loop (cdr hyps) (cdr hs) (+ i 1) (put named (car (car hyps)) id) de))))))
									(dummies (dummy-sorts cx vars (car pf)))
									(bound (fold (λ (m b) (if (eq? (binder-name b) '_) m
										(put m (binder-name b) (and (eq? (binder-kind b) 'bound) (binder-sort b))))) dummies args))
									(root pde (proof (list cx vars dummies named bound) pde (cadr pf) 'proof))
									(w slots (write-hyps pde (writer nargs '()) hs)))
								(check-active cx args (write pde slots w root)))
							(lets ((w _ (write-hyps de (writer nargs '()) hs)))
								(write de empty w concl)))))
				(values
					(object 'thm (decl-name d) nargs #f (caddr (w-put u end-byte))
						(cond ((not pf) stmt-axiom) ((eq? vis 'local) (bior stmt-thm stmt-local)) (else stmt-thm)) (caddr (w-put w end-byte))
						(append (map binder-name args) (reverse (cadddr w))) (map car hyps))
					(list nargs de concl hs))))

		# the context of declaration d, fail a message without its name
		(define (context lookup fail d) (cons lookup (λ (m) (fail (msg (decl-name d) ": " m)))))

		# the info of declaration d for those that cite it, lookup and fail as a context has them; a proof
		# is not needed
		(define (decl-info cx d)
			(case (decl-kind d)
				((sort) #t)
				((term) (list (length (caddr d)) #f))
				((def) (list (length (caddr d)) d))
				(else (lets ((nargs de concl hs (statement cx d))) (list nargs de concl hs)))))

		(define (mmb-info lookup fail d) (decl-info (context lookup fail d) d))

		# declaration d of visibility vis, pf a theorem's (DUMMIES PROOF), else #false: (values OBJECT INFO)
		(define (mmb-compile lookup fail d vis pf)
			(let ((cx (context lookup fail d)))
				(case (decl-kind d)
					((sort) (values (sort-object d) (decl-info cx d)))
					((term def) (values (term-object cx d vis) (decl-info cx d)))
					(else (thm-object cx d vis pf)))))

		# the theorems proof p applies, whose infos compiling it looks up, put on out; a malformed proof
		# is compiling's to report
		(define (mmb-cites p out)
			(cond
				((not (and (pair? p) (pair? (cdr p)))) out)
				((eq? (car p) ':conv) (if (= (length p) 4) (mmb-cites (cadddr p) out) out))
				(else (fold (λ (out q) (mmb-cites q out)) (if (eq? (car p) ':let) out (cons (car p) out)) (cddr p)))))

		# the (DUMMIES PROOF) of an item read from MMU, #false unless a theorem: (values PF ATOMS)
		(define (item-proof-pair x atoms fail)
			(if (not (eq? (item-kind x) 'theorem))
				(values #f atoms)
				(lets ((pf atoms (item-proof-sexps x atoms)))
					(cond
						((string? pf) (fail (msg (item-name x) ": " pf)))
						((not (and (= (length pf) 2) (list? (car pf)))) (fail (msg (item-name x) ": not DUMMIES PROOF")))
						(else (values pf atoms))))))

		# --Reading an object back. blocks are such as pack makes with nrefs references
		(define (blocks? blocks nrefs)
			(and (list? blocks)
				(all
					(λ (block)
						(let loop ((xs block) (room (* 8 block-size)))
							(cond
								((null? xs) (>= room 0))
								((not (pair? xs)) #f)
								((fixnum? (car xs)) (and (<= 1 (car xs) nrefs) (loop (cdr xs) (- room 1))))
								(else (and (bytevector? (car xs)) (loop (cdr xs) (- room (bytevector-length (car xs)))))))))
					blocks)))

		(define ref-ops
			(list 'reg 'bound proof-term proof-term-save proof-dummy proof-thm proof-thm-save unify-term unify-term-save unify-dummy))

		# x is an object as mmb-compile makes them of d, as far as mmb-link takes it apart
		(define (mmb-object? x d)
			(define (names? xs) (and (list? xs) (all symbol? xs)))
			(define (decl? kind name refs nargs ret data op body . names)
				(and (eq? name (decl-name d)) (= (length names) (if (eq? kind 'thm) 2 1)) (all names? names) (equal? nargs (length (caddr d)))
					(case (decl-kind d)
						((term) (and (eq? kind 'term) (equal? ret (cons (car (cadddr d)) #f)) (equal? op stmt-term)))
						((def) (and (eq? kind 'term) (equal? ret (cons (car (cadddr d)) #t)) (member op (list stmt-term (bior stmt-term stmt-local)))))
						((axiom) (and (eq? kind 'thm) (not ret) (equal? op stmt-axiom)))
						((theorem) (and (eq? kind 'thm) (not ret) (member op (list stmt-thm (bior stmt-thm stmt-local)))))
						(else #f))
					(list? refs) (all (λ (r) (and (pair? r) (memq (car r) ref-ops) (symbol? (cdr r)))) refs)
					(let ((n (length refs))) (and (blocks? data n) (blocks? body n)))))
			(and (list? x) (pair? x)
				(cond
					((eq? (decl-kind d) 'sort) (equal? x (sort-object d)))
					((memq (car x) '(term thm)) (and (>= (length x) 9) (apply decl? x)))
					(else #f))))

		# --Linking. A state is (SORTS TERMS THMS BITS): for each kind (name → index . COUNT) of what is
		# placed, and a sort's modifiers. A placed declaration is (KIND ENTRY STMT NAMES): ENTRY the sort's
		# modifiers, or the table entry (NARGS SORT-BYTE DATA); STMT its statement and proof stream; NAMES
		# (NAME VARS [HYPS]); DATA and STMT ropes

		(define link-empty (list (cons empty 0) (cons empty 0) (cons empty 0) empty))

		(define (sort-index st name fail) (or (get (car (car st)) name #f) (fail (msg "not a sort: " name))))
		(define (term-index st name fail) (or (get (car (cadr st)) name #f) (fail (msg "not a term: " name))))
		(define (thm-index st name fail) (or (get (car (caddr st)) name #f) (fail (msg "not a theorem: " name))))

		# the final bytes of reference r
		(define (ref-bytes st r fail)
			(let ((op (car r)) (name (cdr r)))
				(cond
					((eq? op 'reg) (le (sort-index st name fail) 1))
					((eq? op 'bound) (le (+ (sort-index st name fail) #x80) 1))
					((memq op (list proof-dummy unify-dummy)) (cmd op (sort-index st name fail)))
					((memq op (list proof-thm proof-thm-save)) (cmd op (thm-index st name fail)))
					(else (cmd op (term-index st name fail))))))

		# terms and theorems share 1 namespace, sorts have their own
		(define (check-unused st name fail)
			(if (or (get (car (cadr st)) name #f) (get (car (caddr st)) name #f)) (fail "declaration name already used")))

		(define (next-index table name) (cons (put (car table) name (cdr table)) (+ (cdr table) 1)))

		(define (place-sort st x decls fail)
			(lets ((name (cadr x)) (bits (caddr x)) (old (get (cadddr st) name #f)))
				(cond
					((not old)
						(if (= (cdr (car st)) 128) (fail "more than 128 sorts"))
						(values (list (next-index (car st) name) (cadr st) (caddr st) (put (cadddr st) name bits))
							(cons (list 'sort bits (stmt-head stmt-sort 0) (list name)) decls)))
					((= old bits) (values st decls))
					(else (fail "sort redeclared")))))

		# a term or theorem, the fields of its object as the last arguments
		(define (place-decl st decls fail kind name refs nargs ret data op body . names)
			(check-unused st name fail)
			(lets ((refs (list->tuple (map (λ (r) (ref-bytes st r fail)) refs)))
					(body (fill body refs))
					(b (if ret (+ (sort-index st (car ret) fail) (if (cdr ret) #x80 0)) 0))
					(decl (list kind (list nargs b (fill data refs)) (cons (stmt-head op (rope-length body)) body) (cons name names))))
				(values
					(if (eq? kind 'term)
						(list (car st) (next-index (cadr st) name) (caddr st) (cadddr st))
						(list (car st) (cadr st) (next-index (caddr st) name) (cadddr st)))
					(cons decl decls))))

		# object x at the next index of its kind, what it refers to placed before: (values STATE DECLS),
		# its declaration put on decls unless it repeats a sort
		(define (place st x decls fail)
			(let ((fail (λ (m) (fail (msg (cadr x) ": " m)))))
				(if (eq? (car x) 'sort)
					(place-sort st x decls fail)
					(apply place-decl (ilist st decls fail x)))))

		# --The file

		(define (concat xss) (foldr append '() xss))

		(define (u64s xs out) (fold (λ (out x) (rope out (u64 x))) out xs))

		(define name-tag (string->utf8 "Name"))
		(define vars-tag (string->utf8 "VarN"))
		(define hyps-tag (string->utf8 "HypN"))

		# each name once from pos, NUL-terminated, onto the rope out: (values OUT name → position POS)
		(define (strings names pos out)
			(let loop ((ns names) (pos pos) (out out) (at empty))
				(cond
					((null? ns) (values out at pos))
					((get at (car ns) #f) (loop (cdr ns) pos out at))
					(else
						(let ((bs (string->utf8 (symbol->string (car ns)))))
							(loop (cdr ns) (+ pos (bytevector-length bs) 1) (rope (rope out bs) end-byte) (put at (car ns) pos)))))))

		# The index from pos, after the proof stream: the Name, VarN and HypN tables and their
		# strings. decls are (DECL . STATEMENT-POSITION): (values P-INDEX OUT)
		(define (index decls pos)
			(lets ((of (λ (kind) (filter (λ (x) (eq? (car (car x)) kind)) decls)))
					(names (λ (xs) (map (λ (x) (list-ref (car x) 3)) xs)))
					(all (append (of 'sort) (of 'term) (of 'thm)))
					(out at pos (strings (append (map car (names all)) (concat (concat (map cdr (names all))))) pos '()))
					(out (rope out (zeros (padding pos))))
					(pos (+ pos (padding pos)))
					# the str_lists: each term's and theorem's variables, then each theorem's hypotheses
					(lists (append (map cadr (names (of 'term))) (map cadr (names (of 'thm))) (map caddr (names (of 'thm)))))
					(out ptrs pos
						(let loop ((ls lists) (out out) (ptrs '()) (pos pos))
							(if (null? ls)
								(values out (reverse ptrs) pos)
								(loop (cdr ls) (u64s (map (λ (x) (get at x #f)) (car ls)) (rope out (u64 (length (car ls)))))
									(cons pos ptrs) (+ pos (* 8 (+ 1 (length (car ls)))))))))
					(p-names pos)
					(out (u64s (concat (map (λ (x) (list (cdr x) (get at (car (list-ref (car x) 3)) #f))) all)) out))
					(p-vars (+ p-names (* 16 (length all))))
					(nvars (+ (length (of 'term)) (length (of 'thm))))
					(out (u64s ptrs out))
					(p-hyps (+ p-vars (* 8 nvars)))
					(p-index (+ p-hyps (* 8 (length (of 'thm))))))
				(values p-index
					(fold (λ (out e) (rope (rope (rope out (car e)) (u32 0)) (u64 (cdr e))))
						(rope out (u64 3))
						(list (cons name-tag p-names) (cons vars-tag p-vars) (cons hyps-tag p-hyps))))))

		# the table entries from pos: (values (BYTEVECTOR ...) entries' data positions POS), each data
		# 8-aligned
		(define (table entries pos)
			(let loop ((es entries) (pos pos) (out '()) (ps '()))
				(if (null? es)
					(values (reverse out) (reverse ps) pos)
					(lets ((data (caddr (car es))) (k (padding pos)))
						(loop (cdr es) (+ pos k (rope-length data)) (cons data (cons (zeros k) out)) (cons (+ pos k) ps))))))

		(define (header nsorts nterms nthms p-terms p-thms p-proof p-index)
			(fold rope (rope (u32 #x42304d4d) (u32 (+ (<< nsorts 8) 1)))
				(list (u32 nterms) (u32 nthms) (u32 p-terms) (u32 p-thms) (u32 p-proof) (u32 0) (u64 p-index))))

		# a table entry: NARGS, the term's sort byte or 0, the data's position
		(define (entry-header nargs b p) (le (+ (<< p 32) (<< b 16) nargs) 8))

		(define (sort-flags sorts)
			(let loop ((ss sorts) (n 0) (word 0) (out '()))
				(cond ((= n 8) (loop ss 0 0 (rope out (le word 8))))
					((null? ss) (if (= n 0) out (rope out (le word n))))
					(else (loop (cdr ss) (+ n 1) (+ word (<< (cadr (car ss)) (* 8 n))) out)))))

		(define (assemble decls strip? fail)
			(lets ((of (λ (kind) (filter (λ (x) (eq? (car x) kind)) decls)))
					(sorts (of 'sort)) (terms (of 'term)) (thms (of 'thm))
					(p-terms (+ 40 (length sorts) (padding (+ 40 (length sorts)))))
					(term-data term-ps pos (table (map cadr terms) (+ p-terms (* 8 (length terms)))))
					(p-thms (+ pos (padding pos)))
					(thm-data thm-ps p-proof (table (map cadr thms) (+ p-thms (* 8 (length thms)))))
					(_ (if (> p-proof #xffffffff) (fail "MMB tables exceed the 32-bit offset range")))
					(stmt-ps end (let loop ((ds decls) (pos p-proof) (ps '()))
							(if (null? ds)
								(values (reverse ps) pos)
								(loop (cdr ds) (+ pos (rope-length (caddr (car ds)))) (cons pos ps)))))
					(p-index tail (if strip? (values 0 (zeros 4)) (index (zip cons decls stmt-ps) (+ end 1))))
					(headers (λ (xs ps) (rope-bytes (fold rope '() (zip (λ (x p) (entry-header (car x) (cadr x) p)) (map cadr xs) ps))))))
				(rope-chunks (list
						(rope-bytes
							(rope (rope (header (length sorts) (length terms) (length thms) p-terms p-thms p-proof p-index)
									(sort-flags sorts))
								(zeros (padding (+ 40 (length sorts))))))
						(headers terms term-ps)
						term-data (zeros (padding pos)) (headers thms thm-ps) thm-data
						(map caddr decls) (rope-bytes (rope end-byte tail))) '())))

		# objects in order, each after those it refers to, as an MMB, without the index when strip?:
		# (BYTEVECTOR ...). fail takes a message and the name of the object it is on, or #false
		(define (mmb-link objects strip? fail)
			(let loop ((xs objects) (st link-empty) (decls '()))
				(if (null? xs)
					(assemble (reverse decls) strip? (λ (m) (fail m #f)))
					(lets ((st decls (place st (car xs) decls (λ (m) (fail m (cadr (car xs))))))) (loop (cdr xs) st decls)))))

		# the MMB of items read from MMU, compiled and linked 1 by 1, so the first error in the file is the
		# one reported: (values (BYTEVECTOR ...) atoms) or (values message atoms)
		(define (mmb-chunks items atoms strip?)
			(define r (call/cc
				(λ (k)
					(let loop ((xs items) (sorts empty) (terms empty) (thms empty) (st link-empty) (decls '()) (atoms atoms))
						(define (fail m) (k (cons m atoms)))
						(define (lookup kind name) (get (case kind ((sort) sorts) ((term) terms) (else thms)) name #f))
						(if (null? xs)
							(cons (assemble (reverse decls) strip? fail) atoms)
							(lets ((x (car xs)) (d (item-decl x)) (name (decl-name d))
									(_ (if (not (eq? (item-kind x) 'sort)) (check-unused st name (λ (m) (fail (msg name ": " m))))))
									(pf atoms (item-proof-pair x atoms fail))
									(o info (mmb-compile lookup (λ (m) (k (cons m atoms))) d (item-vis x) pf))
									(st decls (place st o decls fail)))
								(case (car o)
									((sort) (loop (cdr xs) (put sorts name info) terms thms st decls atoms))
									((term) (loop (cdr xs) sorts (put terms name info) thms st decls atoms))
									(else (loop (cdr xs) sorts terms (put thms name info) st decls atoms)))))))))
			(values (car r) (cdr r)))))
