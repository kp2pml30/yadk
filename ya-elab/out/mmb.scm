# MMB, the binary proof format mm0-c checks (mm0-c/mmb.md), from MMU items as (out mmu) reads them.
# Up to its index the file is the one `mm0-rs compile -s` makes of the same MMU, byte for byte: the
# statements, proofs and their sharing as mm0-rs imports MMU (mm0-rs/src/mmu/import.rs) and exports
# MMB (mm0-rs/src/mmb/export.rs). Each declaration's nodes are hash-consed, and a node built or
# referred to twice is shared: saved to the heap where it is first written, referred to after. A
# proof's nodes are its statement's, the proof's own, the conclusions of the theorems it applies,
# substituted as their statements share, and the sides of its conversions. The index has the Name,
# VarN and HypN tables (mm0-c's error messages, audits by name), not mm0-rs's Delm, Nota and Lisp

(define-library (out mmb)
	(import (owl toplevel) (mm0 env) (out mmu))
	(export mmb-chunks)
	(begin
		(define (msg . parts)
			(fold (λ (acc x) (string-append acc (if (string? x) x (list->string (render x '()))))) "" parts))

		# --Bytes. A field is a small bytevector of its own; a rope is (), a bytevector or (ROPE . ROPE),
		# in order. Pack completed statements and table entries in blocks, not byte lists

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

		(define (byte n k) (band (>> n (* 8 k)) 255))

		(define (check-width n bits field)
			(if (not (<= 0 n (- (<< 1 bits) 1))) (error "MMB unsigned field out of range:" field bits n)))

		(define (u32 n) (check-width n 32 'header) (bytevector (byte n 0) (byte n 1) (byte n 2) (byte n 3)))

		(define (u64 n)
			(check-width n 64 'index)
			(bytevector (byte n 0) (byte n 1) (byte n 2) (byte n 3) (byte n 4) (byte n 5) (byte n 6) (byte n 7)))

		# a (cmd, data) pair
		(define (cmd c data)
			(cond
				((= data 0) (bytevector c))
				((< data 256) (bytevector (bior c #x40) data))
				((< data 65536) (bytevector (bior c #x80) (byte data 0) (byte data 1)))
				(else (check-width data 32 'command-operand) (bytevector (bior c #xC0) (byte data 0) (byte data 1) (byte data 2) (byte data 3)))))

		(define (padding pos) (band (- 8 (band pos 7)) 7))

		(define zero8 (bytevector 0 0 0 0 0 0 0 0))

		(define (zeros k) (bytevector-copy zero8 0 k))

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

		(define (stmt c proof) (rope-bytes (rope (stmt-head c (rope-length proof)) proof)))

		# a binder type: 55 bits of dependencies, the sort, whether bound
		(define (arg bound? sort deps)
			(bytevector (byte deps 0) (byte deps 1) (byte deps 2) (byte deps 3) (byte deps 4) (byte deps 5) (byte deps 6)
				(bior (if bound? #x80 0) sort)))

		(define end-byte (bytevector 0))

		(define max-bound (<< 1 55))

		(define sort-bits '((pure . 1) (strict . 2) (provable . 4) (free . 8)))

		# --Context: sorts name → index, terms and theorems name → info, the exit for a failure

		(define (cx-sorts cx) (car cx))
		(define (cx-terms cx) (cadr cx))
		(define (cx-thms cx) (caddr cx))
		(define (fail cx . parts) ((cadddr cx) (apply msg parts)))

		(define (sort-id cx s) (car (or (get (cx-sorts cx) s #f) (fail cx "not a sort: " s))))

		# (INDEX NARGS DEFINITION-OR-#FALSE)
		(define (term-info cx t) (or (get (cx-terms cx) t #f) (fail cx "not a term: " t)))

		# (INDEX NARGS DEDUP CONCL NHYPS), the statement's
		(define (thm-info cx t) (or (get (cx-thms cx) t #f) (fail cx "not a theorem: " t)))

		(define (deps-bits cx deps bits)
			(fold (λ (acc d) (bior acc (or (get bits d #f) (fail cx "not a bound variable: " d)))) 0 deps))

		# the binder types of args as a rope, and bound name → its dependency bit
		(define (binders cx args)
			(if (> (length args) #xffff) (fail cx "more than 65535 arguments"))
			(let loop ((bs args) (bit 1) (bits empty) (out '()))
				(if (null? bs)
					(values out bits)
					(let* ((b (car bs)) (s (sort-id cx (binder-sort b))))
						(cond
							((not (eq? (binder-kind b) 'bound)) (loop (cdr bs) bit bits (rope out (arg #f s (deps-bits cx (binder-deps b) bits)))))
							((= bit max-bound) (fail cx "more than 55 bound variables"))
							(else (loop (cdr bs) (* bit 2) (if (eq? (binder-name b) '_) bits (put bits (binder-name b) bit)) (rope out (arg #t s bit)))))))))

		# variable name → index; _ names none
		(define (var-index args)
			(let loop ((bs args) (i 0) (vars empty))
				(if (null? bs)
					vars
					(loop (cdr bs) (+ i 1) (if (eq? (binder-name (car bs)) '_) vars (put vars (binder-name (car bs)) i))))))

		# --Hash-consing. A node is a list: (var I), (dummy NAME SORT), (term T KID ...), (hyp I EXPR),
		# (thm T NARGS CONCL ARG ... SUBPROOF ...), (conv TARGET CONV PROOF), (refl EXPR), (sym CONV),
		# (cong T CONV ...), (unfold T LHS UNFOLDED CONV ARG ...); a dedup is (BUCKETS NODES SHARED NEXT),
		# BUCKETS hash → ((KEY . ID) ...), ids from 0, the variables first

		# of the numbers in key, all fixnums below 2^20
		(define (key-hash key)
			(fold (λ (h x) (band (+ (* h 31) (if (number? x) x 1)) #xfffff)) 0 key))

		(define (node de id) (get (cadr de) id #f))

		(define (shared? de id) (get (caddr de) id #f))

		(define (reuse de id) (if (shared? de id) de (list (car de) (cadr de) (put (caddr de) id #t) (cadddr de))))

		# the id of node key, shared when it was there
		(define (add de key)
			(lets ((h (key-hash key)) (bucket (get (car de) h '())) (old (assoc key bucket)))
				(if old
					(values (cdr old) (reuse de (cdr old)))
					(let ((id (cadddr de)))
						(values id (list (put (car de) h (cons (cons key id) bucket)) (put (cadr de) id key) (caddr de) (+ id 1)))))))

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
						(if (= (length kids) (cadr t))
							(add de (cons 'term (cons (car t) kids)))
							(fail cx "wrong number of arguments: " e))))
				(else (fail cx "not an expression: " e))))

		# --Proofs, as mm0-rs's MMU import adds their nodes. env is (CX VARS DUMMIES PROOFS BOUND), PROOFS
		# hypothesis or :let name → id, BOUND bound argument or dummy → sort id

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

		# the conclusion of theorem td for the argument ids args: a subterm its statement shares is made
		# once and reused after, the arguments reused at each variable
		(define (subst de td args)
			(lets ((sde (caddr td))
					(memo (let loop ((args args) (i 0) (m empty))
						(if (null? args) m (loop (cdr args) (+ i 1) (put m i (car args))))))
					(id de memo
						(let walk ((id (cadddr td)) (de de) (memo memo))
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
							(if (not (equal? (get bound n #f) (sort-id cx s))) (fail cx n ": not a bound variable of sort " s))
							(if (get seen n #f) (fail cx "duplicate unfold dummy: " n))
							(lets ((id de (expr cx (cadr env) (caddr env) de n)))
								(loop (cdr ds) (cdr ns) (put seen n #t) (put sub (caar ds) id) de)))))))

		(define (proof-conclusion n)
			(case (car n) ((hyp) (caddr n)) ((thm) (cadddr n)) ((conv) (cadr n))))

		(define (proof env de p ty)
			(lets ((cx (car env)) (vars (cadr env)) (dummies (caddr env)) (proofs (cadddr env)))
				(define (sub de p ty) (proof env de p ty))
				(define (subs de ps ty) (add-all (λ (de p) (sub de p ty)) de ps))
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
						(lets ((target de (sub de (cadr p) 'expr)) (c de (conv de (caddr p))) (q de (sub de (cadddr p) 'proof))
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
						(lets ((info (term-info cx (cadr p))) (t (car info)) (d (or (caddr info) (fail cx "not a definition: " (cadr p))))
								(_ (if (not (= (length (caddr p)) (cadr info))) (fail cx "wrong number of unfold arguments: " (cadr p))))
								(args de (subs de (caddr p) 'expr))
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
							(shape (and (pair? (cdr p)) (list? (cadr p)) (= (length (cadr p)) (cadr td))))
							(if (not (= (length (cddr p)) (list-ref td 4))) (fail cx "wrong number of hypotheses: " (car p)))
							(lets ((args de (subs de (cadr p) 'expr))
									(hyps de (subs de (cddr p) 'proof))
									(concl de (subst de td args)))
								(add de (append (list 'thm (car td) (cadr td) concl) args hyps)))))
					(else
						(lets ((t (term-info cx (car p))) (kids de (subs de (cdr p) ty)))
							(shape (= (length kids) (cadr t)))
							(if (and (eq? ty 'conv) (any (λ (k) (conv? de k)) kids))
								(lets ((kids de (add-all as-conv de kids))) (add de (cons 'cong (cons (car t) kids))))
								(add de (cons 'term (cons (car t) kids)))))))))

		# --Writing. A writer is (SLOTS NEXT OUT DUMMIES): node id → heap slot, the next slot, the rope
		# written, the names of the dummies made in order, reversed

		(define (writer nargs) (list (fold (λ (m i) (put m i i)) empty (iota 0 1 nargs)) nargs '() '()))

		(define (w-cmd w c data) (list (car w) (cadr w) (rope (caddr w) (cmd c data)) (cadddr w)))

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
						((dummy) (w-take (w-dummy (w-cmd w proof-dummy (caddr n)) (cadr n)) id save?))
						((term)
							(let ((w (out-all w (cddr n))))
								(if save?
									(w-take (w-cmd w proof-term-save (cadr n)) id #t)
									(w-cmd w proof-term (cadr n)))))
						((hyp)
							(let ((slot (get hyps (cadr n) #f)))
								(w-cmd (if save? (w-keep w id slot) w) proof-ref slot)))
						((thm)
							(lets ((nargs (caddr n)) (ids (list-tail n 4))
									(w (out (out-all (out-all w (drop ids nargs)) (take ids nargs)) (cadddr n))))
								(if save?
									(w-take (w-cmd w proof-thm-save (cadr n)) id #t)
									(w-cmd w proof-thm (cadr n)))))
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
					((eq? (car n) 'dummy) (w-take (w-cmd w unify-dummy (caddr n)) id (shared? de id)))
					(else
						(fold (λ (w k) (unify de w k))
							(if (shared? de id)
								(w-take (w-cmd w unify-term-save (cadr n)) id #t)
								(w-cmd w unify-term (cadr n)))
							(cddr n))))))

		# --Declarations. Each gives (KIND ENTRY STMT NAMES [STATEMENT]): KIND sort, term or thm; ENTRY
		# the sort's modifier bits, or the table entry (NARGS SORT-BYTE DATA); STMT its statement and proof
		# stream; NAMES (NAME VARS [HYPS]); a theorem's STATEMENT (DEDUP CONCL) for those applying it

		(define (sort-decl d)
			(list 'sort (fold (λ (acc m) (bior acc (cdr (assq m sort-bits)))) 0 (caddr d))
				(stmt stmt-sort '()) (list (decl-name d))))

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
						(else (put ff (car x) (sort-id cx (cadr x))))))
				empty ds))

		(define (term-decl cx d vis)
			(lets ((args (caddr d)) (nargs (length args)) (ret (cadddr d))
					(out bits (binders cx args))
					(out (rope out (arg #f (sort-id cx (car ret)) (deps-bits cx (cadr ret) bits))))
					(names (map binder-name args)))
				(define (entry data def?) (list nargs (bior (sort-id cx (car ret)) (if def? #x80 0)) (rope-bytes data)))
				(if (eq? (decl-kind d) 'term)
					(list 'term (entry out #f) (stmt stmt-term '()) (list (decl-name d) names))
					(lets ((vars (var-index args)) (value de (expr cx vars (dummy-sorts cx vars (list-ref d 4)) (dedup nargs) (list-ref d 5)))
							(u (unify de (writer nargs) value))
							(w (check-active cx args (write de empty (writer nargs) value))))
						(list 'term (entry (rope (rope out (caddr u)) end-byte) #t)
							(stmt (bior stmt-term (if (eq? vis 'local) stmt-local 0)) (rope (caddr w) end-byte))
							(list (decl-name d) (append names (reverse (cadddr w)))))))))

		# an axiom, or a theorem and its proof's (DUMMIES PROOF) as pf
		(define (thm-decl cx d vis pf)
			(lets ((args (caddr d)) (hyps (cadddr d)) (nargs (length args)) (vars (var-index args))
					(out _ (binders cx args))
					(hs de (add-all (λ (de h) (expr cx vars empty de (cadr h))) (dedup nargs) hyps))
					(concl de (expr cx vars empty de (list-ref d 4)))
					(u (fold (λ (w h) (unify de (w-cmd w unify-hyp 0) h)) (unify de (writer nargs) concl) (reverse hs)))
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
										(put m (binder-name b) (and (eq? (binder-kind b) 'bound) (sort-id cx (binder-sort b)))))) dummies args))
									(root pde (proof (list cx vars dummies named bound) pde (cadr pf) 'proof))
									(w slots (write-hyps pde (writer nargs) hs)))
								(check-active cx args (write pde slots w root)))
							(lets ((w _ (write-hyps de (writer nargs) hs)))
								(write de empty w concl)))))
				(list 'thm (list nargs 0 (rope-bytes (rope (rope out (caddr u)) end-byte)))
					(stmt (cond ((not pf) stmt-axiom) ((eq? vis 'local) (bior stmt-thm stmt-local)) (else stmt-thm)) (rope (caddr w) end-byte))
					(list (decl-name d) (append (map binder-name args) (reverse (cadddr w))) (map car hyps))
					(list de concl (length hs)))))

		# --The file

		(define (concat xss) (foldr append '() xss))

		(define (u64s xs out) (fold (λ (out x) (rope out (u64 x))) out xs))

		(define (ascii s) (list->bytevector (map char->integer (string->list s))))

		# each name once from pos, NUL-terminated, onto the rope out: (values OUT name → position POS)
		(define (strings names pos out)
			(let loop ((ns names) (pos pos) (out out) (at empty))
				(cond
					((null? ns) (values out at pos))
					((get at (car ns) #f) (loop (cdr ns) pos out at))
					(else
						(let ((bs (list->bytevector (string->bytes (symbol->string (car ns))))))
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
					(fold (λ (out e) (rope (rope (rope out (ascii (car e))) (u32 0)) (u64 (cdr e))))
						(rope out (u64 3))
						(list (cons "Name" p-names) (cons "VarN" p-vars) (cons "HypN" p-hyps))))))

		# the table entries from pos: (values (BYTEVECTOR ...) entries' data positions POS), each data
		# 8-aligned
		(define (table entries pos)
			(let loop ((es entries) (pos pos) (out '()) (ps '()))
				(if (null? es)
					(values (reverse out) (reverse ps) pos)
					(lets ((data (caddr (car es))) (k (padding pos)))
						(loop (cdr es) (+ pos k (rope-length data)) (cons data (cons (zeros k) out)) (cons (+ pos k) ps))))))

		(define (header nsorts nterms nthms p-terms p-thms p-proof p-index)
			(fold rope (bytevector 77 77 48 66 1 nsorts 0 0)
				(list (u32 nterms) (u32 nthms) (u32 p-terms) (u32 p-thms) (u32 p-proof) (u32 0) (u64 p-index))))

		# a table entry: NARGS, the term's sort byte or 0, the data's position
		(define (entry-header nargs b p) (bytevector (byte nargs 0) (byte nargs 1) b 0 (byte p 0) (byte p 1) (byte p 2) (byte p 3)))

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
									(list->bytevector (map cadr sorts)))
								(zeros (padding (+ 40 (length sorts))))))
						(headers terms term-ps)
						term-data (zeros (padding pos)) (headers thms thm-ps) thm-data
						(map caddr decls) (rope-bytes (rope end-byte tail))) '())))

		# the MMB of items read from MMU, without the index when strip?: (values (BYTEVECTOR ...) atoms)
		# or (values message atoms)
		(define (mmb-chunks items atoms strip?)
			(define r (call/cc
				(λ (k)
					(let loop ((xs items) (sorts empty) (terms empty) (thms empty) (counts '(0 0 0)) (out '()) (atoms atoms))
						(if (null? xs)
							(cons (assemble (reverse out) strip? (λ (m) (k (cons m atoms)))) atoms)
							(lets ((x (car xs)) (d (item-decl x)) (vis (item-vis x))
									(cx (list sorts terms thms (λ (m) (k (cons (msg (item-name x) ": " m) atoms)))))
									(name (decl-name d))
									(_ (if (and (not (eq? (item-kind x) 'sort)) (or (get terms name #f) (get thms name #f)))
										(fail cx "declaration name already used")))
									(r atoms
										(case (item-kind x)
											((sort) (values (sort-decl d) atoms))
											((term def) (values (term-decl cx d vis) atoms))
											((axiom) (values (thm-decl cx d vis #f) atoms))
											(else
												(lets ((p atoms (item-proof-sexps x atoms)))
													(cond
														((string? p) (k (cons (msg (item-name x) ": " p) atoms)))
														((not (and (= (length p) 2) (list? (car p)))) (k (cons (msg (item-name x) ": not DUMMIES PROOF") atoms)))
														(else (values (thm-decl cx d vis p) atoms))))))))
								(case (car r)
									((sort)
										(let ((old (get sorts name #f)))
											(cond
												(old (if (= (cdr old) (cadr r)) (loop (cdr xs) sorts terms thms counts out atoms) (fail cx "sort redeclared")))
												((= (car counts) 128) (fail cx "more than 128 sorts"))
												(else (loop (cdr xs) (put sorts name (cons (car counts) (cadr r))) terms thms
													(list (+ (car counts) 1) (cadr counts) (caddr counts)) (cons r out) atoms)))))
									((term) (loop (cdr xs) sorts (put terms name (list (cadr counts) (car (cadr r)) (and (eq? (decl-kind d) 'def) d))) thms
										(list (car counts) (+ (cadr counts) 1) (caddr counts)) (cons r out) atoms))
									(else
										(loop (cdr xs) sorts terms (put thms name (append (list (caddr counts) (car (cadr r))) (list-ref r 4)))
											(list (car counts) (cadr counts) (+ (caddr counts) 1)) (cons r out) atoms)))))))))
			(values (car r) (cdr r)))))
