# Short specs of walks: 1 way through a block, from a list of what is given
#
# An item of GIVEN is
#   (below V K)               the number V is below K          (word V)        V is a word
#   (base B K)                K octets at B                    (apart B F T B' F' T')   those 2 spans have no octet in common
#   (load B C V)              the word C octets behind B is V; a new name V is a word
#   (octet B C V)             the same for the octet there; a new name V is below 256. Only in a unit with octetloads.scm
#   (here K)                  K octets go to O, which `pos` says
#   (name Y Q)                Q is the place of the name Y     (fact KEY V TEXT)   what the op KEY gives, by TEXT; without TEXT it is an equality of itself
#                                                          and with `wrap` behind it the add or sub goes round, as walk.scm says
#   (in READY STRUCT)         A has the struct STRUCT, not `arena`: its fields are "STRUCT_FIELD", and `here`, `name` and `out` are not for it
# and CHANGES is (out K SPAN ..), K octets of O, `pos` and the spans (B F T); (span B F T); (spans SPAN ..); (none); or (still), where the memory at the end is `M` itself. ENDS has what is known at the end besides `blm_same`:
#   (load B C TEXT), (octet B C TEXT) for an octet, which a store of 1 octet needs octetput.scm for, or (low C N TEXT LEMMA NATS): the N octets C behind O are those of TEXT, by LEMMA from the numbers NATS, or #false if TEXT is the word
# The theorem NAME is of the shape of `contract` in common.scm; (needs ITEMS KEYED) puts proofs, each (ITEM-OR-ITS-HEAD . PROOF), in the order of GIVEN
(define-library (backend baseline proof ways)
	(import (owl toplevel)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof walk) le bits-of add-theorem)
		(only (backend baseline proof common) field offset pre area-of contract contract-steps contract-text contract-leads))
	(export way way-steps way-go given-text needs sum-text below-word)
	(begin
		(define str string-append)
		(define same '(La1i mEqId))
		(define arena (offset "blc_size_arena"))
		(define (name-text x) (if (number? x) (number-text x) (if (symbol? x) (symbol->string x) x)))
		(define (hyp v) (string->symbol (str "h" (symbol->string v))))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x " /\\ " r ")") x)) #false xs))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		# C and each K times V, (K V), in the order of the walk
		(define (sum-text c . terms)
			(let* ((ts (map (λ (t) (if (= (car t) 1) (name-text (cadr t)) (str "(pMul " (number-text (car t)) " " (name-text (cadr t)) ")"))) terms))
					(parts (if (and (= c 0) (pair? ts) (pair? (cdr ts))) ts (cons (number-text c) ts))))
				(foldr (λ (x r) (if r (str "(pAdd " x " " r ")") x)) #false parts)))
		(define (at-text b c) (if (and (number? c) (= c 0)) (symbol->string b) (str "(pAdd " (symbol->string b) " " (name-text c) ")")))
		(define (offset-of c) (if (string? c) (field c) c))
		(define (value-text v)
			(cond ((not (pair? v)) (name-text v)) ((eq? (car v) 'at) (at-text (cadr v) (offset-of (caddr v))))
				((eq? (car v) 'word) (str "(blm_word L bln_" (mm0-name (cadr v)) ")")) (else (apply sum-text (cdr v)))))
		(define (plain v) (if (and (pair? v) (eq? (car v) 'at)) (list 'at (cadr v) (offset-of (caddr v))) v))

		# (HEAD ..) into those with 1 text each
		(define (spread items)
			(foldr append '()
				(map (λ (i) (case (car i)
					((here) (list (list 'base 'O (cadr i)) '(load A "pos" (at O 0)) (list 'apart 'A 0 arena 'O 0 (cadr i))))
					((name) (list i (list 'base (caddr i) 16)))
					(else (list i)))) items)))
		(define (text-of i)
			(define (x k) (list-ref i k))
			(case (car i)
				((below) (str "(pNat " (name-text (x 1)) #" /\ paLT " (name-text (x 1)) " " (number-text (x 2)) ")"))
				((word) (str "yb_bits u40 " (name-text (x 1))))
				((base) (str "blm_area M " (name-text (x 1)) " " (number-text (x 2))))
				((load octet) (str "mem_raw_loadRel M " (at-text (x 1) (offset-of (x 2))) (if (eq? (car i) 'load) " u8 " " u1 ") (value-text (x 3))))
				((apart) (str "blm_apart (pAdd " (name-text (x 1)) " " (number-text (offset-of (x 2))) ") (pAdd " (name-text (x 1)) " " (number-text (offset-of (x 3))) ") (pAdd "
					(name-text (x 4)) " " (number-text (offset-of (x 5))) ") (pAdd " (name-text (x 4)) " " (number-text (offset-of (x 6))) ")"))
				((name) (str "cgr_sum (pAdd A blf_places) (pAdd mz (pMul u10 " (name-text (x 1)) ")) " (name-text (x 2))))
				((in grouped) #false)
				((fact) (if (pair? (cdddr i)) (x 3) #false))
				(else (error "ways: not an item" i))))
		(define (texted items) (filter text-of (spread items)))
		(define (given-text items) (conj (map text-of (texted items))))
		(define (same-item? key i) (or (equal? key i) (and (<= (length key) (length i)) (equal? key (take i (length key))))))
		(define (needs items keyed)
			(foldr (λ (i r) (let ((p (find (λ (k) (same-item? (car k) i)) keyed)))
				(if (not p) (error "ways: no proof of" i)) (if r `(iand ,(cdr p) ,r) (cdr p)))) #false (texted items)))
		(define (below-word k p) `(Lsyl blm_bitsOf (Lsyl blo_smallWord (iand ,p (La1i (iani ,(bkM-nat k) ,(le k (expt 2 64))))))))

		(define (parts-of items)
			(define with-text (texted items))
			(define n (length with-text))
			(zip cons (iota 0 1 n) with-text))
		(define (spec name block items params through changes ends goal)
			(define numbered (parts-of items))
			(define (proof-of i) (part (car i) (length numbered) (pre)))
			(define (of head) (filter (λ (i) (eq? (cadr i) head)) numbered))
			(define (arg i k) (list-ref (cdr i) k))
			(define bases (map (λ (i) (list (arg i 1) (name-text (arg i 1)) (hyp (arg i 1)) (arg i 2) (proof-of i))) (of 'base)))
			(define (limited v k p) (list v (name-text v) (hyp v) (below-word k p) k p))
			(define below (map (λ (i) (limited (arg i 1) (arg i 2) (proof-of i))) (of 'below)))
			(define named-values
				(append below
					(map (λ (i) (limited (arg i 3) 256 `(Lsyl blm_octetBelow ,(proof-of i)))) (filter (λ (i) (and (symbol? (arg i 3)) (not (assq (arg i 3) below)))) (of 'octet)))
					(map (λ (i) (list (arg i 1) (name-text (arg i 1)) (hyp (arg i 1)) (proof-of i))) (of 'word))))
			(define values
				(fold (λ (vs i) (let ((v (arg i 3))) (if (or (not (symbol? v)) (assq v vs)) vs (append vs (list (list v (name-text v) (hyp v) `(Lsyl blm_loadBits ,(proof-of i))))))))
					named-values (of 'load)))
			(define names (append (map car bases) (map car values)))
			(define still (eq? (car changes) 'still))
			(define spans
				(case (car changes)
					((out) (append (list '(A "pos" "out-end") (list 'O 0 (cadr changes))) (cddr changes))) ((span) (list (cdr changes))) ((spans) (cdr changes)) (else '())))
			(define has-span '(blm_spanHas blm_addSet blm_addSet))
			# that the span I is in the right-nested `blm_and` of N
			(define (nested i n) (cond ((= n 1) has-span) ((= i 0) `(blm_andLeft ,has-span)) (else `(blm_andRight ,(nested (- i 1) (- n 1))))))
			(define (allowed i)
				(cond ((not (eq? (car changes) 'out)) (nested i (length spans))) ((null? (cddr changes)) (nested i 2))
					((< i 2) `(blm_andLeft ,(nested i 2))) (else `(blm_andRight ,(nested (- i 2) (- (length spans) 2))))))
			(define (span-text s)
				(str "(blm_span (pAdd " (name-text (car s)) " " (number-text (offset-of (cadr s))) ") (pAdd " (name-text (car s)) " " (number-text (offset-of (caddr s))) "))"))
			(define (spans-text ss) (foldr (λ (x r) (if r (str "(blm_and " x " " r ")") x)) #false (map span-text ss)))
			(define changes-text
				(case (car changes)
					((out) (let ((out (str "(blo_out A O " (number-text (cadr changes)) ")"))) (if (null? (cddr changes)) out (str "(blm_and " out " " (spans-text (cddr changes)) ")"))))
					((span spans) (spans-text spans))
					(else "mz")))
			(define (end-text e)
				(case (car e)
					((load octet) (str "mem_raw_loadRel m " (at-text (cadr e) (offset-of (caddr e))) (if (eq? (car e) 'load) " u8 " " u1 ") (value-text (cadddr e))))
					((low) (str "blm_low m " (at-text 'O (cadr e)) " " (number-text (caddr e)) " " (cadddr e)))))
			(define (end-term e) (if (eq? (car e) 'low) '(blm_low m x x x) '(mem_raw_loadRel m x x x)))
			(define (conj-term xs) (foldr (λ (x r) (if r (list 'and x r) x)) #false xs))
			(define (end-proof ask) (λ (e)
				(cond
					((memq (car e) '(load octet)) ((ask (car e)) (cadr e) (offset-of (caddr e))))
					# the text is that of the word itself
					((not (list-ref e 4)) ((ask 'octets) 'O (cadr e) (caddr e)))
					(else
						(let* ((nats (foldr (λ (v r) (let ((p (fst (list-ref (assq v values) 5)))) (if r `(iand ,p ,r) p))) #false (list-ref e 5)))
								(is (if nats `(Lsyl ,(list-ref e 4) ,((ask 'lift) nats)) `(La1i ,(list-ref e 4)))))
							`(mpbid ,(congr 'congr_blm_low same same same is) ,((ask 'octets) 'O (cadr e) (caddr e))))))))
			(list name block names '() goal (given-text items)
				(list (conj (cons (if still "M = m" (str "blm_same " changes-text " M m")) (map end-text ends)))
					(conj-term (cons (if still '(= x m) '(blm_same x x m)) (map end-term ends)))
					(λ (ask) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false (cons (ask 'same) (map (end-proof ask) ends)))))
				(list
					(list 'in (let ((i (find (λ (i) (eq? (car i) 'in)) items))) (if i (cdr i) '())))
					(list 'grouped (or (assq 'grouped items) '()))
					(list 'params (map plain params)) (list 'changes changes-text) (list 'still still) (list 'through through) (list 'bases bases) (list 'values values)
					(list 'loads (append (map (λ (i) (list (arg i 1) (offset-of (arg i 2)) (plain (arg i 3)) (proof-of i))) (of 'load))
						(map (λ (i) (list (arg i 1) (offset-of (arg i 2)) (arg i 3) (proof-of i) 'octet)) (of 'octet))))
					(list 'subs (zip (λ (s i) (list (car s) (offset-of (cadr s)) (offset-of (caddr s)) `(La1i ,(allowed i)))) spans (iota 0 1 (length spans))))
					(list 'aparts (map (λ (i) (list (arg i 1) (offset-of (arg i 2)) (offset-of (arg i 3)) (arg i 4) (offset-of (arg i 5)) (offset-of (arg i 6)) (proof-of i))) (of 'apart)))
					(list 'facts
						(append
							(map (λ (i) (list (list 'add (list 'at 'A (field "places")) (list 'lin 0 (list 16 (arg i 1)))) (list 'at (arg i 2) 0) (proof-of i))) (of 'name))
							(map (λ (i) (append (list (arg i 1) (arg i 2) (proof-of i)) (drop (cdr i) 4))) (of 'fact))
							(map (λ (i) (list (cadr i) (caddr i) same)) (filter (λ (i) (and (eq? (car i) 'fact) (null? (cdddr i)))) items))))
					(list 'octets (map (λ (e) (list 'O (cadr e) (caddr e))) (filter (λ (e) (eq? (car e) 'low)) ends)))
					(list 'keep
						(map (λ (e) (append (if (eq? (car e) 'octet) '(octet) '()) (list (cadr e) (offset-of (caddr e))))) (filter (λ (e) (memq (car e) '(load octet))) ends))))))
		# TEXT with the names in place of its words, each (WORD . NAME)
		(define (renamed text names)
			(let loop ((cs (string->list text)) (word '()) (out ""))
				(define (done) (let* ((w (list->string (reverse word))) (n (assoc w names))) (str out (if n (cdr n) w))))
				(cond ((null? cs) (done)) ((memv (car cs) '(#\space #\( #\))) (loop (cdr cs) '() (str (done) (list->string (list (car cs))))))
					(else (loop (cdr cs) (cons (car cs) word) out)))))
		# the way NAME, and NAME_in, the same for classes that need not be known as sets: its GIVEN says that they are numbers
		(define (way F . args)
			(let* ((the-spec (apply spec args)) (F (apply contract (cons F the-spec))) (text (apply contract-text the-spec)) (name (car the-spec)) (vars (cons 'A (caddr the-spec)))
					(items (parts-of (list-ref args 2))) (names (zip (λ (v i) (cons (symbol->string v) (str "s" (number->string i)))) vars (iota 0 1 (length vars))))
					(sets (map (λ (n) (string->symbol (cdr n))) names)) (new (renamed text names)) (count (length vars)))
				(define (nat-of v)
					(if (eq? v 'A) (pth area-of 'anl 'anl 'anl)
						(let* ((of (λ (test) (find (λ (i) (test (cdr i))) items))) (own (λ (heads) (of (λ (i) (and (memq (car i) heads) (eq? (cadr i) v))))))
								(i (or (own '(below word base)) (of (λ (i) (and (memq (car i) '(load octet)) (eq? (cadddr i) v))))))
								(p (part (car i) (length items) (pre))))
							(case (cadr i) ((below) (fst p)) ((word) (fst (snd p))) ((base) (pth p 'anl 'anl 'anl)) ((octet) (fst `(Lsyl blm_octetBelow ,p))) (else (fst (snd `(Lsyl blm_loadBits ,p))))))))
				(let ((F (add-theorem F (string->symbol (str name "_c")) (list (append '(P L R N M) vars '(class)) (append sets '(b set)) '(bound m set))
							(str (foldr (λ (n r) (let ((e (str (cdr n) " = " (car n)))) (if r (str e #" /\ (" r ")") e))) #false names) " -> ((" new ") <-> (" text "))") '(:steps (by congr)))))
					(add-theorem F (string->symbol (str name "_in")) (list (append '(P L R N M) vars '(class)) '(b set) '(bound m set) '(hM "xSet M")) text
						(foldr (λ (i p) `(!! opsUse ,(list-ref sets i) (Lsyl abl_natSet (Lsyl ,(nat-of (list-ref vars i)) ,(up i))) ,p))
							`(Lmpd ,(up count) (mpbid (Lsyl (!! ,(string->symbol (str name "_c")) m) ,(foldr (λ (i r) (let ((e (at count i))) (if r `(iand ,e ,r) e))) #false (iota 1 1 (+ count 1))))
								(La1i (!! ,(string->symbol name) m hM ,@(map (λ (_) 'xSetS) vars)))))
							(iota 0 1 count))))))
		(define (way-steps . args) (apply contract-steps (apply spec args)))
		# NAME_go: `blp_ok` of the block of the way gives `blp_leads` at its word
		(define (way-go F . args) (apply contract-leads (cons F (cons (string->symbol (str (car args) "_go")) (apply spec args)))))
))
