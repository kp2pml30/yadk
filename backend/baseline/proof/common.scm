# The shape that all contracts of parts of the compiler have, and the walks that prove them
#
# From a block with the arguments X .. and the arena at A in the memory M: `blm_ready`, `A. m (POST -> GOAL)` and PRE give `blp_ok` with as
# many steps more as its longest way has. GOAL is `blp_leads` at the word W of the frame for a procedure, else `blp_ok` of the next block
(define-library (backend baseline proof common)
	(import (owl toplevel)
		(only (core form) assert-text)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof code) baseline-numbers)
		(only (backend baseline proof walk) walk-block steps-of walk-text walk-leads))
	(export offset field saved arena-size cells path pre words-text leads-goal ok-goal contract contract-steps contract-text contract-leads area-of frame-at)
	(begin
		(define str string-append)
		# the number of `blf_NAME` or `blc_NAME`, and that of a field
		(define (offset name) (cdr (or (assoc name baseline-numbers) (error "common: no such number" name))))
		(define (field name) (offset (str "blf_" name)))
		# where the frame of a procedure has its Ith value, behind the block to return to
		(define (saved name i) (+ (field (str name "-frame")) (* 8 i)))
		(define arena-size (offset "blc_size_arena"))
		# the address of the 1st cell in the ELF
		(define cells (offset "blc_cells"))
		(define (path . steps) (apply pth (cons 'Lid steps)))
		(define (words-text xs) (str "(sxd_from1 " (foldr (λ (x r) (str "(cgr_w " x " " r ")")) "mz" xs) ")"))
		(define (words-term xs) (list 'sxd_from1 (foldr (λ (x r) (list 'cgr_w x r)) '(mz) xs)))

		# --What is given
		(define (part-of k)
			(case k
				((layout) (path 'anl 'anl 'anl 'anl)) ((has) (path 'anl 'anl 'anl 'anr)) ((nat-n) (path 'anl 'anl 'anr)) ((area) (path 'anl 'anr))
				((next) (path 'anr 'anl)) (else (error "common: nothing given as" k))))
		(define area-of (part-of 'area))
		# a part of PRE
		(define (pre . steps) (apply path (cons 'anr (cons 'anr steps))))
		(define (frame-at frame) (str "mem_raw_loadRel M (pAdd A blf_" (mm0-name frame) "_frame) u8 W"))
		# goals, each (TEXT . TERM), of the names of the results
		(define (leads-goal results) (cons (str "blp_leads P L R W m " (words-text results) " b N") (list 'blp_leads 'P 'L 'R 'W 'm (words-term (map string->symbol results)) 'b 'N)))
		(define (ok-goal block args)
			(let ((name (str "bln_" (mm0-name block))))
				(cons (str "blp_ok P L R " name " m " (words-text args) " b N") (list 'blp_ok 'P 'L 'R (list (string->symbol name)) 'm (words-term (map string->symbol args)) 'b 'N))))
		# `m = X -> (T <-> T with X)` for the term T
		(define (at-memory t) (cadr (names-by #false '((m . Lid)) '() (λ (lf eq back) (back t #false)))))

		# the walk of a contract. VARS are names of classes, each with the set hypothesis of its name; HYPS more binders. POST is
		# (TEXT TERM PROOF), PROOF from ASK as in walk.scm; REST the other parts of the spec, whose bases have the arena besides, and
		# (in (READY STRUCT)) for a struct at A that isn't `arena`: READY is as `blm_ready` with its size
		(define (spec name block vars hyps goal pre-text post rest)
			(define (hyp v) (string->symbol (str "h" (symbol->string v))))
			(define all (append '(M A) vars))
			(define (the k) (let ((p (assq k rest))) (if p (cadr p) '())))
			(define values (map (λ (v) (list v (symbol->string v) (hyp v))) vars))
			(define in (if (null? (the 'in)) '("blm_ready" "arena") (the 'in)))
			(append
				(list
					(list 'name name) (list 'block block)
					(list 'binders (append (list (append '(P L R N) all '(class)) '(b set) '(bound m set)) (map (λ (v) (list (hyp v) (str "xSet " (symbol->string v)))) all) hyps))
					(list 'hyps (append (map hyp all) (map car hyps))) (list 'bound '(m))
					(list 'given (str "(" (car in) " P L M A N /\\ ((A. m (" (car post) " -> " (car goal) ")) /\\ (" pre-text ")))"))
					(list 'memory "M") (list 'memory-set 'hM) (list 'layout (part-of 'layout)) (list 'has (part-of 'has)) (list 'nat-n (part-of 'nat-n))
					(list 'bases (cons (list 'A "A" 'hA (offset (str "blc_size_" (cadr in))) area-of) (the 'bases)))
					(list 'end (λ (ask)
						`(sylc (!! blm_forAll m ,(ask 'set) ,(at-memory (cadr post)) ,(at-memory (cdr goal))) ,((ask 'lift) (part-of 'next)) ,((caddr post) ask)))))
				(filter (λ (p) (not (eq? (car p) 'bases))) rest)))
		(define (contract F . args) (walk-block F (apply spec args)))
		(define (contract-steps . args) (steps-of (apply spec args)))
		(define (contract-text . args) (walk-text (apply spec args)))
		(define (contract-leads F name . args) (walk-leads F (apply spec args) name))
))
