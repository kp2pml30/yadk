# The theorem of `ya-prove sx` with its value in pieces: mm0-c's stack holds terms some 20000 deep, an
# ELF as a list is 80000. (sx-cmd-cut TERM) → (values TOP DEFS): each subterm, the root aside, whose
# height reaches 64 becomes the nullary def sx_cmd_oK, K in postorder; DEFS ((NAME BODY) ...) deepest
# first, TOP the root over them. (sx-cmd-goals ENV CALL OPTIONS WRONG) the declarations for (generate F
# ...): the evaluator's of CALL = V (bootstrap sx eval eval), the defs of V cut, the local lemmas sx_cmd_eK:
# sx_cmd_oK = W (W the evaluator's value at that place, by the congruences sx_S_eq of the encoding)
# and pub sx_cmd_result: CALL = TOP, or = the evaluator's wrong value of TOP when WRONG
(define-library (cmd driver chunk)
	(import (owl toplevel) (only (mm0 env) env-names env-thm env-term) (only (bootstrap sx eval eval) sx-eval-start sx-eval sx-eval-decls sx-eval-view))
	(export sx-cmd-cut sx-cmd-goals sx-cmd-wrong auto-options sx-slot-lemmas)
	(begin
		(define height 64)

		(define (sym . parts)
			(string->symbol (string-concatenate (map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		(define (sx-cmd-wrong t) (if (pair? (cdr t)) (cadr t) (list 'ws_pr t t)))

		# a term → (values TERM' HEIGHT DEFS K), DEFS newest first
		(define (cut e defs k root)
			(if (null? (cdr e))
				(values e 1 defs k)
				(lets ((args h defs k
							(let loop ((xs (cdr e)) (out '()) (h 0) (defs defs) (k k))
								(if (null? xs)
									(values (reverse out) h defs k)
									(lets ((x hx defs k (cut (car xs) defs k #f)))
										(loop (cdr xs) (cons x out) (max h hx) defs k)))))
						(e (cons (car e) args)) (h (+ h 1)))
					(if (and (>= h height) (not root))
						(let ((name (sym "sx_cmd_o" k))) (values (list name) 1 (cons (list name e) defs) (+ k 1)))
						(values e h defs k)))))

		(define (sx-cmd-cut e)
			(lets ((top h defs k (cut e '() 0 #t))) (values top (reverse defs))))

		(define (ax-mps name ps) (fold (λ (acc p) (list 'ax_mp p acc)) name ps))

		(define (starts? s p) (and (>= (string-length s) (string-length p)) (equal? (substring s 0 (string-length p)) p)))
		(define (ends? s p)
			(let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s (- n m) n) p))))

		(define reg-rules
			'(tm_eLd_rax tm_eLd_rcx tm_eLd_rdx tm_eLd_rdi tm_eSt_rax tm_eSt_rcx tm_eSt_rdx tm_eMovI_rax tm_eMovI_rcx))
		(define (literal-name name) (sym "sxcmd_" name))
		(define slot-rules (append '(tm_le32 tm_eShr tm_eJrcxz) reg-rules (map literal-name reg-rules)))

		# After argument evaluation the matcher sees a Nat constructor, not c_x_rax etc.
		# Give it that pattern too, proved locally by the public theorem up to unfolding.
		(define (sx-slot-lemmas env param)
			(map
				(λ (name)
					(lets ((th (env-thm env name)) (imp (list-ref th 4)) (eq (caddr imp)) (lhs (cadr eq))
							(reg (list-ref (env-term env (car (cadr lhs))) 5))
							(call (list (car lhs) reg (caddr lhs))))
						(list 'local `(theorem ,(literal-name name) ,(caddr th) ()
							(wi ,(cadr imp) (wceq ,call ,(caddr eq)))) name)))
				reg-rules))

		# the options of an export as track F's pilot-options (bootstrap/sx/eval/test/pilot.scm), from the names of ENV:
		# a type's intros sx_isT_C and sx_isT_el, constructors' sx_C_set, and per recursive function f its f__rc_set,
		# f__rc_stepSet, f__rc_app and f__rcEq
		(define (auto-with env extra)
			(lets ((names (map symbol->string (caddr (env-names env))))
					(pick (λ (ok?) (map string->symbol (filter ok? names))))
					(intro?
						(λ (s)
							(and (starts? s "sx_is") (not (ends? s "inv")) (not (ends? s "elE"))
								(let loop ((i 5))
									(cond
										((>= (+ i 1) (string-length s)) #f)
										((eqv? (string-ref s i) #\_)
											(let ((c (string-ref s (+ i 1)))) (or (ends? s "_el") (and (char<=? #\A c) (char<=? c #\Z)))))
										(else (loop (+ i 1)))))))))
				(list
					(cons 'intros
						(append (pick intro?) (pick (λ (s) (and (starts? s "sx_") (ends? s "_set") (not (ends? s "__rc_set")))))
							'(ws_prSet) (pick (λ (s) (ends? s "__rc_set"))) (pick (λ (s) (ends? s "__rc_stepSet")))))
					(cons 'rules (append '(ws_fstPr ws_sndPr) (pick (λ (s) (ends? s "__rc_app"))) extra))
					(cons 'congs (append '(sx_indCong rec_appEqA) (pick (λ (s) (ends? s "__rcEq")))))
					'(ctors ws_pr))))

		(define (auto-options env) (auto-with env '()))

		(define (sx-cmd-goals env call options wrong)
			(lets ((extra (if (assq 'slot-templates options) slot-rules '()))
					(options (if (assq 'auto options)
						(append (auto-with env extra) (filter (λ (o) (not (memq (car o) '(auto slot-templates)))) options))
						options))
					(st (sx-eval-start env 'sxcmd options))
					(v p st (sx-eval st call))
					(decls (sx-eval-decls st))
					(see (λ (w) (sx-eval-view st w)))
					# the value written out
					(tree (let tree ((w v)) (let ((n (see w))) (cons (car n) (map tree (cdr n))))))
					(top defs (sx-cmd-cut tree))
					(cuts (list->ff (map (λ (d) (cons (car d) (cadr d))) defs))))
				# a proof of c = w, c a cut term over defs, w the evaluator's value it writes out; #false by unfolding
				(define (same c w lemma)
					(cond
						((and (null? (cdr c)) (get cuts (car c) #f)) (lemma (car c)))
						((null? (cdr c)) #f)
						(else
							(let* ((n (see w)) (ps (map (λ (xy) (same (car xy) (cdr xy) lemma)) (zip cons (cdr c) (cdr n)))))
								(and (any (λ (x) x) ps) (ax-mps (sym (car c) "_eq") (map (λ (x) (or x 'mEqId)) ps)))))))
				(lets ((places
							# each cut def → the evaluator's value at its place
							(let walk ((c top) (w v) (acc empty))
								(cond
									((and (null? (cdr c)) (get cuts (car c) #f)) => (λ (b) (walk b w (put acc (car c) w))))
									((null? (cdr c)) acc)
									(else (let ((n (see w))) (fold (λ (acc xy) (walk (car xy) (cdr xy) acc)) acc (zip cons (cdr c) (cdr n))))))))
						(lemma (λ (name) (sym "sx_cmd_e" (string->symbol (substring (symbol->string name) 8 (string-length (symbol->string name)))))))
						(rhs (if wrong (sx-cmd-wrong top) top))
						(q (same top v lemma)))
					(append decls
						(map (λ (d) (list 'pub (list 'def (car d) '() '(class ()) '() (cadr d)) #f)) defs)
						(map
							(λ (d)
								(let ((w (get places (car d) #f)))
									(list 'local (list 'theorem (lemma (car d)) '() '() (list 'wceq (list (car d)) w)) (or (same (cadr d) w lemma) 'mEqId))))
							defs)
						(list
							(list 'pub (list 'theorem 'sx_cmd_result '() '() (list 'wceq call rhs))
								(cond ((and p q) (list 'mEqTr p (list 'sxe_sym q))) (p p) (q (list 'sxe_sym q)) (else 'mEqId))))))))))
