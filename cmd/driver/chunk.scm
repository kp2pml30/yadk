# The theorem of `ya-prove sx` with its values in pieces: mm0-c's stack holds terms some 40000 deep, an
# ELF as a list is 80000. (sx-cmd-cut TERM K) → (values TOP DEFS): each subterm, the root aside, whose
# height reaches 64 becomes the nullary def sx_cmd_opN, N from K in postorder, and each distinct numeral N of
# 1 to 255 that is not the rest of a longer one sx_cmd_oN, 1 def for all its places, so other octets leave its name
# as it is; DEFS ((NAME BODY) ...), each after those it uses, TOP the root over them. (sx-cmd-cut-call CALL) → (values
# CALL' DEFS): so its arguments from K = 0, but the numerals stay, and an argument of height 64 is a def itself.
# (sx-cmd-defs DEFS) the declarations of DEFS. (sx-cmd-facts CALL FACTS) → ((sx_cmd_tK W) ...), W the fact number K of
# FACTS, a list, with argument K of CALL after it. (sx-cmd-goals ENV CALL K FACTS OPTIONS WRONG ALSO) the declarations for
# (generate F ...), CALL cut by K defs, which ENV has: pub sx_cmd_tK of those facts, the evaluator's of CALL = V
# (bootstrap sx eval eval), the defs of V cut from K, for each sx_cmd_oX of them the local lemma sx_cmd_eX: sx_cmd_oX = W
# (W the evaluator's value at its first place, by the congruences sx_S_eq of the encoding) and pub sx_cmd_result:
# CALL = TOP, or = the evaluator's wrong value of TOP when WRONG; then for each (NAME E W) of ALSO the local lemma NAME:
# E = W, the 1st argument of CALL in E for the name `input`. What the evaluation of CALL has of them is not proved again
(define-library (cmd driver chunk)
	(import (owl toplevel) (only (mm0 env) env-names) (only (bootstrap sx eval eval) sx-eval-stream sx-eval sx-eval-view sx-eval-goals))
	(export sx-cmd-cut sx-cmd-cut-call sx-cmd-defs sx-cmd-facts sx-cmd-goals sx-cmd-wrong auto-options)
	(begin
		(define height 64)

		(define (sym . parts)
			(string->symbol (string-concatenate (map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		(define (sx-cmd-wrong t) (if (pair? (cdr t)) (cadr t) (list 'ws_pr t t)))

		(define (digit? e) (memq (car e) '(sx_B0 sx_B1)))

		# the number below 256 that numeral e, not Z, writes without leading zeros, or #false
		(define (octet e)
			(let loop ((e e) (bit 1) (n 0))
				(cond
					((eq? (car e) 'sx_Z) (and (>= (* 2 n) bit) n))
					((or (= bit 256) (not (digit? e))) #f)
					(else (loop (cadr e) (* 2 bit) (if (eq? (car e) 'sx_B1) (+ n bit) n))))))

		# a term → (values TERM' HEIGHT DEFS K OCTETS), DEFS newest first, OCTETS an ff of octet → its def's name, or keep
		# for the numerals to stay; at says where e is: root, digit, the rest of a numeral, or arg
		(define (cut e defs k octets at)
			(let ((n (and (not (eq? octets 'keep)) (eq? at 'arg) (digit? e) (octet e))))
				(cond
					((null? (cdr e)) (values e 1 defs k octets))
					((and n (get octets n #f)) => (λ (name) (values (list name) 1 defs k octets)))
					(n (let ((name (sym "sx_cmd_o" n))) (values (list name) 1 (cons (list name e) defs) k (put octets n name))))
					(else
						(lets ((below (if (digit? e) 'digit 'arg))
								(args h defs k octets
									(let loop ((xs (cdr e)) (out '()) (h 0) (defs defs) (k k) (octets octets))
										(if (null? xs)
											(values (reverse out) h defs k octets)
											(lets ((x hx defs k octets (cut (car xs) defs k octets below)))
												(loop (cdr xs) (cons x out) (max h hx) defs k octets)))))
								(e (cons (car e) args)) (h (+ h 1)))
							(if (and (>= h height) (not (eq? at 'root)))
								(let ((name (sym "sx_cmd_op" k))) (values (list name) 1 (cons (list name e) defs) (+ k 1) octets))
								(values e h defs k octets)))))))

		(define (sx-cmd-cut e k)
			(lets ((top h defs k octets (cut e '() k empty 'root))) (values top (reverse defs))))

		(define (sx-cmd-cut-call call)
			(lets ((top h defs k octets (cut call '() 0 'keep 'root))) (values top (reverse defs))))

		(define (sx-cmd-defs defs)
			(map (λ (d) (list 'pub (list 'def (car d) '() '(class ()) '() (cadr d)) #f)) defs))

		(define (ax-mps name ps) (fold (λ (acc p) (list 'ax_mp p acc)) name ps))

		(define (starts? s p) (and (>= (string-length s) (string-length p)) (equal? (substring s 0 (string-length p)) p)))
		(define (ends? s p)
			(let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s (- n m) n) p))))

		# the options of an export as track F's pilot-options (bootstrap/sx/eval/test/pilot.scm), from the names of ENV:
		# a type's intros sx_isT_C and sx_isT_el, constructors' sx_C_set, and per recursive function f its f__rc_set,
		# f__rc_stepSet, f__rc_app and f__rcEq
		(define (auto-options env)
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
					(cons 'rules (append '(ws_fstPr ws_sndPr) (pick (λ (s) (ends? s "__rc_app")))))
					(cons 'congs (append '(sx_indCong rec_appEqA) (pick (λ (s) (ends? s "__rcEq")))))
					'(ctors ws_pr))))

		# options OS with the names that MORE gives for the same options after theirs, and its other options
		(define (with-options os more)
			(append (map (λ (o) (let ((m (assq (car o) more))) (if m (append o (cdr m)) o))) os) (filter (λ (m) (not (assq (car m) os))) more)))

		# the evaluation from st, and the declarations after its helpers: (values DECLS ST)
		(define (goals st call k wrong)
			(lets ((v p st (sx-eval st call))
					(see (λ (w) (sx-eval-view st w)))
					# the value written out
					(tree (let tree ((w v)) (let ((n (see w))) (cons (car n) (map tree (cdr n))))))
					(top defs (sx-cmd-cut tree k))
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
							# each cut def → the evaluator's value at its first place
							(let walk ((c top) (w v) (acc empty))
								(cond
									((get acc (car c) #f) acc)
									((and (null? (cdr c)) (get cuts (car c) #f)) => (λ (b) (walk b w (put acc (car c) w))))
									((null? (cdr c)) acc)
									(else (let ((n (see w))) (fold (λ (acc xy) (walk (car xy) (cdr xy) acc)) acc (zip cons (cdr c) (cdr n))))))))
						(lemma (λ (name) (sym "sx_cmd_e" (string->symbol (substring (symbol->string name) 8 (string-length (symbol->string name)))))))
						(rhs (if wrong (sx-cmd-wrong top) top))
						(q (same top v lemma)))
					(values
						(append
							(sx-cmd-defs defs)
							(map
								(λ (d)
									(let ((w (get places (car d) #f)))
										(list 'local (list 'theorem (lemma (car d)) '() '() (list 'wceq (list (car d)) w)) (or (same (cadr d) w lemma) 'mEqId))))
								defs)
							(list
								(list 'pub (list 'theorem 'sx_cmd_result '() '() (list 'wceq call rhs))
									(cond ((and p q) (list 'mEqTr p (list 'sxe_sym q))) (p p) (q (list 'sxe_sym q)) (else 'mEqId)))))
						st))))

		(define (sx-cmd-facts call facts)
			(zip (λ (k w) (list (sym "sx_cmd_t" k) w)) (iota 0 1 (length facts))
				(zip (λ (f x) (append f (list x))) facts (cdr call))))

		(define (put-input e x) (cond ((eq? e 'input) x) ((pair? e) (cons (car e) (map (λ (e) (put-input e x)) (cdr e)))) (else e)))

		# local NAME: E = W for each (NAME E W) of ALSO, by the evaluations that st has: (values DECLS ST)
		(define (parts st also)
			(if (null? also)
				(values '() st)
				(lets ((g (car also)) (name (car g)) (e (cadr g)) (w (caddr g)) (v p st (sx-eval st e)) (u q st (sx-eval st w)))
					(if (not (equal? v u)) (error "sx-cmd-goals: another value than the expected one:" name))
					(lets ((ds st (parts st (cdr also))))
						(values
							(cons (list 'local (list 'theorem name '() '() (list 'wceq e w)) (list 'mEqTr (or p 'mEqId) (if q (list 'sxe_sym q) 'mEqId))) ds)
							st)))))

		(define (sx-cmd-goals env call k facts options wrong also)
			(lets ((os (if (assq 'auto options) (with-options (auto-options env) (filter (λ (o) (not (eq? (car o) 'auto))) options)) options))
					# helpers of a prefix of their own, so that those of the evaluation keep their names
					(typing (sx-eval-goals env 'sxty (map (λ (g) (list (car g) (list 'fact (cadr g)))) (sx-cmd-facts call facts)) os)))
				(append typing
					(sx-eval-stream env 'sxcmd os
						(λ (st)
							(lets ((ds st (goals st call k wrong))
									(more st (parts st (map (λ (g) (list (car g) (put-input (cadr g) (cadr call)) (caddr g))) also))))
								(values (append ds more) st)))))))))
