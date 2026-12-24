# A text that is a program, by a proof of each step of reader.scm, with all rules of read.mm0 and text.mm0. A step is proved for any
# octets behind it and for any lists that it does not look into, so that equal steps have 1 proof
(define-library (frontend lisp source text-example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text def-text)
		(only (frontend sx text terms) at el el-ex ex fst leaf lt nat num-set refl snd sym tr)
		(only (frontend lisp source steps) wits)
		(only (frontend lisp source ground) differ)
		(only (frontend lisp source reader) chars text->chars decimal? inner? digit decode read-step read-text program)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:)
		(prefix (only (model wasm extended sound vals) F) model/wasm/extended/sound/vals:)
		(prefix (only (frontend lisp source ground) F) frontend/lisp/source/ground:))
	(export F defs whole-text)
	(begin
		(define F (unit "frontend/lisp/source/text-example"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/source/example:F)
		(import-unit F frontend/lisp/source/ground:F)
		(import-unit F model/wasm/extended/sound/vals:F)
		(define (closed p) `(ax_mp tru ,p))
		(define (pair a b) `(sylc xPairEq ,a ,b))

		(define lines
			(list
				"# a\r#\r\n# b\n#\n#|b|#(define q (#quote (\"a\\\"\\\\\\|\\a\\b\\t\\n\\r\\x41;\\\n é\"\n"
				" |c| 'd `d ,d ,@d #u8(0 255) #t #true #f #false #\\a #\\null #\\alarm\n"
				" #\\backspace #\\tab #\\newline #\\return #\\escape #\\space\n"
				" #\\delete #\"r\" #x-1F #b+1 #o7 #d9 -12 +3 + +a .b\n"
				" a!$*:<^Z_~ i.0 é € 😀 . #if)))\n"
				"(define f (#lambda (x) (g x)))(define g (#lambda x (f x)))\n"
				"(define r (f q))(define main (#lambda (s . t) (#letrec\n"
				" ((h (#lambda (x) x))) (#if (h s) (#seq r (#quote 0)) (car q)))))\n"
				"# c"))
		(define octets (foldr append '() (map string->bytes lines)))

		# -- Octets
		(theorem F lteOne ((C class) (nc #"pNat C") (lc #"paLT C word_mod8")) #"bytes_seq (bytes_one C) (ms mz)" '(ax_mp lc (ax_mp nc bytes_oneSeqC)))
		(theorem F lteCons ((C I class) (nc #"pNat C") (lc #"paLT C word_mod8") (hi #"x_seq I")) #"bytes_seq (seq_cons C I) (pAdd (ms mz) (x_len I))"
			'(ax_mp hi (ax_mp (lteOne nc lc) bytes_catSeq)))
		(theorem F lteShift ((C I B M class) (nc #"pNat C") (lc #"paLT C word_mod8") (hi #"x_seq I") (hb #"bytes_seq B M"))
			#"io_cat (seq_cons C I) B = seq_cons C (io_cat I B)"
			'(Teqtr (ax_mp mEqId (ax_mp (ax_mp (lteCons nc lc hi) x_seqLength) (ax_mp mEqId ws_catEq)))
				(ax_mp (ax_mp hb (bi1i seq_bytes)) (ax_mp (ax_mp hi (bi1i seq_bytes)) (ax_mp (ax_mp (lteOne nc lc) (bi1i seq_bytes)) ws_vlCatAssoc)))))
		(theorem F lteSet ((B M class) (h #"bytes_seq B M")) #"xSet B" '(ax_mp (ax_mp h (bi1i seq_bytes)) (!! seq_materialize s)))
		(theorem F lteOctetsC ((R L S T class)) #"R = L /\ S = T -> (lp_octets R S <-> lp_octets L T)" (proof (by congr)))
		(theorem F lteConsC ((X S Y T class)) #"X = Y /\ S = T -> seq_cons X S = seq_cons Y T" (proof (by congr)))
		(theorem F lteFin ((y set) (bound n set)) #"pNat y -> finiteNat y" '(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F lteRule ((C R S class) (nc #"pNat C") (lc #"paLT C word_mod8") (hr #"xSet R") (hs #"xSet S") (hc #"xSet (seq_cons C S)") (h #"lp_octets R S"))
			#"lp_octets (lp_c C R) (seq_cons C S)"
			(closed
				`(Lmpd (La1i (xSetP (xSetP ,(num-set 2) (xSetP (xSetP ,(num-set 8) (xSetN nc)) hr)) hc))
					(Lmpd (La1i h) (!! sx_indI1c x1 y1 @ exp @ exp @ !! iald i1 @ exp
						,(wits '((w0 (! xSetS i1)) (w1 (! xSetS y1)) (b1 (xSetN nc)) (l1 hr) (s1 hs))
							`(Lsyl (bi2i xEdge) (Lsyl (!! xRelI w0 w1 xSetS xSetS) ,(ex '(w0 w1)
								`(iand (iand ,(at 8 4) ,(at 8 5)) (orrd ,(ex '(b1 l1 s1)
									`(iand
										(iand
											(sylc xElL ,(pair (sym (at 8 7)) (sym (at 8 8))) (sylc xElR ,(sym (at 8 4)) (Lsyl sxrMem (iand ,(at 8 1) ,(at 8 3)))))
											(iand (Lsyl (!! lteFin n1) (mpbird (Lsyl lgNatC ,(at 8 6)) (La1i nc))) (mpbird (Lsyl word_ltCongL ,(at 8 6)) (La1i lc))))
										,(tr (at 8 5) (tr (at 8 2)
											(pair (pair refl (pair (pair refl (sym (at 8 6))) (sym (at 8 7)))) `(Lsyl lteConsC (iand ,(sym (at 8 6)) ,(sym (at 8 8))))))))))))))))))))
		(define newline-one `(lteOne ,(nat 10) ,(lt 10 256)))
		# the octets R are the text I and the end of a line
		(def F local lteIs ((R I class)) wff #"x_seq I /\ lp_octets R (io_cat I (bytes_one sxt_lf))")
		(theorem F lteOctet ((C R I class) (nc #"pNat C") (lc #"paLT C word_mod8") (hr #"xSet R") (h #"lteIs R I")) #"lteIs (lp_c C R) (seq_cons C I)"
			(lets ((i '(ax_mp h anl)) (seq `(ax_mp ,newline-one (ax_mp ,i bytes_catSeq))) (set (λ (s) `(lteSet ,s))))
				`(iani (ax_mp (lteCons nc lc ,i) x_seqView)
					(ax_mp (lteRule nc lc hr ,(set seq) ,(set `(lteCons nc lc (ax_mp ,seq x_seqView))) (ax_mp h anr))
						(bi2i (ax_mp (iani mEqId (lteShift nc lc ,i ,newline-one)) lteOctetsC))))))
		(theorem F lteNil () #"lp_octets lm_nil mz" (proof (by ground)))
		(theorem F lteEnd () #"lteIs (lp_c sxt_lf lm_nil) bytes_empty"
			(let ((one= `(ax_mp ,newline-one bytes_catEmptyR)))
				`(iani (ax_mp bytes_emptySeq x_seqView)
					(ax_mp (lteRule ,(nat 10) ,(lt 10 256) (xSetP ,(num-set 0) ,(num-set 0)) ,(num-set 0) (lteSet (lteCons ,(nat 10) ,(lt 10 256) (ax_mp bytes_emptySeq x_seqView))) lteNil)
						(bi2i (ax_mp (iani mEqId (Teqtr (ax_mp ,newline-one ioCatNilL) (Teqcom ,one=))) lteOctetsC))))))

		# -- What is generated is a list of declarations, the names of the tuples that have one, and the steps that are proved
		(define (name-by . parts) (string->symbol (apply str parts)))
		(define (declare g d) (put g 'decls (cons d (get g 'decls '()))))
		(define (state g name binders stmt proof) (declare g (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders))))
		(define (by-ground . args) `(:steps (by ground ,@args)))
		(define (show-all head ts) (str "(" head (foldr (λ (t r) (str " " t r)) ")" ts)))
		(define (show t)
			(cond
				((symbol? t) (symbol->string t))
				((equal? t 0) "mz")
				((number? t) (str (if (even? t) "(Tb0 " "(Tb1 ") (show (quotient t 2)) ")"))
				((assq (car t) '((set . "yb_set") (add . "lt_add") (both . "lt_both") (names . "lt_names"))) =>
					(λ (h) (show-all (cdr h) (map show (cdr t)))))
				((eq? (car t) 'seq) (foldr (λ (c r) (show-all "seq_cons" (list (show c) r))) "mz" (cdr t)))
				(else (show-all "pr" (list (show (car t)) (show (cdr t)))))))
		(define (seq? t) (and (pair? t) (eq? (car t) 'seq)))
		(define (set-name x) (name-by x "Set"))
		(define (seq-set os)
			(if (null? os) (num-set 0) `(ax_mp ,(foldr (λ (c p) `(lgSeqCons ,(num-set c) ,p)) 'sxrSeq0 (cdr os)) (ax_mp ,(num-set (car os)) sxrSetCons))))
		(define (term-set t)
			(cond
				((number? t) (num-set t))
				((symbol? t) (set-name t))
				((seq? t) (seq-set (cdr t)))
				(else `(xSetP ,(term-set (car t)) ,(term-set (cdr t))))))
		(define (name g t)
			(if (pair? t)
				(let ((old (assoc t (get g 'names '()))))
					(if old (values g (cdr old))
						(let ((c (name-by "lteC" (length (get g 'names '())))))
							(values
								(put
									(state (declare g (list 'def c 'local (def-text c '() 'class (show t)) #false)) (set-name c) '() (str "xSet " c) (term-set t))
									'names (cons (cons t c) (get g 'names '())))
								c))))
				(values g t)))
		(define (expand g t)
			(if (symbol? t) (car (car (filter (λ (x) (eq? (cdr x) t)) (get g 'names '())))) t))
		(define (expand-all g t)
			(let ((t (expand g t))) (if (and (pair? t) (not (seq? t))) (cons (expand-all g (car t)) (expand-all g (cdr t))) t)))
		# names for the pairs in T
		(define (intern g t)
			(if (and (pair? t) (not (seq? t)))
				(lets ((g a (intern g (car t))) (g d (intern g (cdr t)))) (if (eq? a 2) (name g (cons a d)) (values g (cons a d))))
				(values g t)))
		(define (constants t)
			(cond
				((symbol? t) (list t))
				((and (pair? t) (not (seq? t))) (let ((l (constants (car t)))) (append l (remove (λ (x) (memq x l)) (constants (cdr t))))))
				(else '())))
		(define (rename t to)
			(cond ((symbol? t) (cdr (assq t to))) ((and (pair? t) (not (seq? t))) (cons (rename (car t) to) (rename (cdr t) to))) (else t)))
		(define (fact g stmt . args)
			(let ((n (name-by "lteFact" (length (get g 'decls '()))))) (values (state g n '() stmt (apply by-ground args)) n)))
		(define (items d) (if (= (car d) 0) '() (cons (cadr d) (items (cddr d)))))

		# -- The text
		# the names of what is left from each octet on, the end of a line behind OS with it, and `lteIsN` for the N octets of OS
		(define (texts g os)
			(lets ((g r (name g '(2 (8 . 10) 0 . 0))))
				(let loop ((os (reverse os)) (g (state g 'lteIs0 '() (str "lteIs " r " bytes_empty") 'lteEnd)) (rs (list r '(0 . 0))) (before "bytes_empty") (n 1))
					(if (null? os) (values g rs)
						(lets ((c (car os)) (g r (name g (ilist 2 (cons 8 c) (car rs)))) (i (name-by "lteI" n)))
							(loop (cdr os)
								(state (declare g (list 'def i 'local (def-text i '() 'class (str "seq_cons " (show c) " " before)) #false))
									(name-by "lteIs" n) '() (str "lteIs " r " " i) `(lteOctet ,(nat c) ,(lt c 256) ,(term-set (car rs)) ,(name-by "lteIs" (- n 1))))
								(cons r rs) (symbol->string i) (+ n 1)))))))

		# -- The steps
		(theorem F lteBack ((R S T class) (y set) (hs #"xSet S") (ht #"xSet T") (h #"pr S T e. R")) #"sm_ends R T y -> sm_ends R S y"
			(el 'Lid (el-ex '(t) (leaf
				(wits '((s hs))
					`(Lsyl (!! iex s) @ iand anr @ Lsyl io_chainCons @ iand
						(Lsyl (bi2i xEdge) (sylc xElL ,(pair (sym 'anr) (sym '(Lsyl anl (Lsyl anr anl)))) (La1i h)))
						(Lsyl anr (Lsyl anr anl))))))))
		(theorem F lteHere ((R T class) (y set) (hs #"xSet T")) #"y = T -> sm_ends R T y"
			(wits '((s hs)) '(Lsyl (!! iex s) (iand anr (Lsyl ioR0 (mEqTrd anl (opsSym anr)))))))
		# what a list is made of: that the sequence OS has the octets of a list, that these are the code points CS, and that the digits L
		# behind N are a number in the base B
		(define (octets-fact g os)
			(if (null? os) (values g 'lteNil)
				(lets ((c (car os)) (l (cdr os)) (g f (octets-fact g l)) (n (name-by "lteOctets" (length (get g 'decls '())))))
					(values
						(state g n '() (str "lp_octets " (show (chars os)) " " (show (cons 'seq os)))
							`(lteRule ,(nat c) ,(lt c 256) ,(term-set (chars l)) ,(seq-set l) ,(seq-set os) ,f))
						n))))
		(define (utf8 cs) (string->bytes (list->string cs)))
		(define (decodes-fact g cs)
			(let ((is (str "lp_decodes " (show (chars (utf8 cs))) " " (show (chars cs)))))
				(if (null? cs) (fact g is) (lets ((g f (decodes-fact g (cdr cs)))) (fact g is f)))))
		(define (digits-fact g b n l)
			(define (behind n c) (+ (* b n) (digit b c)))
			(define all (fold behind n l))
			(define is (str "sx_ind (lr_digitsRule " (show b) ") (pr (pr " (show n) " " (show (chars l)) ") " (show all) ")"))
			(if (null? l) (fact g is) (lets ((g f (digits-fact g b (behind n (car l)) (cdr l)))) (fact g is f))))
		(define (codes l) (map cdr (items l)))
		# the facts for what the list B is that was turned round for W
		(define (made-facts g b w)
			(case w
				((34) (lets ((cs (codes b)) (g f (octets-fact g (utf8 cs))) (g h (decodes-fact g cs))) (values g (list f h))))
				((56) (lets ((g f (octets-fact g (codes b)))) (values g (list f))))
				((35)
					(lets ((l (codes b)) (base (assv (car l) '((98 . 2) (111 . 8) (100 . 10) (120 . 16)))))
						(if base
							(lets ((g f (digits-fact g (cdr base) 0 (if (memv (cadr l) '(43 45)) (cddr l) (cdr l))))) (values g (list f)))
							(values g '()))))
				(else (values g '()))))
		# whether the list M is turned round and becomes more than a list or a symbol
		(define (made? m) (and (equal? (caadr m) '(0 . 0)) (memv (cddr m) '(34 35 56))))
		# the state behind `(L M . K)`, where the octets OS are left, whose names are RS; and the proof of the step
		(define (transition g os rs m k)
			(lets
				((m (expand g m)) (tag (if (pair? m) (car m) 0))
					(open (λ (k) (let ((k (expand g k))) (if (pair? k) (cons (expand g (car k)) (cdr k)) k))))
					(n m k
						(cond
							((= tag 22)
								(let ((m (ilist 22 (cons (expand g (caadr m)) (cdadr m)) (cddr m)))) (values 0 (if (made? m) (expand-all g m) m) k)))
							((= tag 23) (values 0 m (open k)))
							((null? os) (values 0 m (open k)))
							(else
								(lets ((r (decode os)) (c (car r)))
									(values (- (length os) (length (cdr r)))
										(if (or (memv tag '(18 19)) (and (= tag 5) (or (decimal? c) (not (inner? c))))) (expand-all g m) m)
										(cond
											((= tag 6) (lets ((k (open k)) (o (car k))) (cons (ilist (car o) (cadr o) (expand g (cddr o))) (cdr k))))
											((and (= tag 0) (= c 41)) (open k))
											(else k)))))))
					(l (if (and (null? os) (= tag 0)) '(0 . 0) (foldr (λ (o l) (ilist 2 (cons 8 o) l)) (list-ref rs n) (take os n))))
					(s (ilist l m k)) (cs (constants s)) (vs (map (λ (i) (name-by "V" i)) (iota 1 1 (+ 1 (length cs))))) (hs (map (λ (v) (name-by "h" v)) vs))
					(p (rename s (zip cons cs vs)))
					(q (read-step (cons (take os n) (cdr p)))) (taken (and (> n 0) (null? (car q))))
					(q (cons (if taken (rename (list-ref rs n) (zip cons cs vs)) (car p)) (cdr q)))
					(old (assoc p (get g 'steps '()))) (step (if old (cdr old) (name-by "lteStep" (length (get g 'steps '())))))
					(g
						(if old g
							(lets ((g facts (if (and (= tag 22) (made? m)) (made-facts g (cdadr m) (cddr m)) (values g '()))))
								(put
									(state g step (append (if (null? vs) '() (list (append vs '(class)))) (zip (λ (v h) (list h (str "xSet " v))) vs hs))
										(str "pr " (show p) " " (show q) " e. lr_step") (apply by-ground facts))
									'steps (cons (cons p step) (get g 'steps '()))))))
					(t (rename q (zip cons vs cs))) (g m (intern g (cadr t))) (g k (intern g (cddr t))) (g k (name g k)))
				(values g (if taken (drop os n) os) (if taken (drop rs n) rs) m k `(,step ,@(map term-set cs)))))
		# that the reading of OS, whose names are RS, comes to an end, from the last state back; the name of the last theorem and the datum
		(define (reading g os rs)
			(let loop ((g g) (os os) (rs rs) (m 0) (k '((0 1 0 . 0) . 0)) (states '()))
				(lets ((s (ilist (car rs) m k)) (now (expand g m)))
					(if (and (equal? k 0) (pair? now) (eq? (car now) 23))
						(let ((stmt (λ (from) (str "y = " (show s) " -> sm_ends lr_step " (show from) " y"))))
							(let back ((g (state g 'lteEnds0 '((y set)) (stmt s) `(lteHere ,(term-set s)))) (l states) (next s) (n 1))
								(if (null? l) (values g (name-by "lteEnds" (- n 1)) (cdr now))
									(let ((s (car (car l))))
										(back
											(state g (name-by "lteEnds" n) '((y set)) (stmt s)
												`(Lsyl (lteBack ,(term-set s) ,(term-set next) ,(cdr (car l))) ,(name-by "lteEnds" (- n 1))))
											(cdr l) s (+ n 1))))))
						(lets ((g os rs m k proof (transition g os rs m k)))
							(loop g os rs m k (cons (cons s proof) states)))))))
		(theorem F lteReadsC ((I D E class)) #"D = E -> (lr_reads I D <-> lr_reads I E)" (proof (by congr)))
		(theorem F lteReads ((bound y l1 s1 n1 set) (I R D class) (hr #"xSet R") (hd #"xSet D") (o #"lteIs R I")
				(h #"y = lr_at3 lm_nil (lr_give D) mz -> sm_ends lr_step (lr_at3 R lr_none (pr (lr_open u1 lm_nil) mz)) y"))
			#"lr_reads I D"
			(let ((zero (num-set 0)))
				(closed
					(wits `((y (xSetP (xSetP ,zero ,zero) (xSetP (xSetP ,(num-set 23) hd) ,zero))) (l1 hr))
						(el `(Lsyl h ,(at 2 1)) (el-ex '(s1) (leaf (el (snd 'anr) (el-ex '(n1) (leaf `(iand (La1i (ax_mp o anl)) ,(ex '(l1)
							`(iand (mpbird (Lsyl lteOctetsC (iand ,(at 4 2) ,refl)) (La1i (ax_mp o anr)))
								,(ex '(s1 y n1) `(iand (iand ,(tr (fst (at 4 3)) (pair (sym (at 4 2)) refl)) ,(at 4 1)) anr)))))))))))))))

		# -- The program: a theorem for each part of the text, that it is the part E of the program
		(define (params g d q)
			(define (is t) (str "lt_params " (show d) " " (show q) " " (show t)))
			(case (car d)
				((0) (lets ((g f (fact g (is 0)))) (values g 0 f)))
				((2) (lets ((g t f (params g (cddr d) (cddr q))) (t (list 'add t (cadr d))) (g f (fact g (is t) f))) (values g t f)))
				(else (let ((t (list 'add 0 d))) (lets ((g f (fact g (is t)))) (values g t f))))))
		(define (form? d w) (and (= (car d) 2) (equal? (cadr d) (cons 10 (text->chars w)))))
		(define (is-of rel s d e) (str "sx_ind lt_exprRule (" rel " " (show s) " " (show d) " " (show e) ")"))
		(define (lambdas expr g s l r)
			(if (= (car l) 0) (fact g (is-of "lt_isR" s l r))
				(lets ((g a (expr g s (cadr (cddr (cadr l))) (cons 2 (cadddr r)))) (g b (lambdas expr g s (cddr l) (cadr r)))) (fact g (is-of "lt_isR" s l r) a b))))
		(define (expr g s d e)
			(define (list-of g l e)
				(if (= (car l) 0) (fact g (is-of "lt_isA" s l e))
					(lets ((g a (expr g s (cadr l) (cadr e))) (g b (list-of g (cddr l) (cddr e)))) (fact g (is-of "lt_isA" s l e) a b))))
			(define (this g . args) (apply fact (ilist g (is-of "lt_isE" s d e) args)))
			(cond
				((= (car d) 10) (if (= (car e) 1) (this g 'lteCar) (this g)))
				((form? d "#quote") (this g))
				((form? d "#lambda")
					(lets ((l (items d)) (g t f (params g (cadr l) (cadr e))) (g b (expr g (list 'both s t) (caddr l) (cddr e)))) (this g f b)))
				((form? d "#letrec")
					(lets ((l (items d)) (r (cadr e)) (in (list 'both s (list 'names r))) (g f (lambdas expr g in (cadr l) r)) (g b (expr g in (caddr l) (cddr e)))) (this g f b)))
				((form? d "#if")
					(lets ((l (items d)) (g a (expr g s (cadr l) (cadr e))) (g b (expr g s (caddr l) (caddr e))) (g c (expr g s (cadddr l) (cdddr e)))) (this g a b c)))
				((form? d "#seq") (lets ((l (items d)) (g a (expr g s (cadr l) (cadr e))) (g b (expr g s (caddr l) (cddr e)))) (this g a b)))
				(else (lets ((g a (list-of g d (cdr e)))) (this g a)))))
		# the group of lambdas that D begins with, what is left, and that they are
		(define (group g d)
			(define (this g l rest . args) (lets ((g f (apply fact (ilist g (str "lt_group " (show d) " " (show l) " " (show rest)) args)))) (values g l rest f)))
			(if (and (= (car d) 2) (form? (caddr (items (cadr d))) "#lambda"))
				(lets ((g l rest f (group g (cddr d)))) (this g (ilist 2 (cddr (cadr d)) l) rest f))
				(this g '(0 . 0) d)))
		(define (forms g s d e)
			(define (this g . args) (apply fact (ilist g (str "sx_ind lt_formsRule (pr " (show s) " (pr " (show d) " " (show e) "))") args)))
			(case (car e)
				((0) (this g))
				((3)
					(lets ((g l rest i (group g d)) (r (cadr e)) (s (list 'both s (list 'names r))) (g f (lambdas expr g s l r)) (g b (forms g s rest (cddr e)))) (this g i f b)))
				(else
					# X, A and B of `lt_let X A B`
					(lets
						((c (cdr e)) (f (cadr c)) (x (cadr (cadr f))) (a (cadr (cddr c))) (b (cddr f))
							(g f (expr g s (caddr (items (cadr d))) a)) (g r (forms g (list 'add s x) (cddr d) b)))
						(this g f r)))))

		# -- As text.mm0 and grammar.mm0 write it
		(define names-of-octets
			'((9 . "sxt_tab") (10 . "sxt_lf") (13 . "sxt_cr") (32 . "sxt_space") (33 . "lr_bang") (34 . "lr_double") (35 . "sxt_hash") (36 . "lr_dollar")
				(39 . "sxt_tick") (40 . "sxt_open") (41 . "sxt_close") (42 . "sxt_star") (43 . "sxt_plus") (44 . "sxt_comma") (45 . "sxt_minus") (46 . "lr_point")
				(48 . "sxt_c0") (56 . "lt_c8") (58 . "lr_colon") (59 . "lr_semicolon") (60 . "lr_less") (64 . "lr_at") (70 . "sxt_cF") (90 . "sxt_cZ")
				(92 . "lr_escapes") (94 . "lr_hat") (95 . "sxt_under") (96 . "sxt_back") (97 . "sxt_a") (98 . "lt_b") (99 . "lt_c") (100 . "lt_d") (101 . "sxt_e")
				(102 . "sxt_f") (103 . "lt_g") (104 . "lt_h") (105 . "sxt_i") (107 . "lt_k") (108 . "lt_l") (109 . "lt_m") (110 . "sxt_n") (111 . "sxt_o") (112 . "lt_p")
				(113 . "sxt_q") (114 . "lt_r") (115 . "sxt_s") (116 . "sxt_t") (117 . "sxt_u") (118 . "lt_v") (119 . "lt_w") (120 . "sxt_x") (121 . "lt_y")
				(124 . "lr_bar") (126 . "lr_tilde")))
		(define (octet c) (let ((n (assv c names-of-octets))) (if n (cdr n) (show c))))
		(define (line-text line) (foldr (λ (c rest) (str "seq_cons " (octet c) " " (if (equal? rest "L") rest (str "(" rest ")")))) "L" (string->bytes line)))
		(define (chars-text l)
			(let loop ((cs (let codes ((l l)) (if (= (car l) 0) '() (cons (octet (cdr (cadr l))) (codes (cddr l)))))))
				(let ((n (length cs)))
					(cond
						((= n 0) "lm_nil")
						((= n 1) (str "(lp_c " (car cs) " lm_nil)"))
						((= n 2) (str "(lp_c2 " (car cs) " " (cadr cs) " lm_nil)"))
						(else (str "(lp_c3 " (car cs) " " (cadr cs) " " (caddr cs) " " (loop (cdddr cs)) ")"))))))
		# the datums of the text, and what `q` is
		(define datums (read-text octets))
		(define q (cadr (cddr (cadr (cddr (cddr (cadr datums)))))))
		(define (sequence-text os) (foldr (λ (c r) (str "(seq_cons " (octet c) " " r ")")) "bytes_empty" os))
		(define (value-of v)
			(let ((x (cdr v)))
				(case (car v)
					((0) "lm_nil")
					((1) "lm_false")
					((2) (str "(lm_pair " (value-of (car x)) " " (value-of (cdr x)) ")"))
					((4) (str "(lp_bytes " (sequence-text (cdr x)) ")"))
					((6) (str "(lm_prim " (show x) ")"))
					((7) "lp_true")
					((8) (str "(lp_nat " (show x) ")"))
					((9) (str "(lp_neg " (show x) ")"))
					((10) (str "(lp_sym " (chars-text x) ")"))
					# of typed values a datum has only texts
					(else (str "(lp_utf8 " (sequence-text (cddr (cdr x))) ")")))))
		(define (value-text v) (if (equal? v q) "lte_q" (value-of v)))
		(define (params-text q)
			(case (car q)
				((0) "lm_qEnd")
				((1) (str "(lm_qRest " (value-text (cdr q)) ")"))
				(else (str "(lm_qArg " (value-text (cadr q)) " " (params-text (cddr q)) ")"))))
		(define (expr-text e)
			(define (rec r) (if (equal? r 0) "mz" (str "(yb_set " (rec (cadr r)) " " (value-text (caddr r)) " (pr " (params-text (car (cadddr r))) " " (expr-text (cdr (cadddr r))) "))")))
			(let ((x (cdr e)))
				(case (car e)
					((0) (str "(lm_var " (value-text x) ")"))
					((1) (str "(lm_const " (value-text x) ")"))
					((2) (str "(lm_lam " (params-text (car x)) " " (expr-text (cdr x)) ")"))
					((3) (str "(lm_rec " (rec (car x)) " " (expr-text (cdr x)) ")"))
					((4) (str "(lm_if " (expr-text (car x)) " " (expr-text (cadr x)) " " (expr-text (cddr x)) ")"))
					((5) (str "(lm_call " (expr-text x) ")"))
					((6) "lm_end")
					((8) (str "(lm_seq " (expr-text (car x)) " " (expr-text (cdr x)) ")"))
					(else (str "(lm_arg " (expr-text (car x)) " " (expr-text (cdr x)) ")")))))
		(define main-program (program octets))
		(define (line-name i) (name-by "lte_" (+ i 1)))
		(define whole-text (foldr (λ (i rest) (str "(" (line-name i) " " rest ")")) "bytes_empty" (iota 0 1 (length lines))))
		# the public definitions, `(NAME BINDERS TEXT)`
		(define defs
			(append (map (λ (i) (list (line-name i) '((L class)) (line-text (list-ref lines i)))) (iota 0 1 (length lines)))
				(list (list 'lte_q '() (value-of q)) (list 'lte_program '() (expr-text main-program)))))
		(define F (put F 'decls (append (reverse (map (λ (d) (list 'def (car d) 'pub (def-text (car d) (cadr d) 'class (caddr d)) #false)) defs)) (get F 'decls '()))))

		(theorem F lteCarFirst ((X V G class) (hx #"xSet X") (hv #"xSet V")) #"pr X V e. yb_set G X V"
			'(ax_mp (ax_mp (iani mEqId mEqId) orl) (bi2i (smSetAt hx hv))))
		(theorem F lteCarNext ((X V Y W G class) (hx #"xSet X") (hv #"xSet V") (n #"~ X = Y") (h #"pr X V e. G")) #"pr X V e. yb_set G Y W"
			'(ax_mp (ax_mp (iani n h) orr) (bi2i (smSetAt hx hv))))
		(define (name-of s) (cons 10 (text->chars s)))
		(theorem F lteCar () #"pr (lp_sym (lp_c3 lt_c sxt_a lt_r lm_nil)) (lm_prim lp_car) e. lt_globals"
			(lets ((x (name-of "car")) (hx (term-set x)) (hv (term-set '(6 . 1))))
				(foldr (λ (other p) `(lteCarNext ,hx ,hv ,(differ x (name-of other)) ,p)) `(lteCarFirst ,hx ,hv) '("values" "call-with-values" "apply" "cons"))))
		(define generated
			(lets
				((g (put empty 'names '())) (g rs (texts g octets)) (g ends d (reading g (append octets '(10)) rs)) (n (length octets))
					(g forms-fact (forms g 0 datums main-program)))
				(tuple g (car rs) ends d (name-by "lteIs" n) forms-fact)))
		(define F (put F 'decls (append (get (ref generated 1) 'decls '()) (get F 'decls '()))))
		(theorem F pub lte_text () (str "lm_text " whole-text " lte_program")
			(lets ((all generated) (r (ref all 2)) (d (ref all 4)) (hd (term-set d)))
				(closed
					(wits `((d1 ,hd))
						(ex '(d1)
							`(iand (mpbird (Lsyl lteReadsC ,(at 1 1)) (La1i (!! lteReads y l1 s1 n1 ,(term-set r) ,hd ,(ref all 5) ,(ref all 3))))
								(mpbird (Lsyl sx_indCong ,(pair refl (pair (at 1 1) refl))) (La1i ,(ref all 6)))))))))))
