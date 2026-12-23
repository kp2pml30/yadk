# 700 rounds of generated defs and theorems on logic.mm0 for thm-jobs.sh and thm-cache.sh, what is wrong or
# changed among them by --param
(import (owl toplevel) (core file) (core main) (core mm1) (prefix (tests steps logic) logic:))

(define F (proof-file "tests/steps/logic.mm0"))
(import-unit F logic:F)

(define (sym s i) (string->symbol (string-append s (number->string i 10))))

(define (thm name binders hyps concl proof) (list 'local (list 'theorem name binders hyps concl) proof))

(define wffs '((reg a wff ()) (reg b wff ())))

(define (d i) (list (sym "d" i)))

# each d is an implication of the one before, so a theorem that unfolds 1 needs all before it declared
(define (round i m)
	(append
		(list
			(list 'local
				(list 'def (sym "d" i) '() '(wff ()) '()
					(cond
						((> i 0) (list 'im (d (- i 1)) (d (- i 1))))
						((equal? m "base") '(im (im (P (zero)) (P (zero))) (im (P (zero)) (P (zero)))))
						(else '(im (P (zero)) (P (zero))))))
				#f)
			(thm (sym "t" i) '() '() (d i) (if (and (= i 4) (equal? m "proof")) '(id) 'id)))
		(case (if (and (= i 12) (equal? m "statement")) 'statement (remainder i 10))
			((statement) (list (thm (sym "u" i) wffs '((h a)) '(im b b) 'id)))
			# of an earlier chunk or batch
			((1) (list (thm (sym "u" i) '() '() (list 'an (d i) (d (quotient i 2))) (list 'ax_an (sym "t" i) (sym "t" (quotient i 2))))))
			# a new dummy, and 1 of a def's
			((2) (list (thm (sym "u" i) wffs '((h a)) 'a '(!! ax_inst x (ax_gen (ax_1 h))))))
			((3) (list (thm (sym "u" i) '() '((h (al1))) '(an (al1) (al1)) '(ax_an h h))
					(thm (sym "v" i) '((bound x nat ())) '((h (al1))) '(al x (P x)) 'h)))
			# no job takes text, a procedure or steps
			((4) (list (thm (sym "u" i) '() '() '(im (P (zero)) (P (zero))) '(! id "P zero"))))
			# e and f meet in c, which a job first has closed (core thm-jobs) as only w reaches it: as itself and as
			# what pick unfolds to
			((5)
				(lets ((at (λ (s) (list (sym s i)))) (value (λ (s a b) (list 'local (list 'def (sym s i) '() '(wff ()) '() (list 'im a b)) #f))))
					(list (thm (sym "u" i) wffs '((h a)) 'a (with-dummies (y) '(ax_inst (ax_gen (ax_1 h)))))
						(value "c" '(P (zero)) '(P (zero)))
						(value "l" (list 'pick (at "c") '(al1)) (at "c")) (value "e" (at "l") (at "l"))
						(value "m" (at "c") (at "c")) (value "f" (at "m") (at "m"))
						(thm (sym "w" i) '() '() (list 'im (at "e") (at "f")) 'id))))
			((6) (list (thm (sym "u" i) wffs '((h a)) 'a '(:steps h))))
			((7) (list (thm (sym "u" i) wffs '((h a) (k b)) '(an a b) '(:exact () (ax_an (a b) h k)))))
			((8) (list (thm (sym "u" i) '() '() (d (- i 4)) (sym "t" (- i 4)))))
			# values in values: 5 unfold
			((9) (list (thm (sym "u" i) '() '() (let open ((i i) (k 5)) (if (= k 0) (d i) (let ((e (open (- i 1) (- k 1)))) (list 'im e e)))) (sym "t" i))))
			(else '()))))

(define (nest n f e) (if (= n 0) e (nest (- n 1) f (f e))))
(define (over e) (list 'im '(P (zero)) e))

# what a proof of 2048 levels makes, against values in values of 256 levels each: a job has all their bodies
(define long
	(append
		(list (thm 'cg '((reg a wff ()) (reg b wff ()) (reg c wff ())) '((h (im a b))) '(im (im c a) (im c b)) '(ax_mp ax_2 (ax_mp ax_1 h))))
		(map (λ (i) (list 'local (list 'def (sym "n" i) '() '(wff ()) '() (nest 256 over (if (= i 0) '(P (zero)) (list (sym "n" (- i 1)))))) #f))
			(iota 0 1 8))
		(list (thm 'long '() '() (list 'im (nest 2048 over '(P (zero))) '(n7)) (nest 2048 (λ (p) (list 'cg p)) 'id)))))

(define (wrong name)
	(cond
		((equal? name "failed") (list (thm 'bad '() '() '(P (zero)) 'id) (thm 'cites '() '() '(im (P (zero)) (P (zero))) '(ax_1 bad)) (thm 'later '() '() '(P (zero)) 'nowhere)))
		((equal? name "ahead") (list (thm 'ahead '() '() (d 0) 't699)))
		((equal? name "twice") (list (thm 'bad '() '() '(P (zero)) 'id) (thm 't5 '() '() (d 0) 'id)))
		((equal? name "sort") (list (thm 'bad '() '() '(zero) 'id)))
		# the mark of a closed value, which only a job may give
		((equal? name "mark") (list (list 'local (list 'def 'bad '() '(wff ()) '() #true) #f)))
		# a def named as a sort is, its body changed
		((equal? name "nat") (list '(local (def nat () (wff ()) () (im (P (zero)) (P (zero)))) #f) (thm 'uses '() '() '(nat) 'id)))
		((equal? name "nat-changed") (list '(local (def nat () (wff ()) () (P (zero))) #f) (thm 'uses '() '() '(nat) 'id)))
		((equal? name "crash") (list (thm 'bad '() '() '(P (zero)) '(id . id))))
		(else '())))

(generate F
	(λ (env m)
		(ilist
			(list 'local '(def al1 () (wff ()) ((x nat)) (al x (P x))) #f)
			# its value looks like a mark of a closed one, and is none
			(list 'local '(def pick ((reg :closed wff ()) (reg b wff ())) (wff ()) () :closed) #f)
			(thm 'id '((reg a wff ())) '() '(im a a) '(ax_mp (ax_mp ax_2 ax_1) (! ax_1 a a)))
			(append
				(if (equal? m "unrelated") '((local (def more () (wff ()) () (P (zero))) #f)) '())
				# in pieces, as the evaluator's are, when m says so
				(let pieces ((from 0))
					(define to (if (equal? m "pieces") (min 700 (+ from 150)) 700))
					(define (rest) (pieces to))
					(append
						(foldr append '() (map (λ (i) (if (= i 350) (append long (wrong m) (round i m)) (round i m))) (iota from 1 to)))
						(if (= to 700) '() rest)))))))
# one written out after the generated ones
(theorem F local after () #"P zero -> P zero" '(ax_mp (ax_1 id) t699))

(define main (proof-main F))
