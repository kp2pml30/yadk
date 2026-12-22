# The ELF of what a baseline compiler makes, through the lowering (backend/object/lower.scm) and the backend: its octets for the
# SX compiler's sources, the ops of each kind, and the files themselves
# Usage: ya-elab -I . -I elab/tests/sx THIS levels|threaded|stack DIR [NAME ...]: DIR/NAME.elf, all by default

(import (owl toplevel) (owl ff) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src base) (bootstrap sx-compiler src sx main)
	(backend amd64-bootstrap image) (backend object lower) (frontend sx source read) (frontend sx source eval) (frontend sx baseline compile)
	(frontend sx baseline threaded) (frontend sx baseline stack) (frontend sx baseline run) (bootstrap sx lang nat))

(define-sx progs (sx-cc-base)
	(define-type Out (or ('ok (List Nat)) 'err))
	(define-fn (t-cat (l (List Nat))) Out `(ok ,l))
	(define-fn (rev-on (l (List Nat)) (r (List Nat))) (List Nat) (match l ('Nil r) (('Cons x s) (rev-on s `(Cons ,x ,r)))))
	(define-fn (t-rev (l (List Nat))) Out `(ok ,(rev-on l 'Nil)))
	# as many calls deep as there are octets
	(define-fn (sum (l (List Nat))) Nat (match l ('Nil 0) (('Cons x r) (nat-add x (sum r)))))
	(define-fn (t-sum (l (List Nat))) Out (let ((s (sum l))) `(ok (Cons ,s (Cons ,(nat-shr s 8) (Cons ,(nat-shr s 16) Nil))))))
	# a loop of 2^12 turns for each octet's unit
	(define-fn (spin (n Nat) (a Nat)) Nat (match n ('Z a) (_ (spin (nat-pred n) (nat-inc a)))))
	(define-fn (t-spin (l (List Nat))) Out (match l (('Cons x _) `(ok (Cons ,(spin (nat-mul 4096 x) 7) Nil))) ('Nil 'err))))

(define sources
	(list (list "sxc-main" sx-top-main 'sxc-main) (list "ab-image" sx-ab-image 'ab-image) (list "sb-compile" sx-baseline 'sb-compile)
		(list "st-compile" sx-threaded 'st-compile) (list "sk-compile" sx-stack 'sk-compile) (list "cat" progs 't-cat) (list "rev" progs 't-rev) (list "sum" progs 't-sum)
		(list "spin" progs 't-spin)))
# the number of ops, jumps and other ends of each kind, `args` the arguments of all jumps
(define (kinds blocks)
	(define (note s key k) (put s key (+ k (get s key 0))))
	(define (kind f) (if (symbol? f) f (if (eq? (car f) 'oB) (caadr f) (car f))))
	(define (term s t)
		(case (car t)
			((oLet) (term (note s (kind (caddr t)) 1) (cadddr t)))
			((oDo) (term (note s (kind (cadr t)) 1) (caddr t)))
			((oBranch) (term (term (note s 'oBranch 1) (caddr t)) (cadddr t)))
			((oJump oJumpInd) (note (note s (car t) 1) 'args (length (caddr t))))
			(else (note s (car t) 1))))
	(sort (λ (a b) (> (cdr a) (cdr b))) (ff->list (fold (λ (s b) (term s (caddr b))) empty (yo-host blocks)))))
(define (main sys)
	(define args (cdr (command-line sys)))
	(define (say . l) (write-stdout sys (string-append (foldr string-append "" (map (λ (x) (if (string? x) x (str x))) l)) "\n")))
	(define compile (cdr (assoc (car args) (list (cons "levels" sb-compile) (cons "threaded" st-compile) (cons "stack" sk-compile)))))
	(for-each
		(λ (s)
			(if (or (null? (cddr args)) (member (car s) (cddr args)))
				(lets ((blocks (compile (sx-source-of (cadr s) (caddr s)))) (bottom (if (eq? blocks 'None) 'None (ol-program (cadr blocks))))
						(elf (if (eq? bottom 'None) 'None (ab-image (cadr bottom)))))
					(cond
						((eq? blocks 'None) (say (car s) ": refused by the compiler")) ((eq? bottom 'None) (say (car s) ": refused by the lowering"))
						((eq? elf 'None) (say (car s) ": refused by the backend"))
						(else
							(let ((octets (map nat->number (from-list (cadr elf)))))
								(say (car s) ": " (length (from-list (cadr blocks))) " blocks, " (length octets) " octets")
								(say "  " (kinds (cadr blocks)))
								(write-file (sys-fs sys) (string-append (cadr args) "/" (car s) ".elf") octets)))))))
		sources)
	0)
