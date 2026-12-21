# The ELFs of terms cmd/yair.scm wrote, by the backend run untrusted, for cpu.py. Each line of LIST is
# `(TERM OUT V ...)`: the blocks and data in the file TERM, with the words V ... as block 0's entry values where any
# is given, compiled to the file OUT. Exit 0 all written, 1 at the first failure
# Usage: ya-elab -I . cmd/yair/elf.scm LIST

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src top value) (bootstrap sx-compiler src bk cv))

(define (octets l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))

(define (irl-len l) (if (eq? l 'nil) 0 (+ 1 (irl-len (caddr l)))))

# data D with the entry values VS, latest parameter first; #false when D has another number of them
(define (enter d vs)
	(let* ((old (cadr d)) (p (foldl (λ (r v) (list 'pair (list 'wordV (number->nat v)) r)) 'nil vs)))
		(and (= (irl-len (caddr old)) (length vs))
			(list 'data (list 'old (cadr old) p (cadddr old)) (caddr d)))))

(define (main sys)
	(define (text file) (read-file-string (sys-fs sys) file))
	(define (fail . parts)
		(write-stderr sys (string-append "elf: " (string-concatenate parts) "\n"))
		1)
	# the blocks and data of a term file: `(L D)`
	(define (term file) (sx-read-value (string-append "(" (text file) ")")))
	(let loop ((jobs (force-ll (read-ll (text (cadr (command-line sys)))))) (last #false) (ld #false))
		(if (null? jobs)
			0
			(let* ((file (caar jobs)) (out (cadar jobs)) (vs (cddar jobs))
					(ld (if (equal? file last) ld (term file)))
					(d (if (null? vs) (cadr ld) (enter (cadr ld) vs)))
					(r (if d (p4c-compile-cv (car ld) d) 'err)))
				(cond
					((not d) (fail out ": not as many values as parameters"))
					((eq? r 'err) (fail out ": the image does not fit"))
					((write-file (sys-fs sys) out (octets (cadr r))) (loop (cdr jobs) file ld))
					(else (fail "cannot write " out)))))))
