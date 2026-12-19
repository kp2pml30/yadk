# A request past the 256 MiB headroom, the decoding of a 12M element list at once, grows the heap
# enough; once that list is dropped, full collections give the memory back
(import (owl toplevel) (ya sys) (ya fasl))

# resident KiB, from /proc
(define (rss sys)
	(let* ((s (read-file-string (sys-fs sys) "/proc/self/status"))
			(lines (map list->string (split (λ (c) (eq? c #\newline)) (string->list s))))
			(l (find (λ (l) (and (> (string-length l) 6) (equal? (substring l 0 6) "VmRSS:"))) lines)))
		(string->number (list->string (filter (λ (c) (and (<= 48 c) (<= c 57))) (string->list l))) 10)))

(define n 12000000)

(define (main sys)
	(let ((peak
				(let ((blob (fasl-encode (iota 0 1 n))))
					(let ((xs (fasl-decode blob)))
						(unless (= (length xs) n) (error "decoded a list of " (length xs)))
						(rss sys)))))
		(let loop ((i 0))
			(when (< i 30)
				(length (iota 0 1 1000000))
				(loop (+ i 1))))
		(unless (< (* 2 (rss sys)) peak)
			(error "resident KiB after the drop and at the peak:" (rss sys) peak))
		0))
