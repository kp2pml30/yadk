# Records for the baseline compiler from the Lisp, and as text to read
#   records.scm make CORE HEAP OUT [wasm]: the core text CORE as records of rank 2, by the 1st pass of the Lisp, with the collector of the text HEAP, or
#     `none`; `wasm` for the runtime of WASIp1
#   records.scm show IN: the records IN, 1 in a line, with the fields that aren't 0
(import (owl toplevel) (ya sys) (only (frontend lisp push text) lps-text) (only (frontend lisp tests runtime) nats runtime-of)
	(only (backend baseline tests host) wasip1-text wasip1-data) (only (backend baseline tests seal) seal-text with-seals) (backend baseline tests records) (only (backend baseline tests dialect) dialect-records-of) (backend baseline tests heap))

(define bottom
	'("block" "const" "addr" "add" "sub" "eq" "ltu" "zext" "trunc" "shl" "lshr" "to-word" "to-code" "load" "store" "forget" "read" "write" "mmap"
		"branch" "jump" "jump-indirect" "exit" "mul" "divu" "remu" "and" "or" "xor" "shl-by" "lshr-by" "ashr-by" "ashr"
		"lts" "sext" "divs" "rems"))
(define floats '("float-1" "float-2" "float-compare" "float-to"))
(define atomics '("cas" "update" "fence"))
(define klasses '("klass-of" "is-code" "klass-flags" "num-slots" "num-octets" "octets-start" "plain-klass" "new-klass" "new-with-klass" "image"))
(define object (append (take bottom 11) (append '("to-any" "from-any") (list-tail bottom 13))))
(define names
	(append bottom (append object (append '("empty" "get" "set" "get-octets" "put-octets" "new" "" "" "")
		(append '("start" "lambda-block" "frame-block" "word" "two" "octets" "enter" "constant" "variable" "is-false" "closure" "group" "lambda" "frame" "branch"
			"return" "apply" "bind" "integer" "symbol" "" "" "" "" "" "" "" "" "" "seal" "unseal" "wrap" "is-small" "unwrap") (append floats (append floats (append atomics (append atomics klasses)))))))))
(define blocks '(0 37 83 84 85))
(define (number n) (if (= n (expt 2 63)) "any" (number->string n 10)))
(define (shown r)
	(define fields
		(foldr (λ (f l) (if (= (cdr f) 0) l (append (list " " (car f) "=" (number (cdr f))) l))) '()
			(zip cons '("n" "a" "b" "c" "d" "v") (cons (cadr r) (take (list-tail r 3) 5)))))
	(define words (if (= (caddr r) 0) '() (cons " [" (append (cdr (foldr (λ (w l) (append (list " " (number w)) l)) '() (list-tail r 8))) '("]")))))
	(foldr string-append "\n" (append (list (if (memv (car r) blocks) "" "\t") (list-ref names (car r))) (append fields words))))
(define (runtime fs platform)
	(lets ((name (str "frontend/lisp/runtime/" platform ".yair")) (text (read-file-string fs name)) (wasm? (string=? platform "wasip1"))
			(blocks (with-seals (runtime-of (seal-text name (if wasm? (wasip1-text name text) text))))))
		(if wasm? (wasip1-data blocks) blocks)))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (in (read-file fs (cadr args))))
		(if (not in) (error "records: cannot read" (cadr args)))
		(if (string=? (car args) "show")
			(for-each (λ (r) (write-stdout sys (shown r))) (split-records (list-tail (numbers (bytevector->list in)) 8)))
			(let ((q (lps-text (nats (bytevector->list in)))))
				(if (eq? q 'None) (error "records: refused by the 1st pass:" (cadr args)))
				(let ((l (dialect-records-of (runtime fs (if (null? (list-tail args 4)) "linux_amd64" "wasip1")) (cadr q))))
					(write-file fs (cadddr args) (if (string=? (caddr args) "none") l (with-heap (heap-records fs (caddr args)) l))))))
		0))
