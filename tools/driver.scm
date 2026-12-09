(define-library (tools driver)
	(export read-file-string write-file-string print print-error command-line exit)
	(import
		(owl core) (scheme base) (owl io) (owl list) (owl port) (owl string) (owl unicode)
		(only (scheme process-context) command-line exit))
	(begin
		;; utf8-decode rejects overlong forms but lets surrogates and code points past U+10FFFF through
		(define (scalar-value? cp)
			(and (< cp #x110000) (not (and (<= #xD800 cp) (<= cp #xDFFF)))))
		;; #false when the file cannot be read or is not UTF-8
		(define (read-file-string path)
			(let* ((bytes (file->list path)) (points (and bytes (utf8-decode bytes))))
				(and points (all scalar-value? points) (runes->string points))))
		(define (write-file-string path text)
			(let ((port (open-output-file path)))
				(and port
					(let ((ok (display-to port text)))
						(close-port port)
						ok))))
		(define (print-error text) (print-to stderr text))))
