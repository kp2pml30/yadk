(define-library (tools driver)
	(export read-file-string write-file-string print print-error command-line exit)
	(import
		(owl core) (owl io) (owl port) (owl string)
		(only (scheme process-context) command-line exit))
	(begin
		;; #false when the file cannot be read or is not UTF-8
		(define (read-file-string path)
			(let ((bytes (file->list path)))
				(and bytes (bytes->string bytes))))
		(define (write-file-string path text)
			(let ((port (open-output-file path)))
				(and port
					(let ((ok (display-to port text)))
						(close-port port)
						ok))))
		(define (print-error text) (print-to stderr text))))
