# Errors are values (ELABORATOR.md E7.1): a fault is raised inside a file by offset, then located
# into an error with file, line and column

(define-library (mm0 error)
	(import (owl toplevel))
	(export
		error-kinds
		make-fault fault? fault-kind fault-offset fault-decl fault-message
		fault-at fault-in
		make-mm0-error mm0-error? mm0-error-kind mm0-error-file mm0-error-line mm0-error-column
		mm0-error-decl mm0-error-message
		locate format-error show)
	(begin
		(define error-kinds
			'(io        # a file cannot be read
				lex       # a character or lexeme that is not MM0
				syntax    # the statement grammar
				import    # a missing or cyclic import
				duplicate # a name declared twice
				undeclared # a sort, term or variable not in scope
				binder    # binder kinds, dependencies, sort modifiers, hypotheses
				sort      # a type mismatch, no coercion
				notation  # a notation, delimiter or precedence rule
				coercion  # a coercion cycle or diamond
				math))    # a math string that does not parse

		# offset and decl may be #false while unknown
		(define-record-type fault
			(make-fault kind offset decl message)
			fault?
			(kind fault-kind)
			(offset fault-offset)
			(decl fault-decl)
			(message fault-message))

		(define (fault-at f offset)
			(if (fault-offset f) f (make-fault (fault-kind f) offset (fault-decl f) (fault-message f))))

		(define (fault-in f decl)
			(if (fault-decl f) f (make-fault (fault-kind f) (fault-offset f) decl (fault-message f))))

		(define-record-type mm0-error
			(make-mm0-error kind file line column decl message)
			mm0-error?
			(kind mm0-error-kind)
			(file mm0-error-file)
			(line mm0-error-line)
			(column mm0-error-column)
			(decl mm0-error-decl)
			(message mm0-error-message))

		# Line and column are 1-based; the column counts bytes. The fault is in piece bv of the file, before those before it
		(define (locate f file bv before)
			(define (walk bv end line column k)
				(let loop ((i 0) (line line) (column column))
					(cond
						((= i end) (k line column))
						((eq? (bytevector-u8-ref bv i) 10) (loop (+ i 1) (+ line 1) 1))
						(else (loop (+ i 1) line (+ column 1))))))
			(let next ((before before) (line 1) (column 1))
				(if (null? before)
					(walk bv (min (or (fault-offset f) 0) (bytevector-length bv)) line column
						(λ (line column) (make-mm0-error (fault-kind f) file line column (fault-decl f) (fault-message f))))
					(walk (car before) (bytevector-length (car before)) line column (λ (line column) (next (cdr before) line column))))))

		(define (show x)
			(cond
				((string? x) x)
				((symbol? x) (symbol->string x))
				((number? x) (number->string x))
				(else (list->string (render x '())))))

		# FILE:LINE:COL: error[KIND] in NAME: MESSAGE, on 1 line
		(define (format-error e)
			(string-append
				(mm0-error-file e) ":" (show (mm0-error-line e)) ":" (show (mm0-error-column e))
				": error[" (show (mm0-error-kind e)) "]"
				(if (mm0-error-decl e) (string-append " in " (show (mm0-error-decl e))) "")
				": " (mm0-error-message e)))))
