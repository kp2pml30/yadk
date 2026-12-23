#| doc
The Program's Effects

`main` receives a `sys` value, the only way to the outside world besides
`debug-print`. Code that does not receive it, or the `fs` value taken from it,
cannot touch files or the process. Neither value can be constructed by user
code: `make-sys` is visible only to the runtime.
|#

(define-library (ya sys)

	(export
		make-sys          # (string ...) → sys
		sys?
		command-line      # sys → (string ...), the program file first
		exit              # sys status → never returns, status 0-255
		write-stdout      # sys string|bytevector|(byte ...) → bool, strings as UTF-8
		write-stderr      # sys string|bytevector|(byte ...) → bool
		sys-fs            # sys → fs
		sys-export-keys   # sys symbol → ((exported-value . library-key) ...) of keyed libraries
		sys-library-sources # sys → ((key name path hash ((import-set key macros?) ...)) ...)
		sys-clock         # sys → microseconds of a monotonic clock, for reports, never for results
		fs?
		read-file         # fs path → bytevector | #false
		read-file-chunks  # fs path → (bytevector ...) | #false, any length, 8 MiB each but the last
		write-file        # fs path bytevector|(byte ...)|(bytevector ...) → bool, the chunks in order
		append-file       # fs path bytevector|(bytevector ...) → bool, after what the file has, if any
		append-file-from  # fs path from → bool, the bytes of the file from after what the file at path has
		write-file-atomic # fs path bytevector|(bytevector ...) → bool: atomic, making missing parent directories
		delete-file       # fs path → bool, whether no file is left at path
		read-file-string  # fs path → string | #false, also when the file is not UTF-8
		write-file-string # fs path string → bool
		debug-print)      # x ... → #true, displayed to stderr with a newline

	(import
		(owl core)
		(owl list)
		(owl math)
		(owl string)
		(owl bytevector)
		(owl unicode)
		(owl render)
		(only (scheme base) string->utf8)
		(only (owl syscall) error)
		(owl declared)
		(owl port)
		(prefix (owl io) io-))

	(begin

		# unique, so only make-sys and fs make values these predicates accept
		(define sys-tag (list 'sys))
		(define fs-tag (list 'fs))

		(define (tagged? tag x)
			(and (record? x) (eq? (ref x 1) tag)))

		(define (sys? x) (tagged? sys-tag x))
		(define (fs? x) (tagged? fs-tag x))

		(define fs (mkt type-record fs-tag))

		(define (make-sys args export-keys library-sources)
			(mkt type-record sys-tag args (declared 'clock) export-keys library-sources))

		(define (check-sys x)
			(if (not (sys? x))
				(error "not a sys value:" x)))

		(define (sys-export-keys sys name)
			(check-sys sys)
			((ref sys 4) name))

		(define (sys-library-sources sys)
			(check-sys sys)
			((ref sys 5)))

		(define (check-fs x path)
			(cond
				((not (fs? x))
					(error "not an fs value:" x))
				((not (string? path))
					(error "not a path:" path))))

		(define (command-line sys)
			(check-sys sys)
			(ref sys 2))

		(define (sys-fs sys)
			(check-sys sys)
			fs)

		(define (sys-clock sys)
			(check-sys sys)
			(let ((t ((ref sys 3))))
				(+ (* (car t) 16777216) (cadr t))))

		(define (exit sys status)
			(check-sys sys)
			(if (io-exit-status? status)
				(io-exit-process status)
				(error "not an exit status:" status)))

		(define (byte? x)
			(and (fixnum? x) (< -1 x) (< x 256)))

		# string | bytevector | (byte ...) → (byte ...)
		(define (output-bytes data)
			(cond
				((string? data) (bytevector->list (string->utf8 data)))
				((bytevector? data) (bytevector->list data))
				((and (list? data) (all byte? data)) data)
				(else (error "not a string, a bytevector or a list of bytes:" data))))

		(define (write-stdout sys data)
			(check-sys sys)
			(io-write-bytes stdout (output-bytes data)))

		(define (write-stderr sys data)
			(check-sys sys)
			(io-write-bytes stderr (output-bytes data)))

		(define (read-file fs path)
			(check-fs fs path)
			(io-read-file path))

		(define (read-file-chunks fs path)
			(check-fs fs path)
			(io-read-file-chunks path))

		(define (write-file fs path data)
			(check-fs fs path)
			(cond
				((or (bytevector? data) (and (list? data) (pair? data) (all bytevector? data)))
					(io-write-file path data))
				((and (list? data) (all byte? data))
					(io-write-file path (list->bytevector data)))
				(else
					(error "not a bytevector, a list of bytes or a list of bytevectors:" data))))

		(define (check-chunks data)
			(if (not (or (bytevector? data) (and (list? data) (all bytevector? data))))
				(error "not a bytevector or a list of bytevectors:" data)))

		(define (write-file-atomic fs path data)
			(check-fs fs path)
			(check-chunks data)
			(io-write-file-atomic path data))

		(define (append-file fs path data)
			(check-fs fs path)
			(check-chunks data)
			(io-append-file path data))

		(define (append-file-from fs path from)
			(check-fs fs path)
			(check-fs fs from)
			(io-append-file-from path from))

		(define (delete-file fs path)
			(check-fs fs path)
			(io-delete-file path))

		(define (read-file-string fs path)
			(let ((bytes (read-file fs path)))
				(let ((points (and bytes (utf8-decode (bytevector->list bytes)))))
					(and points (all scalar-value? points) (runes->string points)))))

		(define (write-file-string fs path text)
			(check-fs fs path)
			(if (not (string? text))
				(error "not a string:" text))
			(write-file fs path (string->utf8 text)))

		# a failed write, as to a closed stderr, is not the program's concern
		(define (debug-print . xs)
			(io-write-bytes stderr (foldr render '(10) xs))
			#true)))
