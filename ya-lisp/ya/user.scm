#| doc
What User Code Can Name

User code may take apart and build pairs, tuples, records and numbers, nothing
else: not closures, procedures, code or raw data, so it cannot reach what a
closure captured or forge code. In every library it can import and in the kernel, the
raw object primitives are replaced by checked versions, and names that reach the
VM's system primitive, make code or construct sys are dropped. Both happen by
name and by value, so an alias of a primitive under another name goes too.
|#

(define-library (ya user)

	(export
		guard-environment)   # env → env' with what user code can name

	(import
		(owl core)
		(owl list)
		(owl list-extra)
		(owl ff)
		(owl eval env)
		(only (owl syscall) error)
		(only (ya sys) make-sys))

	(begin

		# numbers too: their fields are digits, and a malformed one only computes wrongly
		(define (open-type? t)
			(memq t (list type-tuple type-record type-int+ type-int- type-rational type-complex)))

		(define (open? x)
			(and (allocated? x)
				(let ((t (type x)))
					(or (eq? t type-pair) (open-type? t)))))

		# like the primitives, #false for objects they do not open
		(define (user-ref x pos)
			(if (open? x) (ref x pos) #false))

		(define (user-set x pos val)
			(if (open? x) (set x pos val) #false))

		(define (user-object->list x)
			(if (open? x)
				(object->list x)
				(error "not a pair, tuple, record or number:" x)))

		(define (user-listuple t n lst)
			(if (open-type? t)
				(listuple t n lst)
				(error "not a tuple, record or number type:" t)))

		(define (user-mkt t . fields)
			(user-listuple t (length fields) fields))

		# (bind x f) calls f with the fields of x; lets and tuple-case expand to it
		(define (user-bind x f)
			(let ((xs (user-object->list x)))
				(define (at n) (list-ref xs n))
				(case (length xs)
					((0) (f))
					((1) (f (at 0)))
					((2) (f (at 0) (at 1)))
					((3) (f (at 0) (at 1) (at 2)))
					((4) (f (at 0) (at 1) (at 2) (at 3)))
					((5) (f (at 0) (at 1) (at 2) (at 3) (at 4)))
					((6) (f (at 0) (at 1) (at 2) (at 3) (at 4) (at 5)))
					((7) (f (at 0) (at 1) (at 2) (at 3) (at 4) (at 5) (at 6)))
					((8) (f (at 0) (at 1) (at 2) (at 3) (at 4) (at 5) (at 6) (at 7)))
					(else (error "bind: implementation restriction, more than 8 fields:" x)))))

		(define replacements
			(list
				(cons 'ref user-ref)
				(cons 'set user-set)
				(cons 'listuple user-listuple)
				(cons 'mkt user-mkt)
				(cons 'bind user-bind)
				(cons 'object->list user-object->list)
				(cons 'tuple->list user-object->list)))

		(define dropped
			'(primops run set-ticker halt set-memory-limit get-memory-limit get-word-size
				make-sys sys sys-prim raw create-type bind-code mkt-code opcode-arity-ok?))

		# replaced or dropped wherever they are bound, under whatever name
		(define raw-values
			(list ref set listuple mkt bind object->list
				run set-ticker halt set-memory-limit get-memory-limit get-word-size
				make-sys sys sys-prim raw create-type bind-code mkt-code))

		(define (guard-environment env)
			(let ((none (list 'none)))
				(env-fold
					(λ (out name entry)
						(let ((val (env-get env name none)))
							(cond
								((assq name replacements) =>
									(λ (p) (env-set out name (cdr p))))
								((or (memq name dropped) (memq val raw-values))
									out)
								(else
									(env-put-raw out name entry)))))
					empty env)))))
