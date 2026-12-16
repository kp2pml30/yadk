# The result cache of units (core main). The key of a unit's entry covers what can change its result:
# - the run's options: the image and the binary (the VM, the C store, the compiler, ya-lisp's
#   libraries), the key of (core elab)'s library, so of all it imports, --store, --fuel, --param and
#   the format of the output
# - the unit's library: its source, and per library it imports that library's identity: of a unit's
#   library its interface, the skeleton of its source (core source) with the identities of its own
#   imports, else its key, which covers its source and those of its whole import closure. A unit whose
#   source has no skeleton is its library's key, for itself and for its importers
# - the interfaces of the units it imports, and the contents of the frozen files

(define-library (core cache)
	(import (owl toplevel) (ya sys) (ya hash) (ya cache) (only (ya fasl) fasl-encode fasl-decode-or)
		(core imports) (core source)
		(only (mm0 lex) empty-atoms) (only (mm0 load) normalize-path load-file empty-cache) (only (mm0 env) env-files))
	(export unit-keys read-entry write-entry)
	(begin
		# of what (core main) has to do with a result: what a job runs a unit on, and what an entry holds
		(define results-version 2)

		(define (read-entry cache key)
			(let ((v (cache-lookup cache key #f)))
				(and (list? v) (= (length v) 3) (equal? key (car v))
					(list? (caddr v)) (all bytevector? (caddr v))
					(equal? (cadr v) (blake3 (caddr v))) (fasl-decode-or (caddr v) #f))))

		(define (write-entry cache key value)
			(let ((blob (fasl-encode value))) (cache-store cache key (list key (blake3 blob) blob))))

		(define (file-hash fs path)
			(let ((bytes (read-file-chunks fs path))) (and bytes (blake3 bytes))))

		(define (frozen-key fs base x)
			(define (at path) (normalize-path (string-append base "/" path)))
			(let ((mmu (file-hash fs (at (cadr x)))) (mm0 (caddr x)))
				(and mmu (if (not mm0) mmu
					(lets ((loaded cache atoms (load-file fs empty-cache empty-atoms (at mm0))))
						(and (pair? loaded)
							(let ((ds (map (λ (p) (file-hash fs (symbol->string p))) (env-files (car loaded)))))
								(and (all bytevector? ds) (cons mmu ds)))))))))

		(define (digest x) (blake3 (fasl-encode x)))

		# an ff of library key → (OWN . INTERFACE), what stands for a library loaded from a file in the
		# key of its unit and in those of its importers
		(define (library-identities sys cache)
			(define fs (sys-fs sys))
			(define files (fold (λ (ff x) (put ff (string->symbol (car x)) x)) empty (sys-library-sources sys)))
			(define exports-F (fold (λ (ff x) (if (string? (cdr x)) (put ff (string->symbol (cdr x)) #t) ff)) empty (sys-export-keys sys 'F)))
			(define reader (assq unit-skeleton (sys-export-keys sys 'unit-skeleton)))
			# the hash of the skeleton of the file of x, read again only when the cache does not have it;
			# a file changed since it was loaded has none
			(define (skeleton-hash x imported)
				(lets ((hash (list-ref x 3)) (key (and reader (cache-key "elab/source" 1 (list (cdr reader) hash imported))))
						(old (and key (read-entry cache key))))
					(if (pair? old)
						(car old)
						(let ((bytes (read-file fs (caddr x))))
							(and bytes (equal? (blake3 bytes) hash)
								(lets ((skeleton (unit-skeleton (source-forms bytes) imported)) (h (and skeleton (digest skeleton))))
									(if key (write-entry cache key (list h)))
									h))))))
			(define (visit memo key)
				(lets ((k (string->symbol key)) (x (get files k #f)))
					(cond
						((get memo k #f) memo)
						((not x) (put memo k (cons key key)))
						(else
							(lets ((imports (list-ref x 4))
									(memo (fold (λ (memo i) (if (string? (cadr i)) (visit memo (cadr i)) memo)) memo imports))
									(ids (map (λ (i) (if (string? (cadr i)) (cdr (get memo (string->symbol (cadr i)) #f)) (cadr i))) imports))
									(imported
										(filter symbol?
											(map (λ (i) (and (string? (cadr i)) (get exports-F (string->symbol (cadr i)) #f) (bound-name (car i) 'F))) imports)))
									(skeleton
										(and (get exports-F k #f)
											(not (any (λ (i) (or (caddr i) (binds-form? (car i) (not (string? (cadr i)))))) imports))
											(skeleton-hash x imported))))
								(put memo k
									(if skeleton
										(cons (digest (list 'own (list-ref x 3) ids)) (digest (list 'interface skeleton ids)))
										(cons key key))))))))
			(ff-fold (λ (memo k _) (visit memo (symbol->string k))) empty files))

		# an ff of the index of each unit of table (core main) → its key, or unknown
		(define (unit-keys sys cache base table imports options)
			(define fs (sys-fs sys))
			(define libraries (library-identities sys cache))
			(define (identity key)
				(if (string? key) (get libraries (string->symbol key) (cons key key)) (and key (cons key key))))
			# index → (KEY . INTERFACE-KEY)
			(define (visit memo i)
				(if (get memo i #f) memo
					(lets ((u (get table i #f)) (ds (imports u)) (memo (fold visit memo ds))
							(deps (map (λ (j) (cdr (get memo j '(unknown . unknown)))) ds))
							(frozen (map (λ (x) (frozen-key fs base x)) (filter (λ (x) (eq? (car x) 'frozen)) (caddr u))))
							(id (identity (cadr u))))
						(put memo i
							(if (and id (all string? deps) (not (any not frozen)))
								(cons (cache-key "elab/unit" results-version (list options (car u) (car id) deps frozen))
									(cache-key "elab/interface" results-version (list (car u) (cdr id) deps frozen)))
								'(unknown . unknown))))))
			(ff-map (λ (i keys) (car keys)) (ff-fold (λ (memo i _) (visit memo i)) empty table)))))
