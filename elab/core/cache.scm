# The keys of units in the result cache (core main). A unit's covers what can change its result:
# - the run's options: what makes a result (core job), by the key of its library, so of all it imports
#   ((core elab), (core entry)); the binary, which is the VM, the C store and the image with the
#   compiler and ya-lisp's libraries; --store, --fuel, --param and the format of the output
# - the unit's library: its source, and per library it imports that library's identity: of a unit's
#   library its interface, the skeleton of its source (core source) with the identities of its own
#   imports, else its key, which covers its source and those of its whole import closure. A unit whose
#   source has no skeleton is its library's key, for itself and for its importers
# - the interfaces of the units it imports, and the contents of the frozen files
# The key of a unit's kept theorems is without the unit's library: for that each theorem has its chain (core job)
# No version is here: code that comes to make another result or entry is in a key, and a change of what
# a key covers makes other keys

(define-library (core cache)
	(import (owl toplevel) (ya sys) (ya hash) (ya cache) (only (ya fasl) fasl-encode) (only (ya par) par-map)
		(core source) (core entry)
		(only (mm0 lex) empty-atoms) (only (mm0 load) normalize-path load-file empty-cache) (only (mm0 env) env-files))
	(export unit-keys)
	(begin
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

		# an ff of the key of each library of files that may have a skeleton → the skeleton's hash or
		# #false. Those the cache does not have are made in jobs. Their keys are of (core source) and, as
		# any key, of the image, which has the reader
		(define (skeletons sys cache files exports-F)
			(define fs (sys-fs sys))
			(define (library-key name value) (let ((x (assq value (sys-export-keys sys name)))) (and x (cdr x))))
			(define build (list (library-key 'skeleton-hash skeleton-hash) (library-key 'read-entry read-entry)))
			(lets ((todo
						(filter (λ (x) (and (get exports-F (string->symbol (car x)) #f)
								(not (any (λ (i) (or (caddr i) (binds-form? (car i) (not (string? (cadr i)))))) (list-ref x 4)))))
							files))
					# (LIBRARY-KEY ENTRY-KEY PATH HASH . IMPORTED), imported the names of the Fs it imports
					(todo
						(map
							(λ (x)
								(lets ((hash (list-ref x 3))
										(imported
											(filter symbol?
												(map (λ (i) (and (string? (cadr i)) (get exports-F (string->symbol (cadr i)) #f) (bound-name (car i) 'F))) (list-ref x 4)))))
									(ilist (string->symbol (car x)) (and (all self build) (cache-key "elab/source" 2 (list build hash imported))) (caddr x) hash imported)))
							todo))
					(found (map (λ (x) (and (cadr x) (read-entry cache (cadr x)))) todo))
					(done (fold (λ (ff xv) (if (pair? (cdr xv)) (put ff (car (car xv)) (cadr xv)) ff)) empty (zip cons todo found)))
					# a file changed since it was loaded has none
					(new
						(filter cdr
							(map (λ (xv) (let ((x (car xv))) (cons x (and (not (pair? (cdr xv))) (let ((bytes (read-file fs (caddr x)))) (and bytes (equal? (blake3 bytes) (cadddr x)) bytes))))))
								(zip cons todo found))))
					(jobs (map (λ (xb) (cons (cdr xb) (list-tail (car xb) 4))) new))
					(hashes ((if (and (pair? jobs) (pair? (cdr jobs))) par-map map) (λ (x) (skeleton-hash (car x) (cdr x))) jobs)))
				(fold
					(λ (ff xh)
						(let ((x (car xh)))
							(if (cadr x) (write-entry cache (cadr x) (list (cdr xh))))
							(put ff (car x) (cdr xh))))
					done (zip cons (map car new) hashes))))

		# an ff of library key → (OWN . INTERFACE), what stands for a library loaded from a file in the
		# key of its unit and in those of its importers
		(define (library-identities sys cache)
			(define sources (sys-library-sources sys))
			(define files (fold (λ (ff x) (put ff (string->symbol (car x)) x)) empty sources))
			(define exports-F (fold (λ (ff x) (if (string? (cdr x)) (put ff (string->symbol (cdr x)) #t) ff)) empty (sys-export-keys sys 'F)))
			(define hashes (skeletons sys cache sources exports-F))
			(define (visit memo key)
				(lets ((k (string->symbol key)) (x (get files k #f)))
					(cond
						((get memo k #f) memo)
						((not x) (put memo k (cons key key)))
						(else
							(lets ((imports (list-ref x 4))
									(memo (fold (λ (memo i) (if (string? (cadr i)) (visit memo (cadr i)) memo)) memo imports))
									(ids (map (λ (i) (if (string? (cadr i)) (cdr (get memo (string->symbol (cadr i)) #f)) (cadr i))) imports))
									(skeleton (get hashes k #f)))
								(put memo k
									(if skeleton
										(cons (digest (list 'own (list-ref x 3) ids)) (digest (list 'interface skeleton ids)))
										(cons key key))))))))
			(ff-fold (λ (memo k _) (visit memo (symbol->string k))) empty files))

		# an ff of the index of each unit of table (core job) → (KEY . THEOREMS), or 2 times unknown. THEOREMS is
		# the key of the theorems kept of it: as KEY, but without the unit's own source
		(define (unit-keys sys cache base table imports options)
			(define fs (sys-fs sys))
			(define libraries (library-identities sys cache))
			(define (identity key)
				(if (string? key) (get libraries (string->symbol key) (cons key key)) (and key (cons key key))))
			# index → (KEY . INTERFACE-KEY)
			(define (visit memo i)
				(if (get memo i #f) memo
					(lets ((u (get table i #f)) (ds (imports u)) (memo (fold visit memo ds))
							(deps (map (λ (j) (cdr (get memo j '(#f . unknown)))) ds))
							(frozen (map (λ (x) (frozen-key fs base x)) (filter (λ (x) (eq? (car x) 'frozen)) (caddr u))))
							(id (identity (cadr u))))
						(put memo i
							(if (and id (all string? deps) (not (any not frozen)))
								(cons
									(cons (cache-key "elab/unit" 1 (list options (car u) (car id) deps frozen))
										(cache-key "elab/kept" 1 (list options (car u) deps frozen)))
									(cache-key "elab/interface" 1 (list (car u) (cdr id) deps frozen)))
								'((unknown . unknown) . unknown))))))
			(ff-map (λ (i keys) (car keys)) (ff-fold (λ (memo i _) (visit memo i)) empty table)))))
