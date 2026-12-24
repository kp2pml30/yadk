(define-library (ya cache)
   (export make-cache make-cached cache-key cache-lookup cache-file cache-store cache-hold cache-sweep)
   (import (owl core) (owl list) (owl math) (owl string) (owl function)
           (only (owl list-extra) length) (only (owl io) hold-cache sweep-cache read-cache-file getenv) (only (owl syscall) error) (ya sys) (ya hash) (ya fasl))
   (begin
      (define (make-cache fs dir)
         (if (and (fs? fs) (string? dir)) (cons fs dir)
            (error "invalid cache directory or fs" dir)))

      (define (prefix? s)
         (and (string? s)
            (let loop ((xs (string->list s)) (word? #false))
               (if (null? xs) word?
                  (let ((c (car xs)))
                     (cond
                        ((or (and (<= 48 c) (<= c 57)) (and (<= 65 c) (<= c 90))
                             (and (<= 97 c) (<= c 122))) (loop (cdr xs) #true))
                        ((and word? (or (= c 45) (= c 47))) (loop (cdr xs) #false))
                        (else #false)))))))

      (define (cache-key prefix version args)
         (if (not (prefix? prefix)) (error "invalid cache prefix" prefix)
            (let ((h (hash32 (blake3 (fasl-encode (list (image-hash) (fasl-format) prefix version args))))))
               (string-append prefix "/" (substring h 0 2) "/" (substring h 2 4) "/" (substring h 4 52)))))

      (define (cache-lookup cache key miss)
         (if (not (fs? (car cache))) (error "cache-lookup: no fs" cache)
            (let ((blob (read-cache-file (string-append (cdr cache) "/" key))))
               (if blob (fasl-decode-or blob miss) miss))))

      # what cache-store writes, (PATH BYTEVECTOR ...)
      (define (cache-file cache key value)
         (cons (string-append (cdr cache) "/" key) (fasl-encode value)))

      (define (cache-store cache key value)
         (let ((file (cache-file cache key value)))
            (write-file-atomic (car cache) (car file) (cdr file))))

      # the entries of namespace, a list of path components, that this process uses are kept by the sweeps of
      # others, until its own or its end
      (define (cache-hold cache namespace)
         (if (not (fs? (car cache))) (error "cache-hold: no fs" cache)
            (hold-cache (fold (lambda (path part) (string-append path "/" part)) (cdr cache) namespace))))

      # limit-env is the environment variable with the limit in MiB; without, default, #false for a share of the disk
      (define (cache-sweep cache namespaces limit-env default)
         (if (not (fs? (car cache))) (error "cache-sweep: no fs" cache)
            (let ((xs (string->list (or (getenv limit-env) ""))))
               (sweep-cache (cdr cache) namespaces
                  (if (and (pair? xs) (< (length xs) 9) (every (lambda (x) (and (<= 48 x) (<= x 57))) xs))
                     (fold (lambda (n x) (+ (* n 10) (- x 48))) 0 xs) default)))))

      (define (make-cached cache prefix version f)
         (let ((miss (list 'miss)))
            (lambda args
               (lets ((key (cache-key prefix version args)) (value (cache-lookup cache key miss)))
                  (if (eq? value miss)
                     (let ((result (apply f args))) (cache-store cache key result) result)
                     value)))))))
