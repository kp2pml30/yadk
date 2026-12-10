(define-library (ya cache)
   (export make-cache make-cached)
   (import (owl core) (owl list) (owl math) (owl string) (owl function)
           (only (owl syscall) error) (ya sys) (ya hash) (ya fasl))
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

      (define (make-cached cache prefix version f)
         (if (not (prefix? prefix)) (error "invalid cache prefix" prefix)
            (let ((image (image-hash)) (base (string-append (cdr cache) "/" prefix "/"))
                  (fs (car cache)) (miss (list 'miss)))
               (lambda args
                  (lets ((h (hash32 (blake3 (fasl-encode (list image (fasl-format) prefix version args)))))
                         (path (string-append base (substring h 0 2) "/" (substring h 2 4) "/" (substring h 4 52)))
                         (blob (read-file-chunks fs path))
                         (value (if blob (fasl-decode-or blob miss) miss)))
                     (if (eq? value miss)
                        (let ((result (apply f args)))
                           (write-file-atomic fs path (fasl-encode result))
                           result)
                        value))))))))
