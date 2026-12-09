#| doc
Program Serialization

This library writes the next image: a FASL-encoded entry function, which the VM
loads from a file or embeds at build time.
|#

(define-library (owl compile)

   (export
      write-image)   # entry path → bool

   (import
      (owl core)
      (owl fasl)
      (owl list)
      (owl ff)
      (owl symbol)
      (owl lazy)
      (owl function)
      (owl string)
      (owl io)
      (owl port)
      (only (owl bytevector) list->bytevector)
      (only (owl unicode) utf8-decode))

   (begin

      (define (symbols-of node)
         (ff-fold
            (λ (out object count)
               (if (symbol? object)
                  (cons object out)
                  out))
            #n
            (object-closure node)))

      # → ((bytecode . bytecode) ...)
      (define (codes-of obj)
         (map (λ (x) (cons x x))
            (keep bytecode? (objects-below obj))))

      # str -> str', keeping the original when it is not UTF-8
      (define (utf8-decode-string str)
         (let ((cps (utf8-decode (lfoldr cons #n (str-iterr str)))))
            (if cps
               (list->string cps)
               (begin
                  (print-to stderr "warning: bad UTF-8 in command line argument")
                  str))))

      # entry: (sym ...) → ((code . code) ...) → (arg ...) → status
      (define (write-image entry path)
         (lets
            ((entry (entry (symbols-of entry)))
             (entry (entry (codes-of entry)))
             (entry
               (λ (args)
                  (entry (map utf8-decode-string (if (list? args) args (mem-strings args)))))))
            (or (write-file path (list->bytevector (fasl-encode entry)))
               (begin
                  (print-to stderr "cannot write " path)
                  #false))))))
