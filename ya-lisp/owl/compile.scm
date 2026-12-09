#| doc
Program Serialization

This library writes programs in formats required from the compiler. Programs
can currently be written as FASL-encoded bytecode for use in the VM, or a mixture
of C and FASL when compiling to C.
|#

(define-library (owl compile)

   (export
      make-compiler)   # ((make-compiler extra-insts) entry opts native)

   (import
      (owl core)
      (owl fasl)
      (owl list)
      (owl ff)
      (owl symbol)
      (owl bytevector)
      (owl equal)
      (owl function)
      (owl list-extra)
      (owl string)
      (owl io)
      (owl port)
      (owl math)
      (owl render)
      (owl lazy)
      (only (owl fasl) objects-below)
      (owl eval cgen)
      (only (owl syscall) error)
      (only (owl unicode) utf8-decode))

   (begin

      # the entry gets the symbols it holds to intern them

      (define (symbols-of node)
         (ff-fold
            (lambda (out object count)
               (if (symbol? object)
                  (cons object out)
                  out))
            '()
            (object-closure node)))

      (define rts-source
         (let ((bytes (read-file "c/_vm.c")))
            (if bytes
               (list->bytevector bytes)
               (error "cannot read c/_vm.c"))))

      # str -> str' | #false
      (define (utf8-decode-string str)
         (let ((cps (utf8-decode (lfoldr cons '() (str-iterr str)))))
            (if cps
               (list->string cps)
               (begin
                  (print-to stderr "warning: bad UTF-8 in command line argument")
                  # return the string although it has broken data. this allows
                  # paths with broken (or intentional) funny encodings to be
                  # passed as command line arguments.
                  str))))

      (define (with-decoded-args prog)
         (λ (vm-args)
            (prog
               (map utf8-decode-string vm-args))))

      (define (width x)
         (cond
            ((< x 10) 2)
            ((< x 100) 3)
            (else 4)))

      (define (render-byte-array bytes pos)
         (cond
            ((> pos 75)
               (cons 10
                  (render-byte-array bytes 0)))
            ((null? (cdr bytes))
               (render (car bytes) #n))
            (else
               (let ((this (car bytes)))
                  (render this
                     (cons 44
                        (render-byte-array (cdr bytes) (+ pos (width this)))))))))

      (define (render-native-ops nops)
         (runes->string
            (foldr render #n
               (ff-fold
                  (λ (tl func info)
                     (lets ((opcode new-func c-code <- info))
                        # render code if there (shared users do not have it)
                        (if c-code
                           # all of these end to an implicit goto apply
                           (ilist "   case " opcode ":\n" c-code "     break;\n" tl)
                           tl)))
                  #n nops))))


      # nodes = ((func . #(opcode warpper src)) ...)

      # obj → (ff of #[bytecode] → #(native-opcode native-using-bytecode c-fragment|#false))
      (define (choose-native-ops entry extras)
         (let ((all (objects-below entry)))
            (if (null? all)
               (begin
                  # (print " - no native instructions selected")
                  (list->ff all))
               (let loop ((code 0) (obs all) (out #n)) # <- can start at 0 after cleaning up the old code
                  (cond
                     ((null? obs)
                        (list->ff out))
                     ((= code 65536)
                        # would need a larger wrappers, but will not likely be necessary
                        # could be added as (+ (<< 1 6) 0) -> read 4 bytes
                        (error "too many native opcodes."
                           "report this as an issue if this happens for a real program."))
                     ((compile-to-c (car obs) extras) =>
                        (λ (src)
                           (lets
                              ((wrapper (raw (list 0 (>> code 8) (band code 255)) type-bytecode)))
                              (loop (+ code 1) (cdr obs)
                                 (cons (cons (car obs) (prod code wrapper src)) out)))))
                     (else
                        (loop code (cdr obs) out)))))))

      # obj -> fixnum|#false
      (define (extended-opcode obj)
         (if (and (bytecode? obj) (eq? 0 (ref obj 0)))
            (+ (<< (ref obj 1) 8) (ref obj 2))
            #false))

      (define (show-func val)
         (cons 'bytecode (bytevector->list val)))

      # native-ops → (obj → obj')
      (define (make-native-cook native-ops extras)
         (λ (obj)
            (cond
               # if chosen to be a macro instruction in the new vm, replace with new bytecode calling it
               # write a reference to the wrapper function instead of the original bytecode
               ((get native-ops obj #false) =>
                  (lambda (info)
                     (lets ((op func c <- info)) func)))
               # if this is a macro instruction in the current system, convert back
               # to vanilla bytecode, or the target machine won't understand this
               ((extended-opcode obj) =>
                  (λ (opcode)
                     # (print " * mapping superinstruction back to to bytecode: " opcode)
                     (or (get extras opcode #false)
                        (error "could not find bytecode for opcode " opcode))))
               (else obj))))

      # make a ff of opcode → original-bytecode. for example the repl
      # needs to know what the plain bytecode of each compiled version is in
      # order to for example build a new vm with possibly other set of native ops.

      (define (clone-code bc extras) # clone to not be eq? with the ones being compiled
         (cond
            ((extended-opcode bc) =>
               # the opcodes must be described with vanilla bytecode
               # this does not belong here...
               (λ (opcode)
                  (let ((original (get extras opcode #false)))
                     (if original
                        (clone-code original extras)
                        (error "bug: no original code found for superinstruction " opcode)))))
            (else
               (let ((bytes (bytevector->list bc)))
                  (if (eq? (cadr bytes) 0)
                     (error "bug: vm speciazation instruction probably referencing code from current vm: " bytes))
                  (raw bytes type-bytecode))))) # <- reallocate it

      (define (original-sources native-ops extras)
         (ff-fold
            (λ (sources bytecode info)
               (lets ((opcode wrapper c-code <- info))
                  (put sources opcode
                     (clone-code bytecode extras))))
            empty native-ops))

      # _ → ((bytecode . bytecode) ...)
      (define (codes-of obj)
         (map (lambda (x) (cons x x))
            (keep bytecode?
               (objects-below obj))))

      (define (match-suffix? rev suffix)
         (let loop ((rev rev) (suf (reverse (string->list suffix))))
            (cond
               ((null? suf) #true)
               ((null? rev) #false)
               ((eq? (car rev) (car suf)) (loop (cdr rev) (cdr suf)))
               (else #false))))

      # "x.c" → c, "x.fasl" → fasl, else #false
      (define (output-format path)
         (let ((rev (reverse (string->list path))))
            (cond
               ((match-suffix? rev ".c") 'c)
               ((match-suffix? rev ".fasl") 'fasl)
               (else #false))))

      (define (with-args prog)
         (λ (argv)
            (prog (mem-strings argv))))

      # opts: output path, want-symbols, want-codes, want-native-ops → bool
      (define (make-compiler extras)
         (λ (entry opts native)
            (lets
               ((path (get opts 'output #false))
                (format (and path (output-format path)))

                (entry # pass symbols to entry if requested (repls need this)
                  (if (get opts 'want-symbols #false)
                     (entry (symbols-of entry))
                     entry))

                (entry # pass code vectors to entry if requested (repls need this)
                  (if (get opts 'want-codes #false)
                     (entry (codes-of entry)) # <- gets ((code . code) ...), removable?
                     entry))

                (native-ops # choose which bytecode vectors to add as extended vm instructions
                  (choose-native-ops native extras))

                (entry # possibly tell the entry function about extended opcodes
                  (if (get opts 'want-native-ops #false)
                     # entry is actually ((ff of extended-opcode → vanilla-bytecode) → entry)
                     (entry (original-sources native-ops extras))
                     entry))

                (entry (with-args (with-decoded-args entry)))

                (native-cook # make a function to possibly rewrite bytecode during save (usually to native code wrappers)
                   (make-native-cook native-ops extras))

                (bytes # encode the resulting object for saving in some form
                  (fasl-encode-cooked entry native-cook))

                (port (and format (open-output-file path))))
               (cond
                  ((not format)
                     (print-to stderr "output must be a .c or a .fasl file, not " path)
                     #false)
                  ((not port)
                     (print-to stderr "cannot open " path " for writing")
                     #false)
                  ((eq? format 'fasl)
                     (and (write-bytes port bytes) (close-port port)))
                  (else
                     (and
                        (write-bytes port # output fasl-encoded heap as an array
                           (append
                              (string->bytes "static const unsigned char heap[] = {")
                              (render-byte-array bytes 24)))
                        (write-bytes port (string->bytes "};\n"))
                        # dump ovm.c and replace /*AUTOGENERATED INSTRUCTIONS*/ with new native ops (if any)
                        (write-bytes port
                           (string->bytes
                              (str-replace
                                 (list->string (bytevector->list rts-source))
                                 "/*AUTOGENERATED INSTRUCTIONS*/"
                                 (render-native-ops native-ops))))
                        (close-port port)))))))))
