#| doc
Byte Vectors

Byte vectors are vectors holding only numbers in the range 0-255. They are
internally represented as chunks of memory in the garbage collected heap.
Typical use cases for them is packing data for an operating system call, or
receiving data from an external source.

Vectors and byte vectors differ from Scheme in that they are not disjoint
types. Regular vectors can be, or can contain, byte vectors if the content
happens to fit in the range representable by bytes. This makes it possible
to use a more compact representation of data where possible. Representation
changes to regular vectors where necessary, much like numbers are converted
from fixnums to bignums where the values would no longer be representable
by fixnums.

|#

(define-library (owl bytevector)
   (export
      bytevector
      bytevector?
      bytevector-length
      bytevector-u8-ref
      bytevector-uint-le  # unsigned integer, width in bytes (0..8) → bytevector
      bytevector-append
      bytevector-concatenate
      bytevector-concatenate->list
      bytevector-copy
      bytevector->list
      list->bytevector
      bytevector-max-length
      bytes-compare)      # a b of bytes, as bytevectors or strings → #false if a sorts first, 0 if equal, else 1

   (import
      (owl core)
      (only (owl syscall) error))

   (begin

      (define bytevector-max-length 16777215) # MAXPAYL in c/ovm.h

      # by their bytes, unsigned, a proper prefix first
      (define (bytes-compare a b)
         (if (and (sizeb a) (sizeb b))
            (sys-prim 17 a b #f)
            (error "bytes-compare: not bytes:" (list a b))))

      (define (list->bytevector lst)
         (or (raw lst type-bytevector)
            (error "not a list of at most 16777215 bytes")))

      (define (bytevector . lst)
         (list->bytevector lst))

      (define (bytevector-uint-le n width)
         (ext "bytevector-uint-le" n width #f))

      (define (bytevector? obj)
         (eq? (type obj) type-bytevector))

      (define bytevector-length sizeb)

      # the raw primitives also take apart closures and code
      (define (check vec)
         (if (bytevector? vec)
            vec
            (error "not a bytevector:" vec)))

      (define (bytevector-u8-ref vec pos)
         (ref (check vec) pos))

      (define (copy->list vec top end tail)
         (if (lesser? top end)
            (lets ((end _ (fx- end 1)))
               (copy->list vec top end (cons (ref vec end) tail)))
            tail))

      (define (bytevector-copy->list vec top end tail)
         (copy->list (check vec) top end tail))

      (define (bytevector-concatenate->list lst)
         (if (null? lst)
            lst
            (lets ((vec lst lst))
               (bytevector-copy->list vec 0 (sizeb vec) (bytevector-concatenate->list lst)))))

      (define (bytevector-concatenate lst)
         (ext "bytevector-join" lst #f #f))

      (define (bytevector-append . lst)
         (bytevector-concatenate lst))

      (define bytevector-copy
         (case-lambda
            ((vec)
               vec)
            ((vec top)
               (list->bytevector (bytevector-copy->list vec top (sizeb vec) #n)))
            ((vec top end)
               (list->bytevector (bytevector-copy->list vec top end #n)))))

      (define (bytevector->list . lst)
         (bytevector-concatenate->list lst))
))
