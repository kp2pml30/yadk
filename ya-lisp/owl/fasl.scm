#| doc
Data Serialization

This library implements serialization of objects to byte
lists, and parsing of the byte lists to corresponding
objects. The format is used internally for storing memory
images to disk. Files with .fasl suffix used in booting
up Owl are just fasl-encoded functions.

|#

# protocol
# 	<obj>	= 0 <type> <value>		-- immediate object
# 		= 1 <type> <size> <field> ...	-- allocated
# 		= 2 <type> <size> <byte>  ...	-- allocated, raw data
# 		= 3 <count> (<key field> <value field>) ... -- logical finite function, C data codec only
# 		= 4 <table> <index>		-- extern: object of an extern table, C extern codec only
# An extern table (fasl-table) numbers the objects of a root in a DFS post-order of their fields, a
# map once and walked by its entries in the content order below, a symbol not entered, and not an
# object of the tables it is made on; one that would tie by address is refused. It holds the BLAKE3
# of the walk's shape: headers, fields as immediates or positions (an earlier table's object by its
# table and number), bytes, symbols' names; or with a pin given, the BLAKE3 of the pin and the
# object count. The extern codec (fasl-encode-with) writes an object of the value in one of its
# tables as an extern, never copied, the first table's if several have it. It encodes procedures,
# and after the final 0 writes the BLAKE3 of the tables' shapes in order, which the decoding
# tables must match, then the BLAKE3 of the bytes before it.
# A nonempty map is 1 allocated record regardless of tree shape; the empty map is #false.
# Visit key/value pairs in content order, children before parents; the same map root gets a backref.
# Immediates sort before allocations, by type then value. Allocations sort by normalized type
# (all strings type 3, all maps type 24), then by content: strings by runes, symbols by name,
# bytevectors by bytes, maps by count and ordered pairs, others by size and fields recursively.
# Comparison nesting is bounded at 128. Equal-content keys sort by value. If both tie, the
# entry whose key, else value, was written earlier goes first, else the one with the lower key
# address: such a stream is still a correct encoding, but can differ between processes.
# The C decoder builds a fresh tree ordered by VM keys and rejects physical type-24/25 nodes.
# Boot images still use the Scheme codec and the original physical representation.
#
# 	<field>	= 0 <type> <val> -- immediate
# 		= <N> -- pointer to nth last object (see hack warning below)

(define-library (owl fasl)

   (export
      fasl-encode          # ; obj -> (byte ... 0)
      fasl-decode          # (byte ...) -> obj, input can be lazy
      decode-or            # (byte ...) fail → object | (fail reason)
      encode               # obj -> lazy (byte ... 0)
      objects-below        # obj -> (obj ...), all allocated objects below obj
      object-closure       # any -> ff of allocated objects reachable from it with link counts
      decode-stream        # ll failval → (ob ...) | (ob .. failval)
      sub-objects          # obj wanted? -> ((obj . n-occurrences) ...)
      )

   (import
      (owl core)
      (owl bytevector)
      (owl math)
      (owl ff)
      (owl symbol)
      (owl lazy)
      (only (owl syscall) error)
      (owl proof)
      (owl list)
      (owl rlist))

   (begin

      (define enodata #false) # reason to fail if out of data (progressive readers want this)

      #
      # Encoder
      #

      (define low7 #b1111111)

      (define (send-biggish-num num done)
         (if (< num 127)
            (cons (+ num 128) done)
            (send-biggish-num (>> num 7)
               (cons (+ 128 (band num low7)) done))))

      (define (send-number num tail)
         (if (< num 128)
            (cons num tail)
            (send-biggish-num (>> num 7)
               (cons (band num #b01111111) tail))))

      (define type-byte-of type)
         # (type-byte-of val)

      (define (enc-immediate val tail)
         (ilist 0 (type-byte-of val) (send-number (retype val type-fix+) tail)))

      (define (partial-object-closure seen obj)
         (cond
            ((immediate? obj) seen)
            ((get seen obj) =>
               (λ (n) (fupd seen obj (+ n 1))))
            (else
               (let ((seen (put seen obj 1)))
                  (if (raw? obj)
                     seen
                     (fold partial-object-closure seen
                        (object->list obj)))))))

      (define (sub-objects root pred)
         (ff->list
            (partial-object-closure empty root)))

      (define object-closure
         (H partial-object-closure empty))

      (define (objects-below obj)
         (ff-fold
            (λ (out obj _) (cons obj out))
            #n (object-closure obj)))

      (define (index-closure clos) # carry (fp . clos)
         (cdr
            (ff-fold
               (λ (fc val _)
                  (lets ((fp clos fc))
                     (cons (+ fp 1) (fupd clos val fp))))
               (cons 0 clos) clos)))

      (define (render-field clos pos)
         (λ (elem out)
            (if (immediate? elem)
               (enc-immediate elem out)
               (let ((target (get clos elem "bug")))
                  # hack warning: objects cannot refer to themselves and the
                  # heap is unidirectional, so pos - target > 0, so a 0 can
                  # be safely used as the immediate marker, and pointers can
                  # have the delta directly encoded as a natural, which always
                  # starts with a nonzero byte when the natural > 0
                  (send-number (- pos target) out)))))

      (define (render-fields out lst pos clos)
         (foldr (render-field clos pos) out lst))

      (define (copy-bytes out vec p)
         (if (eq? p -1)
            out
            (copy-bytes (cons (ref vec p) out) vec (- p 1))))

      # todo - pack type to this now that they fit 6 bits
      (define (encode-allocated clos)
         (λ (out val pos)
            (if (raw? val)
               (lets
                  # nuke padding bytes since the vm/decoder must fill these while loading
                  # (because different word size may require more/less padding)
                  ((t (fxand (type-byte-of val) #b11111))
                   (bs (sizeb val)))
                  (ilist 2 t
                     (send-number bs
                        (copy-bytes out val (- bs 1)))))
               (lets
                  ((t (type-byte-of val))
                   (s (object-size val)))
                  (ilist 1 t
                     (send-number (- s 1)
                        (render-fields out (object->list val) pos clos)))))))

      (define fasl-finale (list 0)) # stream end marker

      (define (encoder-output clos)
         (let ((enc (encode-allocated clos)))
            (let loop ((kvs (ff-iter clos)))
               (cond
                  ((null? kvs) fasl-finale)
                  ((pair? kvs)
                     (lets ((kv (car kvs)))
                        (enc (λ () (loop (cdr kvs))) (car kv) (cdr kv))))
                  (else (loop (kvs)))))))

      # obj → byte stream
      (define (encode obj)
         (if (allocated? obj)
            (encoder-output (index-closure (object-closure obj)))
            (enc-immediate obj #n)))

      (define (fasl-encode obj)
         (force-ll (encode obj)))

      #
      # Decoder
      #

      (define (grab ll fail)
         (cond
            ((null? ll) (fail enodata))
            ((pair? ll) (values (cdr ll) (car ll)))
            (else (grab (ll) fail))))

      (define (get-nat ll fail top)
         (lets ((ll b (grab ll fail)))
            (if (eq? 0 (fxand b 128)) # leaf case
               (values ll (bior (<< top 7) b))
               (get-nat ll fail (bior (<< top 7) (band b low7))))))

      (define (decode-immediate ll fail)
         (lets
            ((ll type (grab ll fail))
             (ll val  (get-nat ll fail 0)))
            (values ll (retype val type))))

      (define nan "not here") # eq?-unique

      (define (get-fields ll got size fail out)
         (if (eq? size 0)
            (values ll (reverse out))
            (lets ((ll fst (grab ll fail)))
               (if (eq? fst 0)
                  (lets ((ll val (decode-immediate ll fail)))
                     (get-fields ll got (- size 1) fail (cons val out)))
                  (lets
                     ((ll pos (get-nat (cons fst ll) fail 0)))
                     (if (eq? pos 0)
                        (fail "bad reference")
                        (let ((val (rget got (- pos 1) nan)))
                           (if (eq? val nan)
                              (fail "bad reference")
                              (get-fields ll got (- size 1) fail (cons val out))))))))))

      (define (get-bytes ll n fail out)
         (if (eq? n 0)
            (values ll out)
            (lets ((ll byte (grab ll fail)))
               (get-bytes ll (- n 1) fail (cons byte out)))))

      (define (ff-union a b)
         (ff-fold put b a))

      # → ll value | (fail reason)
      (define (decoder ll got fail)
         (cond
            ((null? ll)
               # no terminal 0, treat as a bug
               (fail "no terminal zero"))
            ((pair? ll)
               (lets ((kind ll ll))
                  (cond
                     ((eq? kind 1) # allocated, type SIZE
                        (lets
                           ((ll type (grab ll fail))
                            (ll size (get-nat ll fail 0))
                            (ll fields (get-fields ll got size fail #n))
                            (obj (listuple type size fields)))
                           # could just rcons obj to got, but some thigns are special when
                           # doing just partial heap transfers
                           (cond
                              ((symbol? obj)
                               # symbols must be (re)interned. they are only valid up to equalit within the fasl.
                               (decoder ll
                                  (rcons
                                     (string->symbol (symbol->string obj))
                                     got)
                                  fail))
                              # ((ff? obj)
                              #   ;; WARNING: not safe if obj is invalid
                              #   (ff-bind obj
                              #      (λ (l k v r)
                              #         (decoder ll
                              #            (rcons (ff-union l (put r k v)) got)
                              #            fail))))
                              (else
                                 (decoder ll (rcons obj got) fail)))))
                     ((eq? kind 2) # raw, type SIZE byte ...
                        (lets
                           ((ll type (grab ll fail))
                            (ll size (get-nat ll fail 0))
                            (foo (if (> size 65535) (fail "bad raw object size")))
                            (ll rbytes (get-bytes ll size fail #n))
                            (obj (raw (reverse rbytes) type)))
                           (decoder ll (rcons obj got) fail)))
                     ((eq? kind 0) # fasl stream end marker
                        # object done
                        (values ll (rget got 0 #f)))
                     ((eq? (band kind 3) 3) # shortcut allocated
                        (lets
                           ((type (>> kind 2))
                            (ll size (get-nat ll fail 0))
                            (foo (if (> size 65535) (fail "bad raw object size")))
                            (ll rbytes (get-bytes ll size fail #n))
                            (obj (raw (reverse rbytes) type)))
                           (decoder ll (rcons obj got) fail)))
                     (else
                        (fail (list "unknown object tag: " kind))))))
            (else
               (decoder (ll) got fail))))

      (define (decode-or ll err) # -> ll obj | #n (err why)
         (call/cc2 # setjmp2000
            (λ (ret)
               (lets ((fail (B (H ret #n) err)))
                  (cond
                     ((null? ll) (fail enodata))
                     ((pair? ll)
                        # a leading 0 is special and means the stream has no allocated objects, just one immediate one
                        (if (eq? (car ll) 0)
                           (decode-immediate (cdr ll) fail)
                           (decoder ll rnull fail)))
                     (else (decode-or (ll) err)))))))

      # decode a full (possibly lazy) list of data, and succeed only if it exactly matches a fasl-encoded object

      (define failed "fail") # a unique object

      # ll fail → val | fail
      (define (decode ll fail-val)
         (lets ((ll ob (decode-or ll (λ (why) failed))))
            (cond
               ((eq? ob failed) fail-val)
               ((null? (force-ll ll)) ob)
               (else fail-val))))

      # byte-stream → (ob ...) | (ob ... err)
      (define (decode-stream ll err)
         (cond
            ((pair? ll)
               (lets ((ll ob (decode-or ll (λ (why) failed))))
                  (if (eq? ob failed)
                     (list err)
                     (pair ob (decode-stream ll err)))))
            ((null? ll) ll)
            (else (decode-stream (ll) err))))

      (define fasl-decode decode)

      (example
         (fasl-decode '() 'x) = 'x
         (fasl-decode (fasl-encode 42) 'x) = 42
         (fasl-decode (fasl-encode '(1 2)) 'x) = '(1 2)
         (fasl-encode 42) = '(0 0 42)
         (fasl-encode 1/4+i) = '(1 42 2 0 0 1 0 0 4 1 43 2 1 0 0 1 0)
         (fasl-decode '(0 0 0 0) 'bad) = 'bad
         ((fasl-decode (fasl-encode prime?) 'bad) 13337) = #true
         # (eq? 'foo (fasl-decode (fasl-encode 'foo) #false)) = #false
         )
))
