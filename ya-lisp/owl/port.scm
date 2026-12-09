(define-library (owl port)
   (export
      port?
      fd->port
      port->fd
      stdin
      stdout
      stderr
      stdio-port?)

   (import
      (owl core)
      (only (owl list) memq))

   (begin

      (define (port? x) (eq? (type x) type-port))
      (define (fd->port fd) (retype fd type-port))
      (define (port->fd port) (retype port type-fix+))

      (define stdin (fd->port 0))
      (define stdout (fd->port 1))
      (define stderr (fd->port 2))

      (define stdio-port? (C memq (list stdin stdout stderr)))
))
