#| doc
Default Toplevel

Values exported in this library are available in a program without imports. The form
(exports ...) allows exporting all values exported by another library.
|#

(define-library (owl toplevel)

   (export
      (exports (owl boolean))
      (exports (owl bytevector))
      (exports (owl core))
      (exports (owl digest))
      (exports (owl equal))
      (exports (owl ff))
      (exports (owl function))
      (exports (owl json))
      (exports (owl lazy))
      (exports (owl list))
      (exports (owl list-extra))
      (exports (owl math extra))
      (exports (owl math))
      (exports (owl random))
      (exports (owl regex))
      (exports (owl render))
      (exports (owl rlist))
      (exports (owl sort))
      (exports (owl string))
      (exports (owl symbol))
      (exports (owl syntax-rules))
      (exports (owl tuple))
      (exports (owl vector))
      (exports (ya sys))

      error
      lets/cc
      read
      read-ll
      ref
      (exports (scheme base))
      (exports (scheme cxr)))

   (import
      (owl core)
      (owl boolean)
      (owl list)
      (owl alist)
      (owl rlist)
      (owl list-extra)
      (owl tuple)
      (owl ff)
      (owl lazy)
      (owl math extra)
      (owl string)
      (owl symbol)
      (owl sort)
      (owl function)
      (owl bytevector)
      (owl vector)
      (owl equal)
      (owl random)
      (owl regex)
      (owl render)
      (owl json)
      (owl math)
      (owl digest)
      (owl syntax-rules)
      (only (owl syscall) error)
      (only (owl sexp) read read-ll)
      (scheme base)
      (scheme cxr)
      (ya sys)

      # just pull into the image
      (scheme case-lambda)
      (scheme complex)))
