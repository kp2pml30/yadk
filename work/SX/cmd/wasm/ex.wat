;; The octet example (ya-elab/tests/sx/data/mods/ex.sxv) as WebAssembly text; wasmcc-check.sh assembles it
(module
  (memory 1)
  (data (i32.const 0) "\00\01")
  (func (export "main") (param i32) (result i32)
    i32.const 0
    i32.const 683
    i32.store8
    i32.const 0
    i32.load8_u
    i32.const 171
    i32.sub
    i32.load8_u offset=65535
    i32.load8_u offset=1
    i32.const 1
    i32.sub
    i32.load8_u offset=65535))
