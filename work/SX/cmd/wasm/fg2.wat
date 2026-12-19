;; ya-elab/tests/sx/data/prem/fg2.sxv (R3.1.3's `fg2_mod`) as WebAssembly text: 2 functions, no data
(module
  (memory 1)
  (func (param i32) (result i32)
    i32.const 1
    call 1
    i32.load8_u
    i32.load8_u offset=65535)
  (func (param i32) (result i32)
    i32.const 0
    i32.const 1
    i32.store8
    i32.const 0))
