;; ya-elab/tests/sx/data/prem/flow.sxv as WebAssembly text: blocks, loops, branches and calls
(module
  (memory 1)
  (data (i32.const 0) "\09")
  (func (param i32) (result i32) (local i64)
    (block (result i32)
      (loop
        local.get 0
        local.get 0
        br_if 1
        br 0)
      i32.const 1
      br 0)
    call 1
    call 0
    i32.const 2
    i32.eq
    return)
  (func))
