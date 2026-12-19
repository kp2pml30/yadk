;; ya-elab/tests/sx/data/prem/ops.sxv as WebAssembly text: every simple instruction of the subset
(module
  (memory 1)
  (data (i32.const 0) "\04\05\06")
  (func (param i64) (result i32) (local i32 i64)
    i64.const -1
    local.get 0
    i64.add
    local.set 2
    i32.const 7
    i32.const 9
    i32.add
    i32.const 1
    i32.sub
    local.get 2
    i64.const 1
    i64.sub
    i64.const 3
    i64.eq
    i32.eqz
    local.get 2
    i64.eqz
    i32.eq
    local.set 1
    (loop (result i32)
      i32.const 0
      br_if 0
      memory.size)
    (block
      i32.const 3
      br_if 0)
    i32.const 5
    i32.const 200
    i32.store8 offset=3
    i32.const 5
    i32.load8_u offset=3
    return))
