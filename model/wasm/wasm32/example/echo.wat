(module
  (type (func (param i32 i32 i32 i32) (result i32)))
  (type (func (param i32)))
  (type (func (param i32 i32 i32 i32) (result i32)))
  (type (func))
  (import "wasi_snapshot_preview1" "fd_write" (func (type 0)))
  (import "wasi_snapshot_preview1" "proc_exit" (func (type 1)))
  (import "wasi_snapshot_preview1" "fd_read" (func (type 2)))
  (func (type 3)
    i32.const 0
    i32.const 0
    i32.const 1
    i32.const 16
    call 2
    i32.load offset=16 align=1
    if
      i32.const 1
      i32.const 0
      i32.const 1
      i32.const 16
      call 0
      call 1
    else
      i32.const 0
      call 1
    end)
  (memory 1 1)
  (export "memory" (memory 0))
  (export "_start" (func 3))
  (data (i32.const 0) "\08\00\00\00\01\00\00\00"))
