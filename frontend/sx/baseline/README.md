# The Baseline Compiler

`sk-compile` (`stack.scm`) takes a program of SX functions (`frontend/sx/source/syntax.scm`) to blocks of YAIR with objects
(`model/yair/object/syntax.scm`) in 1 pass: no intermediate language, no types, no optimizations. `backend/object/lower.scm`
and `backend/amd64-bootstrap` make an ELF of these. Gate: `elab/tests/sx-baseline.sh`

| File | Holds |
| --- | --- |
| `io.scm` | the blocks that make the system calls: stdin to a list of octets, a list of numbers to stdout |
| `stack-io.scm` | the call of function 0, what is done with its result, and the routines that each compiled block jumps to |
| `stack.scm` | the compiler: a block per step of the source's machine, that is constants and a jump to a routine |
| `run.scm` | an interpreter of object YAIR for the tests, ordinary ya-lisp |

A value is an object: the number `256 * T + K` in its 8 octets for a constructor `T` with `K` fields, the fields in its slots.
All variables, waiting values and return blocks are in the slots of 1 more object, the stack

## Refused

The result is `'None` for a program with

- a function 0 that has not exactly 1 parameter, or no function
- a parameter that is neither a variable nor `pAny`
- a variable, a function or the body of a row that is not there
- a call with another number of arguments than the function has parameters
- a spine of arguments, fields or parameters that is none
- a constructor from 65536 on, or with 256 fields or more

The rest is taken, typed or not. In a pattern with a variable twice the last one counts

## Exit Codes

| Code | When |
| --- | --- |
| 0 | the result was `('ok L)`, `L` a list of numbers, and all of it was written, each number modulo 256 |
| 1 | the result was another constructor; nothing was written |
| 2 | no result: no row fits, or `('ok X)` where `X` is no list of numbers. Or a limit was reached. Nothing was written |
| 3 | a system call failed, or a write took 0 octets; a start of the output may have been written |

## Limits

- The stack has 2^28 slots. A variable and a waiting value take 1 each, as does the return block of a call, a `let` or a
  `match` that is not in tail position. A loop by tail calls takes no more of it for more turns
- The input has fewer than 2^32 octets, the output at most that many
- Nothing is freed; the lowering has 2^40 octets for all objects

## What The Theorem Says

For every program `p` with `sk-compile p = 'Some q`, all that `q` may do is allowed by the meaning of `p`:
`refines (yo_traces (DP q)) (sxm_traces (DS p))`, with `DP` and `DS` the programs that the SX values stand for. So an exit
with 0 or 1 and every octet written are right

It does not say that `q` gives a result: `sxm_traces` allows to give up with 2 or 3 at any time, so a compiler whose programs
always exit with 2 satisfies the theorem too, and so does 1 that refuses everything. That programs do end with a result is
only tested. A run of `q` that goes on forever is not excluded either
