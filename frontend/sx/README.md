# SX to YAIR

The frontend of the SX compiler, written in SX: `fs-blocks` (`front.scm`) takes a program of `ast.scm` to blocks of YAIR with
the dialect `sx` (`model/yair/sx.scm`). `bootstrap/arena` lowers these to YAIR 0, `bootstrap/sx-compiler/src/sx/compile.scm`
composes both with the backend, `cmd/sxcc.sh` runs that. Gate: `elab/tests/sxc.sh`

| File | Holds |
| --- | --- |
| `ast.scm` | the input: arguments, scrutinees and results are variables, patterns are as in SX |
| `read.scm` | a checked SX program to the input, ordinary ya-lisp, untrusted |
| `gen.scm` | functions to blocks over named variables: matches, calls that return to a frame |
| `equal.scm` | `sx-equal?` as 1 more function, made from the constructors' numbers of fields |
| `front.scm` | names to de Bruijn indices, the start and the end of a run |

The functions pass no state from 1 recursive call to the next and are not mutually recursive, as the export to MM0 asks
(SX4.14): a block is named by its path in the function, not by a counter

A block has at most 64 values, and what is live at its end counts twice, there and as arguments. So a program is refused
(`tooWide`) at about 25 variables live across a call or 27 distinct ones in a constructor

## What is to be proved

Nothing here is proved yet. The statements aimed for, `~>*` being a run:

**Trees.** A numbering `t` of the program's head symbols, injective, relates an SX value to a tree:
`tree (sx_S X1 .. Xn) = tNode (t S) (tree X1 .. tree Xn)`. `ev FS r E V`, the least relation closed under the rules of
`ast.scm`, says that expression `E` has the tree `V` when variable `x` has the tree `r x`

**Frontend.** If `ev FS {} E V` for the body `E` of function 0, then the run of `fs-blocks (prog NS FS)` from `lStart` with no
frame exits, with 0 if `V` is the tree of `'True` and with 1 if of `'False`. By induction on `ev`, of the code and blocks
`gen N BS = fs-gen E l K q`, `BS` among the program's blocks: from `N` at values that agree with `r` on the variables free in
`N`, and with the frames `F`,

- `K = kRet`: `~>*` the return point of `F`'s top frame, its parameter `V`, the frames still `F`
- `K = kGo m x ys`: `~>*` block `m`, its parameters `V` and `r ys`, the frames still `F`

The last alternative of an `eLast` is taken without a test, so a rule of `ev` for it has that `x` matches

**Arena.** `ref M hp w V`, that word `w` stands for the tree `V` in the cells `M`: `w + n < hp` for the `n` fields of `V`, cell
`w` holds the tag and cell `w + 1 + i` a word that stands for field `i`. A frame is the number of its return point and 1
such word per value; the frames fill the cells from `sp` to `2^K`. The relation between a state of the source and one of the
lowered program: the same block and position, up to cuts, `ref M hp w V` for every value in scope and in a frame, the
layout of the frames, and `hp <= sp`

- frozen cells: a step of the lowered program does not lower `hp` and writes no cell below it, so
  `ref M hp w V -> ref M' hp' w V` over any run: a write is at `hp` or above and below the old `sp`
- simulation: a step of the source is 1 or more steps of the lowered program to a related state, or these reach `lAbort`
- so a run of the lowered program that exits, exits with what the source's run exits with. It can fault, but only in
  `lAbort`, which is entered only when fewer cells are free than a tree or a frame takes

Both with the backend's theorem: a run of the ELF that exits with 0 shows that function 0 is `'True`

## Over the bottom subset

A second path, the one meant to compile itself: `lift.scm` (ya-lisp, untrusted) takes a checked program to `core.scm`, first
order code over numbered cells where matches, joins and continuations are already resolved, and to the octets that the
compiler reads. `refboot.scm` turns that into blocks over the objects of `model/yair/refboot.scm`, a stand-in for the dialect
`ref`: it knows a field's index and a tag's number, nothing of their layout. `bootstrap/arena/refboot.scm` lowers these to
the bottom subset (`model/yair/bottom/syntax.scm`), `backend/amd64-bootstrap` makes the ELF, and
`bootstrap/sx-compiler/src/sx/main.scm` composes them into a program from stdin to stdout. `cmd/sxelf.sh` runs it. Gate:
`elab/tests/sxelf.sh`
