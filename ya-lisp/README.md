# ya-lisp

This directory started as the [Owl Lisp](https://gitlab.com/owl-lisp/owl)
source tree, tests and bootstrap image at `7ec11329b87c44834f6099ef2ba00a7e7f597ec4`.
The [MIT notice](../licenses/owl.txt) applies to the upstream code. It is our
language now: threads, mailboxes, the IO multiplexer, the REPL and the libraries
only they used are deleted, `#` is the only line comment, and the reader has raw
strings.

`ya-lisp FILE ARG ...` loads FILE and calls its `main` with a `sys` value, the
program's only way to files and the process (`ya/sys.scm`); `debug-print` writes
to stderr. Effectful and compiler libraries cannot be imported. The runtime
(`owl/runtime.scm`) runs the program under the VM, interns symbols and ends the
process on errors.

Build with `nix build .#ya-lisp` from the repository root: the seed
`fasl/init.fasl` compiles `owl/ol.scm` with `--bootstrap`, which loads every
library from source. `bin/fixpoint.sh fasl/init.fasl fasl/ol.fasl` recompiles
until an image compiles itself byte for byte; the committed seed is that fixed
point. Run `ya-lisp/check.sh` from the repository root for the reader, entry,
fixed point, upstream and project tool tests. `tests/run` runs `tests/*.scm` as
toplevel code with `print` bound to `debug-print`. The upstream README follows,
with its code blocks unindented; much of it describes features since deleted.

# Owl Lisp

Builds:
[![pipeline status](https://gitlab.com/owl-lisp/owl/badges/develop/pipeline.svg)](https://gitlab.com/owl-lisp/owl/commits/develop)

## Overview

Owl Lisp is a functional dialect of the Scheme programming language. It
is mainly based on the applicative subset of the R7RS standard.

## Requirements

You should have make and gcc or clang installed.

## Installation

To install system-wide to /usr

```sh
$ make
$ sudo make install
```

Alternatively you can try it out with

```sh
$ make
$ cp bin/ol /somewhere/convenient
$ /somewhere/convenient/ol
You see a prompt
>
```

## Files

```text
bin/ol      - the owl interpreter/compiler
c/ovm.c     - the virtual machine / shared owl lisp runtime
owl/*.scm   - implementation of owl repl and compiler
fasl/*.fasl - bytecode images for bin/vm used during boot
bin/vm      - plain VM used during boot
c/ol.c      - combined VM and REPL heap image
```

## Usage

Owl can be used either interactively, or to interpret code from files,
or compile programs to fasl-images or c-files. The difference between
an owl program and a plain script is that the program should just have
a function of one argument as the last value, which will be called with
the command line argument list when the program is executed.

In addition to being a regular interpreter, owl also tries to make it
easy to compile programs for different platforms. Owl programs can be
compiled with ol to C-files, which can be compiled to standalone binaries
without needing any owl-specific support files or libraries. The C files
also work on 32- and 64-bit systems, and compile as such at least on
Linux, OpenBSD, and macOS.

For example, to build a hello world program:

```sh
$ echo '(lambda (args) (print "Hello, world!"))' > hello.scm
$ ol -o hello.c hello.scm
$ gcc -o hello hello.c
$ ./hello
Hello, world!
```

Or simply:

```sh
$ echo '(λ (args) (print "Hello, world!"))' \
| ol -x c | gcc -x c -o hello - && ./hello
```

Parts of the compiled programs can be translated to C, instead of being
simply fasl-encoded, to increase speed. Using the --native flag compiles
most of the bytecode to C, and --usual-suspects compiles typically used
functions. To make programs run faster, one can use for example:

```sh
$ ol -O2 -o test.c test.scm && gcc -O2 -o test test.c
```

## Updates and Documentation

For further documentation and updates, see:

- https://haltp.org/owl
- https://gitlab.com/owl-lisp/owl
- https://gitlab.com/owl-lisp

## Links

- Libraries and graphics: https://krzysckh.org/
