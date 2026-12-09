# ya-lisp

This directory vendors the full [Owl Lisp](https://gitlab.com/owl-lisp/owl)
source tree, tests and bootstrap image at `7ec11329b87c44834f6099ef2ba00a7e7f597ec4`.
The [MIT notice](../licenses/owl.txt) applies to the upstream code.
Our changes to upstream files: `owl/sexp.scm` (raw strings, `#` comments, `;`
is a read error), `owl/repl.scm` (loading a missing file fails outside the
REPL), `#` comments instead of `;` in every Lisp file, and `fasl/init.fasl`
rebuilt from this tree. Ours alone:
`check.sh`, `regression/` and this header.

Build with `nix build .#ya-lisp` from the repository root. The seed compiles
`owl/ol.scm` from source so the executable embeds our reader, not the seed's.
Run `ya-lisp/check.sh` from the repository root for the reader, upstream and
project tool tests. It runs all active `tests/*.scm` and `tests/*.sh` in a
temporary copy, including tests for Owl features outside the pure subset.
It follows upstream's `tests/run all`: the 9 files ending in `scm_` or `sh_`
are disabled upstream; `tests/mkrat/` exercises a separately compiled custom
C extension, not the packaged runtime. The upstream README follows, with its
code blocks unindented.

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
