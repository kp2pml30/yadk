.POSIX:

DESTDIR :=
PREFIX  := /usr
BINDIR  := /bin
MANDIR  := /share/man
INSTALL := install
OS      := unix

HOSTCC  := gcc
CC      := $(HOSTCC)
MAKE	:= make

BINVM   := bin/vm
BINVMRUN:= bin/vm
CROSSCC := i686-w64-mingw32-gcc

CFLAGS := -O2
# defined with =, not := as ext/CFLAGS and ext/LDFLAGS are not yet ready
OL_CFLAGS = `cat $(PWD)/ext/CFLAGS`
OL_LDFLAGS = `cat $(PWD)/ext/LDFLAGS`

# for cross compiling, use these variables to set additional flags
CROSS_CFLAGS =
CROSS_LDFLAGS =

## Pseudo targets

all: owl documentation
owl: bin/ol
documentation: owl doc/ol.1.gz doc/ovm.1.gz


### Lisp boostrap

## virtual machine


bin/vm: c/vm.c
	$(CC) $(CFLAGS) $(OL_CFLAGS) -o $@ $? $(LDFLAGS) $(OL_LDFLAGS)

bin/vm-simple:
	# write a host vm later used to build extensions
	# TODO: assuming unix is the host
	touch ext/unix/enabled
	bin/make_c.sh simple
	echo 'static void *heap = 0;' | cat - c/_vm.c | $(HOSTCC) -o $@ $(CFLAGS) $(OL_CFLAGS) -x c -

c/_vm.c: bin/vm-simple c/ovm.c c/ovm.h ext/*/*.c
	# remove comments and most white-space
	#sed -f bin/compact.sed $? >$@
	# clean old build system choice
	rm -f ext/unix/enabled
	rm -f ext/win32/enabled

	# enable chosen os functions
	touch ext/$(OS)/enabled
	bin/make_c.sh

c/vm.c: c/_vm.c
	echo 'static void *heap = 0;' | cat - $? >$@

## bytecode image (fixedpoint)

fasl/ol.fasl: fasl/init.fasl owl/*.scm owl/*/*.scm scheme/*.scm ya/*.scm
	# selfcompile until a fixed point is reached
	$(MAKE) bin/vm
	VM=$(BINVMRUN) sh bin/fixpoint.sh fasl/init.fasl $@

## binary image

c/ol.c: fasl/ol.fasl
	# compile the binary using the fixed point image
	$(BINVMRUN) fasl/ol.fasl --bootstrap owl/ol.scm -s some -o $@

bin/ol: c/ol.c
	$(CC) $(CFLAGS) $(OL_CFLAGS) -o bin/olp $? $(LDFLAGS) $(OL_LDFLAGS)
	sh tests/run bin/olp
	test '!' -f $@ || mv $@ bin/ol-old
	mv bin/olp $@

c/ol-small.c: fasl/ol.fasl
	# without native instructions
	$(BINVMRUN) fasl/ol.fasl --bootstrap owl/ol.scm -s none -o $@

### Documentation

## manual pages

.SUFFIXES: .1 .1.gz
.1.1.gz:
	gzip -9n < $< > $@

### Tests

fasltest: bin/vm fasl/ol.fasl
	sh tests/run bin/vm fasl/ol.fasl

test: bin/ol
	sh tests/run bin/ol

## Automatically generated data

owl/unicode-char-folds.scm:
	echo "(define char-folds '(" >owl/unicode-char-folds.scm
	curl http://www.unicode.org/Public/6.0.0/ucd/CaseFolding.txt | grep "[0-9A-F]* [SFC]; " | sed -re 's/ #.*//' -e 's/( [SFC])?;//g' -e 's/^/ /' -e 's/ / #x/g' -e 's/ /(/' -e 's/$$/)/' | tr "[A-F]" "[a-f]" >> owl/unicode-char-folds.scm
	echo '))' >>owl/unicode-char-folds.scm

## Installation

install: bin/ol bin/vm doc/ol.1.gz doc/ovm.1.gz
	-mkdir -p $(DESTDIR)$(PREFIX)$(BINDIR)
	-mkdir -p $(DESTDIR)$(PREFIX)$(MANDIR)/man1
	$(INSTALL) -m 755 bin/ol $(DESTDIR)$(PREFIX)$(BINDIR)/ol
	$(INSTALL) -m 755 bin/vm $(DESTDIR)$(PREFIX)$(BINDIR)/ovm
	$(INSTALL) -m 644 doc/ol.1.gz $(DESTDIR)$(PREFIX)$(MANDIR)/man1/ol.1.gz
	$(INSTALL) -m 644 doc/ovm.1.gz $(DESTDIR)$(PREFIX)$(MANDIR)/man1/ovm.1.gz

uninstall:
	-rm -f $(DESTDIR)$(PREFIX)$(BINDIR)/ol
	-rm -f $(DESTDIR)$(PREFIX)$(BINDIR)/ovm
	-rm -f $(DESTDIR)$(PREFIX)$(MANDIR)/man1/ol.1.gz
	-rm -f $(DESTDIR)$(PREFIX)$(MANDIR)/man1/ovm.1.gz

clean:
	-rm -f fasl/boot.fasl fasl/bootp.fasl fasl/ol.fasl
	-rm -f c/_vm.c c/vm.c c/ol.c
	-rm -f doc/*.gz
	-rm -rf tmp
	-rm -f bin/ol bin/ol-old bin/vm bin/vm-simple

cross:
	$(MAKE) CC=$(CROSSCC) OS=win32 LDFLAGS='$(LDFLAGS) $(OL_LDFLAGS) $(CROSS_LDFLAGS) -lws2_32' BINVMRUN="`which wine` bin/vm.exe" BINVM=bin/vm.exe CFLAGS='$(CFLAGS) $(OL_CFLAGS) $(CROSS_CFLAGS)' bin/ol.exe

bin/ol.exe: c/ol.c
	$(CC) $(CFLAGS) $(OL_CFLAGS) -o bin/ol $? $(LDFLAGS) $(OL_LDFLAGS)

.PHONY: all documentation owl clean install uninstall test fasltest OS cross
