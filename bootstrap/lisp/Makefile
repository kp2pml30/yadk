.POSIX:

CFLAGS = -std=c23 -O2
VM = c/ovm.c c/store.c c/fasl-encode.c c/fasl-decode.c c/hash.c c/par.c c/prof.c
HEADERS = c/cache-sweep.h c/ovm.h c/ext.h c/fasl.h c/hash.h c/prof.h c/store.h c/vm.h c/blake3/*.h c/blake3/*.c

all: bin/ya-lisp

# loads the image named by its first argument
bin/vm: $(VM) $(HEADERS)
	$(CC) $(CFLAGS) -o $@ $(VM)

# compiles itself until a fixed point
fasl/ol.fasl: bin/vm bin/fixpoint.sh fasl/init.fasl ol.scm owl/*.scm owl/*/*.scm scheme/*.scm ya/*.scm ya/*/*.scm
	sh bin/fixpoint.sh fasl/init.fasl $@

# the VM with the image embedded; the path is relative to c/
bin/ya-lisp: $(VM) $(HEADERS) fasl/ol.fasl
	$(CC) $(CFLAGS) -DYA_IMAGE='"../fasl/ol.fasl"' -o $@ $(VM)

test: bin/ya-lisp
	sh tests/run bin/ya-lisp

clean:
	rm -f fasl/boot.fasl fasl/bootp.fasl fasl/ol.fasl bin/vm bin/ya-lisp
	rm -rf tmp

.PHONY: all test clean
