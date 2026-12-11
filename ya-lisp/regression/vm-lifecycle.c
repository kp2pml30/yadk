/* $ vm-lifecycle A OUT1 B OUT2 A OUT3 B OUT4: the embedded image runs program A with OUT1 as its
	argument, then B with OUT2 on another VM, then the last 2 at once on 2 threads, all in 1 process */

#include <pthread.h>
#include <stdio.h>

#include "../c/vm.h"

struct run { char *argv[3]; int status; };

static void *run(void *arg) {
	struct run *r = arg;
	size_t len;
	const byte *image = vm_embedded_image(&len);
	struct vm *v = vm_new(image, len, 3, r->argv);
	r->status = vm_run(v);
	vm_free(v);
	return NULL;
}

int main(int argc, char **argv) {
	struct run r[4];
	pthread_t t[2];
	if (argc != 9) {
		fputs("usage: vm-lifecycle A OUT1 B OUT2 A OUT3 B OUT4\n", stderr);
		return 2;
	}
	for (int i = 0; i < 4; i++)
		r[i] = (struct run){ { "ya-lisp", argv[1 + 2 * i], argv[2 + 2 * i] }, -1 };
	run(&r[0]);
	run(&r[1]);
	for (int i = 0; i < 2; i++)
		if (pthread_create(&t[i], NULL, run, &r[2 + i]) != 0) {
			fputs("vm-lifecycle: cannot start a thread\n", stderr);
			return 1;
		}
	for (int i = 0; i < 2; i++)
		pthread_join(t[i], NULL);
	for (int i = 0; i < 4; i++)
		if (r[i].status != 0) {
			fprintf(stderr, "vm-lifecycle: run %d: status %d\n", i + 1, r[i].status);
			return 1;
		}
	return 0;
}
