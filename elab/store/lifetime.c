/* A failing unit releases its stores before the VM is destroyed. */
#include <stdio.h>
#include "../../bootstrap/lisp/c/vm.h"

int main(int argc, char **argv) {
	size_t len;
	const byte *image = vm_embedded_image(&len);
	struct vm *v = vm_new(image, len, argc, argv);
	int status = vm_run(v), saw_store = v->stores != NULL, live = 0;
	for (struct store *s = v->stores; s; s = s->next)
		live += s->data != NULL;
	vm_free(v);
	if (status == 1 && saw_store && !live)
		return 0;
	fprintf(stderr, "store lifetime: VM status %d, created stores %d, live arenas %d\n", status, saw_store, live);
	return 1;
}
