#define _DEFAULT_SOURCE
#include <fcntl.h>
#include <spawn.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    posix_spawn_file_actions_t actions;
    if (posix_spawn_file_actions_init(&actions) ||
        posix_spawn_file_actions_addopen(&actions, STDIN_FILENO, argv[3], O_RDONLY, 0)) return 2;
    pid_t child;
    char *args[] = {argv[1], argv[2], NULL};
    int failed = posix_spawn(&child, argv[1], &actions, NULL, args, environ);
    posix_spawn_file_actions_destroy(&actions);
    if (failed) return 2;
    int status;
    struct rusage usage;
    if (wait4(child, &status, 0, &usage) != child || !WIFEXITED(status)) return 2;
    if (WEXITSTATUS(status)) return WEXITSTATUS(status);
    printf("%ld\n", usage.ru_maxrss);
    return 0;
}
